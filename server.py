#!/usr/bin/env python3
"""سایت کانون بازنشستگان شریف — بدون نیاز به نصب هیچ کتابخانه‌ای (فقط Python 3.9+).

دیتابیس:
  • اگر فایل connection.txt وجود داشته باشد  →  SQL Server (از طریق PowerShell داخلی ویندوز)
  • در غیر این صورت                          →  SQLite (فایل data.db) برای تست سریع

اجرا:        python server.py
تست اتصال:   python server.py --check-db
سپس:         http://127.0.0.1:8000       (کاربر نمونه: demo / Demo@1234)
"""
import argparse
import atexit
import base64
import hashlib
import hmac
import json
import mimetypes
import os
import re
import secrets
import sqlite3
import subprocess
import sys
import threading
import time
from datetime import datetime, timedelta, timezone
from http.cookies import SimpleCookie
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qsl, unquote, urlparse

BASE = Path(__file__).resolve().parent
FRONT = (BASE / "frontend").resolve()
SQLITE_PATH = Path(os.getenv("SQLITE_PATH", str(BASE / "data.db"))).resolve()

PUBLIC_DEMO = os.getenv("PUBLIC_DEMO", "false").lower() == "true"
DEMO_USERNAME = os.getenv("DEMO_USERNAME", "demo").strip() or "demo"
DEMO_PASSWORD = os.getenv("DEMO_PASSWORD", "Demo@1234")
DEMO_ADMIN_USERNAME = os.getenv("DEMO_ADMIN_USERNAME", "admin").strip() or "admin"
DEMO_ADMIN_PASSWORD = os.getenv("DEMO_ADMIN_PASSWORD", "Admin@1234")

SESSION_MINUTES = int(os.getenv("SESSION_MINUTES", "60"))
COOKIE_SECURE = os.getenv("COOKIE_SECURE", "false").lower() == "true"
DEMO_SHOW_CODE = os.getenv("DEMO_SHOW_CODE", "true").lower() == "true"   # فقط برای نمایش آزمایشی
MAX_FAILED, LOCK_MIN = 5, 15
CODE_TTL_MIN, CODE_MAX_ATTEMPTS, RESET_REQ_LIMIT, RESET_TOKEN_MIN = 5, 5, 3, 10
PBKDF2_ITER = 600_000

GENERIC_FORGOT = "اگر اطلاعات واردشده صحیح باشد، کد تأیید به موبایل ثبت‌شده ارسال می‌شود."
BAD_CODE = "کد تأیید نادرست یا منقضی شده است."


# ───────────────────────── زمان ─────────────────────────
def ts(minutes: float = 0) -> str:
    """زمان UTC به‌صورت 'YYYY-MM-DD HH:MM:SS' (قابل مقایسه در SQLite و SQL Server)."""
    return (datetime.now(timezone.utc) + timedelta(minutes=minutes)).strftime("%Y-%m-%d %H:%M:%S")


def today() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d")


# ───────────────────────── امنیت ─────────────────────────
def _load_secret() -> bytes:
    if os.getenv("SECRET_KEY"):
        return os.environ["SECRET_KEY"].encode()
    f = BASE / "secret.key"
    if f.exists():
        return f.read_bytes()
    k = secrets.token_bytes(32)
    f.write_bytes(k)
    return k


SECRET = _load_secret()


def b64(b: bytes) -> str:
    return base64.urlsafe_b64encode(b).rstrip(b"=").decode()


def unb64(s: str) -> bytes:
    return base64.urlsafe_b64decode(s + "=" * (-len(s) % 4))


def hash_pw(pw: str) -> str:
    salt = secrets.token_bytes(16)
    h = hashlib.pbkdf2_hmac("sha256", pw.encode(), salt, PBKDF2_ITER)
    return f"pbkdf2${PBKDF2_ITER}${b64(salt)}${b64(h)}"


def verify_pw(stored: str, pw: str) -> bool:
    try:
        _, it, salt, h = stored.split("$")
        calc = hashlib.pbkdf2_hmac("sha256", pw.encode(), unb64(salt), int(it))
        return hmac.compare_digest(calc, unb64(h))
    except Exception:
        return False


DUMMY_HASH = hash_pw("dummy-password")  # برای یکسان‌ماندن زمان پاسخ وقتی کاربر وجود ندارد


def pw_version(stored: str) -> str:
    return hashlib.sha256(stored.encode()).hexdigest()[:16]


def code_hash(account_id: int, code: str) -> str:
    return hmac.new(SECRET, f"{account_id}:{code}".encode(), hashlib.sha256).hexdigest()  # ۶۴ کاراکتر


def make_token(account_id: int, purpose: str, minutes: int, pv: str) -> str:
    payload = json.dumps({"sub": account_id, "p": purpose, "pv": pv, "exp": int(time.time()) + minutes * 60},
                         separators=(",", ":")).encode()
    body = b64(payload)
    return body + "." + b64(hmac.new(SECRET, body.encode(), hashlib.sha256).digest())


def read_token(token: str, purpose: str):
    try:
        body, sig = token.split(".")
        good = b64(hmac.new(SECRET, body.encode(), hashlib.sha256).digest())
        if not hmac.compare_digest(sig, good):
            return None
        d = json.loads(unb64(body))
        if d["p"] != purpose or d["exp"] < time.time():
            return None
        return d
    except Exception:
        return None


_DIGITS = str.maketrans("۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩", "01234567890123456789")


def norm(s) -> str:
    return str(s or "").translate(_DIGITS).strip()


def password_problem(pw: str):
    if len(pw) < 8:
        return "رمز عبور باید حداقل ۸ کاراکتر باشد."
    if not re.search(r"[A-Za-z]", pw) or not re.search(r"\d", pw):
        return "رمز عبور باید شامل حروف انگلیسی و عدد باشد."
    return None


def to_jalali(iso):
    """'2026-04-09' → '1405/01/20'"""
    if not iso:
        return None
    gy, gm, gd = map(int, str(iso)[:10].split("-"))
    g_d_m = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334]
    jy = 979
    gy -= 1600
    gy2 = gy + 1 if gm > 2 else gy
    days = 365 * gy + (gy2 + 3) // 4 - (gy2 + 99) // 100 + (gy2 + 399) // 400 - 80 + gd + g_d_m[gm - 1]
    jy += 33 * (days // 12053)
    days %= 12053
    jy += 4 * (days // 1461)
    days %= 1461
    if days > 365:
        jy += (days - 1) // 365
        days = (days - 1) % 365
    if days < 186:
        jm, jd = 1 + days // 31, 1 + days % 31
    else:
        jm, jd = 7 + (days - 186) // 30, 1 + (days - 186) % 30
    return f"{jy}/{jm:02d}/{jd:02d}"


def jalali_to_gregorian(jy, jm, jd):
    jy += 1595
    days = -355668 + (365 * jy) + ((jy // 33) * 8) + (((jy % 33) + 3) // 4) + jd
    days += ((jm - 1) * 31) if jm < 7 else (((jm - 7) * 30) + 186)
    gy = 400 * (days // 146097)
    days %= 146097
    if days > 36524:
        days -= 1
        gy += 100 * (days // 36524)
        days %= 36524
        if days >= 365:
            days += 1
    gy += 4 * (days // 1461)
    days %= 1461
    if days > 365:
        gy += (days - 1) // 365
        days = (days - 1) % 365
    gd = days + 1
    leap = (gy % 4 == 0 and gy % 100 != 0) or gy % 400 == 0
    sal = [0, 31, 29 if leap else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    gm = 0
    while gm < 13 and gd > sal[gm]:
        gd -= sal[gm]
        gm += 1
    return gy, gm, gd


def parse_date(v, required=False):
    """'1405/01/20' (شمسی) یا '2026-04-09' (میلادی) → '2026-04-09'"""
    v = norm(v).replace("-", "/") if v else ""
    if not v:
        if required:
            raise Err(400, "تاریخ را وارد کنید.")
        return None
    try:
        y, m, d = [int(x) for x in v.split("/")]
        if y < 1800:
            if not (1300 <= y <= 1500 and 1 <= m <= 12 and 1 <= d <= 31):
                raise ValueError
            y, m, d = jalali_to_gregorian(y, m, d)
        datetime(y, m, d)
        return f"{y:04d}-{m:02d}-{d:02d}"
    except Exception:
        raise Err(400, "تاریخ نامعتبر است (مثال: 1405/01/20).")


def send_sms(mobile: str, text: str):
    print(f"[SMS → {mobile}] {text}", flush=True)  # در نسخه‌ی واقعی به شرکت پیامکی وصل می‌شود


# ───────────────────────── لایه‌ی دیتابیس ─────────────────────────
# همه‌ی پرس‌وجوها با نام جدول/ستون‌های database.sql نوشته شده‌اند و با پارامتر «?» (بدون الحاق متن).
class Bin(str):
    """مقدار باینری (برای ستون‌های VARBINARY مثل هش رمز). متنِ ASCII ذخیره می‌شود."""


class DbError(Exception):
    pass


class SqliteDB:
    def __init__(self):
        self.c = sqlite3.connect(SQLITE_PATH, timeout=10)
        self.c.row_factory = sqlite3.Row

    def q(self, sql, params=()):
        cur = self.c.execute(sql, [str(p) if isinstance(p, Bin) else p for p in params])
        rows = [dict(r) for r in cur.fetchall()]
        self.c.commit()
        return rows

    def close(self):
        self.c.close()


# اسکریپت PowerShell: یک پردازش دائمی که درخواست‌ها را به‌صورت JSON (هر خط یک درخواست) می‌گیرد،
# با System.Data.SqlClient (داخل خود ویندوز) روی SQL Server اجرا می‌کند و نتیجه را JSON برمی‌گرداند.
BRIDGE_PS = r"""
$ErrorActionPreference = 'Stop'
$ProgressPreference = 'SilentlyContinue'
$inv = [Globalization.CultureInfo]::InvariantCulture
[Threading.Thread]::CurrentThread.CurrentCulture = $inv
Add-Type -AssemblyName System.Web.Extensions
Add-Type -AssemblyName System.Data
$ser = New-Object System.Web.Script.Serialization.JavaScriptSerializer
$ser.MaxJsonLength = 2147483647
$utf8 = New-Object System.Text.UTF8Encoding($false)
$inp = New-Object System.IO.StreamReader([Console]::OpenStandardInput(), $utf8)
$out = New-Object System.IO.StreamWriter([Console]::OpenStandardOutput(), $utf8)
$out.AutoFlush = $true
function JStr($s) {
  $sb = New-Object System.Text.StringBuilder
  [void]$sb.Append([char]34)
  foreach ($ch in $s.ToCharArray()) {
    $n = [int]$ch
    if ($n -eq 34) { [void]$sb.Append('\"') }
    elseif ($n -eq 92) { [void]$sb.Append('\\') }
    elseif ($n -lt 32 -or $n -gt 126) { [void]$sb.Append(('\u{0:x4}' -f $n)) }
    else { [void]$sb.Append($ch) }
  }
  [void]$sb.Append([char]34)
  return $sb.ToString()
}
function ToJ($o) {
  if ($null -eq $o) { return 'null' }
  if ($o -is [string]) { return (JStr $o) }
  if ($o -is [bool]) { if ($o) { return 'true' } else { return 'false' } }
  if ($o -is [int64] -or $o -is [int32]) { return $o.ToString($inv) }
  if ($o -is [double]) { return $o.ToString('R', $inv) }
  if ($o -is [System.Collections.IDictionary]) {
    $parts = New-Object System.Collections.Generic.List[string]
    foreach ($k in @($o.Keys)) { $parts.Add((JStr ([string]$k)) + ':' + (ToJ $o[$k])) }
    return '{' + ([string]::Join(',', $parts.ToArray())) + '}'
  }
  if ($o -is [System.Collections.IEnumerable]) {
    $parts = New-Object System.Collections.Generic.List[string]
    foreach ($e in $o) { $parts.Add((ToJ $e)) }
    return '[' + ([string]::Join(',', $parts.ToArray())) + ']'
  }
  return (JStr ([string]$o))
}
function Send($o) { $out.WriteLine((ToJ $o)) }
$conn = New-Object System.Data.SqlClient.SqlConnection($env:SHARIF_CONN)
try { $conn.Open(); Send @{ ready = $true } }
catch { Send @{ ready = $false; error = [string]$_.Exception.Message }; exit 1 }
try {
while ($true) {
  $line = $inp.ReadLine()
  if ($line -eq $null) { break }
  $rd = $null
  try {
    $req = $ser.DeserializeObject($line)
    $cmd = $conn.CreateCommand()
    $cmd.CommandText = [string]$req['sql']
    $cmd.CommandTimeout = 30
    $i = 0
    foreach ($v in $req['params']) {
      $pn = '@p' + $i
      if ($v -eq $null) { $val = [DBNull]::Value }
      elseif ($v -is [System.Collections.IDictionary]) { $val = [Text.Encoding]::ASCII.GetBytes([string]$v['bin']) }
      else { $val = $v }
      [void]$cmd.Parameters.AddWithValue($pn, $val)
      $i++
    }
    if ($req['mode'] -eq 'query') {
      $rd = $null
      $rd = $cmd.ExecuteReader()
      $rows = New-Object 'System.Collections.Generic.List[object]'
      while ($rd.Read()) {
        $row = New-Object 'System.Collections.Generic.Dictionary[string,object]'
        for ($c = 0; $c -lt $rd.FieldCount; $c++) {
          $name = [string]$rd.GetName($c)
          if ($rd.IsDBNull($c)) { $row.Add($name, $null) }
          else {
            $val = $rd.GetValue($c)
            if ($val -is [DateTime]) {
              if ($rd.GetDataTypeName($c) -eq 'date') { $o = [string]$val.ToString('yyyy-MM-dd', $inv) }
              else { $o = [string]$val.ToString('yyyy-MM-dd HH:mm:ss', $inv) }
            }
            elseif ($val -is [byte[]]) { $o = [string][Text.Encoding]::ASCII.GetString($val) }
            elseif ($val -is [decimal]) {
              if ($val -eq [math]::Floor($val)) { $o = [int64]$val } else { $o = [double]$val }
            }
            elseif ($val -is [string]) { $o = [string]$val }
            elseif ($val -is [bool]) { $o = [bool]$val }
            elseif ($val -is [byte] -or $val -is [int16] -or $val -is [int32] -or $val -is [int64]) { $o = [int64]$val }
            elseif ($val -is [single] -or $val -is [double]) { $o = [double]$val }
            else { $o = [string]$val.ToString() }
            $row.Add($name, $o)
          }
        }
        $rows.Add($row)
      }
      $rd.Close()
      Send @{ ok = $true; rows = $rows }
    }
    else {
      $n = $cmd.ExecuteNonQuery()
      Send @{ ok = $true; rows = (New-Object 'System.Collections.Generic.List[object]'); affected = [int64]$n }
    }
    $cmd.Dispose()
  }
  catch {
    if ($null -ne $rd) { if (-not $rd.IsClosed) { $rd.Close() } }
    $rd = $null
    [Console]::Error.WriteLine('ERR: ' + $_.Exception.Message)
    Send @{ ok = $false; error = [string]$_.Exception.Message }
  }
}
}
catch { [Console]::Error.WriteLine('FATAL: ' + ($_ | Out-String)); exit 2 }
"""


class MssqlBridge:
    def __init__(self, conn_str: str):
        if "connect timeout" not in conn_str.lower():
            conn_str = conn_str.rstrip("; ") + ";Connect Timeout=15"
        self.conn_str = conn_str
        self.lock = threading.RLock()
        self.proc = None
        self._start()
        atexit.register(self.close)

    def _readline(self):
        line = self.proc.stdout.readline()
        return json.loads(line.decode("utf-8-sig")) if line else None

    def _start(self):
        env = dict(os.environ, SHARIF_CONN=self.conn_str)
        override = os.getenv("SHARIF_BRIDGE_CMD")  # فقط برای تست خودکار
        if override:
            cmd = json.loads(override)
        else:
            enc = base64.b64encode(BRIDGE_PS.encode("utf-16-le")).decode()
            cmd = ["powershell.exe", "-NoProfile", "-NonInteractive", "-InputFormat", "None",
                   "-ExecutionPolicy", "Bypass", "-EncodedCommand", enc]
        self.errlog = open(BASE / "bridge-error.log", "wb")
        try:
            self.proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self.errlog,
                                         env=env, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        except FileNotFoundError:
            raise DbError("PowerShell پیدا نشد. این روش فقط روی ویندوز کار می‌کند.")
        hello = self._readline()
        if not hello or not hello.get("ready"):
            raise DbError((hello or {}).get("error") or "اتصال به SQL Server برقرار نشد (جزئیات در bridge-error.log).")

    def _errtail(self):
        try:
            raw = (BASE / "bridge-error.log").read_bytes()[-1500:]
            txt = raw.decode("utf-8", errors="replace").replace("\x00", "").strip()
        except Exception:
            txt = ""
        code = self.proc.poll() if self.proc else None
        return f"(کد خروج PowerShell: {code}) {txt}".strip()

    def q(self, sql, params=(), raw=False):
        if raw:  # اجرای مستقیم یک بخش SQL (بدون جایگزینی «?»)؛ برای database.sql
            sql2, plist, mode = sql, [], "exec"
        else:
            counter = iter(range(10 ** 6))
            sql2 = re.sub(r"\?", lambda m: f"@p{next(counter)}", sql)
            plist = [{"bin": str(p)} if isinstance(p, Bin) else p for p in params]
            mode = "query" if sql.lstrip().upper().startswith("SELECT") else "exec"
        payload = (json.dumps({"mode": mode, "sql": sql2, "params": plist}, ensure_ascii=True) + "\n").encode("ascii")
        with self.lock:
            for attempt in (1, 2):
                try:
                    if self.proc.poll() is not None:
                        self._start()
                    self.proc.stdin.write(payload)
                    self.proc.stdin.flush()
                    resp = self._readline()
                    if resp is None:
                        raise BrokenPipeError
                    break
                except (BrokenPipeError, OSError):
                    if attempt == 2:
                        raise DbError("ارتباط با SQL Server قطع شد.\n  جزئیات PowerShell: " + self._errtail())
                    self._start()
        if not resp.get("ok"):
            raise DbError(resp.get("error") or "خطای نامشخص دیتابیس")
        return resp.get("rows") or []

    def close(self):  # برای اشتراکی بودن اتصال، بین درخواست‌ها بسته نمی‌شود
        pass

    def shutdown(self):
        try:
            if self.proc and self.proc.poll() is None:
                self.proc.stdin.close()
                self.proc.terminate()
        except Exception:
            pass


def load_conn_string():
    s = os.getenv("DB_CONNECTION_STRING")
    if s:
        return s.strip()
    f = BASE / "connection.txt"
    if f.exists():
        for line in f.read_text(encoding="utf-8-sig").splitlines():
            line = line.strip()
            if line and not line.startswith("#"):
                return line
    return None


BRIDGE = None  # در main مقداردهی می‌شود (فقط وقتی SQL Server انتخاب شده)


def open_db():
    return BRIDGE if BRIDGE else SqliteDB()


def one(db, sql, *a):
    rows = db.q(sql, a)
    return rows[0] if rows else None


def many(db, sql, *a):
    return db.q(sql, a)


def run(db, sql, *a):
    db.q(sql, a)


# ساختار SQLite (فقط برای حالت تست؛ با همان نام‌های database.sql)
SQLITE_SCHEMA = """
CREATE TABLE IF NOT EXISTS Members(MemberId INTEGER PRIMARY KEY AUTOINCREMENT, MembershipNo TEXT UNIQUE,
  NationalCode TEXT UNIQUE, FirstName TEXT, LastName TEXT, FatherName TEXT, BirthDate TEXT, Mobile TEXT, Email TEXT,
  Address TEXT, Department TEXT, RetirementDate TEXT, IsActive INTEGER DEFAULT 1, CreatedAt TEXT DEFAULT CURRENT_TIMESTAMP);
CREATE TABLE IF NOT EXISTS Roles(RoleId INTEGER PRIMARY KEY, RoleName TEXT);
CREATE TABLE IF NOT EXISTS Accounts(AccountId INTEGER PRIMARY KEY AUTOINCREMENT, MemberId INTEGER UNIQUE,
  UserName TEXT UNIQUE, PasswordHash TEXT, PasswordAlgo TEXT DEFAULT 'pbkdf2', RoleId INTEGER DEFAULT 1,
  FailedCount INTEGER DEFAULT 0, LockedUntil TEXT, MustChangePwd INTEGER DEFAULT 1, LastLoginAt TEXT);
CREATE TABLE IF NOT EXISTS PasswordResets(ResetId INTEGER PRIMARY KEY AUTOINCREMENT, AccountId INTEGER, CodeHash TEXT,
  ExpiresAt TEXT, Attempts INTEGER DEFAULT 0, UsedAt TEXT, RequestIp TEXT, CreatedAt TEXT DEFAULT CURRENT_TIMESTAMP);
CREATE TABLE IF NOT EXISTS LoginLog(LogId INTEGER PRIMARY KEY AUTOINCREMENT, AccountId INTEGER, UserName TEXT,
  Success INTEGER, Ip TEXT, UserAgent TEXT, At TEXT DEFAULT CURRENT_TIMESTAMP);
CREATE TABLE IF NOT EXISTS Payslips(PayslipId INTEGER PRIMARY KEY AUTOINCREMENT, MemberId INTEGER, PeriodYear INTEGER,
  PeriodMonth INTEGER, BaseSalary INTEGER, Allowances INTEGER DEFAULT 0, TotalDeduct INTEGER DEFAULT 0,
  PublishedAt TEXT DEFAULT CURRENT_TIMESTAMP);
CREATE TABLE IF NOT EXISTS SalaryOrders(OrderId INTEGER PRIMARY KEY AUTOINCREMENT, MemberId INTEGER, OrderNo TEXT,
  IssueDate TEXT, EffectiveFrom TEXT, BaseSalary INTEGER, FilePath TEXT);
CREATE TABLE IF NOT EXISTS DeductionTypes(DeductionTypeId INTEGER PRIMARY KEY AUTOINCREMENT, Title TEXT UNIQUE);
CREATE TABLE IF NOT EXISTS Deductions(DeductionId INTEGER PRIMARY KEY AUTOINCREMENT, MemberId INTEGER,
  DeductionTypeId INTEGER, PeriodYear INTEGER, PeriodMonth INTEGER, Amount INTEGER, Note TEXT);
CREATE TABLE IF NOT EXISTS LoanTypes(LoanTypeId INTEGER PRIMARY KEY AUTOINCREMENT, Title TEXT UNIQUE,
  MaxAmount INTEGER, MaxInstallments INTEGER);
CREATE TABLE IF NOT EXISTS LoanRequests(LoanRequestId INTEGER PRIMARY KEY AUTOINCREMENT, MemberId INTEGER,
  LoanTypeId INTEGER, Amount INTEGER, Installments INTEGER, Status INTEGER DEFAULT 0, ReviewerNote TEXT,
  RequestedAt TEXT DEFAULT CURRENT_TIMESTAMP, DecidedAt TEXT);
CREATE TABLE IF NOT EXISTS InsurancePlans(PlanId INTEGER PRIMARY KEY AUTOINCREMENT, Title TEXT UNIQUE, Insurer TEXT);
CREATE TABLE IF NOT EXISTS MemberInsurances(Id INTEGER PRIMARY KEY AUTOINCREMENT, MemberId INTEGER, PlanId INTEGER,
  PolicyNo TEXT, StartDate TEXT, EndDate TEXT);
CREATE TABLE IF NOT EXISTS ContentCategories(CategoryId INTEGER PRIMARY KEY, Title TEXT UNIQUE);
CREATE TABLE IF NOT EXISTS Posts(PostId INTEGER PRIMARY KEY AUTOINCREMENT, CategoryId INTEGER, Title TEXT, Summary TEXT,
  Body TEXT, CoverPath TEXT, IsPublished INTEGER DEFAULT 0, PublishedAt TEXT, AuthorAccountId INTEGER);
"""
TABLES = ["Members", "Roles", "Accounts", "PasswordResets", "LoginLog", "Payslips", "SalaryOrders", "DeductionTypes",
          "Deductions", "LoanTypes", "LoanRequests", "InsurancePlans", "MemberInsurances", "ContentCategories", "Posts"]


def init_db(seed=True):
    if not BRIDGE:
        c = sqlite3.connect(SQLITE_PATH)
        c.executescript(SQLITE_SCHEMA)
        c.commit()
        c.close()
    db = open_db()
    try:
        run(db, "SELECT COUNT(*) AS c FROM Members")
    except DbError as e:
        raise DbError(f"جدول‌ها پیدا نشد. ابتدا فایل database.sql را در SSMS اجرا کنید.\n  جزئیات: {e}")
    if seed:
        seed_demo(db)


def seed_demo(db):
    """داده‌ی نمونه؛ فقط چیزهایی که وجود ندارند اضافه می‌شوند."""
    if not one(db, "SELECT 1 AS x FROM Roles WHERE RoleId=1"):
        for rid, name in [(1, "Member"), (2, "Staff"), (3, "Admin")]:
            if not one(db, "SELECT 1 AS x FROM Roles WHERE RoleId=?", rid):
                run(db, "INSERT INTO Roles(RoleId,RoleName) VALUES(?,?)", rid, name)
    if not one(db, "SELECT 1 AS x FROM ContentCategories WHERE CategoryId=1"):
        for cid, t in [(1, "اخبار"), (2, "اطلاعیه"), (3, "مقاله"), (4, "نشر کتاب")]:
            run(db, "INSERT INTO ContentCategories(CategoryId,Title) VALUES(?,?)", cid, t)
    if not one(db, "SELECT 1 AS x FROM LoanTypes"):
        for t, mx, n in [("وام ضروری", 100_000_000, 24), ("وام دانشجویی", 150_000_000, 36), ("وام ازدواج", 200_000_000, 48)]:
            run(db, "INSERT INTO LoanTypes(Title,MaxAmount,MaxInstallments) VALUES(?,?,?)", t, mx, n)
    if not one(db, "SELECT 1 AS x FROM DeductionTypes"):
        for t in ["قسط وام ضروری", "حق عضویت کانون", "بیمه تکمیلی"]:
            run(db, "INSERT INTO DeductionTypes(Title) VALUES(?)", t)
    if not one(db, "SELECT 1 AS x FROM InsurancePlans"):
        for t in ["بیمه تکمیلی درمان", "بیمه عمر و حوادث"]:
            run(db, "INSERT INTO InsurancePlans(Title) VALUES(?)", t)

    m = one(db, "SELECT * FROM Members WHERE MembershipNo=?", "1001")
    if not m:
        run(db, "INSERT INTO Members(MembershipNo,NationalCode,FirstName,LastName,FatherName,Mobile,Department,"
                "RetirementDate) VALUES(?,?,?,?,?,?,?,?)", "1001", "0012345678", "محمد", "احمدی", "علی", "09120000000",
            "دانشکده مهندسی مکانیک", "2016-06-20")
        m = one(db, "SELECT * FROM Members WHERE MembershipNo=?", "1001")
    mid = m["MemberId"]
    if not one(db, "SELECT 1 AS x FROM Accounts WHERE UserName=?", DEMO_USERNAME):
        run(db, "INSERT INTO Accounts(MemberId,UserName,PasswordHash,PasswordAlgo,MustChangePwd) VALUES(?,?,?,?,0)",
            mid, DEMO_USERNAME, Bin(hash_pw(DEMO_PASSWORD)), "pbkdf2")
    # حساب مدیر آزمایشی؛ فقط داده‌های ساختگی و مخصوص نسخه عمومی دمو.
    admin_member = one(db, "SELECT * FROM Members WHERE MembershipNo=?", "0")
    if not admin_member:
        run(db, "INSERT INTO Members(MembershipNo,NationalCode,FirstName,LastName,Mobile) VALUES(?,?,?,?,?)",
            "0", "0000000000", "مدیر", "آزمایشی", "09000000000")
        admin_member = one(db, "SELECT * FROM Members WHERE MembershipNo=?", "0")
    admin_account = one(db, "SELECT * FROM Accounts WHERE UserName=?", DEMO_ADMIN_USERNAME)
    if not admin_account:
        run(db, "INSERT INTO Accounts(MemberId,UserName,PasswordHash,PasswordAlgo,RoleId,MustChangePwd) VALUES(?,?,?,?,3,0)",
            admin_member["MemberId"], DEMO_ADMIN_USERNAME, Bin(hash_pw(DEMO_ADMIN_PASSWORD)), "pbkdf2")
    else:
        # اگر حساب مدیر از اجرای قبلی وجود دارد، نقش مدیریتی آن حفظ/تضمین شود.
        run(db, "UPDATE Accounts SET RoleId=3 WHERE UserName=?", DEMO_ADMIN_USERNAME)
    if one(db, "SELECT COUNT(*) AS c FROM Payslips WHERE MemberId=?", mid)["c"] == 0:
        for y, mo, base, ded in [(1405, 8, 180_000_000, 12_000_000), (1405, 7, 180_000_000, 12_000_000),
                                 (1405, 6, 180_000_000, 15_000_000), (1405, 5, 170_000_000, 12_000_000)]:
            run(db, "INSERT INTO Payslips(MemberId,PeriodYear,PeriodMonth,BaseSalary,Allowances,TotalDeduct) "
                    "VALUES(?,?,?,?,?,?)", mid, y, mo, base, 45_000_000, ded)
        for no, iss, eff, base in [("1405/1284", "2026-04-09", "2026-03-21", 180_000_000),
                                   ("1404/0931", "2025-04-14", "2025-03-21", 170_000_000)]:
            run(db, "INSERT INTO SalaryOrders(MemberId,OrderNo,IssueDate,EffectiveFrom,BaseSalary) VALUES(?,?,?,?,?)",
                mid, no, iss, eff, base)
        dt = {r["Title"]: r["DeductionTypeId"] for r in many(db, "SELECT * FROM DeductionTypes")}
        for title, mo, amt in [("قسط وام ضروری", 8, 8_000_000), ("حق عضویت کانون", 8, 2_000_000),
                               ("بیمه تکمیلی", 8, 2_000_000), ("قسط وام ضروری", 7, 8_000_000)]:
            run(db, "INSERT INTO Deductions(MemberId,DeductionTypeId,PeriodYear,PeriodMonth,Amount) VALUES(?,?,1405,?,?)",
                mid, dt[title], mo, amt)
        pl = {r["Title"]: r["PlanId"] for r in many(db, "SELECT * FROM InsurancePlans")}
        for title, no, st, en in [("بیمه تکمیلی درمان", "TM-77412", "2026-03-21", "2027-03-20"),
                                  ("بیمه عمر و حوادث", "LF-20931", "2025-09-23", "2027-09-22")]:
            run(db, "INSERT INTO MemberInsurances(MemberId,PlanId,PolicyNo,StartDate,EndDate) VALUES(?,?,?,?,?)",
                mid, pl[title], no, st, en)
        lt = one(db, "SELECT * FROM LoanTypes WHERE Title=?", "وام ضروری")
        run(db, "INSERT INTO LoanRequests(MemberId,LoanTypeId,Amount,Installments,Status,RequestedAt) "
                "VALUES(?,?,?,?,1,?)", mid, lt["LoanTypeId"], 100_000_000, 24, "2026-03-21 10:00:00")
    if one(db, "SELECT COUNT(*) AS c FROM Posts")["c"] == 0:
        run(db, "INSERT INTO Posts(CategoryId,Title,Summary,Body,IsPublished,PublishedAt) VALUES(1,?,?,?,1,?)",
            "نمونه خبر", "این یک خبر آزمایشی است.", "متن خبر", "2026-11-01 08:00:00")


# ───────────────────────── مسیرها ─────────────────────────
class Err(Exception):
    def __init__(self, status, msg):
        self.status, self.msg = status, msg


class Req:
    def __init__(self, handler, db, body):
        self.h, self.db, self.body = handler, db, body
        self.ip = handler.client_address[0]
        self.ua = (handler.headers.get("User-Agent") or "")[:300]
        self.out_cookies = []
        ck = SimpleCookie()
        try:
            ck.load(handler.headers.get("Cookie", ""))
        except Exception:
            pass
        self.cookies = {k: v.value for k, v in ck.items()}
        self.acc = self.member = None
        self.query = dict(parse_qsl(urlparse(handler.path).query))

    def set_session(self, account_id, password_hash):
        tok = make_token(account_id, "session", SESSION_MINUTES, pw_version(password_hash))
        self.out_cookies.append(f"session={tok}; Max-Age={SESSION_MINUTES * 60}; Path=/; HttpOnly; SameSite=Lax"
                                + ("; Secure" if COOKIE_SECURE else ""))


def find_account(db, ident):
    ident = norm(ident)
    return (one(db, "SELECT * FROM Accounts WHERE UserName=?", ident)
            or one(db, "SELECT a.* FROM Accounts a JOIN Members m ON m.MemberId=a.MemberId WHERE m.NationalCode=?",
                   ident))


def auth(fn):
    def wrapper(r):
        tok = r.cookies.get("session")
        d = read_token(tok, "session") if tok else None
        unauth = Err(401, "لطفاً وارد شوید.")
        if not d:
            raise unauth
        acc = one(r.db, "SELECT * FROM Accounts WHERE AccountId=?", d["sub"])
        if not acc or d.get("pv") != pw_version(acc["PasswordHash"]):
            raise unauth
        if acc["LockedUntil"] and acc["LockedUntil"] > ts():
            raise unauth
        mem = one(r.db, "SELECT * FROM Members WHERE MemberId=?", acc["MemberId"])
        if not mem or not mem["IsActive"]:
            raise unauth
        r.acc, r.member = acc, mem
        return fn(r)
    return wrapper


def login(r):
    username, password = norm(r.body.get("username")), str(r.body.get("password") or "")
    if not username or not password or len(username) > 50 or len(password) > 128:
        raise Err(400, "نام کاربری و رمز عبور را وارد کنید.")
    acc = one(r.db, "SELECT * FROM Accounts WHERE UserName=?", username)

    def log(ok):
        run(r.db, "INSERT INTO LoginLog(AccountId,UserName,Success,Ip,UserAgent,At) VALUES(?,?,?,?,?,?)",
            acc["AccountId"] if acc else None, username[:50], 1 if ok else 0, r.ip, r.ua, ts())

    if acc and acc["LockedUntil"] and acc["LockedUntil"] > ts():
        log(False)
        raise Err(429, "به‌دلیل تلاش‌های ناموفق، حساب موقتاً قفل شده است. چند دقیقه بعد دوباره تلاش کنید.")
    ok = verify_pw(acc["PasswordHash"] if acc else DUMMY_HASH, password)
    mem = one(r.db, "SELECT * FROM Members WHERE MemberId=?", acc["MemberId"]) if acc else None
    if not (acc and ok and mem and mem["IsActive"]):
        if acc:
            n, locked = (acc["FailedCount"] or 0) + 1, None
            if n >= MAX_FAILED:
                n, locked = 0, ts(LOCK_MIN)
            run(r.db, "UPDATE Accounts SET FailedCount=?, LockedUntil=? WHERE AccountId=?", n, locked, acc["AccountId"])
        log(False)
        raise Err(401, "نام کاربری یا رمز عبور اشتباه است.")
    run(r.db, "UPDATE Accounts SET FailedCount=0, LockedUntil=NULL, LastLoginAt=? WHERE AccountId=?", ts(), acc["AccountId"])
    log(True)
    r.set_session(acc["AccountId"], acc["PasswordHash"])
    return {"ok": True, "must_change_password": bool(acc["MustChangePwd"])}


def logout(r):
    r.out_cookies.append("session=; Max-Age=0; Path=/; HttpOnly; SameSite=Lax")
    return {"ok": True}


def forgot(r):
    result = {"ok": True, "message": GENERIC_FORGOT}
    acc = find_account(r.db, r.body.get("identifier"))
    if not acc:
        return result
    mem = one(r.db, "SELECT * FROM Members WHERE MemberId=?", acc["MemberId"])
    if not mem or not mem["IsActive"] or not mem["Mobile"]:
        return result
    recent = one(r.db, "SELECT COUNT(*) AS c FROM PasswordResets WHERE AccountId=? AND CreatedAt>?",
                 acc["AccountId"], ts(-15))["c"]
    if recent >= RESET_REQ_LIMIT:
        return result
    run(r.db, "UPDATE PasswordResets SET UsedAt=? WHERE AccountId=? AND UsedAt IS NULL", ts(), acc["AccountId"])
    code = f"{secrets.randbelow(10 ** 6):06d}"
    run(r.db, "INSERT INTO PasswordResets(AccountId,CodeHash,ExpiresAt,Attempts,RequestIp,CreatedAt) VALUES(?,?,?,0,?,?)",
        acc["AccountId"], Bin(code_hash(acc["AccountId"], code)), ts(CODE_TTL_MIN), r.ip, ts())
    send_sms(mem["Mobile"], f"کد تأیید کانون بازنشستگان شریف: {code} (اعتبار {CODE_TTL_MIN} دقیقه)")
    if DEMO_SHOW_CODE:
        result["demo_code"] = code
    return result


def verify_code(r):
    code = norm(r.body.get("code"))
    acc = find_account(r.db, r.body.get("identifier"))
    if not acc:
        raise Err(400, BAD_CODE)
    rs = one(r.db, "SELECT * FROM PasswordResets WHERE AccountId=? AND UsedAt IS NULL AND ExpiresAt>? "
                   "ORDER BY ResetId DESC", acc["AccountId"], ts())
    if not rs or rs["Attempts"] >= CODE_MAX_ATTEMPTS:
        raise Err(400, BAD_CODE)
    run(r.db, "UPDATE PasswordResets SET Attempts=Attempts+1 WHERE ResetId=?", rs["ResetId"])
    if not hmac.compare_digest(str(rs["CodeHash"]), code_hash(acc["AccountId"], code)):
        raise Err(400, BAD_CODE)
    run(r.db, "UPDATE PasswordResets SET UsedAt=? WHERE ResetId=?", ts(), rs["ResetId"])
    return {"ok": True,
            "reset_token": make_token(acc["AccountId"], "reset", RESET_TOKEN_MIN, pw_version(acc["PasswordHash"]))}


def reset_password(r):
    d = read_token(str(r.body.get("reset_token") or ""), "reset")
    acc = one(r.db, "SELECT * FROM Accounts WHERE AccountId=?", d["sub"]) if d else None
    if not acc or d.get("pv") != pw_version(acc["PasswordHash"]):
        raise Err(400, "مهلت تغییر رمز تمام شده است. دوباره از ابتدا اقدام کنید.")
    new = str(r.body.get("new_password") or "")
    problem = password_problem(new)
    if problem or len(new) > 128:
        raise Err(400, problem or "رمز عبور بیش از حد طولانی است.")
    run(r.db, "UPDATE Accounts SET PasswordHash=?, PasswordAlgo=?, FailedCount=0, LockedUntil=NULL, MustChangePwd=0 "
              "WHERE AccountId=?", Bin(hash_pw(new)), "pbkdf2", acc["AccountId"])
    return {"ok": True}


@auth
def me(r):
    m, a = r.member, r.acc
    return {"username": a["UserName"], "membership_no": m["MembershipNo"], "first_name": m["FirstName"],
            "last_name": m["LastName"], "father_name": m["FatherName"], "national_code": m["NationalCode"],
            "mobile": m["Mobile"], "department": m["Department"], "retirement_date": to_jalali(m["RetirementDate"]),
            "is_active": bool(m["IsActive"]), "must_change_password": bool(a["MustChangePwd"]),
            "is_staff": int(a["RoleId"] or 1) >= 2}


@auth
def change_password(r):
    if not verify_pw(r.acc["PasswordHash"], str(r.body.get("current_password") or "")):
        raise Err(400, "رمز فعلی نادرست است.")
    new = str(r.body.get("new_password") or "")
    problem = password_problem(new)
    if problem or len(new) > 128:
        raise Err(400, problem or "رمز عبور بیش از حد طولانی است.")
    h = hash_pw(new)
    run(r.db, "UPDATE Accounts SET PasswordHash=?, PasswordAlgo=?, MustChangePwd=0 WHERE AccountId=?",
        Bin(h), "pbkdf2", r.acc["AccountId"])
    r.set_session(r.acc["AccountId"], h)  # نشست‌های دیگر باطل می‌شوند
    return {"ok": True}


@auth
def payslips(r):
    return [{"year": p["PeriodYear"], "month": p["PeriodMonth"], "base_salary": p["BaseSalary"],
             "allowances": p["Allowances"], "total_deduct": p["TotalDeduct"],
             "net_pay": p["BaseSalary"] + p["Allowances"] - p["TotalDeduct"]}
            for p in many(r.db, "SELECT * FROM Payslips WHERE MemberId=? ORDER BY PeriodYear DESC, PeriodMonth DESC",
                          r.member["MemberId"])]


@auth
def salary_orders(r):
    return [{"order_no": o["OrderNo"], "issue_date": to_jalali(o["IssueDate"]),
             "effective_from": to_jalali(o["EffectiveFrom"]), "base_salary": o["BaseSalary"]}
            for o in many(r.db, "SELECT * FROM SalaryOrders WHERE MemberId=? ORDER BY IssueDate DESC",
                          r.member["MemberId"])]


@auth
def deductions(r):
    return [{"year": d["PeriodYear"], "month": d["PeriodMonth"], "title": d["TypeTitle"], "amount": d["Amount"],
             "note": d["Note"]}
            for d in many(r.db, "SELECT d.*, t.Title AS TypeTitle FROM Deductions d JOIN DeductionTypes t "
                                "ON t.DeductionTypeId=d.DeductionTypeId WHERE d.MemberId=? "
                                "ORDER BY d.PeriodYear DESC, d.PeriodMonth DESC, d.DeductionId", r.member["MemberId"])]


@auth
def insurances(r):
    return [{"plan": i["PlanTitle"], "policy_no": i["PolicyNo"], "start_date": to_jalali(i["StartDate"]),
             "end_date": to_jalali(i["EndDate"])}
            for i in many(r.db, "SELECT i.*, p.Title AS PlanTitle FROM MemberInsurances i JOIN InsurancePlans p "
                                "ON p.PlanId=i.PlanId WHERE i.MemberId=? ORDER BY i.StartDate DESC", r.member["MemberId"])]


@auth
def loan_types(r):
    return [{"id": t["LoanTypeId"], "title": t["Title"], "max_amount": t["MaxAmount"],
             "max_installments": t["MaxInstallments"]} for t in many(r.db, "SELECT * FROM LoanTypes ORDER BY LoanTypeId")]


@auth
def my_loans(r):
    return [{"type": l["TypeTitle"], "amount": l["Amount"], "installments": l["Installments"], "status": l["Status"],
             "note": l["ReviewerNote"], "requested_at": to_jalali(l["RequestedAt"])}
            for l in many(r.db, "SELECT l.*, t.Title AS TypeTitle FROM LoanRequests l JOIN LoanTypes t "
                                "ON t.LoanTypeId=l.LoanTypeId WHERE l.MemberId=? ORDER BY l.LoanRequestId DESC",
                          r.member["MemberId"])]


@auth
def request_loan(r):
    try:
        type_id, amount, inst = int(r.body["loan_type_id"]), int(r.body["amount"]), int(r.body["installments"])
    except (KeyError, TypeError, ValueError):
        raise Err(400, "اطلاعات وام نامعتبر است.")
    lt = one(r.db, "SELECT * FROM LoanTypes WHERE LoanTypeId=?", type_id)
    if not lt:
        raise Err(400, "نوع وام نامعتبر است.")
    if amount <= 0 or inst <= 0:
        raise Err(400, "مبلغ و تعداد اقساط باید بیشتر از صفر باشد.")
    if amount > lt["MaxAmount"]:
        raise Err(400, f"سقف مبلغ این وام {int(lt['MaxAmount']):,} ریال است.")
    if inst > lt["MaxInstallments"]:
        raise Err(400, f"حداکثر تعداد اقساط این وام {lt['MaxInstallments']} است.")
    if one(r.db, "SELECT COUNT(*) AS c FROM LoanRequests WHERE MemberId=? AND Status=0", r.member["MemberId"])["c"] >= 3:
        raise Err(400, "حداکثر ۳ درخواست در انتظار بررسی می‌توانید داشته باشید.")
    run(r.db, "INSERT INTO LoanRequests(MemberId,LoanTypeId,Amount,Installments,Status,RequestedAt) VALUES(?,?,?,?,0,?)",
        r.member["MemberId"], type_id, amount, inst, ts())
    return {"ok": True}


def posts(r):
    rows = many(r.db, "SELECT * FROM Posts WHERE IsPublished=1 ORDER BY PublishedAt DESC")[:20]
    return [{"id": p["PostId"], "category_id": p["CategoryId"], "title": p["Title"], "summary": p["Summary"],
             "published_at": to_jalali(p["PublishedAt"])} for p in rows]


# ───────────────────────── پنل مدیریت ─────────────────────────
def staff(fn):
    def check(r):
        if int(r.acc["RoleId"] or 1) < 2:
            raise Err(403, "دسترسی به پنل مدیریت ندارید.")
        return fn(r)
    return auth(check)


def a_text(r, key, label, required=True, maxlen=200):
    v = str(r.body.get(key) or "").strip()
    if required and not v:
        raise Err(400, f"«{label}» را وارد کنید.")
    if len(v) > maxlen:
        raise Err(400, f"«{label}» بیش از حد طولانی است.")
    return v or None


def a_int(r, key, label, required=True, lo=0, hi=10 ** 13):
    v = norm(r.body.get(key)).replace(",", "").replace("٬", "").strip() if r.body.get(key) is not None else ""
    if not v:
        if required:
            raise Err(400, f"«{label}» را وارد کنید.")
        return None
    if not v.isdigit() or not lo <= int(v) <= hi:
        raise Err(400, f"«{label}» نامعتبر است.")
    return int(v)


def a_member(r, key="member_id"):
    m = one(r.db, "SELECT * FROM Members WHERE MemberId=?", a_int(r, key, "عضو"))
    if not m:
        raise Err(404, "عضو پیدا نشد.")
    return m


def temp_password():
    al = "abcdefghjkmnpqrstuvwxyzABCDEFGHJKLMNPQRSTUVWXYZ23456789"
    while True:
        pw = "".join(secrets.choice(al) for _ in range(10))
        if not password_problem(pw):
            return pw


def member_row(m, a):
    return {"id": m["MemberId"], "membership_no": m["MembershipNo"], "national_code": m["NationalCode"],
            "first_name": m["FirstName"], "last_name": m["LastName"], "father_name": m["FatherName"],
            "mobile": m["Mobile"], "department": m["Department"], "retirement_date": to_jalali(m["RetirementDate"]),
            "is_active": bool(m["IsActive"]), "username": a["UserName"] if a else None,
            "role_id": int(a["RoleId"] or 1) if a else None}


def check_member_fields(r, creating):
    f = {"membership_no": a_text(r, "membership_no", "شماره عضویت", maxlen=20),
         "national_code": norm(r.body.get("national_code")),
         "first_name": a_text(r, "first_name", "نام", maxlen=60), "last_name": a_text(r, "last_name", "نام خانوادگی", maxlen=60),
         "father_name": a_text(r, "father_name", "نام پدر", False, 60),
         "mobile": norm(r.body.get("mobile")), "department": a_text(r, "department", "واحد قبلی", False, 150),
         "retirement_date": parse_date(r.body.get("retirement_date"))}
    f["membership_no"] = norm(f["membership_no"])
    if not re.fullmatch(r"\d{10}", f["national_code"] or ""):
        raise Err(400, "کد ملی باید ۱۰ رقم باشد.")
    if not re.fullmatch(r"09\d{9}", f["mobile"] or ""):
        raise Err(400, "شماره موبایل نامعتبر است (مثال: 09121234567).")
    return f


@staff
def admin_members(r):
    q = norm(r.query.get("q", "")).strip()[:50]
    if q:
        like = f"%{q}%"
        rows = many(r.db, "SELECT * FROM Members WHERE MembershipNo LIKE ? OR NationalCode LIKE ? OR LastName LIKE ? "
                          "OR FirstName LIKE ? ORDER BY MemberId DESC", like, like, like, like)
    else:
        rows = many(r.db, "SELECT * FROM Members ORDER BY MemberId DESC")
    out = []
    for m in rows[:50]:
        out.append(member_row(m, one(r.db, "SELECT * FROM Accounts WHERE MemberId=?", m["MemberId"])))
    return out


@staff
def admin_member_create(r):
    f = check_member_fields(r, True)
    username = norm(a_text(r, "username", "نام کاربری", False, 50) or f["membership_no"])
    if not re.fullmatch(r"[A-Za-z0-9_.\-]{3,50}", username):
        raise Err(400, "نام کاربری فقط حروف انگلیسی، عدد و _ . - (حداقل ۳ حرف) باشد.")
    if one(r.db, "SELECT 1 AS x FROM Members WHERE MembershipNo=?", f["membership_no"]):
        raise Err(400, "این شماره عضویت قبلاً ثبت شده است.")
    if one(r.db, "SELECT 1 AS x FROM Members WHERE NationalCode=?", f["national_code"]):
        raise Err(400, "این کد ملی قبلاً ثبت شده است.")
    if one(r.db, "SELECT 1 AS x FROM Accounts WHERE UserName=?", username):
        raise Err(400, "این نام کاربری قبلاً استفاده شده است.")
    run(r.db, "INSERT INTO Members(MembershipNo,NationalCode,FirstName,LastName,FatherName,Mobile,Department,"
              "RetirementDate) VALUES(?,?,?,?,?,?,?,?)", f["membership_no"], f["national_code"], f["first_name"],
        f["last_name"], f["father_name"], f["mobile"], f["department"], f["retirement_date"])
    mid = one(r.db, "SELECT MemberId FROM Members WHERE MembershipNo=?", f["membership_no"])["MemberId"]
    pw = temp_password()
    run(r.db, "INSERT INTO Accounts(MemberId,UserName,PasswordHash,PasswordAlgo,MustChangePwd) VALUES(?,?,?,?,1)",
        mid, username, Bin(hash_pw(pw)), "pbkdf2")
    return {"ok": True, "member_id": mid, "username": username, "temp_password": pw}


@staff
def admin_member_update(r):
    m = a_member(r, "id")
    f = check_member_fields(r, False)
    for col, key in (("MembershipNo", "membership_no"), ("NationalCode", "national_code")):
        other = one(r.db, f"SELECT MemberId FROM Members WHERE {col}=?", f[key])
        if other and other["MemberId"] != m["MemberId"]:
            raise Err(400, "این شماره عضویت یا کد ملی برای عضو دیگری ثبت شده است.")
    active = 1 if r.body.get("is_active", True) else 0
    if not active and m["MemberId"] == r.member["MemberId"]:
        raise Err(400, "نمی‌توانید حساب خودتان را غیرفعال کنید.")
    run(r.db, "UPDATE Members SET MembershipNo=?,NationalCode=?,FirstName=?,LastName=?,FatherName=?,Mobile=?,"
              "Department=?,RetirementDate=?,IsActive=? WHERE MemberId=?", f["membership_no"], f["national_code"],
        f["first_name"], f["last_name"], f["father_name"], f["mobile"], f["department"], f["retirement_date"],
        active, m["MemberId"])
    return {"ok": True}


@staff
def admin_reset_password(r):
    m = a_member(r, "id")
    acc = one(r.db, "SELECT * FROM Accounts WHERE MemberId=?", m["MemberId"])
    if not acc:
        raise Err(404, "این عضو حساب کاربری ندارد.")
    pw = temp_password()
    run(r.db, "UPDATE Accounts SET PasswordHash=?, PasswordAlgo=?, MustChangePwd=1, FailedCount=0, LockedUntil=NULL "
              "WHERE AccountId=?", Bin(hash_pw(pw)), "pbkdf2", acc["AccountId"])
    return {"ok": True, "username": acc["UserName"], "temp_password": pw}


@staff
def admin_set_role(r):
    if int(r.acc["RoleId"]) != 3:
        raise Err(403, "فقط مدیر کل می‌تواند نقش کاربران را تغییر دهد.")
    m = a_member(r, "id")
    role = a_int(r, "role_id", "نقش", lo=1, hi=3)
    if m["MemberId"] == r.member["MemberId"]:
        raise Err(400, "نقش حساب خودتان را نمی‌توانید تغییر دهید.")
    run(r.db, "UPDATE Accounts SET RoleId=? WHERE MemberId=?", role, m["MemberId"])
    return {"ok": True}


@staff
def admin_lookups(r):
    return {"deduction_types": [{"id": x["DeductionTypeId"], "title": x["Title"]} for x in many(r.db, "SELECT * FROM DeductionTypes")],
            "insurance_plans": [{"id": x["PlanId"], "title": x["Title"]} for x in many(r.db, "SELECT * FROM InsurancePlans")],
            "categories": [{"id": x["CategoryId"], "title": x["Title"]} for x in many(r.db, "SELECT * FROM ContentCategories")],
            "is_admin": int(r.acc["RoleId"]) == 3}


@staff
def admin_member_data(r):
    mid = int(norm(r.query.get("id", "0")) or 0)
    m = one(r.db, "SELECT * FROM Members WHERE MemberId=?", mid)
    if not m:
        raise Err(404, "عضو پیدا نشد.")
    return {
        "payslips": [{"id": p["PayslipId"], "year": p["PeriodYear"], "month": p["PeriodMonth"], "base_salary": p["BaseSalary"],
                      "allowances": p["Allowances"], "total_deduct": p["TotalDeduct"]}
                     for p in many(r.db, "SELECT * FROM Payslips WHERE MemberId=? ORDER BY PeriodYear DESC, PeriodMonth DESC", mid)],
        "orders": [{"id": o["OrderId"], "order_no": o["OrderNo"], "issue_date": to_jalali(o["IssueDate"]),
                    "effective_from": to_jalali(o["EffectiveFrom"]), "base_salary": o["BaseSalary"]}
                   for o in many(r.db, "SELECT * FROM SalaryOrders WHERE MemberId=? ORDER BY EffectiveFrom DESC", mid)],
        "deductions": [{"id": d["DeductionId"], "title": d["Title"], "year": d["PeriodYear"], "month": d["PeriodMonth"],
                        "amount": d["Amount"]}
                       for d in many(r.db, "SELECT d.*, t.Title FROM Deductions d JOIN DeductionTypes t ON t.DeductionTypeId="
                                           "d.DeductionTypeId WHERE d.MemberId=? ORDER BY d.PeriodYear DESC, d.PeriodMonth DESC", mid)],
        "insurances": [{"id": i["Id"], "plan": i["Title"], "policy_no": i["PolicyNo"], "start_date": to_jalali(i["StartDate"]),
                        "end_date": to_jalali(i["EndDate"])}
                       for i in many(r.db, "SELECT i.*, p.Title FROM MemberInsurances i JOIN InsurancePlans p ON p.PlanId="
                                           "i.PlanId WHERE i.MemberId=? ORDER BY i.Id DESC", mid)]}


@staff
def admin_payslip(r):
    m = a_member(r)
    y, mo = a_int(r, "year", "سال", lo=1300, hi=1500), a_int(r, "month", "ماه", lo=1, hi=12)
    base, allw, ded = a_int(r, "base_salary", "حقوق پایه"), a_int(r, "allowances", "مزایا", False) or 0, \
        a_int(r, "total_deduct", "کسورات", False) or 0
    if ded > base + allw:
        raise Err(400, "کسورات نمی‌تواند از مجموع حقوق و مزایا بیشتر باشد.")
    if one(r.db, "SELECT 1 AS x FROM Payslips WHERE MemberId=? AND PeriodYear=? AND PeriodMonth=?", m["MemberId"], y, mo):
        run(r.db, "UPDATE Payslips SET BaseSalary=?,Allowances=?,TotalDeduct=?,PublishedAt=? WHERE MemberId=? AND "
                  "PeriodYear=? AND PeriodMonth=?", base, allw, ded, ts(), m["MemberId"], y, mo)
    else:
        run(r.db, "INSERT INTO Payslips(MemberId,PeriodYear,PeriodMonth,BaseSalary,Allowances,TotalDeduct,PublishedAt) "
                  "VALUES(?,?,?,?,?,?,?)", m["MemberId"], y, mo, base, allw, ded, ts())
    return {"ok": True}


@staff
def admin_order(r):
    m = a_member(r)
    run(r.db, "INSERT INTO SalaryOrders(MemberId,OrderNo,IssueDate,EffectiveFrom,BaseSalary) VALUES(?,?,?,?,?)",
        m["MemberId"], norm(a_text(r, "order_no", "شماره حکم", maxlen=30)), parse_date(r.body.get("issue_date"), True),
        parse_date(r.body.get("effective_from"), True), a_int(r, "base_salary", "حقوق پایه"))
    return {"ok": True}


@staff
def admin_deduction(r):
    m = a_member(r)
    t = one(r.db, "SELECT * FROM DeductionTypes WHERE DeductionTypeId=?", a_int(r, "type_id", "نوع کسر"))
    if not t:
        raise Err(400, "نوع کسر نامعتبر است.")
    run(r.db, "INSERT INTO Deductions(MemberId,DeductionTypeId,PeriodYear,PeriodMonth,Amount) VALUES(?,?,?,?,?)",
        m["MemberId"], t["DeductionTypeId"], a_int(r, "year", "سال", lo=1300, hi=1500),
        a_int(r, "month", "ماه", lo=1, hi=12), a_int(r, "amount", "مبلغ"))
    return {"ok": True}


@staff
def admin_insurance(r):
    m = a_member(r)
    p = one(r.db, "SELECT * FROM InsurancePlans WHERE PlanId=?", a_int(r, "plan_id", "نوع بیمه"))
    if not p:
        raise Err(400, "نوع بیمه نامعتبر است.")
    run(r.db, "INSERT INTO MemberInsurances(MemberId,PlanId,PolicyNo,StartDate,EndDate) VALUES(?,?,?,?,?)",
        m["MemberId"], p["PlanId"], norm(a_text(r, "policy_no", "شماره بیمه‌نامه", False, 40) or "") or None,
        parse_date(r.body.get("start_date"), True), parse_date(r.body.get("end_date")))
    return {"ok": True}


@staff
def admin_add_lookup(r):
    kind = str(r.body.get("kind"))
    title = a_text(r, "title", "عنوان", maxlen=80)
    table = {"deduction_type": "DeductionTypes", "insurance_plan": "InsurancePlans"}.get(kind)
    if not table:
        raise Err(400, "نوع نامعتبر است.")
    if one(r.db, f"SELECT 1 AS x FROM {table} WHERE Title=?", title):
        raise Err(400, "این عنوان قبلاً ثبت شده است.")
    run(r.db, f"INSERT INTO {table}(Title) VALUES(?)", title)
    return {"ok": True}


DELETABLE = {"payslip": ("Payslips", "PayslipId"), "order": ("SalaryOrders", "OrderId"),
             "deduction": ("Deductions", "DeductionId"), "insurance": ("MemberInsurances", "Id"), "post": ("Posts", "PostId")}


@staff
def admin_delete(r):
    t = DELETABLE.get(str(r.body.get("kind")))
    if not t:
        raise Err(400, "نوع نامعتبر است.")
    run(r.db, f"DELETE FROM {t[0]} WHERE {t[1]}=?", a_int(r, "id", "شناسه"))
    return {"ok": True}


@staff
def admin_loans(r):
    st = norm(r.query.get("status", ""))
    sql = ("SELECT l.*, t.Title AS TypeTitle, m.FirstName, m.LastName, m.MembershipNo FROM LoanRequests l "
           "JOIN LoanTypes t ON t.LoanTypeId=l.LoanTypeId JOIN Members m ON m.MemberId=l.MemberId ")
    rows = many(r.db, sql + "WHERE l.Status=? ORDER BY l.LoanRequestId DESC", int(st)) if st.isdigit() else \
        many(r.db, sql + "ORDER BY l.LoanRequestId DESC")
    return [{"id": l["LoanRequestId"], "member": f"{l['FirstName']} {l['LastName']}", "membership_no": l["MembershipNo"],
             "type": l["TypeTitle"], "amount": l["Amount"], "installments": l["Installments"], "status": l["Status"],
             "note": l["ReviewerNote"], "requested_at": to_jalali(l["RequestedAt"])} for l in rows[:100]]


@staff
def admin_loan_decide(r):
    status = a_int(r, "status", "وضعیت", lo=1, hi=3)
    lid = a_int(r, "id", "شناسه")
    if not one(r.db, "SELECT 1 AS x FROM LoanRequests WHERE LoanRequestId=?", lid):
        raise Err(404, "درخواست پیدا نشد.")
    run(r.db, "UPDATE LoanRequests SET Status=?, ReviewerNote=?, DecidedAt=? WHERE LoanRequestId=?",
        status, a_text(r, "note", "توضیح", False, 300), ts(), lid)
    return {"ok": True}


@staff
def admin_post(r):
    cat = one(r.db, "SELECT * FROM ContentCategories WHERE CategoryId=?", a_int(r, "category_id", "دسته"))
    if not cat:
        raise Err(400, "دسته نامعتبر است.")
    if len(str(r.body.get("body") or "")) > 8000:
        raise Err(400, "متن بیش از حد طولانی است.")
    run(r.db, "INSERT INTO Posts(CategoryId,Title,Summary,Body,IsPublished,PublishedAt,AuthorAccountId) VALUES(?,?,?,?,1,?,?)",
        cat["CategoryId"], a_text(r, "title", "عنوان"), a_text(r, "summary", "خلاصه", False, 500),
        a_text(r, "body", "متن", maxlen=8000), ts(), r.acc["AccountId"])
    return {"ok": True}


ROUTES = {
    ("POST", "/api/auth/login"): login, ("POST", "/api/auth/logout"): logout,
    ("POST", "/api/auth/forgot"): forgot, ("POST", "/api/auth/verify-code"): verify_code,
    ("POST", "/api/auth/reset-password"): reset_password,
    ("GET", "/api/me"): me, ("POST", "/api/me/change-password"): change_password,
    ("GET", "/api/me/payslips"): payslips, ("GET", "/api/me/salary-orders"): salary_orders,
    ("GET", "/api/me/deductions"): deductions, ("GET", "/api/me/insurances"): insurances,
    ("GET", "/api/loan-types"): loan_types, ("GET", "/api/me/loans"): my_loans,
    ("POST", "/api/me/loans"): request_loan, ("GET", "/api/posts"): posts,
    ("GET", "/api/admin/members"): admin_members, ("POST", "/api/admin/members"): admin_member_create,
    ("POST", "/api/admin/members/update"): admin_member_update, ("POST", "/api/admin/members/reset-password"): admin_reset_password,
    ("POST", "/api/admin/members/role"): admin_set_role, ("GET", "/api/admin/lookups"): admin_lookups,
    ("GET", "/api/admin/member-data"): admin_member_data, ("POST", "/api/admin/payslips"): admin_payslip,
    ("POST", "/api/admin/salary-orders"): admin_order, ("POST", "/api/admin/deductions"): admin_deduction,
    ("POST", "/api/admin/insurances"): admin_insurance, ("POST", "/api/admin/lookups"): admin_add_lookup,
    ("POST", "/api/admin/delete"): admin_delete, ("GET", "/api/admin/loans"): admin_loans,
    ("POST", "/api/admin/loans/decide"): admin_loan_decide, ("POST", "/api/admin/posts"): admin_post,
}


# ───────────────────────── سرور HTTP ─────────────────────────
class Handler(BaseHTTPRequestHandler):
    server_version = "SharifSite"

    def log_message(self, fmt, *args):
        pass

    def _headers(self, extra=()):
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Referrer-Policy", "same-origin")
        for k, v in extra:
            self.send_header(k, v)

    def _json(self, status, data, cookies=()):
        body = json.dumps(data, ensure_ascii=False).encode()
        self.send_response(status)
        self._headers([("Content-Type", "application/json; charset=utf-8"), ("Content-Length", str(len(body))),
                       ("Cache-Control", "no-store")] + [("Set-Cookie", c) for c in cookies])
        self.end_headers()
        self.wfile.write(body)

    def _static(self, path):
        rel = unquote(path).lstrip("/") or "index.html"
        f = (FRONT / rel).resolve()
        if f.is_dir():
            f = f / "index.html"
        if FRONT not in f.parents or not f.is_file():
            return self._json(404, {"detail": "صفحه پیدا نشد."})
        ctype = mimetypes.guess_type(f.name)[0] or "application/octet-stream"
        if ctype.startswith("text/") or ctype in ("application/javascript", "application/json"):
            ctype += "; charset=utf-8"
        data = f.read_bytes()
        self.send_response(200)
        self._headers([("Content-Type", ctype), ("Content-Length", str(len(data)))])
        self.end_headers()
        self.wfile.write(data)

    def _handle(self, method):
        path = urlparse(self.path).path
        # Render health check: پاسخ سریع و مستقل از دیتابیس و فایل‌های رابط کاربری
        if method == "GET" and path == "/health":
            return self._json(200, {"status": "ok"})
        if not path.startswith("/api/"):
            return self._static(path) if method == "GET" else self._json(405, {"detail": "روش نامعتبر."})
        fn = ROUTES.get((method, path))
        if not fn:
            return self._json(404, {"detail": "مسیر پیدا نشد."})
        body = {}
        if method == "POST":
            if "application/json" not in (self.headers.get("Content-Type") or ""):
                return self._json(415, {"detail": "نوع درخواست نامعتبر است."})
            try:
                n = int(self.headers.get("Content-Length") or 0)
                if n > 40_000:
                    return self._json(413, {"detail": "درخواست بیش از حد بزرگ است."})
                body = json.loads(self.rfile.read(n) or b"{}")
                if not isinstance(body, dict):
                    raise ValueError
            except Exception:
                return self._json(400, {"detail": "ورودی نامعتبر است."})
        db = open_db()
        r = Req(self, db, body)
        try:
            self._json(200, fn(r), r.out_cookies)
        except Err as e:
            self._json(e.status, {"detail": e.msg})
        except DbError as e:
            print("DB ERROR:", e, file=sys.stderr)
            self._json(500, {"detail": "خطا در ارتباط با دیتابیس."})
        except Exception as e:
            print("ERROR:", repr(e), file=sys.stderr)
            self._json(500, {"detail": "خطای داخلی سرور."})
        finally:
            db.close()

    def do_GET(self):
        self._handle("GET")

    def do_POST(self):
        self._handle("POST")


def init_sqlserver_schema():
    """فایل database.sql را روی SQL Server اجرا می‌کند (جایگزین SSMS)."""
    conn = load_conn_string()
    if not conn:
        raise DbError("فایل connection.txt پیدا نشد. ابتدا آن را بسازید (README مرحله ۲).")
    master = re.sub(r"(?i)(initial catalog|database)\s*=\s*[^;]*", "Database=master", conn, count=1)
    if "database=master" not in master.lower():
        master = master.rstrip("; ") + ";Database=master"
    print("در حال اتصال به SQL Server ...")
    b = MssqlBridge(master)
    try:
        if b.q("SELECT DB_ID(N'SharifRetirees') AS d")[0]["d"]:
            if b.q("SELECT COUNT(*) AS c FROM SharifRetirees.sys.tables")[0]["c"]:
                print("دیتابیس SharifRetirees از قبل ساخته شده است؛ کاری انجام نشد.")
                return
        text = (BASE / "database.sql").read_text(encoding="utf-8-sig")
        batches = [x.strip() for x in re.split(r"(?im)^[ \t]*GO[ \t]*$", text) if x.strip()]
        for i, batch in enumerate(batches, 1):
            b.q(batch, raw=True)
            print(f"  بخش {i} از {len(batches)} اجرا شد")
        print("✓ دیتابیس SharifRetirees و جدول‌ها ساخته شدند.")
    finally:
        b.shutdown()


def check_db():
    print("نوع دیتابیس:", "SQL Server" if BRIDGE else "SQLite (فایل data.db)")
    db = open_db()
    ok = True
    for t in TABLES:
        try:
            n = one(db, f"SELECT COUNT(*) AS c FROM {t}")["c"]
            print(f"  ✓ {t:<20} {n} رکورد")
        except DbError as e:
            ok = False
            print(f"  ✗ {t:<20} {e}")
    print("نتیجه:", "همه‌چیز درست است." if ok else "مشکل پیدا شد؛ database.sql اجرا شده است؟")
    return ok


def main():
    global BRIDGE
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser()
    ap.add_argument("--host", default="127.0.0.1", help="برای دسترسی از سایر دستگاه‌های شبکه: 0.0.0.0")
    ap.add_argument("--port", type=int, default=8000)
    ap.add_argument("--check-db", action="store_true", help="فقط اتصال و جدول‌ها را بررسی کن")
    ap.add_argument("--init-db", action="store_true", help="دیتابیس و جدول‌ها را از database.sql بساز (بدون SSMS)")
    ap.add_argument("--no-seed", action="store_true", help="داده‌ی نمونه و کاربر demo ساخته نشود")
    args = ap.parse_args()

    conn = load_conn_string()
    try:
        if args.init_db:
            init_sqlserver_schema()
            return
        if conn:
            print("در حال اتصال به SQL Server ...")
            BRIDGE = MssqlBridge(conn)
        init_db(seed=not (args.no_seed or args.check_db))
        if args.check_db:
            sys.exit(0 if check_db() else 1)
    except DbError as e:
        print("\n✗ خطا:", e)
        print("  راهنما: README.md بخش «عیب‌یابی»")
        sys.exit(1)

    srv = ThreadingHTTPServer((args.host, args.port), Handler)
    print(f"دیتابیس: {'SQL Server' if BRIDGE else 'SQLite'}")
    print(f"سرور آماده است:  http://127.0.0.1:{args.port}   (کاربر نمونه: {DEMO_USERNAME})")
    print("برای توقف: Ctrl+C")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\nمتوقف شد.")
    finally:
        if BRIDGE:
            BRIDGE.shutdown()


if __name__ == "__main__":
    main()
