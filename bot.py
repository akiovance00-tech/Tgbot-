#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Telegram-бот «Рабочий график».

* Только стандартная библиотека Python 3.9+ (pip install не нужен).
* Данные лежат в одном файле SQLite (data/schedule.db), есть автобэкапы.
* Настройки читаются из файла .env (см. .env.example) или переменных окружения.

Запуск:  python bot.py
"""

import calendar
import datetime as dt
import html
import http.client
import ipaddress
import json
import logging
import os
import re
import secrets
import socket
import sqlite3
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import zipfile
from io import BytesIO
from logging.handlers import RotatingFileHandler
from pathlib import Path
from xml.sax.saxutils import escape as xml_escape

BASE_DIR = Path(__file__).resolve().parent
POLL_TIMEOUT = 25
log = logging.getLogger("schedule-bot")

MONTHS = ["Январь", "Февраль", "Март", "Апрель", "Май", "Июнь", "Июль", "Август",
          "Сентябрь", "Октябрь", "Ноябрь", "Декабрь"]
WD = ["Пн", "Вт", "Ср", "Чт", "Пт", "Сб", "Вс"]
WD_FULL = ["Понедельник", "Вторник", "Среда", "Четверг", "Пятница", "Суббота", "Воскресенье"]
DEFAULT_PRESETS = ["09:00-21:00", "09:00-15:00", "15:00-21:00"]
LEGACY_DEFAULT_PRESETS = ["09:00-21:00", "09:00-15:00", "09:00-13:00"]
EXCHANGE_PRESETS = ["09:00-15:00", "09:00-21:00", "15:00-21:00"]
KIND_TEXT = {"off": "вых", "vac": "отпуск", "sick": "больничный"}


# ----------------------------------------------------------------------------
# Настройки
# ----------------------------------------------------------------------------

def load_env(path):
    path = Path(path)
    if not path.exists():
        return
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        key, _, val = line.partition("=")
        val = val.strip()
        if len(val) >= 2 and val[0] == val[-1] and val[0] in "\"'":
            val = val[1:-1]
        os.environ.setdefault(key.strip(), val)


def make_tz(name):
    """Часовой пояс: «Europe/Moscow» или смещение вида «UTC+3»."""
    name = (name or "Europe/Moscow").strip()
    m = re.fullmatch(r"(?:UTC|GMT)?\s*([+-])(\d{1,2})(?::?(\d{2}))?", name, re.I)
    if m:
        delta = dt.timedelta(hours=int(m.group(2)), minutes=int(m.group(3) or 0))
        return dt.timezone(-delta if m.group(1) == "-" else delta)
    try:
        from zoneinfo import ZoneInfo
        return ZoneInfo(name)
    except Exception:
        if name == "Europe/Moscow":
            log.warning("База часовых поясов не найдена, использую UTC+3 (Москва).")
            return dt.timezone(dt.timedelta(hours=3))
        raise SystemExit(f"Неизвестный часовой пояс TIMEZONE={name}. "
                         f"Укажите, например, UTC+5 или установите: pip install tzdata")


class Config:
    def __init__(self):
        load_env(BASE_DIR / ".env")
        self.token = os.environ.get("BOT_TOKEN", "").strip()
        self.admin_ids = {int(x) for x in re.findall(r"-?\d+", os.environ.get("ADMIN_IDS", ""))}
        self.tz_name = os.environ.get("TIMEZONE", "Europe/Moscow")
        self.remind_time = os.environ.get("REMIND_TIME", "20:00")
        self.data_dir = Path(os.environ.get("DATA_DIR", BASE_DIR / "data"))
        self.api_url = os.environ.get("TG_API_URL", "https://api.telegram.org").rstrip("/")
        self.proxy = os.environ.get("PROXY", "").strip() or None
        if self.proxy and self.proxy.casefold() in {"fixnet", "fixnet://"}:
            self.proxy = "socks5h://127.0.0.1:10808"


# ----------------------------------------------------------------------------
# Смены и даты
# ----------------------------------------------------------------------------

class Shift:
    """kind: work | off | vac | sick. Для work заданы hours и (необязательно) start/end."""

    def __init__(self, kind, start=None, end=None, hours=0.0):
        self.kind, self.start, self.end, self.hours = kind, start, end, hours

    def text(self):
        """Текст, который можно снова разобрать parse_shift()."""
        if self.kind != "work":
            return KIND_TEXT[self.kind]
        return f"{self.start}-{self.end}" if self.start else fmt_h(self.hours)


_OFF = {"вых", "выходной", "в", "off", "-", "–", "—", "x", "х", "0"}
_VAC = {"отп", "отпуск", "от"}
_SICK = {"бол", "больничный", "б", "бл"}
_T = r"(\d{1,2})(?:[:.](\d{2}))?"
_RANGE_RE = re.compile(rf"^{_T}\s*[-–—]\s*{_T}$")
_HOURS_RE = re.compile(r"^(\d{1,2}(?:[.,]\d{1,2})?)\s*(?:ч|ч\.|h|час|часа|часов)?$")


def fmt_h(h):
    h = round(float(h), 2)
    return (str(int(h)) if h == int(h) else f"{h:g}".replace(".", ","))


def parse_shift(text):
    """'09:00-21:00', '9-21', '12', '12ч', 'вых', 'отп', 'бол' -> Shift."""
    t = (text or "").strip().lower()
    if t in _OFF:
        return Shift("off")
    if t in _VAC:
        return Shift("vac")
    if t in _SICK:
        return Shift("sick")
    m = _RANGE_RE.match(t)
    if m:
        h1, m1, h2, m2 = int(m[1]), int(m[2] or 0), int(m[3]), int(m[4] or 0)
        if h1 > 23 or m1 > 59 or h2 > 24 or m2 > 59 or (h2 == 24 and m2):
            raise ValueError(f"Некорректное время «{text}».")
        s, e = h1 * 60 + m1, h2 * 60 + m2
        if e == s:
            raise ValueError("Начало и конец смены совпадают.")
        if e < s:
            e += 1440  # ночная смена
        return Shift("work", f"{h1:02d}:{m1:02d}", f"{h2 % 24:02d}:{m2:02d}", round((e - s) / 60, 2))
    m = _HOURS_RE.match(t)
    if m:
        h = float(m[1].replace(",", "."))
        if not 0 < h <= 24:
            raise ValueError("Количество часов должно быть от 0 до 24.")
        return Shift("work", None, None, h)
    raise ValueError(f"Не понял смену «{text}». Примеры: 09:00-21:00, 12, вых, отп, бол.")


def fmt_shift(kind, start, end, hours):
    if kind != "work":
        return KIND_TEXT.get(kind, kind)
    if start:
        return f"{start}–{end} ({fmt_h(hours)} ч)"
    return f"{fmt_h(hours)} ч"


def short_shift(kind, start, end, hours):
    if kind != "work":
        return KIND_TEXT.get(kind, kind)
    return f"{start}–{end}" if start else f"{fmt_h(hours)} ч"


def esc(s):
    return html.escape(str(s), quote=False)


def norm(s):
    return " ".join(str(s).casefold().replace("ё", "е").split())


def fmt_date(d):
    return f"{d.day:02d}.{d.month:02d} {WD[d.weekday()].lower()}"


def month_key(y, m):
    return f"{y:04d}-{m:02d}"


def parse_month_key(s):
    y, m = s.split("-")
    y, m = int(y), int(m)
    if not (1 <= m <= 12 and 2000 <= y <= 2100):
        raise ValueError("bad month")
    return y, m


def shift_month(y, m, delta):
    idx = y * 12 + (m - 1) + delta
    return idx // 12, idx % 12 + 1


def month_len(y, m):
    return calendar.monthrange(y, m)[1]


def _part(s):
    m = re.fullmatch(r"(\d{1,2})(?:\.(\d{1,2})(?:\.(\d{2}|\d{4}))?)?", s)
    if not m:
        raise ValueError(f"Не понял дату «{s}». Примеры: 5, 5-9, 05.12, 05.12-09.12, завтра.")
    y = int(m[3]) if m[3] else None
    if y is not None and y < 100:
        y += 2000
    return int(m[1]), (int(m[2]) if m[2] else None), y


def _resolve(part, today):
    d, mo, y = part
    try:
        if mo is None:
            return dt.date(y or today.year, today.month, d)
        if y is not None:
            return dt.date(y, mo, d)
        best = None
        for yy in (today.year - 1, today.year, today.year + 1):
            try:
                c = dt.date(yy, mo, d)
            except ValueError:
                continue
            if best is None or abs((c - today).days) < abs((best - today).days):
                best = c
        if best is None:
            raise ValueError
        return best
    except ValueError:
        raise ValueError(f"Нет такой даты: {d:02d}.{(mo or today.month):02d}") from None


def parse_days(spec, today, limit=93):
    """'1-5,8,10', '05.12-09.12', '1-5.12', 'завтра' -> отсортированный список дат."""
    spec = spec.strip().lower().replace("–", "-").replace("—", "-").replace(" ", "")
    if not spec:
        raise ValueError("Не указаны дни.")
    days = set()
    for tok in filter(None, spec.split(",")):
        if tok in ("сегодня", "завтра", "послезавтра"):
            days.add(today + dt.timedelta(days={"сегодня": 0, "завтра": 1, "послезавтра": 2}[tok]))
            continue
        ends = tok.split("-")
        if len(ends) > 2:
            raise ValueError(f"Не понял дату «{tok}».")
        pa = _part(ends[0])
        if len(ends) == 1:
            days.add(_resolve(pa, today))
            continue
        pb = _part(ends[1])
        if pb[1] is None and pa[1] is not None:
            pb = (pb[0], pa[1], pa[2])
        if pa[1] is None and pb[1] is not None:
            pa = (pa[0], pb[1], pb[2])
        a, b = _resolve(pa, today), _resolve(pb, today)
        if a > b:
            raise ValueError(f"Начало периода позже конца: «{tok}».")
        if (b - a).days >= limit:
            raise ValueError(f"Период «{tok}» слишком длинный (максимум {limit} дн.).")
        days.update(a + dt.timedelta(days=i) for i in range((b - a).days + 1))
    if len(days) > limit:
        raise ValueError(f"Слишком много дней за раз (максимум {limit}).")
    return sorted(days)


# ----------------------------------------------------------------------------
# База данных (SQLite)
# ----------------------------------------------------------------------------

SCHEMA = """
CREATE TABLE IF NOT EXISTS employees (
    id        INTEGER PRIMARY KEY AUTOINCREMENT,
    name      TEXT NOT NULL,
    tg_id     INTEGER UNIQUE,
    token     TEXT UNIQUE,
    is_admin  INTEGER NOT NULL DEFAULT 0,
    active    INTEGER NOT NULL DEFAULT 1,
    remind    INTEGER NOT NULL DEFAULT 1,
    created   TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS shifts (
    employee_id INTEGER NOT NULL REFERENCES employees(id),
    day         TEXT NOT NULL,              -- YYYY-MM-DD
    kind        TEXT NOT NULL,              -- work | off | vac | sick
    start       TEXT,
    end         TEXT,
    hours       REAL NOT NULL DEFAULT 0,
    updated     TEXT NOT NULL,
    PRIMARY KEY (employee_id, day)
);
CREATE INDEX IF NOT EXISTS idx_shifts_day ON shifts(day);
CREATE TABLE IF NOT EXISTS requests (
    id          INTEGER PRIMARY KEY AUTOINCREMENT,
    employee_id INTEGER NOT NULL REFERENCES employees(id),
    kind        TEXT NOT NULL,              -- off | work | overstaff | exchange
    days        TEXT NOT NULL,              -- даты через запятую
    shift_text  TEXT,
    comment     TEXT,
    status      TEXT NOT NULL DEFAULT 'new',-- new | approved | rejected
    created     TEXT NOT NULL,
    decided_by  INTEGER,
    exchange_target_id INTEGER,
    exchange_day TEXT,
    exchange_target_shift TEXT,
    exchange_offer_day TEXT,
    exchange_offer_shift TEXT,
    reject_reason TEXT
);
CREATE TABLE IF NOT EXISTS settings (key TEXT PRIMARY KEY, value TEXT);
CREATE TABLE IF NOT EXISTS state (tg_id INTEGER PRIMARY KEY, name TEXT NOT NULL, data TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS reminders (employee_id INTEGER, day TEXT, PRIMARY KEY (employee_id, day));
"""


class DB:
    def __init__(self, path):
        self.path = str(path)
        self.conn = sqlite3.connect(self.path, check_same_thread=False)
        self.conn.row_factory = sqlite3.Row
        self.conn.execute("PRAGMA journal_mode=WAL")
        self.conn.execute("PRAGMA foreign_keys=ON")
        self.conn.executescript(SCHEMA)
        columns = {row["name"] for row in self.conn.execute("PRAGMA table_info(requests)")}
        migrations = {
            "exchange_target_id": "INTEGER",
            "exchange_day": "TEXT",
            "exchange_target_shift": "TEXT",
            "exchange_offer_day": "TEXT",
            "exchange_offer_shift": "TEXT",
            "reject_reason": "TEXT",
        }
        for name, kind in migrations.items():
            if name not in columns:
                self.conn.execute(f"ALTER TABLE requests ADD COLUMN {name} {kind}")
        self.conn.execute("CREATE INDEX IF NOT EXISTS idx_requests_exchange_target "
                          "ON requests(exchange_target_id, status)")
        self.conn.commit()

    def q(self, sql, args=()):
        return self.conn.execute(sql, args).fetchall()

    def one(self, sql, args=()):
        return self.conn.execute(sql, args).fetchone()

    def ex(self, sql, args=()):
        with self.conn:
            return self.conn.execute(sql, args)

    def get(self, key, default=None):
        r = self.one("SELECT value FROM settings WHERE key=?", (key,))
        return r["value"] if r else default

    def put(self, key, value):
        self.ex("INSERT OR REPLACE INTO settings(key,value) VALUES(?,?)", (key, str(value)))

    def backup_to(self, dest):
        dst = sqlite3.connect(str(dest))
        try:
            self.conn.backup(dst)
        finally:
            dst.close()


# ----------------------------------------------------------------------------
# Клиент Telegram Bot API (urllib, без внешних библиотек)
# ----------------------------------------------------------------------------

class TGError(Exception):
    def __init__(self, code, desc):
        super().__init__(f"{code}: {desc}")
        self.code, self.desc = code, desc or ""


FALLBACK_IPS = ["149.154.167.220"]


def _https_handler(fallback_ips):
    """HTTPS, который при блокировке адреса api.telegram.org (бывает у провайдеров)
    пробует запасные IP Telegram. Имя хоста для TLS и проверки сертификата остаётся прежним."""
    cache = {"ip": None}

    class Conn(http.client.HTTPSConnection):
        def connect(self):
            if self._tunnel_host:  # работа через прокси
                return super().connect()
            good = cache["ip"]
            order = ([good] if good else []) + [self.host] + [ip for ip in fallback_ips if ip != good]
            last = None
            for addr in order:
                try:
                    sock = socket.create_connection((addr, self.port), min(self.timeout or 6, 6), self.source_address)
                except OSError as e:
                    last = e
                    continue
                new = None if addr == self.host else addr
                sock.settimeout(self.timeout)
                if new != good:
                    log.info("Подключение к Telegram: %s", f"через запасной адрес {addr}" if new else "напрямую")
                cache["ip"] = new
                self.sock = self._context.wrap_socket(sock, server_hostname=self.host)
                return
            raise last

    class Handler(urllib.request.HTTPSHandler):
        def https_open(self, req):
            return self.do_open(Conn, req, context=self._context)

    return Handler()


def _socks5_recv(sock, count):
    """Прочитать ровно count байт из SOCKS5-соединения."""
    data = bytearray()
    while len(data) < count:
        part = sock.recv(count - len(data))
        if not part:
            raise OSError("SOCKS5-прокси закрыл соединение")
        data.extend(part)
    return bytes(data)


def _parse_socks5_proxy(proxy_url):
    parsed = urllib.parse.urlsplit(proxy_url)
    if parsed.scheme.lower() not in ("socks5", "socks5h"):
        raise ValueError("Для SOCKS5 используйте socks5h://адрес:порт")
    try:
        host, port = parsed.hostname, parsed.port
    except ValueError as e:
        raise ValueError(f"Неверный адрес SOCKS5-прокси: {e}") from None
    if not host or not port:
        raise ValueError("В адресе SOCKS5-прокси должны быть указаны хост и порт")
    username = urllib.parse.unquote(parsed.username) if parsed.username is not None else None
    password = urllib.parse.unquote(parsed.password) if parsed.password is not None else None
    return host, port, username, password, parsed.scheme.lower() == "socks5h"


def _socks5_connect(proxy, dest_host, dest_port, timeout, source_address=None):
    """Открыть TCP-туннель SOCKS5; socks5h разрешает DNS на стороне прокси."""
    proxy_host, proxy_port, username, password, remote_dns = proxy
    sock = socket.create_connection((proxy_host, proxy_port), timeout, source_address)
    try:
        methods = b"\x00" + (b"\x02" if username is not None else b"")
        sock.sendall(b"\x05" + bytes([len(methods)]) + methods)
        version, method = _socks5_recv(sock, 2)
        if version != 5 or method == 0xFF:
            raise OSError("SOCKS5-прокси не принял способ авторизации")
        if method == 0x02:
            if username is None:
                raise OSError("SOCKS5-прокси требует логин и пароль")
            user, secret = username.encode("utf-8"), (password or "").encode("utf-8")
            if len(user) > 255 or len(secret) > 255:
                raise ValueError("Логин или пароль SOCKS5 длиннее 255 байт")
            sock.sendall(b"\x01" + bytes([len(user)]) + user + bytes([len(secret)]) + secret)
            auth_version, status = _socks5_recv(sock, 2)
            if auth_version != 1 or status != 0:
                raise OSError("SOCKS5-прокси отклонил логин или пароль")
        elif method != 0x00:
            raise OSError(f"SOCKS5-прокси выбрал неподдерживаемый метод авторизации: {method}")

        target = dest_host.strip("[]")
        try:
            ip = ipaddress.ip_address(target)
        except ValueError:
            if remote_dns:
                name = target.rstrip(".").encode("idna")
                if not name or len(name) > 255:
                    raise OSError("Неверное имя узла для SOCKS5")
                address = b"\x03" + bytes([len(name)]) + name
            else:
                resolved = socket.getaddrinfo(target, dest_port, type=socket.SOCK_STREAM)
                ip = ipaddress.ip_address(resolved[0][4][0])
                address = (b"\x01" + ip.packed) if ip.version == 4 else (b"\x04" + ip.packed)
        else:
            address = (b"\x01" + ip.packed) if ip.version == 4 else (b"\x04" + ip.packed)
        sock.sendall(b"\x05\x01\x00" + address + int(dest_port).to_bytes(2, "big"))
        version, status, _reserved, addr_type = _socks5_recv(sock, 4)
        if version != 5:
            raise OSError("Некорректный ответ SOCKS5-прокси")
        if addr_type == 1:
            _socks5_recv(sock, 4 + 2)
        elif addr_type == 3:
            size = _socks5_recv(sock, 1)[0]
            _socks5_recv(sock, size + 2)
        elif addr_type == 4:
            _socks5_recv(sock, 16 + 2)
        else:
            raise OSError("SOCKS5-прокси вернул неизвестный тип адреса")
        if status != 0:
            reasons = {1: "ошибка прокси", 2: "доступ запрещён", 3: "сеть недоступна",
                       4: "узел недоступен", 5: "соединение отклонено", 6: "TTL истёк",
                       7: "команда не поддерживается", 8: "тип адреса не поддерживается"}
            raise OSError(f"SOCKS5: {reasons.get(status, f'ошибка {status}')}")
        return sock
    except Exception:
        sock.close()
        raise


def _socks5_handlers(proxy_url):
    """HTTP(S)-обработчики urllib, использующие SOCKS5 без сторонних пакетов."""
    proxy = _parse_socks5_proxy(proxy_url)

    class SocksHTTPConnection(http.client.HTTPConnection):
        def connect(self):
            self.sock = _socks5_connect(proxy, self.host, self.port, self.timeout, self.source_address)

    class SocksHTTPSConnection(http.client.HTTPSConnection):
        def connect(self):
            raw = _socks5_connect(proxy, self.host, self.port, self.timeout, self.source_address)
            try:
                self.sock = self._context.wrap_socket(raw, server_hostname=self.host)
            except Exception:
                raw.close()
                raise

    class SocksHTTPHandler(urllib.request.HTTPHandler):
        def http_open(self, req):
            return self.do_open(lambda host, **kw: SocksHTTPConnection(host, **kw), req)

    class SocksHTTPSHandler(urllib.request.HTTPSHandler):
        def https_open(self, req):
            return self.do_open(lambda host, **kw: SocksHTTPSConnection(host, **kw), req,
                                context=self._context)

    return SocksHTTPHandler(), SocksHTTPSHandler()


class TG:
    def __init__(self, token, api_url="https://api.telegram.org", proxy=None, fallback_ips=FALLBACK_IPS):
        self.base = f"{api_url}/bot{token}"
        if proxy:
            scheme = urllib.parse.urlsplit(proxy).scheme.lower()
            if scheme in ("socks5", "socks5h"):
                http_handler, https_handler = _socks5_handlers(proxy)
                self.opener = urllib.request.build_opener(
                    urllib.request.ProxyHandler({}), http_handler, https_handler)
                log.info("Используется SOCKS5-прокси %s", urllib.parse.urlsplit(proxy).netloc.rsplit("@", 1)[-1])
            elif scheme in ("http", "https"):
                self.opener = urllib.request.build_opener(
                    urllib.request.ProxyHandler({"http": proxy, "https": proxy}), _https_handler(fallback_ips))
            else:
                raise ValueError("PROXY: поддерживаются http://, https://, socks5:// и socks5h://")
        else:
            self.opener = urllib.request.build_opener(
                urllib.request.ProxyHandler(), _https_handler(fallback_ips))

    def _request(self, method, data, headers, timeout):
        req = urllib.request.Request(f"{self.base}/{method}", data=data, headers=headers)
        try:
            with self.opener.open(req, timeout=timeout) as r:
                body = r.read()
        except urllib.error.HTTPError as e:
            body = e.read()
        try:
            obj = json.loads(body)
        except ValueError:
            raise TGError(0, "Некорректный ответ сервера Telegram") from None
        if not obj.get("ok"):
            raise TGError(obj.get("error_code"), obj.get("description"))
        return obj["result"]

    def call(self, method, _timeout=30, **params):
        data = json.dumps({k: v for k, v in params.items() if v is not None}).encode()
        return self._request(method, data, {"Content-Type": "application/json"}, _timeout)

    def send_document(self, chat_id, filename, content, caption=None):
        b = uuid.uuid4().hex
        out = BytesIO()
        fields = {"chat_id": chat_id}
        if caption:
            fields["caption"] = caption
        for k, v in fields.items():
            out.write(f'--{b}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n'.encode())
        out.write(f'--{b}\r\nContent-Disposition: form-data; name="document"; '
                  f'filename="{filename}"\r\nContent-Type: application/octet-stream\r\n\r\n'.encode())
        out.write(content)
        out.write(f"\r\n--{b}--\r\n".encode())
        return self._request("sendDocument", out.getvalue(),
                             {"Content-Type": f"multipart/form-data; boundary={b}"}, 90)


def ikb(rows):
    """rows: [[(текст, callback_data), ...], ...] -> inline-клавиатура."""
    return {"inline_keyboard": [[{"text": t, "callback_data": d} for t, d in row] for row in rows]}


def rkb(rows):
    return {"keyboard": [[{"text": t} for t in row] for row in rows],
            "resize_keyboard": True, "is_persistent": True}


# ----------------------------------------------------------------------------
# Основа бота: отправка сообщений, состояния, поиск сотрудников
# ----------------------------------------------------------------------------

class Ctx:
    def __init__(self, uid, chat, mid, emp, admin):
        self.uid, self.chat, self.mid, self.emp, self.admin = uid, chat, mid, emp, admin


class BaseMixin:
    def now(self):
        return self.clock() if self.clock else dt.datetime.now(self.tz)

    def today(self):
        return self.now().date()

    # --- Telegram ---
    def send(self, chat, text, kb=None):
        chunks, cur = [], ""
        for line in text.split("\n"):
            if len(cur) + len(line) + 1 > 3900:
                chunks.append(cur)
                cur = ""
            cur += line + "\n"
        chunks.append(cur.rstrip("\n"))
        res = None
        for i, ch in enumerate(chunks):
            res = self.tg.call("sendMessage", chat_id=chat, text=ch or "…", parse_mode="HTML",
                               reply_markup=kb if i == len(chunks) - 1 else None,
                               disable_web_page_preview=True)
        return res

    def show(self, ctx, text, kb=None):
        """Правит сообщение с кнопкой, а для команд/текста шлёт новое."""
        if not ctx.mid:
            return self.send(ctx.chat, text, kb)
        try:
            self.tg.call("editMessageText", chat_id=ctx.chat, message_id=ctx.mid, text=text[:4000],
                         parse_mode="HTML", reply_markup=kb or {"inline_keyboard": []},
                         disable_web_page_preview=True)
        except TGError as e:
            if "not modified" not in e.desc:
                raise

    def notify(self, chat, text, kb=None):
        """Уведомление: ошибки (бот заблокирован и т.п.) не должны ронять обработчик."""
        try:
            return self.send(chat, text, kb)
        except (TGError, OSError) as e:
            log.warning("Не удалось отправить сообщение %s: %s", chat, e)

    def notify_admins(self, text, kb=None, skip=None):
        for a in self.admin_chats():
            if a != skip:
                self.notify(a, text, kb)

    def admin_chats(self):
        ids = set(self.cfg.admin_ids)
        ids |= {r["tg_id"] for r in self.db.q(
            "SELECT tg_id FROM employees WHERE is_admin=1 AND active=1 AND tg_id IS NOT NULL")}
        return sorted(ids)

    # --- пользователи ---
    def emp_by_tg(self, uid):
        return self.db.one("SELECT * FROM employees WHERE tg_id=? AND active=1", (uid,))

    def emp(self, eid):
        return self.db.one("SELECT * FROM employees WHERE id=? AND active=1", (eid,))

    def staff(self):
        return self.db.q("SELECT * FROM employees WHERE active=1 ORDER BY name COLLATE NOCASE")

    def is_admin(self, uid, emp=None):
        return uid in self.cfg.admin_ids or bool(emp and emp["is_admin"])

    def match_employee(self, text):
        """Находит сотрудника по началу строки (имя может состоять из нескольких слов)."""
        tokens = text.split()
        people = {norm(e["name"]): e for e in self.staff()}
        for n in range(len(tokens), 0, -1):
            e = people.get(norm(" ".join(tokens[:n])))
            if e:
                return e, " ".join(tokens[n:])
        return None, text

    def names_hint(self):
        names = ", ".join(esc(e["name"]) for e in self.staff())
        return f"Сотрудники: {names}" if names else "Сотрудников пока нет — добавьте: /addstaff Имя"

    # --- состояния диалога ---
    def get_state(self, uid):
        r = self.db.one("SELECT name, data FROM state WHERE tg_id=?", (uid,))
        return (r["name"], json.loads(r["data"])) if r else (None, {})

    def set_state(self, uid, name, **data):
        self.db.ex("INSERT OR REPLACE INTO state(tg_id,name,data) VALUES(?,?,?)",
                   (uid, name, json.dumps(data)))

    def clear_state(self, uid):
        self.db.ex("DELETE FROM state WHERE tg_id=?", (uid,))

    # --- настройки ---
    def presets(self):
        try:
            items = json.loads(self.db.get("presets"))
            if not items or items == LEGACY_DEFAULT_PRESETS:
                return list(DEFAULT_PRESETS)
            return items
        except (TypeError, ValueError):
            return list(DEFAULT_PRESETS)

    def remind_time(self):
        return self.db.get("remind_time", self.cfg.remind_time)

    # --- работа с графиком ---
    @staticmethod
    def shift_snapshot(row):
        if not row:
            return None
        return json.dumps({"kind": row["kind"], "start": row["start"], "end": row["end"],
                           "hours": float(row["hours"] or 0)}, ensure_ascii=False, sort_keys=True)

    @staticmethod
    def shift_from_snapshot(snapshot):
        data = json.loads(snapshot)
        return Shift(data["kind"], data.get("start"), data.get("end"), float(data.get("hours", 0)))

    def validate_schedule_changes(self, changes, allow_over_three=False):
        """Проверяет число сотрудников по времени и, если не разрешено, общий предел в день."""
        grouped = {}
        for eid, day, shift in changes:
            day_text = day.isoformat() if isinstance(day, dt.date) else str(day)
            grouped.setdefault(day_text, {})[int(eid)] = shift
        for day_text, replacements in grouped.items():
            rows = self.db.q("SELECT s.employee_id,s.kind,s.start,s.end,s.hours FROM shifts s "
                             "JOIN employees e ON e.id=s.employee_id AND e.active=1 WHERE s.day=?", (day_text,))
            workers = {int(r["employee_id"]): r for r in rows
                       if r["kind"] == "work" and int(r["employee_id"]) not in replacements}
            for eid, shift in replacements.items():
                if shift is not None and shift.kind == "work":
                    workers[eid] = {"kind": shift.kind, "start": shift.start, "end": shift.end,
                                    "hours": shift.hours}
            if len(workers) > 3 and not allow_over_three:
                raise ValueError(f"{fmt_date(dt.date.fromisoformat(day_text))}: в день можно назначить максимум 3 сотрудников.")
            spans = []
            for eid, row in workers.items():
                if row["start"] and row["end"]:
                    sh = parse_shift(f"{row['start']}-{row['end']}")
                    start = int(sh.start[:2]) * 60 + int(sh.start[3:])
                    end = int(sh.end[:2]) * 60 + int(sh.end[3:])
                    if end <= start:
                        end += 1440
                else:
                    start, end = 0, 1440
                spans.append((eid, start, end))
            for left, right, maximum, label in ((0, 15 * 60, 1, "до 15:00"),
                                                 (15 * 60, 21 * 60, 2, "после 15:00")):
                points = {left, right}
                for _, start, end in spans:
                    if start < right and end > left:
                        points.add(max(left, start))
                        points.add(min(right, end))
                concurrent = [sum(start <= point < end for _, start, end in spans)
                              for point in sorted(points)[:-1]]
                if max(concurrent, default=0) > maximum:
                    raise ValueError(f"{fmt_date(dt.date.fromisoformat(day_text))}: {label} допускается "
                                     f"{'один сотрудник' if maximum == 1 else 'не более двух сотрудников'} одновременно.")

    def staffing_counts(self, day, changes=()):
        day_text = day.isoformat() if isinstance(day, dt.date) else str(day)
        workers = {int(r["employee_id"]): r for r in self.db.q(
            "SELECT s.employee_id,s.kind,s.start,s.end,s.hours FROM shifts s "
            "JOIN employees e ON e.id=s.employee_id AND e.active=1 WHERE s.day=?", (day_text,))}
        for eid, changed_day, shift in changes:
            changed_text = changed_day.isoformat() if isinstance(changed_day, dt.date) else str(changed_day)
            if changed_text != day_text:
                continue
            eid = int(eid)
            if shift is None or shift.kind != "work":
                workers.pop(eid, None)
            else:
                workers[eid] = {"kind": "work", "start": shift.start, "end": shift.end, "hours": shift.hours}
        spans = []
        for eid, row in workers.items():
            if row["kind"] != "work":
                continue
            if row["start"] and row["end"]:
                start = int(row["start"][:2]) * 60 + int(row["start"][3:])
                end = int(row["end"][:2]) * 60 + int(row["end"][3:])
                if end <= start:
                    end += 1440
            else:
                start, end = 0, 1440
            spans.append((start, end))
        counts = []
        for left, right in ((9 * 60, 15 * 60), (15 * 60, 21 * 60)):
            points = {left, right}
            for start, end in spans:
                if start < right and end > left:
                    points.add(max(left, start))
                    points.add(min(right, end))
            coverage = [sum(start <= point < end for start, end in spans)
                        for point in sorted(points)[:-1]]
            counts.append(min(coverage, default=0))
        return tuple(counts)

    def _write_shift(self, eid, day_text, shift, stamp):
        if shift is None:
            self.db.conn.execute("DELETE FROM shifts WHERE employee_id=? AND day=?", (eid, day_text))
        else:
            self.db.conn.execute(
                "INSERT OR REPLACE INTO shifts(employee_id,day,kind,start,end,hours,updated) "
                "VALUES(?,?,?,?,?,?,?)",
                (eid, day_text, shift.kind, shift.start, shift.end,
                 shift.hours if shift.kind == "work" else 0, stamp))

    def apply_shift(self, eid, days, shift, force=False):
        self.validate_schedule_changes([(eid, d, shift) for d in days], allow_over_three=force)
        stamp = self.now().isoformat(timespec="seconds")
        with self.db.conn:
            for d in days:
                self._write_shift(eid, d.isoformat(), shift, stamp)
        return len(days)

    def notify_change(self, e, days, shift):
        """Сообщает сотруднику, что руководитель изменил его график."""
        if not e["tg_id"]:
            return
        today = self.today()
        days = [d for d in days if d >= today]
        if not days:
            return
        what = "смена убрана" if shift is None else fmt_shift(
            shift.kind, shift.start, shift.end, shift.hours if shift.kind == "work" else 0)
        lines = [f"{fmt_date(d)} — {what}" for d in days[:10]]
        if len(days) > 10:
            lines.append(f"…и ещё {len(days) - 10} дн.")
        self.notify(e["tg_id"], "📣 <b>Ваш график изменён</b>\n" + "\n".join(lines),
                    ikb([[("📅 Открыть график", f"m:{month_key(days[0].year, days[0].month)}:{e['id']}")]]))

    def days_summary(self, days):
        if len(days) <= 6:
            return ", ".join(f"{d.day:02d}.{d.month:02d}" for d in days)
        return f"{days[0].day:02d}.{days[0].month:02d} … {days[-1].day:02d}.{days[-1].month:02d}"


# ----------------------------------------------------------------------------
# Экраны (текст + кнопки)
# ----------------------------------------------------------------------------

class ViewsMixin:
    def month_view(self, viewer_admin, e, y, m):
        first, last = dt.date(y, m, 1), dt.date(y, m, month_len(y, m))
        rows = self.db.q("SELECT * FROM shifts WHERE employee_id=? AND day BETWEEN ? AND ? ORDER BY day",
                         (e["id"], first.isoformat(), last.isoformat()))
        today = self.today()
        lines, total, count = [], 0.0, 0
        for r in rows:
            d = dt.date.fromisoformat(r["day"])
            mark = "👉" if d == today else "▫️"
            lines.append(f"{mark}<code>{d.day:02d} {WD[d.weekday()]}</code> — "
                         f"{esc(fmt_shift(r['kind'], r['start'], r['end'], r['hours']))}")
            if r["kind"] == "work":
                total += r["hours"]
                count += 1
        text = f"📅 <b>{esc(e['name'])}</b> — {MONTHS[m - 1]} {y}\n\n"
        text += "\n".join(lines) if lines else "На этот месяц ничего не назначено."
        text += f"\n\n<b>Итого:</b> смен — {count}, часов — {fmt_h(total)}"
        py, pm = shift_month(y, m, -1)
        ny, nm = shift_month(y, m, 1)
        kb = [[("◀", f"m:{month_key(py, pm)}:{e['id']}"), (f"{MONTHS[m - 1]} {y}", "z"),
               ("▶", f"m:{month_key(ny, nm)}:{e['id']}")]]
        if viewer_admin:
            kb.append([("✏️ Назначить смены", f"a:emp:{e['id']}"), ("👤 Карточка", f"s:{e['id']}")])
        return text, ikb(kb)

    def _team_day(self, d):
        return self.db.q(
            "SELECT e.id, e.name, s.kind, s.start, s.end, s.hours FROM employees e "
            "LEFT JOIN shifts s ON s.employee_id=e.id AND s.day=? WHERE e.active=1 "
            "ORDER BY COALESCE(s.start,'99'), e.name COLLATE NOCASE", (d.isoformat(),))

    def day_view(self, d):
        rows = self._team_day(d)
        work = [r for r in rows if r["kind"] == "work"]
        away = [r for r in rows if r["kind"] and r["kind"] != "work"]
        free = [r for r in rows if not r["kind"]]
        text = f"📆 <b>{WD_FULL[d.weekday()]}, {d.day:02d}.{d.month:02d}.{d.year}</b>"
        text += "\n\n<b>Работают:</b>\n" + ("\n".join(
            f"• {esc(r['name'])} — {esc(fmt_shift(r['kind'], r['start'], r['end'], r['hours']))}"
            for r in work) if work else "никого")
        if away:
            text += "\n\n<b>Не работают:</b>\n" + "\n".join(
                f"• {esc(r['name'])} — {KIND_TEXT[r['kind']]}" for r in away)
        if free:
            text += "\n\n<i>Не назначено:</i> " + ", ".join(esc(r["name"]) for r in free)
        morning, evening = self.staffing_counts(d)
        text += f"\n\n📌 До 15:00: {morning}/1 · после 15:00: {evening}/2"
        if morning != 1 or evening != 2:
            text += "\n⚠️ Не все нормы укомплектованы."
        p, n = d - dt.timedelta(days=1), d + dt.timedelta(days=1)
        kb = [[("◀", f"d:{p}"), ("Сегодня", f"d:{self.today()}"), ("▶", f"d:{n}")],
              [("🗓 Неделя", f"w:{d}")]]
        return text, ikb(kb)

    def week_view(self, d):
        mon = d - dt.timedelta(days=d.weekday())
        today = self.today()
        lines = [f"🗓 <b>Неделя {mon.day:02d}.{mon.month:02d} – "
                 f"{(mon + dt.timedelta(days=6)).day:02d}.{(mon + dt.timedelta(days=6)).month:02d}</b>\n"]
        for i in range(7):
            day = mon + dt.timedelta(days=i)
            parts = [f"{esc(r['name'])} {esc(short_shift(r['kind'], r['start'], r['end'], r['hours']))}"
                     for r in self._team_day(day) if r["kind"] == "work"]
            mark = "👉" if day == today else "▫️"
            lines.append(f"{mark}<b>{WD[i]} {day.day:02d}.{day.month:02d}</b>: " + ("; ".join(parts) if parts else "—"))
        p, n = mon - dt.timedelta(days=7), mon + dt.timedelta(days=7)
        return "\n".join(lines), ikb([[("◀", f"w:{p}"), ("Эта неделя", f"w:{today}"), ("▶", f"w:{n}")]])

    def month_totals(self, y, m):
        first, last = dt.date(y, m, 1), dt.date(y, m, month_len(y, m))
        return self.db.q(
            "SELECT e.id, e.name, e.active, "
            "SUM(CASE WHEN s.kind='work' THEN 1 ELSE 0 END) AS cnt, "
            "SUM(CASE WHEN s.kind='work' THEN s.hours ELSE 0 END) AS hrs "
            "FROM employees e LEFT JOIN shifts s ON s.employee_id=e.id AND s.day BETWEEN ? AND ? "
            "WHERE e.active=1 OR s.day IS NOT NULL GROUP BY e.id ORDER BY e.name COLLATE NOCASE",
            (first.isoformat(), last.isoformat()))

    def hours_view(self, y, m):
        rows = self.month_totals(y, m)
        lines = [f"{'Сотрудник':<16}{'Смен':>5}{'Часов':>8}"]
        tc = th = 0
        for r in rows:
            c, h = r["cnt"] or 0, r["hrs"] or 0
            tc, th = tc + c, th + h
            lines.append(f"{r['name'][:15]:<16}{c:>5}{fmt_h(h):>8}")
        lines.append("-" * 29)
        lines.append(f"{'ИТОГО':<16}{tc:>5}{fmt_h(th):>8}")
        text = f"📊 <b>Часы — {MONTHS[m - 1]} {y}</b>\n<pre>{esc(chr(10).join(lines))}</pre>"
        py, pm = shift_month(y, m, -1)
        ny, nm = shift_month(y, m, 1)
        return text, ikb([[("◀", f"h:{month_key(py, pm)}"), (f"{MONTHS[m - 1]} {y}", "z"),
                           ("▶", f"h:{month_key(ny, nm)}")],
                          [("📤 Скачать Excel", f"x:{month_key(y, m)}")]])

    def build_xlsx(self, y, m):
        """Таблица «сотрудники × дни» — как в бумажном графике. Файл .xlsx собирается вручную."""
        n = month_len(y, m)
        first, last = dt.date(y, m, 1), dt.date(y, m, n)
        people = self.month_totals(y, m)
        shifts = {}
        for r in self.db.q("SELECT * FROM shifts WHERE day BETWEEN ? AND ?",
                           (first.isoformat(), last.isoformat())):
            shifts[(r["employee_id"], int(r["day"][8:]))] = r

        def col(i):
            s = ""
            i += 1
            while i:
                i, rem = divmod(i - 1, 26)
                s = chr(65 + rem) + s
            return s

        def cell(c, r, v, style):
            ref = f"{col(c)}{r}"
            if isinstance(v, (int, float)):
                return f'<c r="{ref}" s="{style}"><v>{v:g}</v></c>'
            if v == "" or v is None:
                return f'<c r="{ref}" s="{style}"/>'
            return f'<c r="{ref}" s="{style}" t="inlineStr"><is><t>{xml_escape(str(v))}</t></is></c>'

        def weekend(day):
            return dt.date(y, m, day).weekday() >= 5

        rows = []
        rows.append(["Сотрудник"] + [(d, 5 if weekend(d) else 1) for d in range(1, n + 1)] + ["Часов", "Смен"])
        rows.append([""] + [(WD[dt.date(y, m, d).weekday()], 5 if weekend(d) else 1) for d in range(1, n + 1)] + ["", ""])
        day_sum = [0.0] * (n + 1)
        for p in people:
            row = [(p["name"] if p["active"] else p["name"] + " (удалён)", 4)]
            for d in range(1, n + 1):
                s = shifts.get((p["id"], d))
                st = 3 if weekend(d) else 2
                if not s:
                    row.append(("", st))
                elif s["kind"] == "work":
                    row.append((s["hours"], st))
                    day_sum[d] += s["hours"]
                else:
                    row.append((KIND_TEXT[s["kind"]], st))
            row += [(p["hrs"] or 0, 4), (p["cnt"] or 0, 4)]
            rows.append(row)
        rows.append([("ИТОГО часов", 4)] + [(day_sum[d] or "", 3 if weekend(d) else 2) for d in range(1, n + 1)]
                    + [(sum(day_sum), 4), ("", 4)])

        xml_rows = []
        for ri, row in enumerate(rows, 1):
            cells = []
            for ci, c in enumerate(row):
                v, st = c if isinstance(c, tuple) else (c, 1)
                cells.append(cell(ci, ri, v, st))
            xml_rows.append(f'<row r="{ri}">{"".join(cells)}</row>')
        sheet = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                 '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
                 '<sheetViews><sheetView workbookViewId="0"><pane xSplit="1" ySplit="2" topLeftCell="B3" '
                 'activePane="bottomRight" state="frozen"/></sheetView></sheetViews>'
                 f'<cols><col min="1" max="1" width="24" customWidth="1"/>'
                 f'<col min="2" max="{n + 1}" width="5.5" customWidth="1"/>'
                 f'<col min="{n + 2}" max="{n + 3}" width="9" customWidth="1"/></cols>'
                 f'<sheetData>{"".join(xml_rows)}</sheetData></worksheet>')
        border = '<border><left style="thin"><color auto="1"/></left><right style="thin"><color auto="1"/></right>' \
                 '<top style="thin"><color auto="1"/></top><bottom style="thin"><color auto="1"/></bottom><diagonal/></border>'
        styles = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                  '<styleSheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
                  '<fonts count="2"><font><sz val="11"/><name val="Calibri"/></font>'
                  '<font><b/><sz val="11"/><name val="Calibri"/></font></fonts>'
                  '<fills count="4"><fill><patternFill patternType="none"/></fill>'
                  '<fill><patternFill patternType="gray125"/></fill>'
                  '<fill><patternFill patternType="solid"><fgColor rgb="FFD9D9D9"/><bgColor indexed="64"/></patternFill></fill>'
                  '<fill><patternFill patternType="solid"><fgColor rgb="FFFCE4D6"/><bgColor indexed="64"/></patternFill></fill></fills>'
                  f'<borders count="2"><border><left/><right/><top/><bottom/><diagonal/></border>{border}</borders>'
                  '<cellStyleXfs count="1"><xf numFmtId="0" fontId="0" fillId="0" borderId="0"/></cellStyleXfs>'
                  '<cellXfs count="6">'
                  '<xf numFmtId="0" fontId="0" fillId="0" borderId="0" xfId="0"/>'
                  '<xf numFmtId="0" fontId="1" fillId="2" borderId="1" xfId="0" applyFont="1" applyFill="1" applyBorder="1" applyAlignment="1"><alignment horizontal="center"/></xf>'
                  '<xf numFmtId="0" fontId="0" fillId="0" borderId="1" xfId="0" applyBorder="1" applyAlignment="1"><alignment horizontal="center"/></xf>'
                  '<xf numFmtId="0" fontId="0" fillId="3" borderId="1" xfId="0" applyFill="1" applyBorder="1" applyAlignment="1"><alignment horizontal="center"/></xf>'
                  '<xf numFmtId="0" fontId="1" fillId="0" borderId="1" xfId="0" applyFont="1" applyBorder="1"/>'
                  '<xf numFmtId="0" fontId="1" fillId="3" borderId="1" xfId="0" applyFont="1" applyFill="1" applyBorder="1" applyAlignment="1"><alignment horizontal="center"/></xf>'
                  '</cellXfs><cellStyles count="1"><cellStyle name="Normal" xfId="0" builtinId="0"/></cellStyles></styleSheet>')
        ns_rel = "http://schemas.openxmlformats.org/officeDocument/2006/relationships"
        buf = BytesIO()
        with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
            z.writestr("[Content_Types].xml",
                       '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                       '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
                       '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
                       '<Default Extension="xml" ContentType="application/xml"/>'
                       '<Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>'
                       '<Override PartName="/xl/worksheets/sheet1.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>'
                       '<Override PartName="/xl/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.styles+xml"/>'
                       '</Types>')
            z.writestr("_rels/.rels",
                       '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                       '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                       f'<Relationship Id="rId1" Type="{ns_rel}/officeDocument" Target="xl/workbook.xml"/></Relationships>')
            z.writestr("xl/workbook.xml",
                       '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                       f'<workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" xmlns:r="{ns_rel}">'
                       f'<sheets><sheet name="{MONTHS[m - 1]} {y}" sheetId="1" r:id="rId1"/></sheets></workbook>')
            z.writestr("xl/_rels/workbook.xml.rels",
                       '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                       '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                       f'<Relationship Id="rId1" Type="{ns_rel}/worksheet" Target="worksheets/sheet1.xml"/>'
                       f'<Relationship Id="rId2" Type="{ns_rel}/styles" Target="styles.xml"/></Relationships>')
            z.writestr("xl/worksheets/sheet1.xml", sheet)
            z.writestr("xl/styles.xml", styles)
        return buf.getvalue()


# ----------------------------------------------------------------------------
# Команды и текстовые сообщения
# ----------------------------------------------------------------------------

B_MY, B_TODAY, B_WEEK = "📅 Мой график", "👥 Сегодня", "🗓 Неделя"
B_REQ, B_SET, B_ADMIN = "✋ Запрос", "⚙️ Настройки", "🛠 Управление"
BUTTONS = {B_MY, B_TODAY, B_WEEK, B_REQ, B_SET, B_ADMIN}

HELP_USER = (
    "<b>Что умеет бот</b>\n"
    "📅 <b>Мой график</b> — ваши смены и часы по месяцам\n"
    "👥 <b>Сегодня</b> — кто работает сегодня (и в любой другой день)\n"
    "🗓 <b>Неделя</b> — график всей команды на неделю\n"
    "✋ <b>Запрос</b> — выходной, смена или обмен с коллегой\n"
    "⚙️ <b>Настройки</b> — напоминания и изменение имени в профиле\n\n"
    "Команды: /my /today /week /request /settings /id")

HELP_ADMIN = (
    "\n\n<b>Для руководителя</b>\n"
    "🛠 <b>Управление</b> — назначение смен кнопками, сотрудники, запросы, часы, Excel\n\n"
    "Быстрые команды (дни: <code>5</code>, <code>1-5,8,10</code>, <code>05.12-09.12</code>, "
    "<code>завтра</code>; смена: <code>09:00-21:00</code>, <code>12</code>, <code>вых</code>, "
    "<code>отп</code>, <code>бол</code>):\n"
    "/set Даша 1-5,8 09:00-21:00 — назначить смену\n"
    "/clear Даша 1-5 — убрать смены\n"
    "/addstaff Имя — добавить сотрудника (бот выдаст его личную ссылку)\n"
    "/staff — список сотрудников\n"
    "/hours [12.2026] — часы за месяц\n"
    "/export [12.2026] — Excel-таблица за месяц\n"
    "/say текст — сообщение всем сотрудникам\n"
    "/remindtime 20:00 — время вечернего напоминания\n"
    "/presets 09:00-21:00; 09:00-13:00 — быстрые варианты смен\n"
    "/backup — прислать копию базы данных")


class CommandsMixin:
    def menu_kb(self, ctx):
        rows = []
        if ctx.emp:
            rows.append([B_MY, B_TODAY])
            rows.append([B_WEEK, B_REQ])
        else:
            rows.append([B_TODAY, B_WEEK])
        rows.append([B_SET, B_ADMIN] if ctx.admin else [B_SET])
        return rkb(rows)

    def handle_message(self, m):
        if m["chat"].get("type") != "private" or "from" not in m:
            return
        uid, chat = m["from"]["id"], m["chat"]["id"]
        text = (m.get("text") or "").strip()
        if not text:
            return
        emp = self.emp_by_tg(uid)
        ctx = Ctx(uid, chat, None, emp, self.is_admin(uid, emp))
        if text.startswith("/"):
            parts = text.split(None, 1)
            cmd = parts[0][1:].split("@")[0].lower()
            return self.handle_command(ctx, cmd, parts[1].strip() if len(parts) > 1 else "", m["from"])
        if not ctx.emp and not ctx.admin:
            return self.send(chat, self.unknown_text(uid))
        if text in BUTTONS:
            self.clear_state(uid)
            return self.handle_button(ctx, text)
        name, data = self.get_state(uid)
        if name:
            return self.handle_state_text(ctx, name, data, text)
        self.send(chat, "Не понял сообщение. Выберите действие кнопкой внизу или откройте /help.",
                  self.menu_kb(ctx))

    def unknown_text(self, uid):
        return ("👋 Это бот рабочего графика.\n\nЧтобы подключиться, откройте <b>личную ссылку</b>, "
                "которую вам выдал руководитель.\n\n"
                f"Ваш Telegram ID: <code>{uid}</code>")

    def handle_button(self, ctx, text):
        if text == B_MY:
            return self.cmd_my(ctx)
        if text == B_TODAY:
            return self.show(ctx, *self.day_view(self.today()))
        if text == B_WEEK:
            return self.show(ctx, *self.week_view(self.today()))
        if text == B_REQ:
            return self.request_menu(ctx)
        if text == B_SET:
            return self.settings_screen(ctx)
        if text == B_ADMIN and ctx.admin:
            return self.admin_panel(ctx)

    def handle_command(self, ctx, cmd, args, user):
        uid = ctx.uid
        if cmd == "id":
            return self.send(ctx.chat, f"Ваш Telegram ID: <code>{uid}</code>")
        if cmd == "start":
            return self.cmd_start(ctx, args, user)
        if not ctx.emp and not ctx.admin:
            return self.send(ctx.chat, self.unknown_text(uid))
        if cmd != "cancel":
            self.clear_state(uid)
        simple = {"my": self.cmd_my, "today": lambda c: self.show(c, *self.day_view(self.today())),
                  "week": lambda c: self.show(c, *self.week_view(self.today())),
                  "request": self.request_menu, "settings": self.settings_screen}
        if cmd in simple:
            return simple[cmd](ctx)
        if cmd == "cancel":
            self.clear_state(uid)
            return self.send(ctx.chat, "Отменено.", self.menu_kb(ctx))
        if cmd == "help":
            return self.send(ctx.chat, HELP_USER + (HELP_ADMIN if ctx.admin else ""), self.menu_kb(ctx))
        admin_cmds = {"set": lambda: self.cmd_set(ctx, args, False), "clear": lambda: self.cmd_set(ctx, args, True),
                      "addstaff": lambda: self.cmd_addstaff(ctx, args), "staff": lambda: self.staff_list(ctx),
                      "hours": lambda: self.cmd_month(ctx, args, "hours"),
                      "export": lambda: self.cmd_month(ctx, args, "export"),
                      "say": lambda: self.cmd_say(ctx, args), "remindtime": lambda: self.cmd_remindtime(ctx, args),
                      "presets": lambda: self.cmd_presets(ctx, args), "backup": lambda: self.send_backup(ctx.chat),
                      "admin": lambda: self.admin_panel(ctx)}
        if cmd in admin_cmds:
            if not ctx.admin:
                return self.send(ctx.chat, "⛔ Эта команда доступна только руководителю.")
            return admin_cmds[cmd]()
        self.send(ctx.chat, "Неизвестная команда. Откройте /help.", self.menu_kb(ctx))

    # --- подключение сотрудника по личной ссылке ---
    def cmd_start(self, ctx, token, user):
        uid = ctx.uid
        if token:
            e = self.db.one("SELECT * FROM employees WHERE token=? AND active=1", (token,))
            if not e:
                if ctx.emp:
                    pass  # уже подключён, ссылка просто устарела
                else:
                    return self.send(ctx.chat, "Ссылка недействительна или уже использована. "
                                               "Попросите руководителя выдать новую.")
            elif ctx.emp and ctx.emp["id"] != e["id"]:
                return self.send(ctx.chat, f"Ваш Telegram уже подключён к сотруднику «{esc(ctx.emp['name'])}».")
            else:
                self.db.ex("UPDATE employees SET tg_id=?, token=NULL WHERE id=?", (uid, e["id"]))
                ctx.emp = self.emp(e["id"])
                who = esc(e["name"]) + (f" (@{user['username']})" if user.get("username") else "")
                self.notify_admins(f"✅ {who} подключился к боту.", skip=uid)
                self.send(ctx.chat, f"✅ Готово, <b>{esc(e['name'])}</b>! Теперь вы будете получать график и напоминания.")
        if not ctx.emp and not ctx.admin:
            return self.send(ctx.chat, self.unknown_text(uid))
        self.clear_state(uid)
        greet = f"Здравствуйте, {esc(ctx.emp['name'])}!" if ctx.emp else "Здравствуйте!"
        self.send(ctx.chat, f"{greet}\nВыберите действие кнопкой внизу. Справка — /help.", self.menu_kb(ctx))

    # --- экраны ---
    def cmd_my(self, ctx):
        if not ctx.emp:
            return self.send(ctx.chat, "Вы не привязаны к сотруднику. Добавьте себя: /addstaff Имя "
                                       "и откройте выданную ссылку.", self.menu_kb(ctx))
        t = self.today()
        self.show(ctx, *self.month_view(ctx.admin, ctx.emp, t.year, t.month))

    def settings_screen(self, ctx):
        lines = ["⚙️ <b>Настройки и профиль</b>", f"Ваш Telegram ID: <code>{ctx.uid}</code>"]
        kb = []
        if ctx.emp:
            on = bool(ctx.emp["remind"])
            lines.append(f"Имя в графике: <b>{esc(ctx.emp['name'])}</b>")
            lines.append(f"Напоминание о завтрашней смене (в {self.remind_time()}): <b>{'включено' if on else 'выключено'}</b>")
            kb.append([("🔕 Выключить напоминания" if on else "🔔 Включить напоминания", "t:rem")])
            kb.append([("✏️ Изменить своё имя", "n:self")])
        if ctx.admin:
            lines.append(f"\n<b>Для руководителя</b>\nЧасовой пояс: {esc(self.cfg.tz_name)}"
                         f"\nВремя напоминаний: {self.remind_time()} (/remindtime)"
                         f"\nБыстрые смены: {esc(', '.join(self.presets()))} (/presets)")
            kb.append([("👥 Изменить имя сотрудника", "n:list")])
        self.show(ctx, "\n".join(lines), ikb(kb) if kb else None)

    def begin_name_edit(self, ctx, eid, self_edit=False):
        e = self.emp(eid)
        if not e:
            return "Сотрудник не найден"
        self.set_state(ctx.uid, "name_edit", eid=eid, self_edit=self_edit, mid=ctx.mid)
        return self.show(ctx, f"✏️ Введите новое имя для <b>{esc(e['name'])}</b> (до 40 символов).\n"
                              "Отмена — /cancel")

    def finish_name_edit(self, ctx, data, text):
        name = " ".join(text.split())
        if not name or len(name) > 40:
            return self.send(ctx.chat, "⚠️ Имя должно содержать от 1 до 40 символов. Попробуйте ещё раз или /cancel.")
        eid = int(data["eid"])
        if data.get("self_edit"):
            if not ctx.emp or ctx.emp["id"] != eid:
                self.clear_state(ctx.uid)
                return self.send(ctx.chat, "⛔ Можно менять только своё имя.")
        elif not ctx.admin:
            self.clear_state(ctx.uid)
            return self.send(ctx.chat, "⛔ Изменять имя сотрудника может только руководитель.")
        e = self.emp(eid)
        if not e:
            self.clear_state(ctx.uid)
            return self.send(ctx.chat, "Сотрудник не найден.")
        duplicate = self.db.one("SELECT id FROM employees WHERE active=1 AND id<>? AND lower(name)=lower(?)",
                                (eid, name))
        if duplicate or any(x["id"] != eid and norm(x["name"]) == norm(name) for x in self.staff()):
            return self.send(ctx.chat, "⚠️ Сотрудник с таким именем уже есть. Введите другое имя или /cancel.")
        self.db.ex("UPDATE employees SET name=? WHERE id=? AND active=1", (name, eid))
        self.clear_state(ctx.uid)
        updated = self.emp(eid)
        if e["tg_id"] and e["tg_id"] != ctx.uid:
            self.notify(e["tg_id"], f"ℹ️ Руководитель изменил ваше имя в графике: <b>{esc(name)}</b>.")
        if data.get("self_edit"):
            ctx.emp = updated
            return self.settings_screen(ctx)
        return self.send(ctx.chat, f"✅ Имя изменено: <b>{esc(e['name'])}</b> → <b>{esc(name)}</b>.")

    def admin_panel(self, ctx):
        pending = self.db.one("SELECT COUNT(*) c FROM requests WHERE status='new'")["c"]
        people = self.staff()
        waiting = sum(1 for e in people if not e["tg_id"])
        text = (f"🛠 <b>Управление</b>\nСотрудников: {len(people)}" +
                (f" (ждут подключения: {waiting})" if waiting else "") +
                f"\nЗапросов на рассмотрении: {pending}")
        t = self.today()
        kb = [[("➕ Назначить смены", "a:pick")],
              [("👥 Сотрудники", "s:list"), (f"📋 Запросы ({pending})", "a:req")],
              [("📊 Часы за месяц", f"h:{month_key(t.year, t.month)}"), ("📤 Excel", f"x:{month_key(t.year, t.month)}")]]
        self.show(ctx, text, ikb(kb))

    # --- команды руководителя ---
    def cmd_addstaff(self, ctx, name):
        name = " ".join(name.split())
        if not name or len(name) > 40:
            return self.send(ctx.chat, "Напишите имя: <code>/addstaff Даша</code> (до 40 символов).")
        if any(norm(e["name"]) == norm(name) for e in self.staff()):
            return self.send(ctx.chat, "Сотрудник с таким именем уже есть.")
        token = secrets.token_urlsafe(9)
        self.db.ex("INSERT INTO employees(name, token, created) VALUES(?,?,?)",
                   (name, token, self.now().isoformat(timespec="seconds")))
        self.send(ctx.chat, f"✅ Сотрудник <b>{esc(name)}</b> добавлен.\n\n" + self.link_text(token))

    def link_text(self, token):
        return ("Перешлите ему эту личную ссылку (одноразовая) — после нажатия он будет подключён:\n"
                f"https://t.me/{self.username}?start={token}")

    def cmd_set(self, ctx, args, clear):
        usage = ("Формат: <code>/clear Даша 1-5</code>" if clear else
                 "Формат: <code>/set Даша 1-5,8 09:00-21:00</code>")
        e, rest = self.match_employee(args)
        if not e:
            return self.send(ctx.chat, f"Не нашёл сотрудника. {usage}\n{self.names_hint()}")
        toks = rest.split()
        if not toks:
            return self.send(ctx.chat, usage)
        i = 1
        while i < len(toks) and toks[i - 1].endswith(","):
            i += 1
        spec, shift_text = " ".join(toks[:i]), " ".join(toks[i:])
        try:
            days = parse_days(spec, self.today())
            if clear:
                shift = None
            else:
                if not shift_text:
                    raise ValueError("Не указана смена. " + usage)
                shift = parse_shift(shift_text)
        except ValueError as ex:
            return self.send(ctx.chat, f"⚠️ {esc(ex)}")
        try:
            self.apply_shift(e["id"], days, shift, force=ctx.admin)
        except ValueError as ex:
            return self.send(ctx.chat, f"⚠️ {esc(ex)} График не изменён.")
        what = "смены убраны" if shift is None else esc(fmt_shift(
            shift.kind, shift.start, shift.end, shift.hours if shift.kind == "work" else 0))
        self.send(ctx.chat, f"✅ <b>{esc(e['name'])}</b>: {len(days)} дн. ({self.days_summary(days)}) — {what}")
        if e["tg_id"] != ctx.uid:
            self.notify_change(e, days, shift)

    def cmd_month(self, ctx, args, what):
        t = self.today()
        y, m = t.year, t.month
        if args:
            mm = re.fullmatch(r"(\d{1,2})[./](\d{4})", args.strip())
            if not mm or not 1 <= int(mm[1]) <= 12:
                return self.send(ctx.chat, f"Укажите месяц так: <code>/{what} 12.2026</code>")
            y, m = int(mm[2]), int(mm[1])
        if what == "hours":
            self.send(ctx.chat, *self.hours_view(y, m))
        else:
            self.send_export(ctx.chat, y, m)

    def send_export(self, chat, y, m):
        data = self.build_xlsx(y, m)
        self.tg.send_document(chat, f"schedule_{y}-{m:02d}.xlsx", data, f"График — {MONTHS[m - 1]} {y}")

    def send_backup(self, chat):
        path = self.make_backup()
        self.tg.send_document(chat, path.name, path.read_bytes(), "Копия базы данных графика")

    def cmd_say(self, ctx, text):
        if not text:
            return self.send(ctx.chat, "Напишите текст: <code>/say Завтра собрание в 10:00</code>")
        n = 0
        for e in self.staff():
            if e["tg_id"] and e["tg_id"] != ctx.uid and self.notify(e["tg_id"], f"📢 <b>Сообщение от руководителя</b>\n{esc(text)}"):
                n += 1
        self.send(ctx.chat, f"✅ Отправлено сотрудникам: {n}")

    def cmd_remindtime(self, ctx, args):
        mm = re.fullmatch(r"([01]?\d|2[0-3])[:.]([0-5]\d)", args.strip())
        if not mm:
            return self.send(ctx.chat, "Формат: <code>/remindtime 20:00</code>")
        self.db.put("remind_time", f"{int(mm[1]):02d}:{mm[2]}")
        self.send(ctx.chat, f"✅ Напоминания о завтрашней смене будут приходить в {self.remind_time()}.")

    def cmd_presets(self, ctx, args):
        if not args:
            return self.send(ctx.chat, f"Сейчас: <code>{esc('; '.join(self.presets()))}</code>\n"
                                       "Изменить: <code>/presets 09:00-21:00; 09:00-13:00; 12</code>")
        items = [x.strip() for x in args.replace(",", ";").split(";") if x.strip()]
        try:
            items = [parse_shift(x).text() for x in items]
            if not items or any(parse_shift(x).kind != "work" for x in items):
                raise ValueError("Укажите рабочие смены (время или часы).")
            if len(items) > 8:
                raise ValueError("Не больше 8 вариантов.")
        except ValueError as ex:
            return self.send(ctx.chat, f"⚠️ {esc(ex)}")
        self.db.put("presets", json.dumps(items))
        self.send(ctx.chat, f"✅ Быстрые смены: {esc('; '.join(items))}")

    # --- ввод текстом в рамках диалога ---
    def handle_state_text(self, ctx, name, data, text):
        if name == "cal_custom":
            try:
                shift = parse_shift(text)
            except ValueError as ex:
                return self.send(ctx.chat, f"⚠️ {esc(ex)}\nПопробуйте ещё раз или /cancel.")
            self.clear_state(ctx.uid)
            return self.finish_assign(ctx, data, shift)
        if name == "rq":
            return self.create_request(ctx, data["type"], text)
        if name == "overstaff_reason":
            return self.finish_overstaff_request(ctx, data, text)
        if name == "overstaff_reject":
            return self.finish_overstaff_rejection(ctx, data, text)
        if name == "name_edit":
            return self.finish_name_edit(ctx, data, text)
        if name == "ex_custom":
            try:
                shift = parse_shift(text)
                if shift.kind != "work" or not shift.start:
                    raise ValueError("Для обмена укажите интервал времени, например 10:00-16:00.")
            except ValueError as ex:
                return self.send(ctx.chat, f"⚠️ {esc(ex)}\nПопробуйте ещё раз или /cancel.")
            data["wanted_shift"] = shift.text()
            return self.exchange_offer_choice(ctx, data)
        if name == "ex_reason":
            return self.create_exchange_request(ctx, data, text)
        if name == "ex_reject":
            return self.finish_exchange_rejection(ctx, data, text)
        self.clear_state(ctx.uid)

    # --- запросы сотрудников ---
    def request_menu(self, ctx):
        if not ctx.emp:
            return self.send(ctx.chat, "Запросы доступны сотрудникам, подключённым по личной ссылке.")
        self.show(ctx, "✋ <b>Запросы и обмен сменами</b>\nВыберите действие:",
                  ikb([[ ("🏖 Хочу выходной", "q:off")], [("💼 Хочу выйти в смену", "q:work")],
                       [("🔄 Обмен сменами", "e:begin")], [("📨 Мои запросы", "q:mine")],
                       [("📥 Обмены со мной", "q:incoming")]]))

    def work_request_exceeds_limit(self, eid, day, shift):
        if shift is None or shift.kind != "work":
            return False
        day_text = day.isoformat() if isinstance(day, dt.date) else str(day)
        rows = self.db.q("SELECT s.employee_id,s.kind FROM shifts s "
                         "JOIN employees e ON e.id=s.employee_id AND e.active=1 WHERE s.day=?", (day_text,))
        workers = {int(r["employee_id"]) for r in rows if r["kind"] == "work"}
        workers.add(int(eid))
        return len(workers) > 3

    def create_request(self, ctx, kind, text):
        parts = text.split(None, 1)
        try:
            days = parse_days(parts[0], self.today(), limit=31)
        except (ValueError, IndexError) as ex:
            return self.send(ctx.chat, f"⚠️ {esc(ex) if str(ex) else 'Напишите дату.'}\nПопробуйте ещё раз или /cancel.")
        if days[0] < self.today():
            return self.send(ctx.chat, "⚠️ Дата уже прошла. Напишите будущую дату или /cancel.")
        rest = parts[1] if len(parts) > 1 else ""
        shift_text = None
        if kind == "work" and rest:
            first = rest.split(None, 1)
            try:
                s = parse_shift(first[0])
                if s.kind == "work":
                    shift_text = s.text()
                    rest = first[1] if len(first) > 1 else ""
            except ValueError:
                pass

        if kind == "work":
            requested_shift = parse_shift(shift_text or self.presets()[0])
            extra_days = [d for d in days if self.work_request_exceeds_limit(ctx.emp["id"], d, requested_shift)]
            if extra_days:
                normal_days = [d.isoformat() for d in days if d not in extra_days]
                data = {"days": [d.isoformat() for d in extra_days], "normal_days": normal_days,
                        "shift_text": shift_text, "reason": rest.strip()}
                self.set_state(ctx.uid, "overstaff_reason", **data)
                if not data["reason"]:
                    summary = ", ".join(fmt_date(d) for d in extra_days[:8])
                    return self.show(ctx, f"⚠️ На {esc(summary)} уже назначены 3 сотрудника.\n"
                                           "❓ <b>Зачем?</b> Напишите причину, почему хотите выйти в смену, для руководителя "
                                           "(до 500 символов).", ikb([[('❌ Отмена', 'q:x')]]))
                return self.finish_overstaff_request(ctx, data, data["reason"])

        self.clear_state(ctx.uid)
        cur = self.db.ex("INSERT INTO requests(employee_id,kind,days,shift_text,comment,created) VALUES(?,?,?,?,?,?)",
                         (ctx.emp["id"], kind, ",".join(d.isoformat() for d in days), shift_text, rest,
                          self.now().isoformat(timespec="seconds")))
        self.send(ctx.chat, "📨 Запрос отправлен руководителю. Я сообщу, когда он будет рассмотрен.", self.menu_kb(ctx))
        req = self.db.one("SELECT * FROM requests WHERE id=?", (cur.lastrowid,))
        request_text, kb = self.request_card(req)
        self.notify_admins(request_text, kb)

    def finish_overstaff_request(self, ctx, data, reason):
        reason = " ".join(reason.split())
        if not reason or len(reason) > 500:
            return self.send(ctx.chat, "⚠️ Напишите причину длиной до 500 символов. Повторите или /cancel.")
        self.clear_state(ctx.uid)
        now = self.now().isoformat(timespec="seconds")
        created_ids = []
        normal_days = [dt.date.fromisoformat(x) for x in data.get("normal_days", [])]
        if normal_days:
            cur = self.db.ex("INSERT INTO requests(employee_id,kind,days,shift_text,comment,created) "
                             "VALUES(?,?,?,?,?,?)",
                             (ctx.emp["id"], "work", ",".join(d.isoformat() for d in normal_days),
                              data.get("shift_text"), "", now))
            created_ids.append(cur.lastrowid)
        cur = self.db.ex("INSERT INTO requests(employee_id,kind,days,shift_text,comment,created) "
                         "VALUES(?,?,?,?,?,?)",
                         (ctx.emp["id"], "overstaff", ",".join(data["days"]), data.get("shift_text"), reason, now))
        created_ids.append(cur.lastrowid)
        self.send(ctx.chat, "📨 Запрос руководителю отправлен. Я сообщу, когда он будет рассмотрен.", self.menu_kb(ctx))
        for rid in created_ids:
            req = self.db.one("SELECT * FROM requests WHERE id=?", (rid,))
            request_text, kb = self.request_card(req)
            self.notify_admins(request_text, kb)

    def exchange_request_card(self, r, actionable=False):
        e = self.db.one("SELECT name FROM employees WHERE id=?", (r["employee_id"],))
        target = self.db.one("SELECT name FROM employees WHERE id=?", (r["exchange_target_id"],))
        day = dt.date.fromisoformat(r["exchange_day"] or r["days"].split(",")[0])
        wanted = parse_shift(r["shift_text"])
        original = self.shift_from_snapshot(r["exchange_target_shift"])
        text = (f"🔄 <b>Запрос обмена #{r['id']}</b>\n"
                f"От: <b>{esc(e['name'])}</b>\nКому: <b>{esc(target['name'])}</b>\n"
                f"📅 {fmt_date(day)} — просит взять смену <b>{esc(fmt_shift(wanted.kind, wanted.start, wanted.end, wanted.hours))}</b>\n"
                f"Сейчас у вас: {esc(fmt_shift(original.kind, original.start, original.end, original.hours))}")
        if r["exchange_offer_day"]:
            offered = self.shift_from_snapshot(r["exchange_offer_shift"])
            offer_day = dt.date.fromisoformat(r["exchange_offer_day"])
            text += (f"\n↔️ Взамен отдаёт свою смену {fmt_date(offer_day)}: "
                     f"<b>{esc(fmt_shift(offered.kind, offered.start, offered.end, offered.hours))}</b>")
        else:
            text += "\n↔️ Ответную смену не предлагает."
        if r["comment"]:
            text += f"\n💬 Причина: {esc(r['comment'])}"
        if r["status"] == "approved":
            return text + "\n\n✅ <b>Обмен одобрен</b>", None
        if r["status"] == "rejected":
            text += "\n\n❌ <b>Обмен отклонён</b>"
            if r["reject_reason"]:
                text += f"\nПричина: {esc(r['reject_reason'])}"
            return text, None
        if actionable:
            return text, ikb([[ ("✅ Одобрить", f"v:ok:{r['id']}"),
                               ("❌ Отклонить", f"v:no:{r['id']}")]])
        return text + "\n\n⏳ Ожидает решения сотрудника.", None

    def request_card(self, r, actionable=False):
        if r["kind"] == "exchange":
            return self.exchange_request_card(r, actionable)
        e = self.db.one("SELECT name FROM employees WHERE id=?", (r["employee_id"],))
        days = [dt.date.fromisoformat(x) for x in r["days"].split(",")]
        ds = ", ".join(fmt_date(d) for d in days[:8]) + (f" … (всего {len(days)})" if len(days) > 8 else "")
        if r["kind"] == "overstaff":
            what = "просит добавить смену сверх дневного лимита"
            if r["shift_text"]:
                what += f" ({esc(r['shift_text'])})"
            text = f"⚠️ <b>Запрос превышения лимита #{r['id']}</b>\n{esc(e['name'])} {what}\n📆 {ds}"
            text += f"\n❓ <b>Зачем?</b> {esc(r['comment'] or 'Причина не указана')}"
        else:
            what = "🏖 хочет выходной" if r["kind"] == "off" else "💼 хочет выйти в смену" + (
                f" ({esc(r['shift_text'])})" if r["shift_text"] else "")
            text = f"📋 <b>Запрос #{r['id']}</b>\n{esc(e['name'])} {what}\n📆 {ds}"
            if r["comment"]:
                text += f"\n💬 {esc(r['comment'])}"
        status = {"approved": "\n\n✅ <b>Одобрено</b>", "rejected": "\n\n❌ <b>Отклонено</b>"}.get(r["status"])
        if status:
            if r["status"] == "rejected" and r["reject_reason"]:
                text += f"\nПричина отказа: {esc(r['reject_reason'])}"
            return text + status, None
        if r["kind"] == "overstaff":
            return text, ikb([[("Одобрить", f"r:ok:{r['id']}"), ("Отклонить", f"r:no:{r['id']}")]])
        return text, ikb([[("✅ Одобрить", f"r:ok:{r['id']}"), ("❌ Отклонить", f"r:no:{r['id']}")]])


# ----------------------------------------------------------------------------
# Кнопки (callback), сотрудники, календарь выбора дней
# ----------------------------------------------------------------------------

ADMIN_KEYS = {"a", "s", "h", "x", "c", "p", "r"}


class CallbacksMixin:
    def handle_callback(self, cb):
        uid, msg = cb["from"]["id"], cb.get("message")
        toast = None
        try:
            if msg and msg["chat"].get("type") == "private":
                emp = self.emp_by_tg(uid)
                ctx = Ctx(uid, msg["chat"]["id"], msg["message_id"], emp, self.is_admin(uid, emp))
                if emp or ctx.admin:
                    toast = self.route_cb(ctx, cb.get("data") or "")
        finally:
            try:
                self.tg.call("answerCallbackQuery", callback_query_id=cb["id"], text=toast)
            except (TGError, OSError):
                pass

    def route_cb(self, ctx, data):
        p = data.split(":")
        k = p[0]
        if k == "z":
            return None
        if k == "e":
            return self.cb_exchange(ctx, p)
        if k == "v":
            return self.cb_exchange_decision(ctx, p[1], int(p[2]))
        if k == "n":
            return self.cb_name(ctx, p)
        if k in ADMIN_KEYS and not ctx.admin:
            return "⛔ Нет доступа"
        if k == "m":
            e = self.emp(int(p[2]))
            if not e:
                return "Сотрудник не найден"
            if not ctx.admin and not (ctx.emp and ctx.emp["id"] == e["id"]):
                return "⛔ Нет доступа"
            y, m = parse_month_key(p[1])
            return self.show(ctx, *self.month_view(ctx.admin, e, y, m))
        if k == "d":
            return self.show(ctx, *self.day_view(dt.date.fromisoformat(p[1])))
        if k == "w":
            return self.show(ctx, *self.week_view(dt.date.fromisoformat(p[1])))
        if k == "t" and ctx.emp:
            self.db.ex("UPDATE employees SET remind=1-remind WHERE id=?", (ctx.emp["id"],))
            ctx.emp = self.emp(ctx.emp["id"])
            return self.settings_screen(ctx)
        if k == "q" and ctx.emp:
            return self.cb_request(ctx, p[1])
        if k == "h":
            return self.show(ctx, *self.hours_view(*parse_month_key(p[1])))
        if k == "x":
            self.send_export(ctx.chat, *parse_month_key(p[1]))
            return "Отправляю файл…"
        if k == "a":
            return self.cb_admin(ctx, p)
        if k == "s":
            return self.cb_staff(ctx, p)
        if k == "c":
            return self.cb_calendar(ctx, p)
        if k == "p":
            return self.cb_pick(ctx, p[1])
        if k == "r":
            return self.cb_decide(ctx, p[1], int(p[2]))

    def cb_name(self, ctx, p):
        what = p[1] if len(p) > 1 else ""
        if what == "self":
            if not ctx.emp:
                return "Профиль сотрудника не привязан к вашему Telegram."
            return self.begin_name_edit(ctx, ctx.emp["id"], self_edit=True)
        if what == "list":
            if not ctx.admin:
                return "⛔ Изменять имена сотрудников может только руководитель."
            kb = [[(e["name"], f"n:edit:{e['id']}")] for e in self.staff()]
            kb.append([("⬅️ Настройки", "n:back")])
            return self.show(ctx, "👥 Выберите сотрудника, чьё имя нужно изменить:", ikb(kb))
        if what == "edit":
            if not ctx.admin:
                return "⛔ Нет доступа"
            return self.begin_name_edit(ctx, int(p[2]))
        if what == "back":
            return self.settings_screen(ctx)
        return "Неизвестное действие"

    # --- обмен сменами ---
    def exchange_dates(self, eid, offset=0):
        end = self.today() + dt.timedelta(days=120)
        return self.db.q("SELECT day,kind,start,end,hours FROM shifts "
                         "WHERE employee_id=? AND kind='work' AND day>=? AND day<=? "
                         "ORDER BY day LIMIT 16 OFFSET ?",
                         (eid, self.today().isoformat(), end.isoformat(), offset))

    def show_exchange_dates(self, ctx, eid, offset=0):
        rows = self.exchange_dates(eid, offset)
        e = self.emp(eid)
        if not e:
            return "Сотрудник не найден"
        if not rows and offset == 0:
            return self.show(ctx, f"У сотрудника <b>{esc(e['name'])}</b> нет предстоящих смен в ближайшие 120 дней.",
                             ikb([[ ("⬅️ К сотрудникам", "e:begin")], [("❌ Отмена", "e:cancel")]]))
        kb = []
        for row in rows:
            d = dt.date.fromisoformat(row["day"])
            label = f"{fmt_date(d)} · {short_shift(row['kind'], row['start'], row['end'], row['hours'])}"
            kb.append([(label, f"e:day:{eid}:{row['day']}")])
        if offset:
            kb.append([("◀️ Ранее", f"e:dates:{eid}:{max(0, offset - 16)}")])
        if len(rows) == 16:
            kb.append([("Ещё даты ▶️", f"e:dates:{eid}:{offset + 16}")])
        kb += [[("⬅️ К сотрудникам", "e:begin")], [("❌ Отмена", "e:cancel")]]
        return self.show(ctx, f"📅 Выберите дату смены <b>{esc(e['name'])}</b>:", ikb(kb))

    def cb_exchange(self, ctx, p):
        if not ctx.emp:
            return "Обмен сменами доступен подключённым сотрудникам."
        what = p[1] if len(p) > 1 else ""
        if what == "cancel":
            self.clear_state(ctx.uid)
            return self.request_menu(ctx)
        if what == "begin":
            rows = self.db.q("SELECT DISTINCT e.id,e.name FROM employees e JOIN shifts s ON s.employee_id=e.id "
                             "WHERE e.active=1 AND e.tg_id IS NOT NULL AND e.id<>? AND s.kind='work' "
                             "AND s.day>=? AND s.day<=? ORDER BY e.name COLLATE NOCASE",
                             (ctx.emp["id"], self.today().isoformat(),
                              (self.today() + dt.timedelta(days=120)).isoformat()))
            if not rows:
                return self.show(ctx, "Пока нет коллег с предстоящими сменами, доступными для обмена.",
                                 ikb([[ ("⬅️ Назад", "q:back")]]))
            kb = [[(row["name"], f"e:emp:{row['id']}")] for row in rows]
            kb.append([("❌ Отмена", "e:cancel")])
            return self.show(ctx, "🔄 С кем хотите обменяться?", ikb(kb))
        if what == "emp":
            eid = int(p[2])
            if eid == ctx.emp["id"] or not self.emp(eid):
                return "Выберите другого активного сотрудника."
            return self.show_exchange_dates(ctx, eid)
        if what == "dates":
            return self.show_exchange_dates(ctx, int(p[2]), int(p[3]))
        if what == "day":
            eid, day_text = int(p[2]), p[3]
            day = dt.date.fromisoformat(day_text)
            row = self.db.one("SELECT * FROM shifts WHERE employee_id=? AND day=? AND kind='work'", (eid, day_text))
            if eid == ctx.emp["id"] or not self.emp(eid) or day < self.today() or not row:
                return "Эта смена уже недоступна. Выберите сотрудника и дату ещё раз."
            self.set_state(ctx.uid, "exchange", target_id=eid, target_day=day_text,
                           target_shift=self.shift_snapshot(row))
            kb = [[(label, f"e:time:{i}")] for i, label in enumerate(EXCHANGE_PRESETS)]
            kb += [[("🕒 Другое время…", "e:time:custom")], [("❌ Отмена", "e:cancel")]]
            return self.show(ctx, f"📅 {fmt_date(day)} · смена коллеги: "
                                  f"<b>{esc(short_shift(row['kind'], row['start'], row['end'], row['hours']))}</b>\n"
                                  "Какое время вы хотите взять? Выберите вариант или задайте своё.", ikb(kb))
        if what == "time":
            state, data = self.get_state(ctx.uid)
            if state != "exchange":
                return "Сессия обмена устарела — начните заново."
            if p[2] == "custom":
                self.set_state(ctx.uid, "ex_custom", **data)
                return self.show(ctx, "🕒 Напишите интервал своей смены, например <code>10:00-16:00</code>.\n"
                                      "Отмена — /cancel")
            try:
                shift = parse_shift(EXCHANGE_PRESETS[int(p[2])])
            except (ValueError, IndexError):
                return "Вариант времени не найден."
            data["wanted_shift"] = shift.text()
            return self.exchange_offer_choice(ctx, data)
        if what == "offer":
            state, data = self.get_state(ctx.uid)
            if state != "exchange":
                return "Сессия обмена устарела — начните заново."
            if p[2] == "no":
                data.pop("offer_day", None)
                data.pop("offer_shift", None)
                return self.exchange_reason_prompt(ctx, data)
            if p[2] == "yes":
                rows = self.db.q("SELECT s.day,s.kind,s.start,s.end,s.hours FROM shifts s "
                                 "WHERE s.employee_id=? AND s.kind='work' AND s.day>=? AND s.day<=? "
                                 "AND s.day<>? ORDER BY s.day",
                                 (ctx.emp["id"], self.today().isoformat(),
                                  (self.today() + dt.timedelta(days=120)).isoformat(), data["target_day"]))
                available = []
                for row in rows:
                    occupied = self.db.one("SELECT 1 FROM shifts WHERE employee_id=? AND day=?",
                                           (data["target_id"], row["day"]))
                    if not occupied:
                        available.append(row)
                if not available:
                    return self.show(ctx, "Нет свободной даты, куда коллега мог бы принять вашу смену. "
                                          "Можно отправить запрос без ответной смены.",
                                     ikb([[ ("Продолжить без обмена", "e:offer:no")], [("❌ Отмена", "e:cancel")]]))
                kb = [[(f"{fmt_date(dt.date.fromisoformat(row['day']))} · "
                        f"{short_shift(row['kind'], row['start'], row['end'], row['hours'])}",
                        f"e:give:{row['day']}")] for row in available[:40]]
                kb += [[("Без ответной смены", "e:offer:no")], [("❌ Отмена", "e:cancel")]]
                return self.show(ctx, "Выберите одну из своих смен. Коллега сможет принять её только если в этот день "
                                      "у него пока нет назначения.", ikb(kb))
        if what == "give":
            state, data = self.get_state(ctx.uid)
            if state != "exchange":
                return "Сессия обмена устарела — начните заново."
            day_text = p[2]
            row = self.db.one("SELECT * FROM shifts WHERE employee_id=? AND day=? AND kind='work'",
                              (ctx.emp["id"], day_text))
            occupied = self.db.one("SELECT 1 FROM shifts WHERE employee_id=? AND day=?",
                                   (data["target_id"], day_text))
            if not row or occupied or day_text == data["target_day"] or dt.date.fromisoformat(day_text) < self.today():
                return "Эта смена больше недоступна. Начните обмен заново."
            data["offer_day"] = day_text
            data["offer_shift"] = self.shift_snapshot(row)
            return self.exchange_reason_prompt(ctx, data)
        return "Действие обмена не распознано."

    def exchange_offer_choice(self, ctx, data):
        self.set_state(ctx.uid, "exchange", **data)
        shift = parse_shift(data["wanted_shift"])
        return self.show(ctx, f"Вы хотите взять смену <b>{esc(data['wanted_shift'])}</b>. "
                              "Предложить коллеге одну из своих смен взамен?", ikb([
                                  [("Да, выбрать свою смену", "e:offer:yes")],
                                  [("Нет, без ответной смены", "e:offer:no")],
                                  [("❌ Отмена", "e:cancel")]]))

    def exchange_reason_prompt(self, ctx, data):
        self.set_state(ctx.uid, "ex_reason", **data)
        return self.show(ctx, "💬 Напишите причину обмена (до 500 символов).", 
                         ikb([[ ("❌ Отмена", "e:cancel")]]))

    def create_exchange_request(self, ctx, data, reason):
        reason = " ".join(reason.split())
        if not reason or len(reason) > 500:
            return self.send(ctx.chat, "⚠️ Укажите причину длиной до 500 символов. Попробуйте ещё раз или /cancel.")
        target_id, day_text = int(data["target_id"]), data["target_day"]
        target = self.emp(target_id)
        current = self.db.one("SELECT * FROM shifts WHERE employee_id=? AND day=?", (target_id, day_text))
        if not target or not target["tg_id"] or self.shift_snapshot(current) != data["target_shift"]:
            self.clear_state(ctx.uid)
            return self.send(ctx.chat, "⚠️ Смена коллеги уже изменилась или коллега недоступен. Начните запрос заново.")
        own_same_day = self.db.one("SELECT 1 FROM shifts WHERE employee_id=? AND day=?",
                                   (ctx.emp["id"], day_text))
        if own_same_day:
            self.clear_state(ctx.uid)
            return self.send(ctx.chat, "⚠️ У вас уже есть назначение на эту дату. Обменять смену поверх него нельзя.")
        wanted = parse_shift(data["wanted_shift"])
        offer_day = data.get("offer_day")
        offer_snapshot = data.get("offer_shift")
        changes = [(target_id, day_text, None), (ctx.emp["id"], day_text, wanted)]
        if offer_day:
            own_offer = self.db.one("SELECT * FROM shifts WHERE employee_id=? AND day=?",
                                    (ctx.emp["id"], offer_day))
            target_offer = self.db.one("SELECT 1 FROM shifts WHERE employee_id=? AND day=?",
                                       (target_id, offer_day))
            if self.shift_snapshot(own_offer) != offer_snapshot or target_offer:
                self.clear_state(ctx.uid)
                return self.send(ctx.chat, "⚠️ Ответная смена уже изменилась или коллега занят в этот день. "
                                             "Начните запрос заново.")
            changes += [(ctx.emp["id"], offer_day, None),
                        (target_id, offer_day, self.shift_from_snapshot(offer_snapshot))]
        try:
            self.validate_schedule_changes(changes)
        except ValueError as ex:
            self.clear_state(ctx.uid)
            return self.send(ctx.chat, f"⚠️ {esc(ex)} Обмен сейчас нарушил бы ограничения графика.")
        pending = self.db.one("SELECT id FROM requests WHERE kind='exchange' AND status='new' "
                              "AND (exchange_day=? OR exchange_offer_day=?) "
                              "AND (employee_id IN (?,?) OR exchange_target_id IN (?,?)) LIMIT 1",
                              (day_text, offer_day or "", ctx.emp["id"], target_id, ctx.emp["id"], target_id))
        if pending:
            self.clear_state(ctx.uid)
            return self.send(ctx.chat, "⚠️ Между вами уже есть незавершённый запрос на эти даты.")
        cur = self.db.ex("INSERT INTO requests(employee_id,kind,days,shift_text,comment,created,"
                         "exchange_target_id,exchange_day,exchange_target_shift,exchange_offer_day,exchange_offer_shift) "
                         "VALUES(?,'exchange',?,?,?,?,?,?,?,?,?)",
                         (ctx.emp["id"], day_text, wanted.text(), reason, self.now().isoformat(timespec="seconds"),
                          target_id, day_text, data["target_shift"], offer_day, offer_snapshot))
        self.clear_state(ctx.uid)
        req = self.db.one("SELECT * FROM requests WHERE id=?", (cur.lastrowid,))
        text, kb = self.request_card(req, actionable=True)
        self.notify(target["tg_id"], text, kb)
        self.send(ctx.chat, f"📨 Запрос обмена #{cur.lastrowid} отправлен сотруднику <b>{esc(target['name'])}</b>. "
                            "Я сообщу, когда он ответит.", self.menu_kb(ctx))

    # --- запросы ---
    def cb_request(self, ctx, what):
        cancel = [("❌ Отмена", "q:x")]
        if what == "off":
            self.set_state(ctx.uid, "rq", type="off")
            return self.show(ctx, "🏖 Напишите <b>дату или период</b> и, если хотите, причину.\n"
                                  "Например: <code>15.12</code> или <code>15-17.12 семейные дела</code>", ikb([cancel]))
        if what == "work":
            self.set_state(ctx.uid, "rq", type="work")
            return self.show(ctx, "💼 Напишите <b>дату</b> и желаемую смену. Если на эту дату уже назначены "
                                  "три сотрудника, бот дополнительно спросит «Зачем?» и передаст ваш ответ руководителю.\n"
                                  "Например: <code>20.12 09:00-21:00</code> или просто <code>20.12</code>", ikb([cancel]))
        if what == "x":
            self.clear_state(ctx.uid)
            return self.show(ctx, "Отменено.")
        if what == "mine":
            rows = self.db.q("SELECT * FROM requests WHERE employee_id=? ORDER BY id DESC LIMIT 10", (ctx.emp["id"],))
            icon = {"new": "⏳", "approved": "✅", "rejected": "❌"}
            lines = [f"{icon[r['status']]} #{r['id']} "
                     f"{'обмен' if r['kind'] == 'exchange' else ('выходной' if r['kind'] == 'off' else ('дополнительная смена' if r['kind'] == 'overstaff' else 'смена'))}: "
                     f"{', '.join(fmt_date(dt.date.fromisoformat(x)) for x in r['days'].split(',')[:4])}"
                     for r in rows]
            return self.show(ctx, "📨 <b>Мои запросы</b>\n" + ("\n".join(lines) if lines else "Пока пусто."),
                             ikb([[("⬅️ Назад", "q:back")]]))
        if what == "incoming":
            rows = self.db.q("SELECT * FROM requests WHERE kind='exchange' AND exchange_target_id=? "
                             "ORDER BY id DESC LIMIT 10", (ctx.emp["id"],))
            self.show(ctx, f"📥 <b>Обмены со мной</b>\nЗапросов: {len(rows)}",
                      ikb([[("⬅️ Назад", "q:back")]]))
            for r in rows:
                self.send(ctx.chat, *self.request_card(r, actionable=(r["status"] == "new")))
            return
        if what == "back":
            return self.request_menu(ctx)

    def cb_exchange_decision(self, ctx, action, rid):
        r = self.db.one("SELECT * FROM requests WHERE id=? AND kind='exchange'", (rid,))
        if not r:
            return "Запрос обмена не найден"
        if not ctx.emp or ctx.emp["id"] != r["exchange_target_id"]:
            return "⛔ Ответить на этот запрос может только выбранный сотрудник."
        if action == "cancel":
            state, data = self.get_state(ctx.uid)
            if state == "ex_reject" and int(data.get("rid", -1)) == rid:
                self.clear_state(ctx.uid)
            return self.show(ctx, *self.request_card(r, actionable=(r["status"] == "new")))
        if r["status"] != "new":
            return self.show(ctx, *self.request_card(r))
        if action == "no":
            self.set_state(ctx.uid, "ex_reject", rid=rid, mid=ctx.mid)
            return self.show(ctx, f"Напишите причину отклонения запроса #{rid} (до 500 символов).",
                             ikb([[("↩️ Не отклонять", f"v:cancel:{rid}")]]))
        if action != "ok":
            return "Действие не распознано"
        requester = self.emp(r["employee_id"])
        target = self.emp(r["exchange_target_id"])
        day_text = r["exchange_day"]
        if not requester or not target or dt.date.fromisoformat(day_text) < self.today():
            return self.show(ctx, "⚠️ Участник обмена недоступен или дата уже прошла. Запрос оставлен без изменений.",
                             ikb([[("📥 К обменам", "q:incoming")]]))
        target_current = self.db.one("SELECT * FROM shifts WHERE employee_id=? AND day=?",
                                     (target["id"], day_text))
        if self.shift_snapshot(target_current) != r["exchange_target_shift"]:
            return self.show(ctx, "⚠️ Смена коллеги уже изменилась. Обмен не применён; запрос нужно отклонить.",
                             ikb([[("📥 К обменам", "q:incoming")]]))
        wanted = parse_shift(r["shift_text"])
        requester_current = self.db.one("SELECT 1 FROM shifts WHERE employee_id=? AND day=?",
                                        (requester["id"], day_text))
        if requester_current:
            return self.show(ctx, "⚠️ У заявителя уже появилось назначение на эту дату. Обмен не применён.",
                             ikb([[ ("📥 К обменам", "q:incoming")]]))
        changes = [(target["id"], day_text, None), (requester["id"], day_text, wanted)]
        offer_row = None
        if r["exchange_offer_day"]:
            offer_row = self.db.one("SELECT * FROM shifts WHERE employee_id=? AND day=?",
                                    (requester["id"], r["exchange_offer_day"]))
            target_offer = self.db.one("SELECT 1 FROM shifts WHERE employee_id=? AND day=?",
                                       (target["id"], r["exchange_offer_day"]))
            if self.shift_snapshot(offer_row) != r["exchange_offer_shift"] or target_offer:
                return self.show(ctx, "⚠️ Ответная смена изменилась или у вас уже есть назначение на эту дату. "
                                       "Обмен не применён.",
                                 ikb([[("📥 К обменам", "q:incoming")]]))
            changes += [(requester["id"], r["exchange_offer_day"], None),
                        (target["id"], r["exchange_offer_day"],
                         self.shift_from_snapshot(r["exchange_offer_shift"]))]
        try:
            self.validate_schedule_changes(changes)
            for changed_day in {item[1] for item in changes}:
                morning, evening = self.staffing_counts(changed_day, changes)
                if morning != 1 or evening != 2:
                    raise ValueError(f"{fmt_date(dt.date.fromisoformat(changed_day))}: по правилу графика "
                                     f"нужен 1 сотрудник до 15:00 и 2 после 15:00 "
                                     f"(сейчас получилось {morning} и {evening}).")
            stamp = self.now().isoformat(timespec="seconds")
            with self.db.conn:
                latest = self.db.one("SELECT status FROM requests WHERE id=?", (rid,))
                if not latest or latest["status"] != "new":
                    raise ValueError("Запрос уже обработан другим способом.")
                latest_target = self.db.one("SELECT * FROM shifts WHERE employee_id=? AND day=?",
                                            (target["id"], day_text))
                if self.shift_snapshot(latest_target) != r["exchange_target_shift"]:
                    raise ValueError("Смена коллеги успела измениться.")
                latest_requester = self.db.one("SELECT 1 FROM shifts WHERE employee_id=? AND day=?",
                                               (requester["id"], day_text))
                if latest_requester:
                    raise ValueError("У заявителя уже появилось назначение на эту дату.")
                if offer_row:
                    latest_offer = self.db.one("SELECT * FROM shifts WHERE employee_id=? AND day=?",
                                               (requester["id"], r["exchange_offer_day"]))
                    latest_target_offer = self.db.one("SELECT 1 FROM shifts WHERE employee_id=? AND day=?",
                                                      (target["id"], r["exchange_offer_day"]))
                    if self.shift_snapshot(latest_offer) != r["exchange_offer_shift"] or latest_target_offer:
                        raise ValueError("Ответная смена успела измениться.")
                self.validate_schedule_changes(changes)
                for changed_day in {item[1] for item in changes}:
                    morning, evening = self.staffing_counts(changed_day, changes)
                    if morning != 1 or evening != 2:
                        raise ValueError(f"{fmt_date(dt.date.fromisoformat(changed_day))}: требуется "
                                         f"1 сотрудник до 15:00 и 2 после 15:00; получилось "
                                         f"{morning} и {evening}.")
                self._write_shift(target["id"], day_text, None, stamp)
                self._write_shift(requester["id"], day_text, wanted, stamp)
                if offer_row:
                    self._write_shift(requester["id"], r["exchange_offer_day"], None, stamp)
                    self._write_shift(target["id"], r["exchange_offer_day"],
                                      self.shift_from_snapshot(r["exchange_offer_shift"]), stamp)
                self.db.conn.execute("UPDATE requests SET status='approved',decided_by=? WHERE id=? AND status='new'",
                                     (ctx.uid, rid))
        except ValueError as ex:
            return self.show(ctx, f"⚠️ Обмен не применён: {esc(ex)}", ikb([[("📥 К обменам", "q:incoming")]]))
        updated = self.db.one("SELECT * FROM requests WHERE id=?", (rid,))
        self.show(ctx, *self.request_card(updated))
        message = f"✅ Сотрудник {esc(target['name'])} одобрил обмен #{rid}. " \
                  f"Теперь ваша смена {fmt_date(dt.date.fromisoformat(day_text))}: " \
                  f"<b>{esc(fmt_shift(wanted.kind, wanted.start, wanted.end, wanted.hours))}</b>."
        if r["exchange_offer_day"]:
            offered = self.shift_from_snapshot(r["exchange_offer_shift"])
            message += (f"\nВы передали смену {fmt_date(dt.date.fromisoformat(r['exchange_offer_day']))} "
                        f"сотруднику {esc(target['name'])}.")
        if requester["tg_id"]:
            self.notify(requester["tg_id"], message)
        return "Обмен одобрен; график обновлён."

    def finish_exchange_rejection(self, ctx, data, reason):
        reason = " ".join(reason.split())
        if not reason or len(reason) > 500:
            return self.send(ctx.chat, "⚠️ Напишите причину отклонения длиной до 500 символов. Повторите или /cancel.")
        rid = int(data["rid"])
        r = self.db.one("SELECT * FROM requests WHERE id=? AND kind='exchange'", (rid,))
        if not r or not ctx.emp or ctx.emp["id"] != r["exchange_target_id"]:
            self.clear_state(ctx.uid)
            return self.send(ctx.chat, "Запрос не найден или вы не можете его отклонить.")
        if r["status"] != "new":
            self.clear_state(ctx.uid)
            return self.send(ctx.chat, "Этот запрос уже обработан.")
        self.db.ex("UPDATE requests SET status='rejected',decided_by=?,reject_reason=? WHERE id=? AND status='new'",
                   (ctx.uid, reason, rid))
        self.clear_state(ctx.uid)
        updated = self.db.one("SELECT * FROM requests WHERE id=?", (rid,))
        display_ctx = Ctx(ctx.uid, ctx.chat, data.get("mid"), ctx.emp, ctx.admin)
        self.show(display_ctx, *self.request_card(updated))
        requester = self.emp(updated["employee_id"])
        if requester and requester["tg_id"]:
            self.notify(requester["tg_id"], f"❌ Запрос обмена #{rid} отклонён сотрудником "
                                             f"<b>{esc(ctx.emp['name'])}</b>.\nПричина: {esc(reason)}")

    def cb_decide(self, ctx, action, rid):
        r = self.db.one("SELECT * FROM requests WHERE id=?", (rid,))
        if not r:
            return "Запрос не найден"
        if action == "cancel":
            state, data = self.get_state(ctx.uid)
            if state == "overstaff_reject" and int(data.get("rid", -1)) == rid:
                self.clear_state(ctx.uid)
            return self.show(ctx, *self.request_card(r))
        if r["status"] != "new":
            self.show(ctx, *self.request_card(r))
            return "Запрос уже обработан"
        if action == "no" and r["kind"] == "overstaff":
            self.set_state(ctx.uid, "overstaff_reject", rid=rid, mid=ctx.mid)
            return self.show(ctx, f"Напишите причину отказа по запросу #{rid} (до 500 символов).",
                             ikb([[('↩️ Не отклонять', f"r:cancel:{rid}")]]))
        e = self.db.one("SELECT * FROM employees WHERE id=?", (r["employee_id"],))
        days = [dt.date.fromisoformat(x) for x in r["days"].split(",")]
        if action == "ok":
            if r["kind"] == "off":
                shift = Shift("off")
            else:
                shift = parse_shift(r["shift_text"] or self.presets()[0])
            try:
                self.apply_shift(e["id"], days, shift,
                                 force=ctx.admin and r["kind"] == "overstaff")
            except ValueError as ex:
                text, kb = self.request_card(r)
                return self.show(ctx, f"⚠️ Запрос нельзя одобрить: {esc(ex)}\n\n{text}", kb)
            status, verdict = "approved", "✅ одобрен"
        else:
            status, verdict = "rejected", "❌ отклонён"
        self.db.ex("UPDATE requests SET status=?, decided_by=? WHERE id=?", (status, ctx.uid, rid))
        r = self.db.one("SELECT * FROM requests WHERE id=?", (rid,))
        self.show(ctx, *self.request_card(r))
        if e["tg_id"]:
            self.notify(e["tg_id"], f"Ваш запрос #{rid} {verdict}.\n" +
                        ", ".join(fmt_date(d) for d in days[:8]))
        return "Готово"

    def finish_overstaff_rejection(self, ctx, data, reason):
        reason = " ".join(reason.split())
        if not reason or len(reason) > 500:
            return self.send(ctx.chat, "⚠️ Напишите причину отказа длиной до 500 символов. Повторите или /cancel.")
        rid = int(data["rid"])
        r = self.db.one("SELECT * FROM requests WHERE id=? AND kind='overstaff'", (rid,))
        if not r or r["status"] != "new":
            self.clear_state(ctx.uid)
            return self.send(ctx.chat, "Запрос не найден или уже обработан.")
        cur = self.db.ex("UPDATE requests SET status='rejected',decided_by=?,reject_reason=? "
                         "WHERE id=? AND status='new' AND kind='overstaff'",
                         (ctx.uid, reason, rid))
        if cur.rowcount != 1:
            self.clear_state(ctx.uid)
            return self.send(ctx.chat, "Запрос уже обработан другим руководителем.")
        self.clear_state(ctx.uid)
        updated = self.db.one("SELECT * FROM requests WHERE id=?", (rid,))
        display_ctx = Ctx(ctx.uid, ctx.chat, data.get("mid"), ctx.emp, ctx.admin)
        self.show(display_ctx, *self.request_card(updated))
        requester = self.emp(updated["employee_id"])
        if requester and requester["tg_id"]:
            self.notify(requester["tg_id"], f"❌ Запрос #{rid} на смену сверх дневного лимита отклонён.\n"
                                             f"Причина: {esc(reason)}")
        return "Запрос отклонён; причина отправлена сотруднику."

    # --- панель руководителя ---
    def cb_admin(self, ctx, p):
        what = p[1]
        if what == "menu":
            return self.admin_panel(ctx)
        if what == "pick":
            people = self.staff()
            if not people:
                return self.show(ctx, "Сначала добавьте сотрудников: <code>/addstaff Имя</code>",
                                 ikb([[("⬅️ Назад", "a:menu")]]))
            kb = [[(e["name"], f"a:emp:{e['id']}")] for e in people] + [[("⬅️ Назад", "a:menu")]]
            return self.show(ctx, "Кому назначаем смены?", ikb(kb))
        if what == "emp":
            e = self.emp(int(p[2]))
            if not e:
                return "Сотрудник не найден"
            t = self.today()
            self.set_state(ctx.uid, "cal", eid=e["id"], y=t.year, m=t.month, sel=[])
            return self.cal_render(ctx)
        if what == "req":
            rows = self.db.q("SELECT * FROM requests WHERE status='new' ORDER BY id")
            if not rows:
                return self.show(ctx, "Новых запросов нет 👍", ikb([[("⬅️ Назад", "a:menu")]]))
            self.show(ctx, f"📋 Запросов на рассмотрении: {len(rows)}", ikb([[("⬅️ Назад", "a:menu")]]))
            for r in rows:
                self.send(ctx.chat, *self.request_card(r))

    def staff_list(self, ctx):
        people = self.staff()
        text = ("👥 <b>Сотрудники</b>\n✅ — подключён к боту, ⏳ — ещё не открыл ссылку\n"
                "Добавить: <code>/addstaff Имя</code>") if people else \
            "Сотрудников пока нет.\nДобавьте первого: <code>/addstaff Имя</code>"
        kb = [[(("✅ " if e["tg_id"] else "⏳ ") + e["name"] + (" 👑" if e["is_admin"] else ""), f"s:{e['id']}")]
              for e in people] + [[("⬅️ Назад", "a:menu")]]
        self.show(ctx, text, ikb(kb))

    def staff_card(self, e):
        status = "✅ подключён" if e["tg_id"] else "⏳ ждёт подключения по ссылке"
        text = (f"👤 <b>{esc(e['name'])}</b>\nСтатус: {status}\nРоль: {'руководитель 👑' if e['is_admin'] else 'сотрудник'}\n"
                f"Напоминания: {'вкл' if e['remind'] else 'выкл'}")
        if e["token"]:
            text += "\n\n" + self.link_text(e["token"])
        t = self.today()
        kb = [[("📅 График", f"m:{month_key(t.year, t.month)}:{e['id']}"), ("✏️ Назначить", f"a:emp:{e['id']}")],
              [("✍️ Изменить имя", f"s:name:{e['id']}"),
               ("🔁 Перепривязать" if e["tg_id"] else "🔗 Новая ссылка", f"s:rel:{e['id']}"),
               ("👑 Снять права" if e["is_admin"] else "👑 Сделать админом", f"s:adm:{e['id']}")],
              [("🗑 Удалить", f"s:del:{e['id']}"), ("⬅️ К списку", "s:list")]]
        return text, ikb(kb)

    def cb_staff(self, ctx, p):
        what = p[1]
        if what == "list":
            return self.staff_list(ctx)
        eid = int(p[2]) if len(p) > 2 else int(what)
        e = self.emp(eid)
        if not e:
            return "Сотрудник не найден"
        if what.isdigit():
            return self.show(ctx, *self.staff_card(e))
        back = [("⬅️ Назад", f"s:{eid}")]
        if what == "name":
            return self.begin_name_edit(ctx, eid)
        if what == "rel":
            if e["tg_id"]:
                return self.show(ctx, f"Отвязать <b>{esc(e['name'])}</b> от текущего Telegram и выдать новую ссылку? "
                                      "Старый аккаунт потеряет доступ.",
                                 ikb([[("Да, перепривязать", f"s:relok:{eid}")], back]))
            what = "relok"
        if what == "relok":
            self.db.ex("UPDATE employees SET token=?, tg_id=NULL WHERE id=?", (secrets.token_urlsafe(9), eid))
            return self.show(ctx, *self.staff_card(self.emp(eid)))
        if what == "adm":
            if e["tg_id"] is None:
                return "Сначала сотрудник должен подключиться по ссылке"
            if e["tg_id"] in self.cfg.admin_ids:
                return "Это главный админ (из файла .env)"
            self.db.ex("UPDATE employees SET is_admin=1-is_admin WHERE id=?", (eid,))
            return self.show(ctx, *self.staff_card(self.emp(eid)))
        if what == "del":
            return self.show(ctx, f"Удалить сотрудника <b>{esc(e['name'])}</b>? Его прошлые смены сохранятся в отчётах, "
                                  "но он потеряет доступ к боту.", ikb([[("Да, удалить", f"s:delok:{eid}")], back]))
        if what == "delok":
            self.db.ex("UPDATE employees SET active=0, tg_id=NULL, token=NULL, is_admin=0 WHERE id=?", (eid,))
            self.db.ex("UPDATE requests SET status='rejected' WHERE employee_id=? AND status='new'", (eid,))
            return self.staff_list(ctx)

    # --- календарь ---
    def _cal_state(self, ctx):
        name, st = self.get_state(ctx.uid)
        return st if name in ("cal", "cal_custom") else None

    def cal_render(self, ctx):
        st = self._cal_state(ctx)
        e = self.emp(st["eid"])
        y, m = st["y"], st["m"]
        has = {r["day"] for r in self.db.q("SELECT day FROM shifts WHERE employee_id=? AND day LIKE ?",
                                           (e["id"], f"{month_key(y, m)}-%"))}
        sel = set(st["sel"])
        kb = [[("◀", "c:n:-1"), (f"{MONTHS[m - 1]} {y}", "z"), ("▶", "c:n:1")],
              [(w, "z") for w in WD]]
        for week in calendar.Calendar(0).monthdayscalendar(y, m):
            row = []
            for d in week:
                if not d:
                    row.append((" ", "z"))
                    continue
                iso = dt.date(y, m, d).isoformat()
                label = ("✅" if iso in sel else "") + str(d) + ("•" if iso in has else "")
                row.append((label, f"c:t:{iso}"))
            kb.append(row)
        kb.append([("Пн–Пт", "c:q:wk"), ("Сб–Вс", "c:q:we"), ("Все", "c:q:all"), ("Сброс", "c:q:clr")])
        kb.append([("❌ Отмена", "c:x"), (f"Далее ➡️ ({len(sel)})", "c:go")])
        text = (f"✏️ <b>{esc(e['name'])}</b> — выберите дни\n"
                f"Нажимайте на числа, можно листать месяцы. «•» — смена уже назначена.\nВыбрано дней: {len(sel)}")
        self.show(ctx, text, ikb(kb))

    def cb_calendar(self, ctx, p):
        st = self._cal_state(ctx)
        if not st:
            return "Сессия устарела — начните заново"
        what = p[1]
        if what == "x":
            self.clear_state(ctx.uid)
            return self.admin_panel(ctx)
        sel = set(st["sel"])
        y, m = st["y"], st["m"]
        if what == "t":
            sel ^= {p[2]}
        elif what == "n":
            st["y"], st["m"] = shift_month(y, m, int(p[2]))
        elif what == "q":
            days = [dt.date(y, m, d) for d in range(1, month_len(y, m) + 1)]
            pick = {"wk": [d for d in days if d.weekday() < 5], "we": [d for d in days if d.weekday() >= 5],
                    "all": days, "clr": []}[p[2]]
            if p[2] == "clr":
                sel = set()
            else:
                sel |= {d.isoformat() for d in pick}
        elif what == "go":
            if not sel:
                return "Выберите хотя бы один день"
            st["sel"] = sorted(sel)
            self.set_state(ctx.uid, "cal", **st)
            return self.cal_choose(ctx, st)
        st["sel"] = sorted(sel)
        self.set_state(ctx.uid, "cal", **st)
        self.cal_render(ctx)

    def cal_choose(self, ctx, st):
        e = self.emp(st["eid"])
        days = [dt.date.fromisoformat(x) for x in st["sel"]]
        kb = []
        for i, pr in enumerate(self.presets()):
            s = parse_shift(pr)
            kb.append([(fmt_shift(s.kind, s.start, s.end, s.hours), f"p:{i}")])
        kb += [[("Вых", "p:o"), ("Отпуск", "p:v"), ("Больничный", "p:s")],
               [("✍️ Своя смена", "p:c"), ("🗑 Убрать смену", "p:d")],
               [("⬅️ К календарю", "p:b"), ("❌ Отмена", "c:x")]]
        self.show(ctx, f"<b>{esc(e['name'])}</b>: выбрано дней — {len(days)} ({self.days_summary(days)})\n"
                       "Какую смену поставить?", ikb(kb))

    def cb_pick(self, ctx, what):
        st = self._cal_state(ctx)
        if not st:
            return "Сессия устарела — начните заново"
        if what == "b":
            self.set_state(ctx.uid, "cal", **st)
            return self.cal_render(ctx)
        if what == "c":
            self.set_state(ctx.uid, "cal_custom", **st)
            return self.show(ctx, "✍️ Напишите смену сообщением:\n<code>09:00-18:00</code> или количество часов "
                                  "<code>8</code>, а также <code>вых</code>, <code>отп</code>, <code>бол</code>.\n"
                                  "Отмена — /cancel")
        if what == "d":
            shift = None
        elif what in ("o", "v", "s"):
            shift = Shift({"o": "off", "v": "vac", "s": "sick"}[what])
        else:
            items = self.presets()
            if not what.isdigit() or int(what) >= len(items):
                return "Вариант не найден"
            shift = parse_shift(items[int(what)])
        self.finish_assign(ctx, st, shift)

    def finish_assign(self, ctx, st, shift):
        e = self.emp(st["eid"])
        if not e:
            self.clear_state(ctx.uid)
            return self.show(ctx, "Сотрудник не найден.")
        days = [dt.date.fromisoformat(x) for x in st["sel"]]
        try:
            self.apply_shift(e["id"], days, shift, force=ctx.admin)
        except ValueError as ex:
            return self.show(ctx, f"⚠️ {esc(ex)} График не изменён.",
                             ikb([[ ("⬅️ К выбору смены", "p:b")], [("❌ Отмена", "c:x")]]))
        self.clear_state(ctx.uid)
        what = "смены убраны" if shift is None else esc(fmt_shift(
            shift.kind, shift.start, shift.end, shift.hours if shift.kind == "work" else 0))
        t = days[0]
        kb = ikb([[("➕ Ещё", "a:pick"), ("📅 График", f"m:{month_key(t.year, t.month)}:{e['id']}")]])
        self.show(ctx, f"✅ <b>{esc(e['name'])}</b>: {len(days)} дн. ({self.days_summary(days)}) — {what}", kb)
        if e["tg_id"] != ctx.uid:
            self.notify_change(e, days, shift)


# ----------------------------------------------------------------------------
# Планировщик, бэкапы, главный цикл
# ----------------------------------------------------------------------------

class Bot(BaseMixin, ViewsMixin, CommandsMixin, CallbacksMixin):
    def __init__(self, cfg, db, tg, tz, clock=None):
        self.cfg, self.db, self.tg, self.tz, self.clock = cfg, db, tg, tz, clock
        self.username = "your_bot"
        self.stopping = False

    def make_backup(self):
        folder = self.cfg.data_dir / "backups"
        folder.mkdir(parents=True, exist_ok=True)
        path = folder / f"schedule-{self.today().isoformat()}.db"
        self.db.backup_to(path)
        for old in sorted(folder.glob("schedule-*.db"))[:-14]:
            old.unlink()
        return path

    def send_reminders(self, today):
        tomorrow = (today + dt.timedelta(days=1)).isoformat()
        rows = self.db.q(
            "SELECT e.id, e.tg_id, s.start, s.end, s.hours FROM employees e "
            "JOIN shifts s ON s.employee_id=e.id AND s.day=? AND s.kind='work' "
            "WHERE e.active=1 AND e.remind=1 AND e.tg_id IS NOT NULL "
            "AND NOT EXISTS (SELECT 1 FROM reminders r WHERE r.employee_id=e.id AND r.day=s.day)", (tomorrow,))
        d = today + dt.timedelta(days=1)
        for r in rows:
            self.db.ex("INSERT OR IGNORE INTO reminders VALUES(?,?)", (r["id"], tomorrow))
            self.notify(r["tg_id"], f"⏰ Завтра ({fmt_date(d)}) у вас смена: "
                                    f"<b>{esc(fmt_shift('work', r['start'], r['end'], r['hours']))}</b>")
        self.db.ex("DELETE FROM reminders WHERE day < ?", ((today - dt.timedelta(days=7)).isoformat(),))

    def tick(self):
        now = self.now()
        hh, mm = (int(x) for x in self.remind_time().split(":"))
        if (now.hour, now.minute) >= (hh, mm):
            self.send_reminders(now.date())
        if now.hour >= 3 and self.db.get("last_backup") != now.date().isoformat():
            path = self.make_backup()
            self.db.put("last_backup", now.date().isoformat())
            log.info("Бэкап сохранён: %s", path)
            for chat in self.admin_chats()[:1]:
                try:
                    self.tg.send_document(chat, path.name, path.read_bytes(), "Ежедневная копия базы графика")
                except (TGError, OSError) as e:
                    log.warning("Не удалось отправить бэкап в Telegram: %s", e)

    def handle_update(self, u):
        try:
            if "message" in u:
                self.handle_message(u["message"])
            elif "callback_query" in u:
                self.handle_callback(u["callback_query"])
        except (TGError, OSError) as e:
            log.error("Ошибка Telegram при обработке обновления: %s", e)
        except Exception:
            log.exception("Ошибка при обработке обновления")
            chat = (u.get("message") or {}).get("chat", {}).get("id")
            if chat:
                self.notify(chat, "⚠️ Что-то пошло не так. Попробуйте ещё раз или откройте /start.")

    def setup_commands(self):
        user = [("my", "Мой график"), ("today", "Кто работает сегодня"), ("week", "График на неделю"),
                ("request", "Запрос выходного/смены"), ("settings", "Настройки"), ("help", "Справка")]
        admin = user + [("admin", "Панель управления"), ("set", "Назначить смену"), ("staff", "Сотрудники"),
                        ("hours", "Часы за месяц"), ("export", "Excel за месяц")]
        fmt = lambda items: [{"command": c, "description": d} for c, d in items]
        try:
            self.tg.call("setMyCommands", commands=fmt(user))
            for a in self.cfg.admin_ids:
                self.tg.call("setMyCommands", commands=fmt(admin), scope={"type": "chat", "chat_id": a})
        except (TGError, OSError) as e:
            log.warning("Не удалось установить меню команд: %s", e)

    def run(self):
        delay = 5
        while True:
            try:
                self.username = self.tg.call("getMe")["username"]
                self.tg.call("deleteWebhook")
                break
            except TGError as e:
                if e.code == 401:
                    raise SystemExit("Неверный BOT_TOKEN — проверьте файл .env")
                log.error("Ошибка при запуске: %s", e)
            except OSError as e:
                log.warning("Нет связи с серверами Telegram (%s). Повтор через %s с. Если так постоянно — "
                            "Telegram блокируется в вашей сети: нужен VPN/прокси (PROXY в .env) "
                            "или сервер за пределами РФ, см. гайд.", e, delay)
            time.sleep(delay)
            delay = min(delay * 2, 60)
        self.setup_commands()
        log.info("Бот @%s запущен. Администраторы: %s", self.username, sorted(self.cfg.admin_ids) or "не заданы!")
        offset, delay = None, 1
        while not self.stopping:
            try:
                updates = self.tg.call("getUpdates", _timeout=POLL_TIMEOUT + 15, offset=offset,
                                       timeout=POLL_TIMEOUT, allowed_updates=["message", "callback_query"])
            except TGError as e:
                if e.code == 401:
                    raise SystemExit("Неверный BOT_TOKEN — проверьте файл .env")
                log.error("Ошибка getUpdates: %s", e)
                time.sleep(5)
                continue
            except OSError as e:
                log.warning("Нет связи с Telegram (%s), повтор через %s с", e, delay)
                time.sleep(delay)
                delay = min(delay * 2, 60)
                continue
            delay = 1
            for u in updates:
                offset = u["update_id"] + 1
                self.handle_update(u)
            try:
                self.tick()
            except Exception:
                log.exception("Ошибка планировщика")


def main():
    cfg = Config()
    cfg.data_dir.mkdir(parents=True, exist_ok=True)
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s", handlers=[
        logging.StreamHandler(),
        RotatingFileHandler(cfg.data_dir / "bot.log", maxBytes=1_000_000, backupCount=3, encoding="utf-8")])
    if not cfg.token:
        raise SystemExit("Не задан BOT_TOKEN. Скопируйте .env.example в .env и впишите токен от @BotFather.")
    if not cfg.admin_ids:
        log.warning("ADMIN_IDS пуст: управлять графиком будет некому. Узнайте свой ID командой /id в боте.")
    bot = Bot(cfg, DB(cfg.data_dir / "schedule.db"), TG(cfg.token, cfg.api_url, cfg.proxy), make_tz(cfg.tz_name))
    try:
        bot.run()
    except KeyboardInterrupt:
        log.info("Остановлено.")


if __name__ == "__main__":
    main()
