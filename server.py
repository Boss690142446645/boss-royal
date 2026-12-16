import hashlib
import hmac
import json
import math
import os
import random
import re
import secrets
import shutil
import threading
import time
import urllib.error
import urllib.request
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse

BASE_DIR = Path(__file__).resolve().parent


def _resolve_data_dir() -> Path:
    env_dir = os.environ.get("BR_DATA_DIR", "").strip()
    if env_dir:
        p = Path(env_dir)
        p.mkdir(parents=True, exist_ok=True)
        return p
    for mount in (Path("/var/data"), Path("/data"), Path("/persistent")):
        if mount.exists() and mount.is_dir() and os.access(mount, os.W_OK):
            p = mount / "bossroyal_persistent_data"
            p.mkdir(parents=True, exist_ok=True)
            return p
    p = BASE_DIR.parent / "bossroyal_persistent_data"
    try:
        p.mkdir(parents=True, exist_ok=True)
        return p
    except Exception:
        fallback = BASE_DIR / "bossroyal_persistent_data"
        fallback.mkdir(parents=True, exist_ok=True)
        return fallback


DATA_DIR = _resolve_data_dir()
STATE_FILE = DATA_DIR / "bossroyal_server_state.json"
LEGACY_STATE_FILE = BASE_DIR / "bossroyal_server_state.json"
HTML_CANDIDATES = [
    BASE_DIR / "BossRoyal-v8_9_4_6.html",
    BASE_DIR / "BossRoyal-v8_9_4_5.html",
    BASE_DIR / "BossRoyal-v8_9_4_4.html",
    BASE_DIR / "BossRoyal-v8_9_4_3.html",
    BASE_DIR / "BossRoyal-v8_9_4.html",
    BASE_DIR / "BossRoyal-v8_9_4_2.html",
    BASE_DIR / "BossRoyal-v8_9_3_2.html",
    BASE_DIR / "BossRoyal-v8_4_3_4_2_2.html",
    BASE_DIR / "BossRoyal-v8_9_3.html",
    BASE_DIR / "BossRoyal-v8_9_2.html",
    BASE_DIR / "BossRoyal-v8_4_3_4_2.html",
    BASE_DIR / "BossRoyal-v8_4_3_4.html",
    BASE_DIR / "BossRoyal-v8_4_3.html",
    BASE_DIR / "BossRoyal-v8_4.html",
]
def _resolve_html_file() -> Path:
    for p in HTML_CANDIDATES:
        if p.exists():
            return p
    dynamic_htmls = sorted(
        [p for p in BASE_DIR.glob("BossRoyal*.html") if p.is_file()],
        key=lambda p: p.stat().st_mtime,
        reverse=True,
    )
    if dynamic_htmls:
        return dynamic_htmls[0]
    return HTML_CANDIDATES[0]


HTML_FILE = _resolve_html_file()
FALLBACK_HTML_FILE = BASE_DIR / "BossRoyal-v8_4.html"
FAVICON_FILE = BASE_DIR / "favicon.png"

HOST = os.environ.get("BR_HOST", "0.0.0.0")
PORT = int(os.environ.get("PORT") or os.environ.get("BR_PORT") or "8080")

TG_BOT_TOKEN = os.environ.get("TG_BOT_TOKEN", "").strip().strip('"').strip("'")
TG_ADMIN_ID = str(os.environ.get("TG_ADMIN_ID", "")).strip().strip('"').strip("'")

if not TG_BOT_TOKEN or not TG_ADMIN_ID:
    raise RuntimeError(
        "Set TG_BOT_TOKEN and TG_ADMIN_ID in environment variables before starting server.py"
    )

MAX_BALANCE = 10_000_000
MIN_WITHDRAW_BSK = 300
WITHDRAW_FEE_RATE = 0.05
RED_NUMBERS = {1, 3, 5, 7, 9, 12, 14, 16, 18, 19, 21, 23, 25, 27, 30, 32, 34, 36}

RATE_LIMIT_WINDOW = 10.0
RATE_LIMIT_MAX = 60
_rate_buckets: dict[str, list[float]] = {}

LOGIN_FAIL_WINDOW = 300.0
LOGIN_FAIL_MAX = 8
LOGIN_LOCK_SECONDS = 120.0
_login_failures: dict[str, list[float]] = {}
_login_locks: dict[str, float] = {}

ORDER_COOLDOWN_SECONDS = 15.0
_last_order_ts: dict[str, float] = {}


def _check_login_lock(key: str) -> int:
    now = _now()
    until = _login_locks.get(key, 0.0)
    if until > now:
        return int(until - now) + 1
    if key in _login_locks:
        _login_locks.pop(key, None)
    return 0


def _record_login_failure(key: str) -> int:
    now = _now()
    arr = [t for t in _login_failures.get(key, []) if now - t <= LOGIN_FAIL_WINDOW]
    arr.append(now)
    _login_failures[key] = arr
    if len(arr) >= LOGIN_FAIL_MAX:
        _login_locks[key] = now + LOGIN_LOCK_SECONDS
        _login_failures[key] = []
        return int(LOGIN_LOCK_SECONDS)
    return 0


def _clear_login_failures(key: str) -> None:
    _login_failures.pop(key, None)
    _login_locks.pop(key, None)


_state_lock = threading.RLock()
_awaiting_notice_chats: set[str] = set()

_active_bj: dict[str, dict] = {}
_active_mines: dict[str, dict] = {}
_active_crash: dict[str, dict] = {}

CRASH_BETTING_SECONDS = 30.0
CRASH_DISPLAY_SECONDS = 3.5


def _generate_live_crash_point() -> float:
    r = random.random()
    if r < 0.03:
        return 1.00
    val = 0.99 / max(1e-6, (1.0 - r))
    return round(min(max(1.01, val), 50.00), 2)


def _calc_live_multiplier(elapsed_sec: float) -> float:
    return round(1.00 + (max(0.0, elapsed_sec) ** 1.45) * 0.28, 2)


def _ensure_crash_cycle(st: dict) -> tuple[dict, bool]:
    changed = False
    live = st.get("liveCrash")
    now = _now()

    if not isinstance(live, dict) or not live.get("phase"):
        live = {
            "roundId": int(st.get("crashRoundCounter") or 1),
            "phase": "betting",
            "phaseStartedAt": now,
            "multiplier": 1.00,
            "crashPoint": _generate_live_crash_point(),
            "bets": {},
            "history": list(st.get("crashHistory") or []),
        }
        st["liveCrash"] = live
        st["crashRoundCounter"] = live["roundId"]
        changed = True

    phase = live.get("phase")
    started = float(live.get("phaseStartedAt") or now)
    elapsed = max(0.0, now - started)

    if phase == "betting":
        live["multiplier"] = 1.00
        if elapsed >= CRASH_BETTING_SECONDS:
            live["phase"] = "flying"
            live["phaseStartedAt"] = now
            live["multiplier"] = 1.00
            changed = True

    elif phase == "flying":
        crash_pt = float(live.get("crashPoint") or 1.01)
        next_mult = _calc_live_multiplier(elapsed)

        for uid, b in list((live.get("bets") or {}).items()):
            if not isinstance(b, dict) or b.get("cashedOut"):
                continue
            auto_m = float(b.get("autoMult") or 0.0)
            if auto_m >= 1.05 and next_mult >= auto_m and auto_m < crash_pt:
                stake = int(b.get("bet") or 0)
                payout = int(math.floor(stake * auto_m))
                b["cashedOut"] = True
                b["cashoutMult"] = round(auto_m, 2)
                b["payout"] = payout

                pl = (st.get("players") or {}).get(uid)
                if isinstance(pl, dict):
                    pl["balance"] = min(MAX_BALANCE, int(pl.get("balance", 0)) + payout)
                    pl["wins"] = int(pl.get("wins", 0)) + 1
                    if pl.get("email") and pl["email"] in st.get("users", {}):
                        st["users"][pl["email"]]["balance"] = pl["balance"]
                        st["users"][pl["email"]]["wins"] = pl["wins"]
                    _push_live_event(
                        st,
                        pl.get("nick") or b.get("nick") or "Player",
                        "Crash",
                        f"автовывод +{payout} BSK на {auto_m:.2f}x в Royal Crash",
                        payout,
                    )
                changed = True

        if next_mult >= crash_pt:
            live["phase"] = "crashed"
            live["phaseStartedAt"] = now
            live["multiplier"] = crash_pt
            hist = list(live.get("history") or [])
            hist.insert(0, {
                "roundId": live.get("roundId"),
                "crashPoint": crash_pt,
                "ts": int(now),
            })
            live["history"] = hist[:20]
            st["crashHistory"] = live["history"]
            changed = True
        else:
            if next_mult != live.get("multiplier"):
                live["multiplier"] = next_mult
                changed = True

    elif phase == "crashed":
        live["multiplier"] = float(live.get("crashPoint") or live.get("multiplier") or 1.00)
        if elapsed >= CRASH_DISPLAY_SECONDS:
            next_round = int(live.get("roundId") or 1) + 1
            st["crashRoundCounter"] = next_round
            st["liveCrash"] = {
                "roundId": next_round,
                "phase": "betting",
                "phaseStartedAt": now,
                "multiplier": 1.00,
                "crashPoint": _generate_live_crash_point(),
                "bets": {},
                "history": list(live.get("history") or [])[:20],
            }
            live = st["liveCrash"]
            changed = True

    return live, changed


def _build_crash_snapshot(st: dict, player_id: str | None = None) -> dict:
    live, _ = _ensure_crash_cycle(st)
    now = _now()
    phase = live.get("phase")
    started = float(live.get("phaseStartedAt") or now)
    elapsed = max(0.0, now - started)

    remaining = max(0.0, round(CRASH_BETTING_SECONDS - elapsed, 2)) if phase == "betting" else 0.0
    mult = float(live.get("multiplier") or 1.00)
    if phase == "flying":
        mult = min(_calc_live_multiplier(elapsed), float(live.get("crashPoint") or 50.0))

    bets_dict = live.get("bets") or {}
    my_bet = bets_dict.get(player_id) if player_id else None
    public_bets = [
        {
            "nick": b.get("nick", "Player"),
            "bet": int(b.get("bet", 0)),
            "autoMult": float(b.get("autoMult") or 0.0),
            "cashedOut": bool(b.get("cashedOut")),
            "cashoutMult": b.get("cashoutMult"),
            "payout": int(b.get("payout") or 0),
        }
        for b in bets_dict.values()
        if isinstance(b, dict)
    ]

    return {
        "roundId": int(live.get("roundId") or 1),
        "phase": phase,
        "bettingSecondsTotal": CRASH_BETTING_SECONDS,
        "bettingRemaining": remaining,
        "multiplier": round(mult, 2),
        "crashPoint": float(live.get("crashPoint")) if phase == "crashed" else None,
        "myBet": my_bet,
        "bets": public_bets,
        "history": list(live.get("history") or [])[:20],
    }

CRASH_BETTING_SECONDS = 30.0
CRASH_DISPLAY_SECONDS = 3.5


def _generate_live_crash_point() -> float:
    r = random.random()
    if r < 0.03:
        return 1.00
    val = 0.99 / max(1e-6, (1.0 - r))
    return round(min(max(1.01, val), 50.00), 2)


def _calc_live_multiplier(elapsed_sec: float) -> float:
    return round(1.00 + (max(0.0, elapsed_sec) ** 1.45) * 0.28, 2)


def _ensure_crash_cycle(st: dict) -> tuple[dict, bool]:
    changed = False
    live = st.get("liveCrash")
    now = _now()

    if not isinstance(live, dict) or not live.get("phase"):
        live = {
            "roundId": int(st.get("crashRoundCounter") or 1),
            "phase": "betting",
            "phaseStartedAt": now,
            "multiplier": 1.00,
            "crashPoint": _generate_live_crash_point(),
            "bets": {},
            "history": list(st.get("crashHistory") or []),
        }
        st["liveCrash"] = live
        st["crashRoundCounter"] = live["roundId"]
        changed = True

    phase = live.get("phase")
    started = float(live.get("phaseStartedAt") or now)
    elapsed = max(0.0, now - started)

    if phase == "betting":
        live["multiplier"] = 1.00
        if elapsed >= CRASH_BETTING_SECONDS:
            live["phase"] = "flying"
            live["phaseStartedAt"] = now
            live["multiplier"] = 1.00
            changed = True

    elif phase == "flying":
        crash_pt = float(live.get("crashPoint") or 1.01)
        next_mult = _calc_live_multiplier(elapsed)

        for uid, b in list((live.get("bets") or {}).items()):
            if not isinstance(b, dict) or b.get("cashedOut"):
                continue
            auto_m = float(b.get("autoMult") or 0.0)
            if auto_m >= 1.05 and next_mult >= auto_m and auto_m < crash_pt:
                stake = int(b.get("bet") or 0)
                payout = int(math.floor(stake * auto_m))
                b["cashedOut"] = True
                b["cashoutMult"] = round(auto_m, 2)
                b["payout"] = payout

                pl = (st.get("players") or {}).get(uid)
                if isinstance(pl, dict):
                    pl["balance"] = min(MAX_BALANCE, int(pl.get("balance", 0)) + payout)
                    pl["wins"] = int(pl.get("wins", 0)) + 1
                    if pl.get("email") and pl["email"] in st.get("users", {}):
                        st["users"][pl["email"]]["balance"] = pl["balance"]
                        st["users"][pl["email"]]["wins"] = pl["wins"]
                    _push_live_event(
                        st,
                        pl.get("nick") or b.get("nick") or "Player",
                        "Crash",
                        f"автовывод +{payout} BSK на {auto_m:.2f}x в Royal Crash",
                        payout,
                    )
                changed = True

        if next_mult >= crash_pt:
            live["phase"] = "crashed"
            live["phaseStartedAt"] = now
            live["multiplier"] = crash_pt
            hist = list(live.get("history") or [])
            hist.insert(0, {
                "roundId": live.get("roundId"),
                "crashPoint": crash_pt,
                "ts": int(now),
            })
            live["history"] = hist[:20]
            st["crashHistory"] = live["history"]
            changed = True
        else:
            if next_mult != live.get("multiplier"):
                live["multiplier"] = next_mult
                changed = True

    elif phase == "crashed":
        live["multiplier"] = float(live.get("crashPoint") or live.get("multiplier") or 1.00)
        if elapsed >= CRASH_DISPLAY_SECONDS:
            next_round = int(live.get("roundId") or 1) + 1
            st["crashRoundCounter"] = next_round
            st["liveCrash"] = {
                "roundId": next_round,
                "phase": "betting",
                "phaseStartedAt": now,
                "multiplier": 1.00,
                "crashPoint": _generate_live_crash_point(),
                "bets": {},
                "history": list(live.get("history") or [])[:20],
            }
            live = st["liveCrash"]
            changed = True

    return live, changed


def _build_crash_snapshot(st: dict, player_id: str | None = None) -> dict:
    live, _ = _ensure_crash_cycle(st)
    now = _now()
    phase = live.get("phase")
    started = float(live.get("phaseStartedAt") or now)
    elapsed = max(0.0, now - started)

    remaining = max(0.0, round(CRASH_BETTING_SECONDS - elapsed, 2)) if phase == "betting" else 0.0
    mult = float(live.get("multiplier") or 1.00)
    if phase == "flying":
        mult = min(_calc_live_multiplier(elapsed), float(live.get("crashPoint") or 50.0))

    bets_dict = live.get("bets") or {}
    my_bet = bets_dict.get(player_id) if player_id else None
    public_bets = [
        {
            "nick": b.get("nick", "Player"),
            "bet": int(b.get("bet", 0)),
            "autoMult": float(b.get("autoMult") or 0.0),
            "cashedOut": bool(b.get("cashedOut")),
            "cashoutMult": b.get("cashoutMult"),
            "payout": int(b.get("payout") or 0),
        }
        for b in bets_dict.values()
        if isinstance(b, dict)
    ]

    return {
        "roundId": int(live.get("roundId") or 1),
        "phase": phase,
        "bettingSecondsTotal": CRASH_BETTING_SECONDS,
        "bettingRemaining": remaining,
        "multiplier": round(mult, 2),
        "crashPoint": float(live.get("crashPoint")) if phase == "crashed" else None,
        "myBet": my_bet,
        "bets": public_bets,
        "history": list(live.get("history") or [])[:20],
    }


def _now() -> float:
    return time.time()


def _hash_password(password: str, salt: str) -> str:
    dk = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), salt.encode("utf-8"), 150_000)
    return dk.hex()


def _default_player(player_id: str, nick: str | None = None, email: str | None = None) -> dict:
    raw_base = nick if (nick and str(nick).strip()) else (player_id or "Player")
    clean_nick = _sanitize_public_nick(raw_base)
    return {
        "playerId": player_id,
        "nick": clean_nick,
        "email": (email or "").lower(),
        "balance": 0,
        "welcomeClaimed": False,
        "totalDepositedBsk": 0,
        "totalBankBsk": 0,
        "peakBankBsk": 0,
        "rounds": 0,
        "wins": 0,
        "lastActive": int(_now()),
        "createdAt": int(_now()),
    }


def _default_state() -> dict:
    return {
        "secretKey": secrets.token_hex(32),
        "users": {},
        "tokens": {},
        "players": {},
        "orders": {},
        "tgOffset": 0,
        "siteMode": "open",
        "siteNotice": "Проводятся плановые технические работы. Скоро откроем BOSS ROYAL!",
    }


def _backup_state_file() -> None:
    if not STATE_FILE.exists():
        return
    try:
        bak_dir = DATA_DIR / "backups"
        bak_dir.mkdir(parents=True, exist_ok=True)
        ts_name = f"state_{int(_now())}.json"
        shutil.copy2(STATE_FILE, bak_dir / ts_name)
        all_baks = sorted(bak_dir.glob("state_*.json"))
        for old_bak in all_baks[:-25]:
            old_bak.unlink(missing_ok=True)
    except Exception:
        pass


def load_state() -> dict:
    with _state_lock:
        return _load_state_unlocked()


def _load_state_unlocked() -> dict:
    legacy_candidates = [
        LEGACY_STATE_FILE,
        BASE_DIR / "bossroyal_persistent_data" / "bossroyal_server_state.json",
        BASE_DIR.parent / "bossroyal_persistent_data" / "bossroyal_server_state.json",
        Path("/var/data/bossroyal/bossroyal_server_state.json"),
        Path("/var/data/bossroyal_persistent_data/bossroyal_server_state.json"),
    ]
    if not STATE_FILE.exists():
        for leg in legacy_candidates:
            if leg != STATE_FILE and leg.exists():
                try:
                    legacy_raw = json.loads(leg.read_text(encoding="utf-8"))
                    if isinstance(legacy_raw, dict) and (
                        legacy_raw.get("users") or legacy_raw.get("players") or legacy_raw.get("orders")
                    ):
                        STATE_FILE.write_text(leg.read_text(encoding="utf-8"), encoding="utf-8")
                        break
                except Exception:
                    pass
    if not STATE_FILE.exists():
        st = _default_state()
        save_state(st)
        return st

    try:
        if STATE_FILE.exists():
            cur_obj = json.loads(STATE_FILE.read_text(encoding="utf-8"))
            if isinstance(cur_obj, dict) and not (cur_obj.get("users") or cur_obj.get("players") or cur_obj.get("orders")):
                for leg in legacy_candidates:
                    if leg != STATE_FILE and leg.exists():
                        try:
                            l_obj = json.loads(leg.read_text(encoding="utf-8"))
                            if isinstance(l_obj, dict) and (l_obj.get("users") or l_obj.get("players") or l_obj.get("orders")):
                                STATE_FILE.write_text(leg.read_text(encoding="utf-8"), encoding="utf-8")
                                break
                        except Exception:
                            continue
                bdir = DATA_DIR / "backups"
                if bdir.exists():
                    snaps = sorted(bdir.glob("state_*.json"), key=lambda p: p.stat().st_mtime, reverse=True)
                    for sp in snaps:
                        try:
                            s_obj = json.loads(sp.read_text(encoding="utf-8"))
                            if isinstance(s_obj, dict) and (s_obj.get("users") or s_obj.get("players") or s_obj.get("orders")):
                                STATE_FILE.write_text(sp.read_text(encoding="utf-8"), encoding="utf-8")
                                break
                        except Exception:
                            continue
    except Exception:
        pass

    for candidate in (STATE_FILE, STATE_FILE.with_name(f"{STATE_FILE.name}.bak")):
        if not candidate.exists():
            continue
        try:
            raw = json.loads(candidate.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                base = _default_state()
                base.update(raw)
                if not base.get("secretKey"):
                    base["secretKey"] = secrets.token_hex(32)
                if base.get("siteMode") not in ("open", "maintenance", "updating"):
                    base["siteMode"] = "open"
                if isinstance(base.get("orders"), list):
                    base["orders"] = {
                        o["id"]: o
                        for o in base["orders"]
                        if isinstance(o, dict) and o.get("id")
                    }
                elif not isinstance(base.get("orders"), dict):
                    base["orders"] = {}
                if _apply_one_time_level_reset(base):
                    try:
                        save_state(base)
                    except Exception:
                        pass
                return base
        except Exception:
            continue

    return _default_state()


def _write_json_atomic(target: Path, payload: dict | list) -> None:
    target.parent.mkdir(parents=True, exist_ok=True)
    serialized = json.dumps(payload, ensure_ascii=False, indent=2)
    tmp = target.with_name(f"{target.name}.{os.getpid()}.tmp")
    tmp.write_text(serialized, encoding="utf-8")
    os.replace(tmp, target)


def _sync_split_files(st: dict) -> None:
    try:
        accounts_payload = {
            "users": st.get("users", {}),
            "updatedAt": int(_now()),
        }
        levels_tops_payload = {
            "players": st.get("players", {}),
            "levelFormula": "dep_and_bank_tiers",
            "updatedAt": int(_now()),
        }
        orders_sessions_payload = {
            "orders": st.get("orders", {}),
            "tokens": st.get("tokens", {}),
            "tgOffset": st.get("tgOffset", 0),
            "siteMode": st.get("siteMode", "open"),
            "siteNotice": st.get("siteNotice", ""),
            "updatedAt": int(_now()),
        }
        _write_json_atomic(DATA_DIR / "accounts_data.json", accounts_payload)
        _write_json_atomic(DATA_DIR / "levels_tops_data.json", levels_tops_payload)
        _write_json_atomic(DATA_DIR / "orders_sessions_data.json", orders_sessions_payload)
    except Exception:
        pass


def save_state(st: dict) -> None:
    with _state_lock:
        now_ts = _now()
        if isinstance(st.get("tokens"), dict):
            st["tokens"] = {
                k: v for k, v in st["tokens"].items()
                if isinstance(v, dict) and float(v.get("exp", 0)) > now_ts
            }
        _write_json_atomic(STATE_FILE, st)
        try:
            serialized = json.dumps(st, ensure_ascii=False, indent=2)
            if LEGACY_STATE_FILE != STATE_FILE and LEGACY_STATE_FILE.exists():
                LEGACY_STATE_FILE.write_text(serialized, encoding="utf-8")
        except Exception:
            pass

    def _bg_aux_sync() -> None:
        try:
            with _state_lock:
                _sync_split_files(st)
                _backup_state_file()
        except Exception:
            pass

    threading.Thread(target=_bg_aux_sync, daemon=True).start()


def allow_request(ip: str) -> bool:
    t = _now()
    arr = [x for x in _rate_buckets.get(ip, []) if t - x <= RATE_LIMIT_WINDOW]
    if len(arr) >= RATE_LIMIT_MAX:
        _rate_buckets[ip] = arr
        return False
    arr.append(t)
    _rate_buckets[ip] = arr
    return True


def tg_api_call(method: str, payload: dict) -> dict | None:
    url = f"https://api.telegram.org/bot{TG_BOT_TOKEN}/{method}"
    data = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=data,
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=3) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except (urllib.error.URLError, TimeoutError, json.JSONDecodeError, OSError):
        return None


DEFAULT_NOTICE_MAINTENANCE = "Проводятся внеплановые технические работы. Скоро восстановим доступ к BOSS ROYAL!"
DEFAULT_NOTICE_UPDATING = "На сайте устанавливается новое обновление BOSS ROYAL. Скоро вернёмся в строй!"


def admin_keyboard() -> dict:
    return {
        "keyboard": [
            [
                {"text": "🟢 Включить сайт"},
                {"text": "🔴 Выключить сайт"},
            ],
            [
                {"text": "🛠 Режим обновления"},
                {"text": "✏️ Текст на сайте"},
            ],
            [
                {"text": "🎛 Панель управления"},
                {"text": "📊 Статистика"},
            ],
            [
                {"text": "⏳ Заявки"},
                {"text": "🏆 Топ игроков"},
            ],
            [
                {"text": "📈 Сводка и банк"},
                {"text": "👥 Игроки"},
            ],
        ],
        "resize_keyboard": True,
        "is_persistent": True,
    }


def _site_mode_badge(mode: str) -> str:
    return {
        "open": "🟢 ВКЛЮЧЁН (работает в штатном режиме)",
        "maintenance": "🔴 ВЫКЛЮЧЕН (Технические неполадки)",
        "updating": "🛠 ОБНОВЛЕНИЕ (Идёт загрузка обновления)",
    }.get(mode, mode)


def _format_control_panel(st: dict) -> tuple[str, dict]:
    mode = st.get("siteMode", "open")
    notice = st.get("siteNotice", "")
    users_cnt = len(st.get("users", {}))
    players_cnt = len(st.get("players", {}))
    pending_cnt = sum(1 for o in st.get("orders", {}).values() if o.get("status") == "pending")
    now_ts = int(_now())
    online_cnt = sum(
        1 for p in st.get("players", {}).values()
        if isinstance(p, dict) and (now_ts - int(p.get("lastActive", 0))) <= 25
    )

    text = (
        f"👑 <b>ПАНЕЛЬ УПРАВЛЕНИЯ BOSS ROYAL</b>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🌐 <b>Статус сайта:</b> {_site_mode_badge(mode)}\n"
        f"💬 <b>Сообщение на заглушке:</b>\n<i>«{notice}»</i>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🟢 <b>Онлайн сейчас:</b> {online_cnt} • 👥 <b>Аккаунтов:</b> {users_cnt} • 🎮 <b>Профилей:</b> {players_cnt}\n"
        f"⏳ <b>Ожидающих заявок:</b> {pending_cnt}\n\n"
        f"Выберите действие кнопками ниже:"
    )

    inline = {
        "inline_keyboard": [
            [
                {
                    "text": ("✅ 🟢 Включить сайт" if mode == "open" else "🟢 Включить сайт"),
                    "callback_data": "site:open",
                },
            ],
            [
                {
                    "text": ("✅ 🔴 Выключить (Тех. неполадки)" if mode == "maintenance" else "🔴 Выключить (Тех. неполадки)"),
                    "callback_data": "site:maintenance",
                },
            ],
            [
                {
                    "text": ("✅ 🛠 Режим обновления" if mode == "updating" else "🛠 Режим обновления"),
                    "callback_data": "site:updating",
                },
            ],
            [
                {"text": "✏️ Изменить текст заглушки", "callback_data": "site:edit_notice"},
                {"text": "🔄 Обновить", "callback_data": "panel:refresh"},
            ],
            [
                {"text": f"⏳ Заявки ({pending_cnt})", "callback_data": "panel:orders"},
                {"text": "📊 Статистика", "callback_data": "panel:stats"},
                {"text": "🏆 Топ", "callback_data": "panel:top"},
            ],
            [
                {"text": "📈 Сводка и банк", "callback_data": "panel:summary"},
                {"text": "👥 Игроки", "callback_data": "panel:players"},
            ],
        ]
    }
    return text, inline


def send_admin_panel(chat_id: str | int, text: str, inline_markup: dict | None = None) -> None:
    payload: dict = {
        "chat_id": str(chat_id),
        "text": text,
        "parse_mode": "HTML",
        "reply_markup": inline_markup if inline_markup is not None else admin_keyboard(),
    }
    tg_api_call("sendMessage", payload)


def send_control_dashboard(chat_id: str | int, st: dict, ensure_reply_kb: bool = False) -> None:
    if ensure_reply_kb:
        tg_api_call(
            "sendMessage",
            {
                "chat_id": str(chat_id),
                "text": "⌨️ Меню быстрого доступа активировано.",
                "reply_markup": admin_keyboard(),
            },
        )
    text, inline = _format_control_panel(st)
    send_admin_panel(chat_id, text, inline_markup=inline)


def send_admin_order_message(order: dict) -> None:
    import html as _html_mod
    req_id = _html_mod.escape(str(order.get("reqId") or ""))
    raw_req_id = str(order.get("reqId") or "")
    if order.get("type") == "deposit":
        text = (
            f"💰 <b>НОВАЯ ЗАЯВКА НА ПОПОЛНЕНИЕ #{req_id}</b>\n\n"
            f"👤 <b>Игрок:</b> <code>{_html_mod.escape(str(order.get('playerId') or ''))}</code>\n"
            f"💬 <b>Контакт / TG:</b> {_html_mod.escape(str(order.get('senderNote') or ''))}\n"
            f"💵 <b>Оплата:</b> {_html_mod.escape(str(order.get('payDesc') or ''))}\n"
            f"📍 <b>Реквизит:</b> <code>{_html_mod.escape(str(order.get('targetAddr') or ''))}</code>\n"
            f"🪙 <b>Начислить:</b> <b>{_html_mod.escape(str(order.get('coins') or 0))} BSK</b>"
        )
        plain_text = (
            f"💰 НОВАЯ ЗАЯВКА НА ПОПОЛНЕНИЕ #{raw_req_id}\n\n"
            f"👤 Игрок: {order.get('playerId')}\n"
            f"💬 Контакт / TG: {order.get('senderNote')}\n"
            f"💵 Оплата: {order.get('payDesc')}\n"
            f"📍 Реквизит: {order.get('targetAddr')}\n"
            f"🪙 Начислить: {order.get('coins')} BSK"
        )
        approve_cb = f"dep_ok:{raw_req_id}"
        reject_cb = f"dep_no:{raw_req_id}"
    else:
        text = (
            f"📤 <b>ЗАЯВКА НА ВЫВОД СРЕДСТВ #{req_id}</b>\n\n"
            f"👤 <b>Игрок:</b> <code>{_html_mod.escape(str(order.get('playerId') or ''))}</code>\n"
            f"🪙 <b>Списано:</b> <b>{_html_mod.escape(str(order.get('coins') or 0))} BSK</b>\n"
            f"💸 <b>К выплате (после 5%):</b> <b>{_html_mod.escape(str(order.get('payoutStr') or ''))}</b>\n"
            f"👛 <b>Кошелёк / Сеть:</b> {_html_mod.escape(str(order.get('network') or ''))}\n"
            f"📍 <b>Адрес:</b> <code>{_html_mod.escape(str(order.get('address') or ''))}</code>"
        )
        plain_text = (
            f"📤 ЗАЯВКА НА ВЫВОД СРЕДСТВ #{raw_req_id}\n\n"
            f"👤 Игрок: {order.get('playerId')}\n"
            f"🪙 Списано: {order.get('coins')} BSK\n"
            f"💸 К выплате (после 5%): {order.get('payoutStr')}\n"
            f"👛 Кошелёк / Сеть: {order.get('network')}\n"
            f"📍 Адрес: {order.get('address')}"
        )
        approve_cb = f"wd_ok:{raw_req_id}"
        reject_cb = f"wd_no:{raw_req_id}"

    markup = {
        "inline_keyboard": [
            [
                {"text": "✅ Подтвердить", "callback_data": approve_cb},
                {"text": "❌ Отклонить", "callback_data": reject_cb},
            ]
        ]
    }

    def _dispatch_order_tg() -> None:
        try:
            if not TG_BOT_TOKEN or not TG_ADMIN_ID:
                print("[TG_ORDER] Missing TG_BOT_TOKEN or TG_ADMIN_ID", flush=True)
                return
            res = tg_api_call(
                "sendMessage",
                {
                    "chat_id": TG_ADMIN_ID,
                    "text": text,
                    "parse_mode": "HTML",
                    "reply_markup": markup,
                },
            )
            if not res or not res.get("ok"):
                tg_api_call(
                    "sendMessage",
                    {
                        "chat_id": TG_ADMIN_ID,
                        "text": plain_text,
                        "reply_markup": markup,
                    },
                )
        except Exception as exc:
            print(f"[TG_ORDER] Failed to send order notification: {exc}", flush=True)

    _dispatch_order_tg()


def _format_stats_summary(st: dict) -> str:
    users_cnt = len(st.get("users", {}))
    players = st.get("players", {})
    total_bal = sum(max(0, int(p.get("balance", 0))) for p in players.values())
    pending_orders = [o for o in st.get("orders", {}).values() if o.get("status") == "pending"]
    mode = st.get("siteMode", "open")
    return (
        f"📊 <b>СТАТИСТИКА BOSS ROYAL</b>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🌐 <b>Режим сайта:</b> {_site_mode_badge(mode)}\n"
        f"👥 <b>Зарегистрировано аккаунтов:</b> {users_cnt}\n"
        f"🎮 <b>Профилей в базе:</b> {len(players)}\n"
        f"🪙 <b>Суммарный баланс BSK:</b> {total_bal}\n"
        f"⏳ <b>Ожидающих заявок:</b> {len(pending_orders)}"
    )


def _format_pending_orders(st: dict) -> tuple[str, dict | None]:
    pending = [o for o in st.get("orders", {}).values() if o.get("status") == "pending"]
    if not pending:
        return "⏳ <b>Ожидающих заявок нет.</b>", {
            "inline_keyboard": [[{"text": "🔙 В панель управления", "callback_data": "panel:refresh"}]]
        }
    lines = ["⏳ <b>ОЖИДАЮЩИЕ ЗАЯВКИ:</b>\n"]
    buttons = []
    for o in pending[-10:]:
        req_id = o.get("reqId")
        is_dep = o.get("type") == "deposit"
        kind = "💰 Пополнение" if is_dep else "📤 Вывод"
        lines.append(f"• <b>#{req_id}</b> — {kind}: <b>{o.get('coins')} BSK</b> ({o.get('playerId')})")
        ok_cb = f"dep_ok:{req_id}" if is_dep else f"wd_ok:{req_id}"
        no_cb = f"dep_no:{req_id}" if is_dep else f"wd_no:{req_id}"
        buttons.append([
            {"text": f"✅ #{req_id}", "callback_data": ok_cb},
            {"text": f"❌ #{req_id}", "callback_data": no_cb},
        ])
    buttons.append([{"text": "🔙 В панель управления", "callback_data": "panel:refresh"}])
    return "\n".join(lines), {"inline_keyboard": buttons}


def _format_bank_summary(st: dict) -> str:
    players = [p for p in st.get("players", {}).values() if isinstance(p, dict)]
    total_bal = sum(max(0, int(p.get("balance", 0))) for p in players)
    total_dep = sum(max(0, int(p.get("totalDepositedBsk", 0))) for p in players)
    total_bank = sum(max(0, int(p.get("totalBankBsk", 0)), int(p.get("totalDepositedBsk", 0)) + int(p.get("balance", 0))) for p in players)
    done_deps = sum(max(0, int(o.get("coins", 0))) for o in st.get("orders", {}).values() if o.get("type") == "deposit" and o.get("status") == "done")
    done_wds = sum(max(0, int(o.get("coins", 0))) for o in st.get("orders", {}).values() if o.get("type") != "deposit" and o.get("status") == "done")
    return (
        f"📈 <b>ФИНАНСОВАЯ СВОДКА BOSS ROYAL</b>\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"🪙 <b>Текущие балансы:</b> {total_bal:,} BSK\n"
        f"💳 <b>Всего пополнений (профили):</b> {total_dep:,} BSK\n"
        f"🏦 <b>Суммарный банк игроков:</b> {total_bank:,} BSK\n"
        f"✅ <b>Подтверждено заявок на ввод:</b> {done_deps:,} BSK\n"
        f"📤 <b>Подтверждено заявок на вывод:</b> {done_wds:,} BSK"
    ).replace(",", " ")


def _format_players_directory(st: dict) -> str:
    players = [p for p in st.get("players", {}).values() if isinstance(p, dict)]
    players.sort(key=lambda p: (int(p.get("balance", 0)), int(p.get("totalDepositedBsk", 0))), reverse=True)
    if not players:
        return "👥 <b>Активных профилей игроков пока нет.</b>"
    lines = ["👥 <b>ПОСЛЕДНИЕ / ТОП ПРОФИЛИ ИГРОКОВ:</b>\n"]
    for idx, p in enumerate(players[:8], 1):
        nick = _sanitize_public_nick(p.get("nick"))
        bal = int(p.get("balance", 0))
        dep = int(p.get("totalDepositedBsk", 0))
        lvl = _calc_account_level(max(dep, int(p.get("totalBankBsk", 0)), dep + bal))
        lines.append(f"{idx}. <b>{nick}</b> • LVL {lvl} • Баланс: <b>{bal}</b> BSK • Поп: {dep} BSK")
    return "\n".join(lines)


def _format_top_players(st: dict) -> str:
    lb = build_real_leaderboard(st, limit=10)
    if not lb:
        return "🏆 <b>Реальных игроков с активностью пока нет.</b>"
    lines = ["🏆 <b>РЕАЛЬНЫЙ ТОП ИГРОКОВ BOSS ROYAL:</b>\n"]
    for idx, item in enumerate(lb, 1):
        lines.append(f"{idx}. <b>{_sanitize_public_nick(item.get('nick'))}</b> • LVL {item['level']} • {item['balance']} BSK")
    return "\n".join(lines)


def _apply_site_mode(st: dict, new_mode: str) -> str:
    st["siteMode"] = new_mode
    if new_mode == "maintenance":
        if not st.get("siteNotice") or st.get("siteNotice") == DEFAULT_NOTICE_UPDATING:
            st["siteNotice"] = DEFAULT_NOTICE_MAINTENANCE
        return "🔴 <b>Сайт ВЫКЛЮЧЕН!</b>\nПосетители видят экран «Технические неполадки»."
    if new_mode == "updating":
        if not st.get("siteNotice") or st.get("siteNotice") == DEFAULT_NOTICE_MAINTENANCE:
            st["siteNotice"] = DEFAULT_NOTICE_UPDATING
        return "🛠 <b>Включён РЕЖИМ ОБНОВЛЕНИЯ!</b>\nПосетители видят уведомление о выходе обновления."
    return "🟢 <b>Сайт ВКЛЮЧЁН!</b>\nДоступ для всех игроков полностью открыт."


def process_telegram_updates(st: dict, prefetched_res: dict | None = None) -> bool:
    res = prefetched_res if prefetched_res is not None else tg_api_call(
        "getUpdates",
        {
            "offset": st.get("tgOffset", 0),
            "timeout": 0,
            "allowed_updates": ["callback_query", "message"],
        },
    )
    if not res or not res.get("ok"):
        return False

    changed = False
    for upd in res.get("result", []):
        upd_id = upd.get("update_id", 0)
        if upd_id >= st.get("tgOffset", 0):
            st["tgOffset"] = upd_id + 1
            changed = True

        msg = upd.get("message")
        if msg:
            from_user = msg.get("from") or {}
            sender_id = str(from_user.get("id", ""))
            chat_id = str((msg.get("chat") or {}).get("id") or "")
            txt = str(msg.get("text") or "").strip()

            if sender_id != TG_ADMIN_ID:
                continue

            if chat_id:
                if chat_id in _awaiting_notice_chats and not txt.startswith("/"):
                    _awaiting_notice_chats.discard(chat_id)
                    if txt.lower() not in ("отмена", "cancel"):
                        st["siteNotice"] = txt[:240]
                        changed = True
                        send_admin_panel(chat_id, f"✅ <b>Текст заглушки обновлён:</b>\n<i>«{st['siteNotice']}»</i>")
                    send_control_dashboard(chat_id, st, ensure_reply_kb=False)
                    continue

                if txt in ("/start", "/panel", "/menu", "🎛 Панель управления"):
                    send_control_dashboard(chat_id, st, ensure_reply_kb=True)
                elif txt in ("🟢 Включить сайт", "/site_on"):
                    msg_res = _apply_site_mode(st, "open")
                    changed = True
                    send_admin_panel(chat_id, msg_res)
                    send_control_dashboard(chat_id, st, ensure_reply_kb=False)
                elif txt in ("🔴 Выключить сайт", "/site_off"):
                    msg_res = _apply_site_mode(st, "maintenance")
                    changed = True
                    send_admin_panel(chat_id, msg_res)
                    send_control_dashboard(chat_id, st, ensure_reply_kb=False)
                elif txt in ("🛠 Режим обновления", "/site_update"):
                    msg_res = _apply_site_mode(st, "updating")
                    changed = True
                    send_admin_panel(chat_id, msg_res)
                    send_control_dashboard(chat_id, st, ensure_reply_kb=False)
                elif txt in ("✏️ Текст на сайте", "/site_notice"):
                    _awaiting_notice_chats.add(chat_id)
                    send_admin_panel(
                        chat_id,
                        "✏️ <b>Отправьте следующим сообщением новый текст для экрана заглушки на сайте</b>\n<i>(или напишите «отмена» для отмены)</i>."
                    )
                elif txt in ("📊 Статистика", "/stats"):
                    send_admin_panel(chat_id, _format_stats_summary(st))
                elif txt in ("⏳ Заявки", "/orders"):
                    o_txt, o_kb = _format_pending_orders(st)
                    send_admin_panel(chat_id, o_txt, inline_markup=o_kb)
                elif txt in ("🏆 Топ игроков", "/top"):
                    send_admin_panel(chat_id, _format_top_players(st))
                elif txt in ("📈 Сводка и банк", "/summary"):
                    send_admin_panel(chat_id, _format_bank_summary(st))
                elif txt in ("👥 Игроки", "/players"):
                    send_admin_panel(chat_id, _format_players_directory(st))
                elif txt.startswith("/site_notice "):
                    new_n = txt[len("/site_notice "):].strip()
                    if new_n:
                        st["siteNotice"] = new_n[:240]
                        changed = True
                        send_admin_panel(chat_id, f"✅ Текст уведомления обновлён: <i>{st['siteNotice']}</i>")
            continue

        cq = upd.get("callback_query")
        if not cq:
            continue

        cq_id = cq.get("id")
        from_user = cq.get("from") or {}
        sender_id = str(from_user.get("id", ""))
        cq_msg = cq.get("message") or {}
        cq_chat_id = str((cq_msg.get("chat") or {}).get("id") or TG_ADMIN_ID)
        cq_msg_id = cq_msg.get("message_id")
        data_str = str(cq.get("data") or "")

        if sender_id != TG_ADMIN_ID:
            if cq_id:
                tg_api_call("answerCallbackQuery", {"callback_query_id": cq_id, "text": "Нет прав доступа", "show_alert": True})
            continue

        if data_str.startswith("site:"):
            action = data_str.split(":", 1)[1]
            if action in ("open", "maintenance", "updating"):
                _apply_site_mode(st, action)
                changed = True
                if cq_id:
                    tg_api_call("answerCallbackQuery", {"callback_query_id": cq_id, "text": "Статус сайта обновлён"})
                p_txt, p_kb = _format_control_panel(st)
                if cq_msg_id:
                    tg_api_call(
                        "editMessageText",
                        {
                            "chat_id": cq_chat_id,
                            "message_id": cq_msg_id,
                            "text": p_txt,
                            "parse_mode": "HTML",
                            "reply_markup": p_kb,
                        },
                    )
            elif action == "edit_notice":
                _awaiting_notice_chats.add(cq_chat_id)
                if cq_id:
                    tg_api_call("answerCallbackQuery", {"callback_query_id": cq_id, "text": "Отправьте текст следующим сообщением"})
                send_admin_panel(
                    cq_chat_id,
                    "✏️ <b>Отправьте следующим сообщением новый текст для экрана заглушки на сайте</b>\n<i>(или напишите «отмена» для отмены)</i>."
                )
            continue

        if data_str.startswith("panel:"):
            sub = data_str.split(":", 1)[1]
            if cq_id:
                tg_api_call("answerCallbackQuery", {"callback_query_id": cq_id, "text": "Обновлено"})
            if sub == "refresh":
                p_txt, p_kb = _format_control_panel(st)
                if cq_msg_id:
                    tg_api_call(
                        "editMessageText",
                        {
                            "chat_id": cq_chat_id,
                            "message_id": cq_msg_id,
                            "text": p_txt,
                            "parse_mode": "HTML",
                            "reply_markup": p_kb,
                        },
                    )
            elif sub == "orders":
                o_txt, o_kb = _format_pending_orders(st)
                send_admin_panel(cq_chat_id, o_txt, inline_markup=o_kb)
            elif sub == "stats":
                send_admin_panel(cq_chat_id, _format_stats_summary(st))
            elif sub == "top":
                send_admin_panel(cq_chat_id, _format_top_players(st))
            elif sub == "summary":
                send_admin_panel(cq_chat_id, _format_bank_summary(st))
            elif sub == "players":
                send_admin_panel(cq_chat_id, _format_players_directory(st))
            continue

        if ":" not in data_str:
            continue

        action, req_id = data_str.split(":", 1)
        order = st.get("orders", {}).get(req_id)
        if not order:
            if cq_id:
                tg_api_call("answerCallbackQuery", {"callback_query_id": cq_id, "text": "Заявка не найдена", "show_alert": True})
            continue

        if order.get("status") != "pending":
            if cq_id:
                tg_api_call("answerCallbackQuery", {"callback_query_id": cq_id, "text": f"Уже обработано: {order.get('status')}", "show_alert": True})
            continue

        changed = True
        player_id = order.get("playerId", "")
        coins = max(0, int(order.get("coins", 0)))
        pl = st.get("players", {}).get(player_id)

        if action == "dep_ok":
            order["status"] = "done"
            target_email = str(order.get("targetEmail") or (pl.get("email") if isinstance(pl, dict) else "") or "").strip().lower()
            matched_players = []
            if isinstance(pl, dict):
                matched_players.append(pl)
            if target_email:
                for p_rec in st.get("players", {}).values():
                    if isinstance(p_rec, dict) and str(p_rec.get("email") or "").strip().lower() == target_email and p_rec not in matched_players:
                        matched_players.append(p_rec)
            for p_item in matched_players:
                p_item["balance"] = min(MAX_BALANCE, int(p_item.get("balance", 0)) + coins)
                p_item["totalDepositedBsk"] = int(p_item.get("totalDepositedBsk", 0)) + coins
                p_item["totalBankBsk"] = min(MAX_BALANCE * 4, max(int(p_item.get("totalBankBsk", 0)), int(p_item["totalDepositedBsk"]) + int(p_item["balance"])))
                p_item["peakBankBsk"] = min(MAX_BALANCE * 4, max(int(p_item.get("peakBankBsk", 0)), int(p_item["totalBankBsk"]), int(p_item["balance"])))
                p_item["lastActive"] = int(_now())
            if target_email and isinstance(st.get("users"), dict) and target_email in st["users"]:
                u = st["users"][target_email]
                u["balance"] = min(MAX_BALANCE, int(u.get("balance", 0)) + coins)
                u["totalDepositedBsk"] = int(u.get("totalDepositedBsk", 0)) + coins
                u["totalBankBsk"] = min(MAX_BALANCE * 4, max(int(u.get("totalBankBsk", 0)), int(u["totalDepositedBsk"]) + int(u["balance"])))
                u["peakBankBsk"] = min(MAX_BALANCE * 4, max(int(u.get("peakBankBsk", 0)), int(u["totalBankBsk"]), int(u["balance"])))
            new_text = (cq_msg.get("text") or "") + f"\n\n✅ <b>ПОДТВЕРЖДЕНО (+{coins} BSK начислено)</b>"
            answer_text = f"Зачислено +{coins} BSK игроку {player_id}"
        elif action == "dep_no":
            order["status"] = "rejected"
            new_text = (cq_msg.get("text") or "") + "\n\n❌ <b>ОТКЛОНЕНО</b>"
            answer_text = "Заявка на пополнение отклонена"
        elif action == "wd_ok":
            order["status"] = "done"
            new_text = (cq_msg.get("text") or "") + "\n\n✅ <b>ВЫПЛАТА ПОДТВЕРЖДЕНА</b>"
            answer_text = "Вывод подтверждён"
        elif action == "wd_no":
            order["status"] = "rejected"
            if pl is not None:
                pl["balance"] = min(MAX_BALANCE, int(pl.get("balance", 0)) + coins)
                pl["lastActive"] = int(_now())
                if pl.get("email"):
                    u = st.get("users", {}).get(pl["email"])
                    if u:
                        u["balance"] = pl["balance"]
            new_text = (cq_msg.get("text") or "") + f"\n\n❌ <b>ОТКЛОНЕНО ({coins} BSK возвращено игроку)</b>"
            answer_text = f"Вывод отклонён, {coins} BSK возвращены"
        else:
            continue

        if cq_id:
            tg_api_call("answerCallbackQuery", {"callback_query_id": cq_id, "text": answer_text})
        if cq_msg_id:
            tg_api_call(
                "editMessageText",
                {
                    "chat_id": cq_chat_id,
                    "message_id": cq_msg_id,
                    "text": new_text,
                    "parse_mode": "HTML",
                },
            )

    return changed


def _tg_polling_loop() -> None:
    while True:
        try:
            with _state_lock:
                cur_offset = int(_load_state_unlocked().get("tgOffset", 0) or 0)
            res = tg_api_call(
                "getUpdates",
                {
                    "offset": cur_offset,
                    "timeout": 1,
                    "allowed_updates": ["callback_query", "message"],
                },
            )
            if res and res.get("ok") and res.get("result"):
                with _state_lock:
                    st = _load_state_unlocked()
                    if process_telegram_updates(st, prefetched_res=res):
                        save_state(st)
        except Exception:
            pass
        time.sleep(0.35)


def get_or_create_player(st: dict, player_id: str, nick: str | None = None, email: str | None = None) -> dict:
    clean_id = (player_id or "Guest_anon").strip()[:80]
    players = st.setdefault("players", {})
    inferred_email = (email or "").strip().lower()
    if not inferred_email and "(" in clean_id and ")" in clean_id:
        inside = clean_id[clean_id.rfind("(") + 1 : clean_id.rfind(")")].strip().lower()
        if "@" in inside and "." in inside.split("@")[-1]:
            inferred_email = inside
    if clean_id not in players:
        players[clean_id] = _default_player(clean_id, nick=nick, email=inferred_email or None)
    pl = players[clean_id]
    pl["lastActive"] = int(_now())
    if nick and not pl.get("email"):
        pl["nick"] = nick.strip()[:24]
    if inferred_email:
        pl["email"] = inferred_email
    return pl


def _resolve_session_user(st: dict, token: str | None) -> dict | None:
    if not token:
        return None
    tok = token.strip()
    if not tok:
        return None
    tok_map = st.get("tokens", {})
    entry = tok_map.get(tok)
    if not isinstance(entry, dict):
        return None
    exp = float(entry.get("exp", 0))
    if exp <= _now():
        tok_map.pop(tok, None)
        return None
    email = str(entry.get("email") or "").strip().lower()
    if not email:
        return None
    u = st.get("users", {}).get(email)
    if u:
        return u
    for pl in st.get("players", {}).values():
        if isinstance(pl, dict) and str(pl.get("email") or "").strip().lower() == email:
            nick = str(pl.get("nick") or email.split("@")[0]).strip()[:24] or email.split("@")[0]
            salt = secrets.token_hex(16)
            u_new = {
                "email": email,
                "nick": nick,
                "salt": salt,
                "passwordHash": _hash_password(secrets.token_urlsafe(16), salt),
                "balance": min(MAX_BALANCE, max(0, int(pl.get("balance", 0)))),
                "welcomeClaimed": bool(pl.get("welcomeClaimed", False)),
                "totalDepositedBsk": max(0, int(pl.get("totalDepositedBsk", 0))),
                "rounds": max(0, int(pl.get("rounds", 0))),
                "wins": max(0, int(pl.get("wins", 0))),
                "createdAt": int(_now()),
            }
            st.setdefault("users", {})[email] = u_new
            return u_new
    return None


def _issue_session_token(st: dict, email: str) -> str:
    clean_email = email.strip().lower()
    tok = secrets.token_urlsafe(32)
    st.setdefault("tokens", {})[tok] = {
        "email": clean_email,
        "exp": _now() + 60 * 60 * 24 * 30,
    }
    return tok


def _sync_player_with_user(st: dict, player_id: str, user: dict) -> dict:
    email = str(user.get("email") or "").strip().lower()
    nick = _sanitize_public_nick(user.get("nick"))
    user["nick"] = nick
    canonical_pid = f"{nick} ({email})"
    pl_canon = get_or_create_player(st, canonical_pid, nick=nick, email=email)
    pl_canon["nick"] = nick
    pl_canon["email"] = email

    dup_keys = []
    for pid_k, p_obj in list(st.get("players", {}).items()):
        if not isinstance(p_obj, dict) or pid_k == canonical_pid:
            continue
        p_em = str(p_obj.get("email") or "").strip().lower()
        if p_em == email or f"({email})" in pid_k.lower():
            user["balance"] = min(MAX_BALANCE, max(int(user.get("balance", 0)), int(p_obj.get("balance", 0))))
            user["totalDepositedBsk"] = max(int(user.get("totalDepositedBsk", 0)), int(p_obj.get("totalDepositedBsk", 0)))
            user["totalBankBsk"] = min(MAX_BALANCE * 4, max(int(user.get("totalBankBsk", 0)), int(p_obj.get("totalBankBsk", 0))))
            user["peakBankBsk"] = min(MAX_BALANCE * 4, max(int(user.get("peakBankBsk", 0)), int(p_obj.get("peakBankBsk", 0))))
            user["rounds"] = max(int(user.get("rounds", 0)), int(p_obj.get("rounds", 0)))
            user["wins"] = max(int(user.get("wins", 0)), int(p_obj.get("wins", 0)))
            if p_obj.get("welcomeClaimed"):
                user["welcomeClaimed"] = True
            dup_keys.append(pid_k)
    for dk in dup_keys:
        st.get("players", {}).pop(dk, None)

    account_welcome = bool(user.get("welcomeClaimed", False))

    if player_id and player_id != canonical_pid and player_id in st.get("players", {}):
        old_pl = st["players"][player_id]
        if old_pl.get("email") == email:
            pl_canon["balance"] = min(
                MAX_BALANCE,
                max(int(pl_canon.get("balance", 0)), int(old_pl.get("balance", 0)))
            )
            pl_canon["totalDepositedBsk"] = max(
                int(pl_canon.get("totalDepositedBsk", 0)),
                int(old_pl.get("totalDepositedBsk", 0))
            )
            pl_canon["rounds"] = max(int(pl_canon.get("rounds", 0)), int(old_pl.get("rounds", 0)))
            pl_canon["wins"] = max(int(pl_canon.get("wins", 0)), int(old_pl.get("wins", 0)))
            old_pl["balance"] = pl_canon["balance"]
            old_pl["totalDepositedBsk"] = pl_canon["totalDepositedBsk"]
            old_pl["rounds"] = pl_canon["rounds"]
            old_pl["wins"] = pl_canon["wins"]
            old_pl["welcomeClaimed"] = account_welcome
            old_pl["email"] = email
            old_pl["nick"] = nick

    user["welcomeClaimed"] = account_welcome
    pl_canon["welcomeClaimed"] = account_welcome
    if player_id and player_id in st.get("players", {}) and st["players"][player_id].get("email") == email:
        st["players"][player_id]["welcomeClaimed"] = account_welcome

    pl_canon["balance"] = min(MAX_BALANCE, max(0, int(user.get("balance", pl_canon.get("balance", 0)))))
    pl_canon["totalDepositedBsk"] = max(
        0,
        int(user.get("totalDepositedBsk", 0)),
        int(pl_canon.get("totalDepositedBsk", 0)),
    )
    user["totalDepositedBsk"] = pl_canon["totalDepositedBsk"]
    pl_canon["rounds"] = max(0, int(user.get("rounds", pl_canon.get("rounds", 0))))
    pl_canon["wins"] = max(0, int(user.get("wins", pl_canon.get("wins", 0))))
    computed_bank = max(
        0,
        int(user.get("totalBankBsk", 0)),
        int(pl_canon.get("totalBankBsk", 0)),
        int(pl_canon["totalDepositedBsk"]) + int(pl_canon["balance"]),
    )
    peak_bank = max(
        0,
        int(user.get("peakBankBsk", 0)),
        int(pl_canon.get("peakBankBsk", 0)),
        int(pl_canon["balance"]),
        computed_bank,
    )
    pl_canon["totalBankBsk"] = min(MAX_BALANCE * 4, computed_bank)
    pl_canon["peakBankBsk"] = min(MAX_BALANCE * 4, peak_bank)
    user["totalBankBsk"] = pl_canon["totalBankBsk"]
    user["peakBankBsk"] = pl_canon["peakBankBsk"]
    user["balance"] = pl_canon["balance"]
    user["welcomeClaimed"] = account_welcome
    return pl_canon

def _merge_guest_progress_into_user(st: dict, guest_id: str, user: dict) -> None:
    gid = str(guest_id or "").strip()
    if not gid or not gid.startswith("Guest_"):
        return
    players = st.get("players", {})
    g_pl = players.get(gid)
    if not isinstance(g_pl, dict):
        return
    if g_pl.get("mergedIntoEmail"):
        return

    g_bal = max(0, int(g_pl.get("balance", 0)))
    g_rounds = max(0, int(g_pl.get("rounds", 0)))
    g_wins = max(0, int(g_pl.get("wins", 0)))
    g_welcome = bool(g_pl.get("welcomeClaimed", False))

    if g_bal > 0:
        user["balance"] = min(MAX_BALANCE, int(user.get("balance", 0)) + g_bal)
    if g_rounds > 0:
        user["rounds"] = int(user.get("rounds", 0)) + g_rounds
    if g_wins > 0:
        user["wins"] = int(user.get("wins", 0)) + g_wins
    if g_welcome:
        user["welcomeClaimed"] = True

    g_pl["balance"] = 0
    g_pl["mergedIntoEmail"] = user["email"]


def _sanitize_public_nick(raw_nick: str | None) -> str:
    txt = str(raw_nick or "Player").strip()
    txt = re.sub(r"\s*\([^)]*\)", "", txt).strip()
    txt = re.sub(r"\s*\(.*$", "", txt).strip()
    if "@" in txt:
        txt = txt.split("@", 1)[0].strip()
    txt = re.sub(r"[<>]", "", txt).strip()
    return (txt[:24] or "Player")


def _apply_one_time_level_reset(st: dict) -> bool:
    if st.get("_levelResetApplied_v1"):
        return False
    for u in st.get("users", {}).values():
        if isinstance(u, dict):
            u["totalDepositedBsk"] = 0
    for p in st.get("players", {}).values():
        if isinstance(p, dict):
            p["totalDepositedBsk"] = 0
    st["_levelResetApplied_v1"] = True
    return True


def _calc_account_level(total_deposited_bsk: int) -> int:
    dep = max(0, int(total_deposited_bsk))
    if dep < 49_500:
        return (dep // 500) + 1
    rem = dep - 49_500
    if rem < 900_000:
        return 100 + (rem // 1000)
    rem2 = rem - 900_000
    return 1000 + (rem2 // 5000)


_ACTION_TIMESTAMPS: dict[str, list[float]] = {}


def _ban_entity(st: dict, player_id: str, user_obj: dict | None, pl: dict | None, reason: str) -> None:
    now_i = int(_now())
    if pl is not None:
        pl["banned"] = True
        pl["banReason"] = reason
        pl["bannedAt"] = now_i
    if user_obj is not None:
        user_obj["banned"] = True
        user_obj["banReason"] = reason
        user_obj["bannedAt"] = now_i
    if pl and pl.get("email") and pl["email"] in st.get("users", {}):
        u = st["users"][pl["email"]]
        u["banned"] = True
        u["banReason"] = reason
        u["bannedAt"] = now_i
    if player_id and player_id in st.get("players", {}):
        st["players"][player_id]["banned"] = True
        st["players"][player_id]["banReason"] = reason
        st["players"][player_id]["bannedAt"] = now_i


def _check_anticheat_and_ban(st: dict, player_id: str, user_obj: dict | None, pl: dict | None, path: str, body: dict) -> str | None:
    if (pl and pl.get("banned")) or (user_obj and user_obj.get("banned")):
        return (user_obj or pl or {}).get("banReason") or "Аккаунт заблокирован навсегда за нарушение правил."

    if "clientBalance" in body and body.get("clientBalance") is not None:
        try:
            cb = int(body.get("clientBalance"))
            if cb < 0 or cb > MAX_BALANCE:
                _ban_entity(st, player_id, user_obj, pl, "Навсегда: попытка подмены баланса.")
                return "Аккаунт заблокирован навсегда: попытка накрутки баланса."
        except (ValueError, TypeError):
            _ban_entity(st, player_id, user_obj, pl, "Навсегда: некорректные данные баланса.")
            return "Аккаунт заблокирован навсегда: нарушение безопасности."

    if path.startswith("/api/games/") and "bet" in body:
        try:
            b_val = int(body.get("bet"))
            if b_val <= 0 or b_val > MAX_BALANCE:
                _ban_entity(st, player_id, user_obj, pl, "Навсегда: попытка передать некорректную/отрицательную ставку.")
                return "Аккаунт заблокирован навсегда: попытка накрутки через ставку."
        except (ValueError, TypeError):
            _ban_entity(st, player_id, user_obj, pl, "Навсегда: подделка параметров ставки.")
            return "Аккаунт заблокирован навсегда: нарушение безопасности."

    if path.startswith("/api/games/") or path.startswith("/api/orders/"):
        t = _now()
        key = (user_obj.get("email") if user_obj else player_id) or "anon"
        arr = [x for x in _ACTION_TIMESTAMPS.get(key, []) if t - x <= 5.0]
        arr.append(t)
        _ACTION_TIMESTAMPS[key] = arr
        if len(arr) > 30:
            _ban_entity(st, player_id, user_obj, pl, "Навсегда: обнаружена автоматизация / спам-накрутка.")
            return "Аккаунт заблокирован навсегда: обнаружена автоматизация."

    return None



_TOWER_GAMES: dict[str, dict] = {}
TOWER_MULTS = [1.25, 1.65, 2.20, 2.95, 4.00, 5.50, 7.80, 11.50]
_TOWER_GAMES: dict[str, dict] = {}

CASES_SERVER_DEFS = {
    "starter": {
        "price": 50,
        "items": [
            {"label": "15 BSK", "bsk": 15, "rarity": "common", "chance": "46%", "weight": 4600},
            {"label": "35 BSK", "bsk": 35, "rarity": "common", "chance": "29%", "weight": 2900},
            {"label": "60 BSK", "bsk": 60, "rarity": "rare", "chance": "15%", "weight": 1500},
            {"label": "120 BSK", "bsk": 120, "rarity": "epic", "chance": "7%", "weight": 700},
            {"label": "250 BSK", "bsk": 250, "rarity": "legendary", "chance": "2.4%", "weight": 240},
            {"label": "500 BSK", "bsk": 500, "rarity": "mythic", "chance": "0.6%", "weight": 60},
        ],
    },
    "vip": {
        "price": 250,
        "items": [
            {"label": "100 BSK", "bsk": 100, "rarity": "common", "chance": "50%", "weight": 5000},
            {"label": "200 BSK", "bsk": 200, "rarity": "common", "chance": "28%", "chance_num": 28, "weight": 2800},
            {"label": "350 BSK", "bsk": 350, "rarity": "rare", "chance": "14%", "weight": 1400},
            {"label": "600 BSK", "bsk": 600, "rarity": "epic", "chance": "5.5%", "weight": 550},
            {"label": "1 200 BSK", "bsk": 1200, "rarity": "legendary", "chance": "2%", "weight": 200},
            {"label": "2 500 BSK", "bsk": 2500, "rarity": "mythic", "chance": "0.5%", "weight": 50},
        ],
    },
    "jackpot": {
        "price": 1000,
        "items": [
            {"label": "400 BSK", "bsk": 400, "rarity": "common", "chance": "54%", "weight": 5400},
            {"label": "800 BSK", "bsk": 800, "rarity": "common", "chance": "27%", "weight": 2700},
            {"label": "1 500 BSK", "bsk": 1500, "rarity": "rare", "chance": "12%", "weight": 1200},
            {"label": "3 000 BSK", "bsk": 3000, "rarity": "epic", "chance": "4.8%", "weight": 480},
            {"label": "6 000 BSK", "bsk": 6000, "rarity": "legendary", "chance": "1.9%", "weight": 190},
            {"label": "15 000 BSK", "bsk": 15000, "rarity": "mythic", "chance": "0.3%", "weight": 30},
        ],
    },
    "legend": {
        "price": 2500,
        "items": [
            {"label": "1 000 BSK", "bsk": 1000, "rarity": "common", "chance": "52%", "weight": 5200},
            {"label": "2 000 BSK", "bsk": 2000, "rarity": "common", "chance": "26%", "weight": 2600},
            {"label": "3 800 BSK", "bsk": 3800, "rarity": "rare", "chance": "13%", "weight": 1300},
            {"label": "7 500 BSK", "bsk": 7500, "rarity": "epic", "chance": "6.2%", "weight": 620},
            {"label": "15 000 BSK", "bsk": 15000, "rarity": "legendary", "chance": "2.3%", "weight": 230},
            {"label": "35 000 BSK", "bsk": 35000, "rarity": "mythic", "chance": "0.5%", "weight": 50},
        ],
    },
    "mythic": {
        "price": 7500,
        "items": [
            {"label": "3 000 BSK", "bsk": 3000, "rarity": "common", "chance": "35%", "weight": 3500},
            {"label": "5 500 BSK", "bsk": 5500, "rarity": "rare", "chance": "27%", "weight": 2700},
            {"label": "9 500 BSK", "bsk": 9500, "rarity": "epic", "chance": "19%", "weight": 1900},
            {"label": "18 000 BSK", "bsk": 18000, "rarity": "legendary", "chance": "12%", "weight": 1200},
            {"label": "42 000 BSK", "bsk": 42000, "rarity": "mythic", "chance": "5.5%", "weight": 550},
            {"label": "95 000 BSK", "bsk": 95000, "rarity": "mythic", "chance": "1.5%", "weight": 150},
        ],
    },
}

_VAULT_GAMES: dict[str, dict] = {}
VAULT_CURVES = {
    3: [1.85, 3.40, 6.20],
    4: [1.45, 2.15, 3.15, 4.50],
    5: [1.15, 1.40, 1.70, 2.10, 2.60],
}

def _push_live_event(st: dict, nick: str, game: str, text_ru: str, win_bsk: int) -> None:
    feed = st.setdefault("liveFeed", [])
    clean = _sanitize_public_nick(nick)
    feed.insert(0, {
        "nick": clean,
        "game": game,
        "text": text_ru,
        "win": int(win_bsk),
        "ts": int(_now()),
    })
    del feed[20:]


def build_real_leaderboard(st: dict, limit: int = 10) -> list[dict]:
    merged_by_key: dict[str, dict] = {}
    users_map = st.get("users", {}) if isinstance(st.get("users"), dict) else {}
    nick_to_email: dict[str, str] = {}
    for u_em, u_obj in users_map.items():
        if isinstance(u_obj, dict):
            cn = _sanitize_public_nick(u_obj.get("nick")).lower()
            clean_em = str(u_obj.get("email") or u_em or "").strip().lower()
            if cn and clean_em:
                nick_to_email[cn] = clean_em

    def _upsert_entry(raw_nick: str | None, raw_em: str | None, rec: dict, extra_rec: dict | None = None) -> None:
        em = str(raw_em or rec.get("email") or "").strip().lower()
        clean_n = _sanitize_public_nick((extra_rec.get("nick") if isinstance(extra_rec, dict) else None) or raw_nick or rec.get("nick"))
        if not em and clean_n.lower() in nick_to_email:
            em = nick_to_email[clean_n.lower()]
        u_obj = users_map.get(em) if em and isinstance(users_map.get(em), dict) else (extra_rec if isinstance(extra_rec, dict) else None)

        bal = max(0, int(rec.get("balance", 0) or 0), int(u_obj.get("balance", 0) or 0) if isinstance(u_obj, dict) else 0)
        rounds = max(0, int(rec.get("rounds", 0) or 0), int(u_obj.get("rounds", 0) or 0) if isinstance(u_obj, dict) else 0)
        dep = max(0, int(rec.get("totalDepositedBsk", 0) or 0), int(u_obj.get("totalDepositedBsk", 0) or 0) if isinstance(u_obj, dict) else 0)
        total_bank = max(
            0,
            int(rec.get("totalBankBsk", 0) or 0),
            int(u_obj.get("totalBankBsk", 0) or 0) if isinstance(u_obj, dict) else 0,
            dep + bal,
        )
        peak_bank = max(
            0,
            int(rec.get("peakBankBsk", 0) or 0),
            int(u_obj.get("peakBankBsk", 0) or 0) if isinstance(u_obj, dict) else 0,
            bal,
            total_bank,
        )
        wins_cnt = max(0, int(rec.get("wins", 0) or 0), int(u_obj.get("wins", 0) or 0) if isinstance(u_obj, dict) else 0)
        has_real_identity = bool(clean_n and not clean_n.lower().startswith("guest_")) or bool(em)
        if not has_real_identity and bal == 0 and rounds == 0 and dep == 0 and total_bank == 0:
            return
        dedup_key = f"nick:{clean_n.lower()}" if clean_n else (f"email:{em}" if em else "unknown")
        prev = merged_by_key.get(dedup_key)
        if prev:
            bal = max(bal, prev["balance"])
            dep = max(dep, prev["deposited"])
            total_bank = max(total_bank, prev["totalBank"], dep + bal)
            peak_bank = max(peak_bank, prev["peakBank"], total_bank)
            rounds = max(rounds, prev["rounds"])
            wins_cnt = max(wins_cnt, prev["wins"])
        lvl = _calc_account_level(max(dep, total_bank, peak_bank))
        merged_by_key[dedup_key] = {
            "nick": clean_n,
            "balance": bal,
            "deposited": dep,
            "totalBank": total_bank,
            "peakBank": peak_bank,
            "level": lvl,
            "rounds": rounds,
            "wins": wins_cnt,
        }

    for u_em, u_obj in users_map.items():
        if isinstance(u_obj, dict):
            _upsert_entry(u_obj.get("nick"), u_obj.get("email") or u_em, u_obj)

    for p in (st.get("players", {}) if isinstance(st.get("players"), dict) else {}).values():
        if isinstance(p, dict):
            _upsert_entry(p.get("nick"), p.get("email"), p)

    items = list(merged_by_key.values())
    for it in merged_by_key.values():
        if it["totalBank"] == 0:
            it["totalBank"] = max(it["balance"], it["deposited"], it["peakBank"])
    items.sort(key=lambda x: (x["totalBank"], x["balance"], x["level"], x["rounds"]), reverse=True)
    return items[:limit]


def _card_value(rank: str) -> int:
    if rank == "A":
        return 11
    if rank in ("K", "Q", "J", "10"):
        return 10
    return int(rank)


def _hand_total(hand: list[dict]) -> int:
    total = sum(_card_value(c["rank"]) for c in hand)
    aces = sum(1 for c in hand if c["rank"] == "A")
    while total > 21 and aces > 0:
        total -= 10
        aces -= 1
    return total


def _new_deck() -> list[dict]:
    ranks = ["2", "3", "4", "5", "6", "7", "8", "9", "10", "J", "Q", "K", "A"]
    suits = ["♠", "♥", "♦", "♣"]
    deck = [{"rank": r, "suit": s} for s in suits for r in ranks]
    random.shuffle(deck)
    return deck


def _settle_bj_stand(st: dict, pl: dict, game: dict) -> dict:
    deck = game["deck"]
    p_hand = game["pHand"]
    d_hand = game["dHand"]
    bet = game["bet"]

    while _hand_total(d_hand) < 17:
        if not deck:
            deck = _new_deck()
        d_hand.append(deck.pop())

    p_pts = _hand_total(p_hand)
    d_pts = _hand_total(d_hand)

    pl["rounds"] = int(pl.get("rounds", 0)) + 1
    if d_pts > 21 or p_pts > d_pts:
        payout = bet * 2
        pl["balance"] = min(MAX_BALANCE, int(pl.get("balance", 0)) + payout)
        pl["wins"] = int(pl.get("wins", 0)) + 1
        _push_live_event(st, pl.get("nick"), "Blackjack", f"выиграл +{payout} BSK в Блэкджек VIP", payout)
        outcome = "win"
        delta = payout - bet
        msg = f"Победа! +{payout} BSK"
    elif p_pts == d_pts:
        pl["balance"] = min(MAX_BALANCE, int(pl.get("balance", 0)) + bet)
        outcome = "push"
        delta = 0
        msg = "Ничья — ставка возвращена"
    else:
        outcome = "lose"
        delta = -bet
        msg = f"Дилер выиграл ({d_pts} против {p_pts})"

    if pl.get("email") and pl["email"] in st.get("users", {}):
        u = st["users"][pl["email"]]
        u["balance"] = pl["balance"]
        u["rounds"] = pl["rounds"]
        u["wins"] = pl["wins"]

    return {
        "finished": True,
        "outcome": outcome,
        "delta": delta,
        "msg": msg,
        "pHand": p_hand,
        "dHand": d_hand,
        "pPts": p_pts,
        "dPts": d_pts,
        "balance": pl["balance"],
    }


def _mines_next_mult(mines_count: int, safe_opened: int) -> float:
    safe_total = 25 - mines_count
    mult = 1.0
    for i in range(safe_opened):
        rem_tiles = 25 - i
        rem_safe = safe_total - i
        if rem_safe <= 0:
            break
        mult *= (rem_tiles / rem_safe) * 0.96
    return round(mult, 2)


def _handle_api_post_inner(path: str, body: dict, headers: dict | None = None) -> tuple[int, dict]:
    headers = headers or {}
    req_token = str(body.get("token") or headers.get("X-Session-Token") or headers.get("x-session-token") or "").strip()
    with _state_lock:
        st = _load_state_unlocked()

        site_mode = st.get("siteMode", "open")
        site_notice = st.get("siteNotice", "")
        if site_mode != "open" and path not in ("/api/sync",):
            return 503, {
                "ok": False,
                "error": site_notice or "Сайт временно на технических работах",
                "siteMode": site_mode,
                "siteNotice": site_notice,
            }

        session_user = _resolve_session_user(st, req_token)
        player_id = str(body.get("playerId") or "Guest_anon").strip()[:80]
        if session_user and (not player_id or player_id.startswith("Guest_")):
            player_id = f"{session_user['nick']} ({session_user['email']})"

        if path == "/api/auth/logout":
            tok_to_del = req_token or str(body.get("token") or "").strip()
            if tok_to_del and isinstance(st.get("tokens"), dict) and tok_to_del in st["tokens"]:
                st["tokens"].pop(tok_to_del, None)
                save_state(st)
            return 200, {"ok": True}

        if path == "/api/auth/forgot-password":
            email = str(body.get("email") or "").strip().lower()
            if not email or "@" not in email or "." not in email.split("@")[-1]:
                return 400, {"ok": False, "error": "Введите корректный Email."}
            lock_key = f"pw_reset:{email}"
            rem_lock = _check_login_lock(lock_key)
            if rem_lock > 0:
                return 429, {"ok": False, "error": f"Слишком много запросов. Повторите через {rem_lock} сек."}
            code = f"{secrets.randbelow(900000) + 100000}"
            code_salt = secrets.token_hex(8)
            st.setdefault("passwordResets", {})[email] = {
                "codeHash": _hash_password(code, code_salt),
                "codeSalt": code_salt,
                "exp": _now() + 900,
                "attempts": 0,
            }
            save_state(st)
            try:
                if email in st.get("users", {}):
                    tg_api_call(
                        "sendMessage",
                        {
                            "chat_id": os.environ.get("TG_ADMIN_CHAT_ID") or os.environ.get("TELEGRAM_CHAT_ID") or "",
                            "text": f"🔑 <b>Код восстановления пароля BOSS ROYAL</b>\nАккаунт: <code>{email}</code>\nКод: <code>{code}</code> (действует 15 мин)",
                            "parse_mode": "HTML",
                        },
                    ) if (os.environ.get("TG_ADMIN_CHAT_ID") or os.environ.get("TELEGRAM_CHAT_ID")) else None
            except Exception:
                pass
            return 200, {
                "ok": True,
                "message": "Запрос на восстановление создан. Код подтверждения отправлен (действует 15 минут).",
            }

        if path == "/api/auth/reset-password":
            email = str(body.get("email") or "").strip().lower()
            code = str(body.get("code") or "").strip()
            new_password = str(body.get("newPassword") or body.get("password") or "")
            if not email or "@" not in email or "." not in email.split("@")[-1]:
                return 400, {"ok": False, "error": "Введите корректный Email."}
            if len(code) < 4:
                return 400, {"ok": False, "error": "Введите код подтверждения."}
            if len(new_password) < 6:
                return 400, {"ok": False, "error": "Новый пароль должен содержать минимум 6 символов."}
            resets = st.setdefault("passwordResets", {})
            rec = resets.get(email)
            if not isinstance(rec, dict) or float(rec.get("exp", 0)) <= _now():
                resets.pop(email, None)
                save_state(st)
                return 400, {"ok": False, "error": "Код истёк или не запрашивался. Запросите новый код."}
            if int(rec.get("attempts", 0)) >= 5:
                resets.pop(email, None)
                save_state(st)
                return 429, {"ok": False, "error": "Превышено число попыток. Запросите код заново."}
            expected_hash = _hash_password(code, str(rec.get("codeSalt") or ""))
            if not secrets.compare_digest(expected_hash, str(rec.get("codeHash") or "")):
                rec["attempts"] = int(rec.get("attempts", 0)) + 1
                save_state(st)
                return 400, {"ok": False, "error": "Неверный код подтверждения."}
            users = st.setdefault("users", {})
            u = users.get(email)
            if not isinstance(u, dict):
                resets.pop(email, None)
                save_state(st)
                return 404, {"ok": False, "error": "Аккаунт с таким Email не найден."}
            new_salt = secrets.token_hex(16)
            u["salt"] = new_salt
            u["passwordHash"] = _hash_password(new_password, new_salt)
            resets.pop(email, None)
            tok_map = st.get("tokens", {})
            if isinstance(tok_map, dict):
                st["tokens"] = {
                    tk: tv for tk, tv in tok_map.items()
                    if not (isinstance(tv, dict) and str(tv.get("email") or "").strip().lower() == email)
                }
            new_tok = _issue_session_token(st, email)
            clean_nick = _sanitize_public_nick(u.get("nick"))
            u["nick"] = clean_nick
            pl_synced = _sync_player_with_user(st, f"{clean_nick} ({email})", u)
            save_state(st)
            return 200, {
                "ok": True,
                "token": new_tok,
                "user": {"email": email, "nick": clean_nick},
                "balance": pl_synced["balance"],
                "welcomeClaimed": pl_synced["welcomeClaimed"],
                "totalDepositedBsk": pl_synced["totalDepositedBsk"],
                "rounds": pl_synced["rounds"],
                "wins": pl_synced["wins"],
                "message": "Пароль успешно изменён! Вы вошли в аккаунт.",
            }

        if path == "/api/auth/restore":
            email = str(body.get("email") or "").strip().lower()
            nick = str(body.get("nick") or "").strip()[:24]
            if not email or "@" not in email or len(nick) < 2:
                return 400, {"ok": False, "error": "Некорректные данные восстановления."}
            users = st.setdefault("users", {})
            u = users.get(email)
            if not u:
                matched_pl = None
                for cand_pl in st.get("players", {}).values():
                    if isinstance(cand_pl, dict) and str(cand_pl.get("email") or "").strip().lower() == email:
                        matched_pl = cand_pl
                        break
                if matched_pl is None:
                    return 404, {"ok": False, "error": "Аккаунт не найден на сервере. Войдите по паролю."}
                salt = secrets.token_hex(16)
                u = {
                    "email": email,
                    "nick": str(matched_pl.get("nick") or nick).strip()[:24] or nick,
                    "salt": salt,
                    "passwordHash": _hash_password(secrets.token_urlsafe(24), salt),
                    "balance": min(MAX_BALANCE, max(0, int(matched_pl.get("balance", 0)))),
                    "welcomeClaimed": bool(matched_pl.get("welcomeClaimed", False)),
                    "totalDepositedBsk": max(0, int(matched_pl.get("totalDepositedBsk", 0))),
                    "rounds": max(0, int(matched_pl.get("rounds", 0))),
                    "wins": max(0, int(matched_pl.get("wins", 0))),
                    "createdAt": int(_now()),
                }
                users[email] = u
            pl = _sync_player_with_user(st, player_id, u)
            new_tok = _issue_session_token(st, email)
            save_state(st)
            return 200, {
                "ok": True,
                "token": new_tok,
                "user": {"email": u["email"], "nick": u["nick"]},
                "balance": pl["balance"],
                "welcomeClaimed": pl["welcomeClaimed"],
                "totalDepositedBsk": pl["totalDepositedBsk"],
                "totalBankBsk": max(int(pl.get("totalBankBsk", 0) or 0), int(pl.get("totalDepositedBsk", 0) or 0) + int(pl.get("balance", 0) or 0)),
                "peakBankBsk": max(int(pl.get("peakBankBsk", 0) or 0), int(pl.get("totalBankBsk", 0) or 0), int(pl.get("totalDepositedBsk", 0) or 0) + int(pl.get("balance", 0) or 0)),
                "totalBankBsk": max(int(pl.get("totalBankBsk", 0)), int(pl.get("totalDepositedBsk", 0)) + int(pl.get("balance", 0))),
                "peakBankBsk": max(int(pl.get("peakBankBsk", 0)), int(pl.get("totalBankBsk", 0)), int(pl.get("balance", 0))),
                "level": _calc_account_level(max(int(pl.get("totalDepositedBsk", 0)), int(pl.get("totalBankBsk", 0)), int(pl.get("totalDepositedBsk", 0)) + int(pl.get("balance", 0)))),
                "rounds": pl["rounds"],
                "wins": pl["wins"],
            }

        if path in ("/api/auth/register", "/api/auth/login", "/api/register", "/api/login"):
            ban_pre = _check_anticheat_and_ban(st, player_id, session_user, None, path, body)
            if ban_pre:
                save_state(st)
                return 403, {"ok": False, "banned": True, "banReason": ban_pre, "error": ban_pre}
            is_reg = path in ("/api/auth/register", "/api/register")
            email = str(body.get("email") or body.get("username") or "").strip().lower()
            password = str(body.get("password") or "")
            nick = str(body.get("nick") or body.get("username") or "").strip()[:24]
            lock_key = f"auth:{email or 'anon'}"
            rem_lock = _check_login_lock(lock_key)
            if rem_lock > 0:
                return 429, {"ok": False, "error": f"Слишком много попыток входа. Повторите через {rem_lock} сек."}

            if not email or "@" not in email or "." not in email.split("@")[-1]:
                return 400, {"ok": False, "error": "Введите корректный Email."}
            if len(password) < 6:
                return 400, {"ok": False, "error": "Пароль должен содержать минимум 6 символов."}

            users = st.setdefault("users", {})
            if is_reg:
                if len(nick) < 2:
                    return 400, {"ok": False, "error": "Введите никнейм (минимум 2 символа)."}
                if email in users:
                    return 409, {"ok": False, "error": "Аккаунт с таким Email уже зарегистрирован."}
                for existing_u in users.values():
                    if str(existing_u.get("nick") or "").strip().lower() == nick.strip().lower():
                        return 409, {"ok": False, "error": "Этот никнейм уже занят другим игроком."}
                salt = secrets.token_hex(16)
                init_bal = 0
                init_dep = 0
                init_rounds = 0
                init_wins = 0
                init_welcome = False
                users[email] = {
                    "email": email,
                    "nick": nick,
                    "salt": salt,
                    "passwordHash": _hash_password(password, salt),
                    "balance": init_bal,
                    "welcomeClaimed": init_welcome,
                    "totalDepositedBsk": init_dep,
                    "rounds": init_rounds,
                    "wins": init_wins,
                    "betHistory": [],
                    "createdAt": int(_now()),
                }
                guest_id = str(body.get("guestId") or "").strip()[:80]
                _merge_guest_progress_into_user(st, guest_id, users[email])
                pl = _sync_player_with_user(st, player_id, users[email])
                new_tok = _issue_session_token(st, email)
                save_state(st)
                return 200, {
                    "ok": True,
                    "token": new_tok,
                    "user": {"email": email, "nick": nick},
                    "balance": pl["balance"],
                    "welcomeClaimed": False,
                    "totalDepositedBsk": pl["totalDepositedBsk"],
                    "rounds": pl["rounds"],
                    "wins": pl["wins"],
                    "betHistory": (users[email].get("betHistory") or [])[:50],
                }
            else:
                u = users.get(email)
                if not u:
                    for pl_obj in st.get("players", {}).values():
                        if isinstance(pl_obj, dict) and str(pl_obj.get("email") or "").strip().lower() == email:
                            salt = secrets.token_hex(16)
                            rec_nick = str(pl_obj.get("nick") or nick or email.split("@")[0]).strip()[:24] or email.split("@")[0]
                            u = {
                                "email": email,
                                "nick": rec_nick,
                                "salt": salt,
                                "passwordHash": _hash_password(password, salt),
                                "balance": min(MAX_BALANCE, max(0, int(pl_obj.get("balance", 0)))),
                                "welcomeClaimed": bool(pl_obj.get("welcomeClaimed", False)),
                                "totalDepositedBsk": max(0, int(pl_obj.get("totalDepositedBsk", 0))),
                                "rounds": max(0, int(pl_obj.get("rounds", 0))),
                                "wins": max(0, int(pl_obj.get("wins", 0))),
                                "createdAt": int(_now()),
                            }
                            users[email] = u
                            break
                if not u:
                    backup_nick = str(body.get("clientSavedNick") or "").strip()[:24]
                    has_local_record = bool(body.get("hasLocalUserRecord"))
                    if has_local_record and backup_nick:
                        salt = secrets.token_hex(16)
                        u = {
                            "email": email,
                            "nick": backup_nick,
                            "salt": salt,
                            "passwordHash": _hash_password(password, salt),
                            "balance": min(MAX_BALANCE, max(0, int(body.get("clientBalance") or 0))),
                            "welcomeClaimed": bool(body.get("clientWelcomeClaimed", False)),
                            "totalDepositedBsk": max(0, int(body.get("clientTotalDepositedBsk") or 0)),
                            "rounds": max(0, int(body.get("clientRounds") or 0)),
                            "wins": max(0, int(body.get("clientWins") or 0)),
                            "createdAt": int(_now()),
                        }
                        users[email] = u
                if not u:
                    _record_login_failure(lock_key)
                    return 401, {"ok": False, "error": "Аккаунт не найден. Сначала зарегистрируйтесь."}
                pw_hash = _hash_password(password, u["salt"])
                if not hmac.compare_digest(pw_hash, u["passwordHash"]):
                    locked_sec = _record_login_failure(lock_key)
                    if locked_sec > 0:
                        return 429, {"ok": False, "error": f"Слишком много неверных попыток. Вход заблокирован на {locked_sec} сек."}
                    return 401, {"ok": False, "error": "Неверный пароль."}
                _clear_login_failures(lock_key)
                for pl_rec in st.get("players", {}).values():
                    if isinstance(pl_rec, dict) and str(pl_rec.get("email") or "").strip().lower() == email:
                        u["balance"] = min(MAX_BALANCE, max(int(u.get("balance", 0)), int(pl_rec.get("balance", 0))))
                        u["totalDepositedBsk"] = max(int(u.get("totalDepositedBsk", 0)), int(pl_rec.get("totalDepositedBsk", 0)))
                        u["totalBankBsk"] = min(MAX_BALANCE * 4, max(int(u.get("totalBankBsk", 0)), int(pl_rec.get("totalBankBsk", 0)), int(u["totalDepositedBsk"]) + int(u["balance"])))
                        u["peakBankBsk"] = min(MAX_BALANCE * 4, max(int(u.get("peakBankBsk", 0)), int(pl_rec.get("peakBankBsk", 0)), int(u["totalBankBsk"])))
                        u["rounds"] = max(int(u.get("rounds", 0)), int(pl_rec.get("rounds", 0)))
                        u["wins"] = max(int(u.get("wins", 0)), int(pl_rec.get("wins", 0)))
                        if pl_rec.get("welcomeClaimed"):
                            u["welcomeClaimed"] = True
                u["totalBankBsk"] = min(MAX_BALANCE * 4, max(int(u.get("totalBankBsk", 0)), int(u.get("totalDepositedBsk", 0)) + int(u.get("balance", 0))))
                u["peakBankBsk"] = min(MAX_BALANCE * 4, max(int(u.get("peakBankBsk", 0)), int(u["totalBankBsk"])))
                c_bal = min(MAX_BALANCE, max(0, int(body.get("clientBalance") or 0)))
                c_dep = max(0, int(body.get("clientTotalDepositedBsk") or 0))
                c_rounds = max(0, int(body.get("clientRounds") or 0))
                c_wins = max(0, int(body.get("clientWins") or 0))
                c_welcome = bool(body.get("clientWelcomeClaimed", False))
                if c_bal > int(u.get("balance", 0)):
                    u["balance"] = c_bal
                if c_dep > int(u.get("totalDepositedBsk", 0)):
                    u["totalDepositedBsk"] = c_dep
                if c_rounds > int(u.get("rounds", 0)):
                    u["rounds"] = c_rounds
                if c_wins > int(u.get("wins", 0)):
                    u["wins"] = c_wins
                if c_welcome:
                    u["welcomeClaimed"] = True
                guest_id = str(body.get("guestId") or "").strip()[:80]
                _merge_guest_progress_into_user(st, guest_id, u)
                pl = _sync_player_with_user(st, player_id, u)
                new_tok = _issue_session_token(st, email)
                save_state(st)
                return 200, {
                    "ok": True,
                    "token": new_tok,
                    "user": {"email": u["email"], "nick": u["nick"]},
                    "balance": pl["balance"],
                    "welcomeClaimed": pl["welcomeClaimed"],
                    "totalDepositedBsk": pl["totalDepositedBsk"],
                    "totalBankBsk": pl.get("totalBankBsk", max(int(pl.get("totalDepositedBsk", 0)), int(u.get("totalBankBsk", 0)))),
                    "peakBankBsk": pl.get("peakBankBsk", max(int(pl.get("peakBankBsk", 0)), int(u.get("peakBankBsk", 0)))),
                    "level": _calc_account_level(max(int(pl.get("totalDepositedBsk", 0)), int(pl.get("totalBankBsk", 0)), int(u.get("totalBankBsk", 0)))),
                    "rounds": pl["rounds"],
                    "wins": pl["wins"],
                    "betHistory": (u.get("betHistory") or [])[:50],
                }

        if path == "/api/sync" and isinstance(body, dict):
            req_dep = body.get("totalDepositedBsk")
            if isinstance(req_dep, (int, float)) and req_dep >= 0:
                dep_val = min(MAX_BALANCE, max(0, int(req_dep)))
                if dep_val > int(pl.get("totalDepositedBsk", 0)):
                    pl["totalDepositedBsk"] = dep_val
                    if session_user is not None:
                        session_user["totalDepositedBsk"] = max(int(session_user.get("totalDepositedBsk", 0)), dep_val)
                    save_state(st)

        if path == "/api/history/bet":
            pl_hist = get_or_create_player(st, player_id)
            target_u = session_user
            if not target_u and pl_hist.get("email") and pl_hist["email"] in st.get("users", {}):
                target_u = st["users"][pl_hist["email"]]
            if not target_u and "(" in player_id and player_id.endswith(")"):
                m_em = player_id.rsplit("(", 1)[-1][:-1].strip().lower()
                if m_em in st.get("users", {}):
                    target_u = st["users"][m_em]
            holder = target_u if target_u is not None else pl_hist
            item = {
                "game": str(body.get("game") or "Игра")[:40],
                "stake": max(0, min(MAX_BALANCE, int(body.get("stake") or 0))),
                "mult": str(body.get("mult") or "-")[:20],
                "delta": max(-MAX_BALANCE, min(MAX_BALANCE, int(body.get("delta") or 0))),
                "time": str(body.get("time") or "")[:12],
            }
            hist = holder.setdefault("betHistory", [])
            if not isinstance(hist, list):
                hist = []
                holder["betHistory"] = hist
            hist.insert(0, item)
            del hist[50:]
            save_state(st)
            return 200, {"ok": True, "betHistory": hist[:50]}

        if path == "/api/history/clear":
            pl_hist = get_or_create_player(st, player_id)
            target_u = session_user
            if not target_u and pl_hist.get("email") and pl_hist["email"] in st.get("users", {}):
                target_u = st["users"][pl_hist["email"]]
            if not target_u and "(" in player_id and player_id.endswith(")"):
                m_em = player_id.rsplit("(", 1)[-1][:-1].strip().lower()
                if m_em in st.get("users", {}):
                    target_u = st["users"][m_em]
            holder = target_u if target_u is not None else pl_hist
            holder["betHistory"] = []
            save_state(st)
            return 200, {"ok": True, "betHistory": []}

        pl = get_or_create_player(st, player_id)
        if session_user:
            pl = _sync_player_with_user(st, player_id, session_user)

        user_obj = session_user
        if not user_obj and pl.get("email") and pl["email"] in st.get("users", {}):
            user_obj = st["users"][pl["email"]]
        if not user_obj and "(" in player_id and player_id.endswith(")"):
            maybe_email = player_id.rsplit("(", 1)[-1][:-1].strip().lower()
            if maybe_email in st.get("users", {}):
                user_obj = st["users"][maybe_email]

        ban_err = _check_anticheat_and_ban(st, player_id, user_obj, pl, path, body)
        if ban_err:
            save_state(st)
            return 403, {
                "ok": False,
                "banned": True,
                "banReason": ban_err,
                "error": ban_err,
            }

        if path == "/api/bonus/welcome":
            if user_obj:
                already = bool(user_obj.get("welcomeClaimed", False))
                if already:
                    pl = _sync_player_with_user(st, player_id, user_obj)
                    save_state(st)
                    return 200, {
                        "ok": True,
                        "alreadyClaimed": True,
                        "welcomeClaimed": True,
                        "balance": int(pl.get("balance", 0)),
                    }

                user_obj["welcomeClaimed"] = True
                user_obj["balance"] = min(MAX_BALANCE, int(user_obj.get("balance", 0)) + 50)
                pl = _sync_player_with_user(st, player_id, user_obj)
                save_state(st)
                return 200, {
                    "ok": True,
                    "alreadyClaimed": False,
                    "welcomeClaimed": True,
                    "bonus": 50,
                    "balance": int(pl.get("balance", 0)),
                }

            already = bool(pl.get("welcomeClaimed", False))
            if already:
                pl["welcomeClaimed"] = True
                save_state(st)
                return 200, {
                    "ok": True,
                    "alreadyClaimed": True,
                    "welcomeClaimed": True,
                    "balance": int(pl.get("balance", 0)),
                }

            pl["welcomeClaimed"] = True
            pl["balance"] = min(MAX_BALANCE, int(pl.get("balance", 0)) + 50)
            save_state(st)
            return 200, {
                "ok": True,
                "alreadyClaimed": False,
                "welcomeClaimed": True,
                "bonus": 50,
                "balance": int(pl.get("balance", 0)),
            }
        if path == "/api/orders/deposit":
            last_ts = _last_order_ts.get(player_id, 0.0)
            if _now() - last_ts < ORDER_COOLDOWN_SECONDS:
                wait_s = int(ORDER_COOLDOWN_SECONDS - (_now() - last_ts)) + 1
                return 429, {"ok": False, "error": f"Подождите {wait_s} сек. перед отправкой следующей заявки."}
            req_id = str(body.get("reqId") or "").strip()[:24]
            coins = int(body.get("coins") or 0)
            pay_desc = str(body.get("payDesc") or "").strip()[:120]
            sender_note = str(body.get("senderNote") or "Не указан").strip()[:80]
            target_addr = str(body.get("targetAddr") or "").strip()[:100]
            if not req_id or coins <= 0 or coins > MAX_BALANCE:
                return 400, {"ok": False, "error": "Некорректные данные заявки на пополнение."}
            if len(sender_note) < 2 or sender_note == "Не указан":
                return 400, {"ok": False, "error": "Укажите ваш ник или @username для идентификации платежа."}

            order = {
                "reqId": req_id,
                "type": "deposit",
                "playerId": player_id,
                "senderNote": sender_note,
                "payDesc": pay_desc,
                "targetAddr": target_addr,
                "coins": coins,
                "summary": pay_desc,
                "status": "pending",
                "targetEmail": pl.get("email") or None,
                "createdAt": int(_now()),
            }
            st.setdefault("orders", {})[req_id] = order
            _last_order_ts[player_id] = _now()
            save_state(st)
            send_admin_order_message(order)
            return 200, {"ok": True, "order": order, "balance": pl["balance"]}

        if path == "/api/orders/withdraw":
            last_ts = _last_order_ts.get(player_id, 0.0)
            if _now() - last_ts < ORDER_COOLDOWN_SECONDS:
                wait_s = int(ORDER_COOLDOWN_SECONDS - (_now() - last_ts)) + 1
                return 429, {"ok": False, "error": f"Подождите {wait_s} сек. перед следующей заявкой на вывод."}
            req_id = str(body.get("reqId") or "").strip()[:24]
            coins = int(body.get("coins") or 0)
            address = str(body.get("address") or "").strip()[:120]
            network = str(body.get("network") or "USD (Tron TRC20)").strip()[:40]
            ton_usd_rate = float(body.get("tonUsdRate") or 0.780796)
            if not req_id or coins < MIN_WITHDRAW_BSK:
                return 400, {"ok": False, "error": f"Минимальная сумма вывода — {MIN_WITHDRAW_BSK} BSK."}
            if len(address) < 20:
                return 400, {"ok": False, "error": "Укажите корректный адрес кошелька."}
            if "TRC20" in network and not address.startswith("T"):
                return 400, {"ok": False, "error": "Для сети Tron (TRC20) адрес должен начинаться на T."}
            if int(pl.get("balance", 0)) < coins:
                return 400, {"ok": False, "error": "Недостаточно BSK на балансе."}

            net_usd = (coins * (1.0 - WITHDRAW_FEE_RATE)) * 0.01
            if "TON" in network:
                safe_rate = ton_usd_rate if ton_usd_rate > 0.01 else 0.780796
                payout_str = f"≈ {net_usd / safe_rate:.4f} TON (${net_usd:.2f})"
            else:
                payout_str = f"${net_usd:.2f} USDT (Tron TRC20)"

            pl["balance"] = int(pl.get("balance", 0)) - coins
            if pl.get("email") and pl["email"] in st.get("users", {}):
                st["users"][pl["email"]]["balance"] = pl["balance"]

            order = {
                "reqId": req_id,
                "type": "withdraw",
                "playerId": player_id,
                "coins": coins,
                "payoutStr": payout_str,
                "network": network,
                "address": address,
                "summary": f"{payout_str} → {address}",
                "status": "pending",
                "targetEmail": pl.get("email") or None,
                "createdAt": int(_now()),
            }
            st.setdefault("orders", {})[req_id] = order
            _last_order_ts[player_id] = _now()
            save_state(st)
            send_admin_order_message(order)
            return 200, {"ok": True, "order": order, "balance": pl["balance"]}

        if path == "/api/games/bj/deal":
            bet = int(body.get("bet") or 0)
            if bet <= 0 or bet > MAX_BALANCE:
                return 400, {"ok": False, "error": "Некорректная ставка."}
            if int(pl.get("balance", 0)) < bet:
                return 400, {"ok": False, "error": "Недостаточно BSK для ставки."}

            pl["balance"] = int(pl.get("balance", 0)) - bet
            if pl.get("email") and pl["email"] in st.get("users", {}):
                st["users"][pl["email"]]["balance"] = pl["balance"]

            deck = _new_deck()
            p_hand = [deck.pop(), deck.pop()]
            d_hand = [deck.pop(), deck.pop()]
            p_pts = _hand_total(p_hand)
            d_pts = _hand_total(d_hand)

            if p_pts == 21 or d_pts == 21:
                pl["rounds"] = int(pl.get("rounds", 0)) + 1
                if p_pts == 21 and d_pts != 21:
                    payout = int(math.floor(bet * 2.5))
                    pl["balance"] = min(MAX_BALANCE, int(pl.get("balance", 0)) + payout)
                    pl["wins"] = int(pl.get("wins", 0)) + 1
                    _push_live_event(st, pl.get("nick"), "Blackjack", f"выбил BLACKJACK +{payout} BSK в Блэкджек VIP", payout)
                    outcome, delta, msg = "win", payout - bet, f"BLACKJACK 3:2! +{payout} BSK"
                elif d_pts == 21 and p_pts != 21:
                    outcome, delta, msg = "lose", -bet, "Блэкджек у дилера"
                else:
                    pl["balance"] = min(MAX_BALANCE, int(pl.get("balance", 0)) + bet)
                    outcome, delta, msg = "push", 0, "Двойной Блэкджек — ничья"

                if pl.get("email") and pl["email"] in st.get("users", {}):
                    u = st["users"][pl["email"]]
                    u["balance"] = pl["balance"]
                    u["rounds"] = pl["rounds"]
                    u["wins"] = pl["wins"]

                save_state(st)
                return 200, {
                    "ok": True,
                    "finished": True,
                    "outcome": outcome,
                    "delta": delta,
                    "msg": msg,
                    "pHand": p_hand,
                    "dHand": d_hand,
                    "pPts": p_pts,
                    "dPts": d_pts,
                    "balance": pl["balance"],
                }

            _active_bj[player_id] = {
                "deck": deck,
                "pHand": p_hand,
                "dHand": d_hand,
                "bet": bet,
                "doubled": False,
            }
            save_state(st)
            return 200, {
                "ok": True,
                "finished": False,
                "pHand": p_hand,
                "dHand": d_hand,
                "pPts": p_pts,
                "dPts": _card_value(d_hand[0]["rank"]),
                "canDouble": int(pl.get("balance", 0)) >= bet,
                "balance": pl["balance"],
            }

        if path == "/api/games/bj/action":
            action = str(body.get("action") or "")
            game = _active_bj.get(player_id)
            if not game:
                return 400, {"ok": False, "error": "Нет активной раздачи Блэкджека."}

            deck = game["deck"]
            p_hand = game["pHand"]

            if action == "double":
                extra = game["bet"]
                if int(pl.get("balance", 0)) < extra:
                    return 400, {"ok": False, "error": "Недостаточно BSK для удвоения."}
                pl["balance"] = int(pl.get("balance", 0)) - extra
                game["bet"] *= 2
                game["doubled"] = True
                if pl.get("email") and pl["email"] in st.get("users", {}):
                    st["users"][pl["email"]]["balance"] = pl["balance"]
                if not deck:
                    deck = _new_deck()
                p_hand.append(deck.pop())
                if _hand_total(p_hand) > 21:
                    _active_bj.pop(player_id, None)
                    pl["rounds"] = int(pl.get("rounds", 0)) + 1
                    if pl.get("email") and pl["email"] in st.get("users", {}):
                        st["users"][pl["email"]]["rounds"] = pl["rounds"]
                    save_state(st)
                    return 200, {
                        "ok": True,
                        "finished": True,
                        "outcome": "lose",
                        "delta": -game["bet"],
                        "msg": f"Перебор ({_hand_total(p_hand)})! Проигрыш -{game['bet']} BSK",
                        "pHand": p_hand,
                        "dHand": game["dHand"],
                        "pPts": _hand_total(p_hand),
                        "dPts": _hand_total(game["dHand"]),
                        "balance": pl["balance"],
                    }
                res_obj = _settle_bj_stand(st, pl, game)
                _active_bj.pop(player_id, None)
                save_state(st)
                return 200, {"ok": True, **res_obj}

            if action == "hit":
                if not deck:
                    deck = _new_deck()
                p_hand.append(deck.pop())
                p_pts = _hand_total(p_hand)
                if p_pts > 21:
                    _active_bj.pop(player_id, None)
                    pl["rounds"] = int(pl.get("rounds", 0)) + 1
                    if pl.get("email") and pl["email"] in st.get("users", {}):
                        st["users"][pl["email"]]["rounds"] = pl["rounds"]
                    save_state(st)
                    return 200, {
                        "ok": True,
                        "finished": True,
                        "outcome": "lose",
                        "delta": -game["bet"],
                        "msg": f"Перебор ({p_pts})! Проигрыш -{game['bet']} BSK",
                        "pHand": p_hand,
                        "dHand": game["dHand"],
                        "pPts": p_pts,
                        "dPts": _hand_total(game["dHand"]),
                        "balance": pl["balance"],
                    }
                if p_pts == 21:
                    res_obj = _settle_bj_stand(st, pl, game)
                    _active_bj.pop(player_id, None)
                    save_state(st)
                    return 200, {"ok": True, **res_obj}
                save_state(st)
                return 200, {
                    "ok": True,
                    "finished": False,
                    "pHand": p_hand,
                    "dHand": game["dHand"],
                    "pPts": p_pts,
                    "dPts": _card_value(game["dHand"][0]["rank"]),
                    "canDouble": False,
                    "balance": pl["balance"],
                }

            if action == "stand":
                res_obj = _settle_bj_stand(st, pl, game)
                _active_bj.pop(player_id, None)
                save_state(st)
                return 200, {"ok": True, **res_obj}

            return 400, {"ok": False, "error": "Неизвестное действие."}

        if path == "/api/games/roulette":
            bet = int(body.get("bet") or 0)
            raw_picks = body.get("picks")
            if isinstance(raw_picks, list) and raw_picks:
                picks = [str(x).strip() for x in raw_picks if str(x).strip()]
            else:
                picks = [str(body.get("pick") or "red").strip()]
            picks = list(dict.fromkeys(picks))

            if bet <= 0 or bet > MAX_BALANCE:
                return 400, {"ok": False, "error": "Некорректная ставка."}
            if not picks or len(picks) > 2 or any(p not in ("red", "black", "even", "odd", "zero") for p in picks):
                return 400, {"ok": False, "error": "Некорректный выбор исхода."}
            if ("red" in picks and "black" in picks) or ("even" in picks and "odd" in picks) or ("zero" in picks and len(picks) > 1):
                return 400, {"ok": False, "error": "Несовместимая комбинация исходов."}
            if int(pl.get("balance", 0)) < bet:
                return 400, {"ok": False, "error": "Недостаточно BSK для ставки."}

            pl["balance"] = int(pl.get("balance", 0)) - bet
            pl["rounds"] = int(pl.get("rounds", 0)) + 1

            num = random.randint(0, 36)
            is_red = num in RED_NUMBERS
            is_black = num != 0 and not is_red
            is_even = num != 0 and (num % 2 == 0)
            is_odd = num != 0 and (num % 2 == 1)
            color_ru = "ЗЕЛЁНОЕ (ZERO)" if num == 0 else ("КРАСНОЕ" if is_red else "ЧЁРНОЕ")
            parity_ru = "" if num == 0 else (", ЧЁТНОЕ" if is_even else ", НЕЧЁТНОЕ")

            def _match_one(p: str) -> bool:
                if p == "red":
                    return is_red
                if p == "black":
                    return is_black
                if p == "even":
                    return is_even
                if p == "odd":
                    return is_odd
                if p == "zero":
                    return num == 0
                return False

            if len(picks) == 1:
                won = _match_one(picks[0])
                mult = 14 if (won and picks[0] == "zero") else (2 if won else 0)
            else:
                won = all(_match_one(p) for p in picks)
                mult = 4 if won else 0

            payout = bet * mult if won else 0
            if won:
                pl["balance"] = min(MAX_BALANCE, int(pl.get("balance", 0)) + payout)
                pl["wins"] = int(pl.get("wins", 0)) + 1
                _push_live_event(st, pl.get("nick"), "Roulette", f"выбил {num} ({color_ru}) в Рулетке и выиграл +{payout} BSK ({mult}x)", payout)

            if pl.get("email") and pl["email"] in st.get("users", {}):
                u = st["users"][pl["email"]]
                u["balance"] = pl["balance"]
                u["rounds"] = pl["rounds"]
                u["wins"] = pl["wins"]

            save_state(st)
            return 200, {
                "ok": True,
                "num": num,
                "colorRu": color_ru + parity_ru,
                "won": won,
                "mult": mult,
                "payout": payout,
                "delta": payout - bet,
                "balance": pl["balance"],
            }

        if path == "/api/games/mines/start":
            bet = int(body.get("bet") or 0)
            mines_count = int(body.get("minesCount") or 5)
            if bet <= 0 or bet > MAX_BALANCE:
                return 400, {"ok": False, "error": "Некорректная ставка."}
            if mines_count not in (3, 5, 8, 10):
                return 400, {"ok": False, "error": "Недопустимое количество мин."}
            if int(pl.get("balance", 0)) < bet:
                return 400, {"ok": False, "error": "Недостаточно BSK для ставки."}

            pl["balance"] = int(pl.get("balance", 0)) - bet
            if pl.get("email") and pl["email"] in st.get("users", {}):
                st["users"][pl["email"]]["balance"] = pl["balance"]

            mine_positions = set(random.sample(range(25), mines_count))
            _active_mines[player_id] = {
                "bet": bet,
                "minesCount": mines_count,
                "mines": mine_positions,
                "opened": set(),
                "mult": 1.0,
            }
            save_state(st)
            return 200, {"ok": True, "balance": pl["balance"]}

        if path == "/api/games/mines/open":
            idx = int(body.get("index", -1))
            game = _active_mines.get(player_id)
            if not game:
                return 400, {"ok": False, "error": "Нет активного раунда Mines."}
            if idx < 0 or idx >= 25 or idx in game["opened"]:
                return 400, {"ok": False, "error": "Некорректная клетка."}

            if idx in game["mines"]:
                all_mines = sorted(game["mines"])
                bet_lost = game["bet"]
                _active_mines.pop(player_id, None)
                pl["rounds"] = int(pl.get("rounds", 0)) + 1
                if pl.get("email") and pl["email"] in st.get("users", {}):
                    u = st["users"][pl["email"]]
                    u["balance"] = pl["balance"]
                    u["rounds"] = pl["rounds"]
                save_state(st)
                return 200, {
                    "ok": True,
                    "boom": True,
                    "mines": all_mines,
                    "delta": -bet_lost,
                    "balance": pl["balance"],
                }

            game["opened"].add(idx)
            safe_count = len(game["opened"])
            mult = _mines_next_mult(game["minesCount"], safe_count)
            game["mult"] = mult
            est = int(math.floor(game["bet"] * mult))
            save_state(st)
            return 200, {
                "ok": True,
                "boom": False,
                "mult": mult,
                "est": est,
                "balance": pl["balance"],
            }

        if path == "/api/games/mines/cashout":
            game = _active_mines.get(player_id)
            if not game or len(game["opened"]) == 0:
                return 400, {"ok": False, "error": "Откройте хотя бы одну безопасную клетку."}

            all_mines = sorted(game["mines"])
            payout = int(math.floor(game["bet"] * game["mult"]))
            _active_mines.pop(player_id, None)
            pl["balance"] = min(MAX_BALANCE, int(pl.get("balance", 0)) + payout)
            pl["rounds"] = int(pl.get("rounds", 0)) + 1
            pl["wins"] = int(pl.get("wins", 0)) + 1

            if pl.get("email") and pl["email"] in st.get("users", {}):
                u = st["users"][pl["email"]]
                u["balance"] = pl["balance"]
                u["rounds"] = pl["rounds"]
                u["wins"] = pl["wins"]

            if payout > game["bet"]:
                _push_live_event(st, pl.get("nick"), "Mines", f"забрал +{payout} BSK ({game['mult']:.2f}x) в Boss Mines", payout)
            save_state(st)
            return 200, {"ok": True, "payout": payout, "mines": all_mines, "balance": pl["balance"]}

        if path == "/api/games/crash/launch":
            bet = int(body.get("bet") or 0)
            auto_mult = float(body.get("autoMult") or 0.0)
            if bet <= 0 or bet > MAX_BALANCE:
                return 400, {"ok": False, "error": "Некорректная ставка."}
            if int(pl.get("balance", 0)) < bet:
                return 400, {"ok": False, "error": "Недостаточно BSK для ставки."}

            pl["balance"] = int(pl.get("balance", 0)) - bet
            if pl.get("email") and pl["email"] in st.get("users", {}):
                st["users"][pl["email"]]["balance"] = pl["balance"]

            r = random.random()
            if r < 0.45:
                planned_max = round(1.05 + random.random() * 0.85, 2)
            elif r < 0.85:
                planned_max = round(1.90 + random.random() * 2.10, 2)
            else:
                planned_max = round(4.00 + random.random() * 6.00, 2)

            _active_crash[player_id] = {
                "bet": bet,
                "plannedMax": planned_max,
                "autoMult": auto_mult,
                "settled": False,
            }
            save_state(st)
            return 200, {"ok": True, "plannedMax": planned_max, "balance": pl["balance"]}

        if path == "/api/games/crash/finish":
            game = _active_crash.get(player_id)
            if not game or game.get("settled"):
                return 400, {"ok": False, "error": "Раунд Crash уже завершён или не найден."}

            game["settled"] = True
            _active_crash.pop(player_id, None)
            won = bool(body.get("won"))
            req_mult = float(body.get("mult") or 1.0)
            pl["rounds"] = int(pl.get("rounds", 0)) + 1

            payout = 0
            used_mult = min(req_mult, float(game["plannedMax"]))
            if won:
                auto_m = float(game.get("autoMult") or 0.0)
                if auto_m >= 1.05 and auto_m < used_mult:
                    used_mult = auto_m
                used_mult = max(1.01, round(used_mult, 2))
                payout = int(math.floor(game["bet"] * used_mult))
                pl["balance"] = min(MAX_BALANCE, int(pl.get("balance", 0)) + payout)
                pl["wins"] = int(pl.get("wins", 0)) + 1
                _push_live_event(st, pl.get("nick"), "Crash", f"забрал +{payout} BSK на {used_mult:.2f}x в Royal Crash", payout)

            if pl.get("email") and pl["email"] in st.get("users", {}):
                u = st["users"][pl["email"]]
                u["balance"] = pl["balance"]
                u["rounds"] = pl["rounds"]
                u["wins"] = pl["wins"]

            save_state(st)
            return 200, {
                "ok": True,
                "won": won,
                "mult": used_mult,
                "payout": payout,
                "balance": pl["balance"],
            }

        if path == "/api/games/crash/bet":
            live, changed = _ensure_crash_cycle(st)
            if live.get("phase") != "betting":
                if changed:
                    save_state(st)
                return 400, {"ok": False, "error": "Приём ставок закрыт — дождитесь нового 30-секундного цикла.", "crash": _build_crash_snapshot(st, player_id)}

            bets_map = live.setdefault("bets", {})
            if player_id in bets_map:
                if changed:
                    save_state(st)
                return 400, {"ok": False, "error": "Ставка в этом раунде уже принята.", "crash": _build_crash_snapshot(st, player_id)}

            bet = int(body.get("bet") or 0)
            auto_mult = float(body.get("autoMult") or 0.0)
            if bet <= 0 or bet > MAX_BALANCE:
                return 400, {"ok": False, "error": "Некорректная ставка."}
            if int(pl.get("balance", 0)) < bet:
                return 400, {"ok": False, "error": "Недостаточно BSK для ставки."}

            pl["balance"] = int(pl.get("balance", 0)) - bet
            pl["rounds"] = int(pl.get("rounds", 0)) + 1
            if pl.get("email") and pl["email"] in st.get("users", {}):
                st["users"][pl["email"]]["balance"] = pl["balance"]
                st["users"][pl["email"]]["rounds"] = pl["rounds"]

            bets_map[player_id] = {
                "nick": pl.get("nick") or "Player",
                "bet": bet,
                "autoMult": round(auto_mult, 2) if auto_mult >= 1.05 else 0.0,
                "cashedOut": False,
                "cashoutMult": None,
                "payout": 0,
            }
            save_state(st)
            return 200, {"ok": True, "balance": pl["balance"], "crash": _build_crash_snapshot(st, player_id)}

        if path == "/api/games/crash/cashout":
            live, changed = _ensure_crash_cycle(st)
            if live.get("phase") != "flying":
                if changed:
                    save_state(st)
                return 400, {"ok": False, "error": "Забрать выигрыш можно только во время полёта ракеты.", "crash": _build_crash_snapshot(st, player_id)}

            bets_map = live.setdefault("bets", {})
            b = bets_map.get(player_id)
            if not isinstance(b, dict) or b.get("cashedOut"):
                if changed:
                    save_state(st)
                return 400, {"ok": False, "error": "У вас нет активной ставки в текущем раунде.", "crash": _build_crash_snapshot(st, player_id)}

            snap_now = _build_crash_snapshot(st, player_id)
            used_mult = max(1.01, round(float(snap_now.get("multiplier") or 1.01), 2))
            auto_m = float(b.get("autoMult") or 0.0)
            if auto_m >= 1.05 and auto_m < used_mult:
                used_mult = round(auto_m, 2)

            payout = int(math.floor(int(b.get("bet") or 0) * used_mult))
            b["cashedOut"] = True
            b["cashoutMult"] = used_mult
            b["payout"] = payout

            pl["balance"] = min(MAX_BALANCE, int(pl.get("balance", 0)) + payout)
            pl["wins"] = int(pl.get("wins", 0)) + 1
            if pl.get("email") and pl["email"] in st.get("users", {}):
                u = st["users"][pl["email"]]
                u["balance"] = pl["balance"]
                u["wins"] = pl["wins"]

            _push_live_event(st, pl.get("nick"), "Crash", f"забрал +{payout} BSK на {used_mult:.2f}x в Royal Crash", payout)
            save_state(st)
            return 200, {
                "ok": True,
                "mult": used_mult,
                "payout": payout,
                "balance": pl["balance"],
                "crash": _build_crash_snapshot(st, player_id),
            }

        if path == "/api/games/crash/bet":
            live, changed = _ensure_crash_cycle(st)
            if live.get("phase") != "betting":
                if changed:
                    save_state(st)
                return 400, {"ok": False, "error": "Приём ставок закрыт — дождитесь нового 30-секундного цикла.", "crash": _build_crash_snapshot(st, player_id)}

            bets_map = live.setdefault("bets", {})
            if player_id in bets_map:
                if changed:
                    save_state(st)
                return 400, {"ok": False, "error": "Ставка в этом раунде уже принята.", "crash": _build_crash_snapshot(st, player_id)}

            bet = int(body.get("bet") or 0)
            auto_mult = float(body.get("autoMult") or 0.0)
            if bet <= 0 or bet > MAX_BALANCE:
                return 400, {"ok": False, "error": "Некорректная ставка."}
            if int(pl.get("balance", 0)) < bet:
                return 400, {"ok": False, "error": "Недостаточно BSK для ставки."}

            pl["balance"] = int(pl.get("balance", 0)) - bet
            pl["rounds"] = int(pl.get("rounds", 0)) + 1
            if pl.get("email") and pl["email"] in st.get("users", {}):
                st["users"][pl["email"]]["balance"] = pl["balance"]
                st["users"][pl["email"]]["rounds"] = pl["rounds"]

            bets_map[player_id] = {
                "nick": pl.get("nick") or "Player",
                "bet": bet,
                "autoMult": round(auto_mult, 2) if auto_mult >= 1.05 else 0.0,
                "cashedOut": False,
                "cashoutMult": None,
                "payout": 0,
            }
            save_state(st)
            return 200, {"ok": True, "balance": pl["balance"], "crash": _build_crash_snapshot(st, player_id)}

        if path == "/api/games/crash/cashout":
            live, changed = _ensure_crash_cycle(st)
            if live.get("phase") != "flying":
                if changed:
                    save_state(st)
                return 400, {"ok": False, "error": "Забрать выигрыш можно только во время полёта ракеты.", "crash": _build_crash_snapshot(st, player_id)}

            bets_map = live.setdefault("bets", {})
            b = bets_map.get(player_id)
            if not isinstance(b, dict) or b.get("cashedOut"):
                if changed:
                    save_state(st)
                return 400, {"ok": False, "error": "У вас нет активной ставки в текущем раунде.", "crash": _build_crash_snapshot(st, player_id)}

            snap_now = _build_crash_snapshot(st, player_id)
            used_mult = max(1.01, round(float(snap_now.get("multiplier") or 1.01), 2))
            auto_m = float(b.get("autoMult") or 0.0)
            if auto_m >= 1.05 and auto_m < used_mult:
                used_mult = round(auto_m, 2)

            payout = int(math.floor(int(b.get("bet") or 0) * used_mult))
            b["cashedOut"] = True
            b["cashoutMult"] = used_mult
            b["payout"] = payout

            pl["balance"] = min(MAX_BALANCE, int(pl.get("balance", 0)) + payout)
            pl["wins"] = int(pl.get("wins", 0)) + 1
            if pl.get("email") and pl["email"] in st.get("users", {}):
                u = st["users"][pl["email"]]
                u["balance"] = pl["balance"]
                u["wins"] = pl["wins"]

            _push_live_event(st, pl.get("nick"), "Crash", f"забрал +{payout} BSK на {used_mult:.2f}x в Royal Crash", payout)
            save_state(st)
            return 200, {
                "ok": True,
                "mult": used_mult,
                "payout": payout,
                "balance": pl["balance"],
                "crash": _build_crash_snapshot(st, player_id),
            }

        if path == "/api/games/cases/open":
            case_id = str(body.get("caseId") or "mythic").strip().lower()
            c_def = CASES_SERVER_DEFS.get(case_id) or CASES_SERVER_DEFS["mythic"]
            count = int(body.get("count") or 1)
            if count not in (1, 3, 4, 5):
                count = 1
            unit_price = int(c_def["price"])
            total_cost = unit_price * count
            if int(pl.get("balance", 0)) < total_cost:
                return 400, {"ok": False, "error": f"Недостаточно BSK для открытия ({total_cost} BSK)."}

            pl["balance"] = max(0, int(pl.get("balance", 0)) - total_cost)
            pl["rounds"] = int(pl.get("rounds") or 0) + count
            pl["lastActive"] = int(_now())
            if session_user:
                session_user["balance"] = pl["balance"]
                session_user["rounds"] = pl["rounds"]

            pool = c_def["items"]
            total_w = sum(int(it.get("weight", 1)) for it in pool) or 1
            rolls = []
            total_payout = 0
            best_drop = None
            for _ in range(count):
                r_num = secrets.randbelow(total_w)
                acc = 0
                won_idx = 0
                for idx_i, it in enumerate(pool):
                    acc += int(it.get("weight", 1))
                    if r_num < acc:
                        won_idx = idx_i
                        break
                chosen = dict(pool[won_idx])
                bsk_val = int(chosen.get("bsk", 0))
                total_payout += bsk_val
                if best_drop is None or bsk_val > int(best_drop.get("bsk", 0)):
                    best_drop = chosen
                rolls.append({
                    "wonIndex": won_idx,
                    "wonItem": chosen,
                    "payout": bsk_val,
                })

            pl["balance"] = max(0, min(MAX_BALANCE, int(pl.get("balance", 0)) + total_payout))
            if total_payout > 0:
                pl["wins"] = int(pl.get("wins") or 0) + 1
            if session_user:
                session_user["balance"] = pl["balance"]
                session_user["wins"] = pl["wins"]

            if best_drop and int(best_drop.get("bsk", 0)) >= 5000:
                _push_live_event(
                    st,
                    pl.get("nick", "Игрок"),
                    "Boss Cases",
                    f"выбил {best_drop.get('label')} ({str(best_drop.get('rarity', '')).upper()}) из кейса!",
                    int(best_drop.get("bsk", 0)),
                )
            save_state(st)
            return 200, {
                "ok": True,
                "caseId": case_id,
                "count": count,
                "cost": total_cost,
                "payout": total_payout,
                "delta": total_payout - total_cost,
                "results": rolls,
                "balance": pl["balance"],
            }

        if path == "/api/games/tower/start":
            bet = int(body.get("bet") or 0)
            if bet < 1 or bet > MAX_BALANCE:
                return 400, {"ok": False, "error": "Некорректная ставка."}
            if int(pl.get("balance", 0)) < bet:
                return 400, {"ok": False, "error": "Недостаточно BSK для ставки."}
            pl["balance"] = max(0, int(pl.get("balance", 0)) - bet)
            pl["rounds"] = int(pl.get("rounds") or 0) + 1
            pl["lastActive"] = int(_now())
            if session_user:
                session_user["balance"] = pl["balance"]
                session_user["rounds"] = pl["rounds"]
            # Pick 1 trap column (0..2) per floor (0..7)
            traps = [secrets.randbelow(3) for _ in range(len(TOWER_MULTS))]
            _TOWER_GAMES[player_id] = {
                "bet": bet,
                "floor": 0,
                "mult": 1.0,
                "traps": traps,
            }
            save_state(st)
            return 200, {
                "ok": True,
                "bet": bet,
                "floor": 0,
                "mult": 1.0,
                "balance": pl["balance"],
            }

        if path == "/api/games/tower/step":
            tg = _TOWER_GAMES.get(player_id)
            if not isinstance(tg, dict):
                return 400, {"ok": False, "error": "Активный раунд Башни не найден. Нажмите «Начать»."}
            col = int(body.get("col", -1))
            if col not in (0, 1, 2):
                return 400, {"ok": False, "error": "Выберите ячейку (0, 1 или 2)."}
            cur_floor = int(tg.get("floor", 0))
            traps = tg.get("traps") or []
            if cur_floor < 0 or cur_floor >= len(TOWER_MULTS) or len(traps) != len(TOWER_MULTS):
                _TOWER_GAMES.pop(player_id, None)
                save_state(st)
                return 400, {"ok": False, "error": "Состояние Башни сброшено. Начните новый раунд."}
            if col == int(traps[cur_floor]):
                _TOWER_GAMES.pop(player_id, None)
                save_state(st)
                return 200, {
                    "ok": True,
                    "boom": True,
                    "floor": cur_floor + 1,
                    "trapCol": int(traps[cur_floor]),
                    "balance": pl["balance"],
                }
            new_floor = cur_floor + 1
            new_mult = float(TOWER_MULTS[cur_floor])
            tg["floor"] = new_floor
            tg["mult"] = new_mult
            finished_top = new_floor >= len(TOWER_MULTS)
            if finished_top:
                _TOWER_GAMES.pop(player_id, None)
                bet = int(tg["bet"])
                payout = int(round(bet * new_mult))
                pl["balance"] = max(0, min(MAX_BALANCE, int(pl.get("balance", 0)) + payout))
                pl["wins"] = int(pl.get("wins") or 0) + 1
                pl["lastActive"] = int(_now())
                if session_user:
                    session_user["balance"] = pl["balance"]
                    session_user["wins"] = pl["wins"]
                if payout >= 200:
                    _push_live_event(st, pl.get("nick", "Игрок"), "Royal Tower", f"покорил вершину Башни на {new_mult:.2f}x (+{payout} BSK)!", payout)
                save_state(st)
                return 200, {
                    "ok": True,
                    "boom": False,
                    "finishedTop": True,
                    "floor": new_floor,
                    "mult": new_mult,
                    "payout": payout,
                    "delta": payout - bet,
                    "balance": pl["balance"],
                }
            save_state(st)
            return 200, {
                "ok": True,
                "boom": False,
                "finishedTop": False,
                "floor": new_floor,
                "mult": new_mult,
                "balance": pl["balance"],
            }

        if path == "/api/games/tower/cashout":
            tg = _TOWER_GAMES.pop(player_id, None)
            if not isinstance(tg, dict) or int(tg.get("floor", 0)) <= 0:
                return 400, {"ok": False, "error": "Сначала пройдите хотя бы 1 этаж Башни."}
            bet = int(tg["bet"])
            mult = float(tg["mult"])
            payout = int(round(bet * mult))
            pl["balance"] = max(0, min(MAX_BALANCE, int(pl.get("balance", 0)) + payout))
            pl["wins"] = int(pl.get("wins") or 0) + 1
            pl["lastActive"] = int(_now())
            if session_user:
                session_user["balance"] = pl["balance"]
                session_user["wins"] = pl["wins"]
            if payout >= 200:
                _push_live_event(st, pl.get("nick", "Игрок"), "Royal Tower", f"забрал +{payout} BSK на {mult:.2f}x в Башне!", payout)
            save_state(st)
            return 200, {
                "ok": True,
                "payout": payout,
                "mult": mult,
                "delta": payout - bet,
                "balance": pl["balance"],
            }

        if path == "/api/games/vault/start":
            bet = int(body.get("bet") or 0)
            vault_count = int(body.get("vaultCount") or 4)
            if vault_count not in (3, 4, 5):
                vault_count = 4
            if bet < 1 or bet > MAX_BALANCE:
                return 400, {"ok": False, "error": "Некорректная ставка."}
            if int(pl.get("balance", 0)) < bet:
                return 400, {"ok": False, "error": "Недостаточно BSK для ставки."}

            pl["balance"] = max(0, int(pl.get("balance", 0)) - bet)
            pl["rounds"] = int(pl.get("rounds") or 0) + 1
            pl["lastActive"] = int(_now())
            if session_user:
                session_user["balance"] = pl["balance"]
                session_user["rounds"] = pl["rounds"]

            step_mults = list(VAULT_CURVES.get(vault_count, VAULT_CURVES[4]))

            _VAULT_GAMES[player_id] = {
                "bet": bet,
                "vaultCount": vault_count,
                "step": 0,
                "mult": 1.0,
                "stepMults": step_mults,
                "opened": [],
            }
            save_state(st)
            return 200, {
                "ok": True,
                "bet": bet,
                "vaultCount": vault_count,
                "step": 0,
                "maxSteps": len(step_mults),
                "mult": 1.0,
                "stepMults": step_mults,
                "balance": pl["balance"],
            }

        if path == "/api/games/vault/pick":
            vg = _VAULT_GAMES.get(player_id)
            if not vg:
                return 400, {"ok": False, "error": "Активный взлом сейфа не найден. Начните раунд."}
            v_count = int(vg["vaultCount"])
            cell_idx = int(body.get("cell") if body.get("cell") is not None else -1)
            if cell_idx < 0 or cell_idx >= v_count:
                return 400, {"ok": False, "error": "Неверная ячейка сейфа."}

            bet = int(vg["bet"])
            step_mults = vg["stepMults"]
            cur_step = int(vg["step"])

            # Fresh secret alarm cell & jackpot cell for this stage
            alarm_cell = random.randint(0, v_count - 1)
            jackpot_candidates = [i for i in range(v_count) if i != alarm_cell]
            jackpot_cell = random.choice(jackpot_candidates) if jackpot_candidates else -1

            if cell_idx == alarm_cell:
                _VAULT_GAMES.pop(player_id, None)
                save_state(st)
                return 200, {
                    "ok": True,
                    "alarm": True,
                    "picked": cell_idx,
                    "alarmCell": alarm_cell,
                    "jackpotCell": jackpot_cell,
                    "step": cur_step,
                    "delta": -bet,
                    "balance": pl["balance"],
                }

            new_step = cur_step + 1
            base_mult = float(step_mults[min(new_step - 1, len(step_mults) - 1)])
            is_jackpot_hit = (cell_idx == jackpot_cell and random.random() < 0.35)
            new_mult = round(base_mult + (0.75 if is_jackpot_hit else 0.0), 2)
            vg["step"] = new_step
            vg["mult"] = new_mult

            payout = int(round(bet * new_mult))
            finished_all = new_step >= len(step_mults)
            if finished_all:
                _VAULT_GAMES.pop(player_id, None)
                pl["balance"] = max(0, min(MAX_BALANCE, int(pl.get("balance", 0)) + payout))
                pl["wins"] = int(pl.get("wins") or 0) + 1
                if session_user:
                    session_user["balance"] = pl["balance"]
                    session_user["wins"] = pl["wins"]
                _push_live_event(st, pl.get("nick", "Игрок"), "Royal Vault", f"взломал Сейф Босса ({new_mult:.2f}x) и вынес +{payout} BSK!", payout)
                save_state(st)

            return 200, {
                "ok": True,
                "alarm": False,
                "jackpot": is_jackpot_hit,
                "picked": cell_idx,
                "alarmCell": alarm_cell,
                "jackpotCell": jackpot_cell,
                "step": new_step,
                "maxSteps": len(step_mults),
                "mult": new_mult,
                "payout": payout,
                "delta": payout - bet,
                "finishedAll": finished_all,
                "balance": pl["balance"],
            }

        if path == "/api/games/vault/cashout":
            vg = _VAULT_GAMES.pop(player_id, None)
            if not vg or int(vg.get("step", 0)) <= 0:
                return 400, {"ok": False, "error": "Сначала вскройте хотя бы 1 сейф."}
            bet = int(vg["bet"])
            mult = float(vg["mult"])
            payout = int(round(bet * mult))
            pl["balance"] = max(0, min(MAX_BALANCE, int(pl.get("balance", 0)) + payout))
            pl["wins"] = int(pl.get("wins") or 0) + 1
            pl["lastActive"] = int(_now())
            if session_user:
                session_user["balance"] = pl["balance"]
                session_user["wins"] = pl["wins"]
            if payout >= 200:
                _push_live_event(st, pl.get("nick", "Игрок"), "Royal Vault", f"вынес +{payout} BSK на {mult:.2f}x из Сейфа Босса!", payout)
            save_state(st)
            return 200, {
                "ok": True,
                "payout": payout,
                "mult": mult,
                "delta": payout - bet,
                "balance": pl["balance"],
            }

        if path == "/api/games/slots":
            bet = int(body.get("bet") or 0)
            if bet <= 0 or bet > MAX_BALANCE:
                return 400, {"ok": False, "error": "Некорректная ставка."}
            if int(pl.get("balance", 0)) < bet:
                return 400, {"ok": False, "error": "Недостаточно BSK для ставки."}

            pl["balance"] = int(pl.get("balance", 0)) - bet
            pl["rounds"] = int(pl.get("rounds", 0)) + 1

            slot_symbols = [
                {"id": "cherry", "icon": "🍒", "label": "Cherry", "weight": 34},
                {"id": "lemon", "icon": "🍋", "label": "Lemon", "weight": 26},
                {"id": "diamond", "icon": "💎", "label": "Diamond", "weight": 18},
                {"id": "crown", "icon": "👑", "label": "Crown", "weight": 12},
                {"id": "seven", "icon": "7️⃣", "label": "Royal 7", "weight": 7},
                {"id": "jackpot", "icon": "🔥", "label": "Boss Fire", "weight": 3},
            ]
            payout_table = {
                "cherry": 2.0,
                "lemon": 3.0,
                "diamond": 5.0,
                "crown": 8.0,
                "seven": 15.0,
                "jackpot": 35.0,
            }

            total_w = sum(s["weight"] for s in slot_symbols)

            def _spin_one() -> dict:
                roll_w = random.uniform(0, total_w)
                acc_w = 0.0
                for sym in slot_symbols:
                    acc_w += float(sym["weight"])
                    if roll_w <= acc_w:
                        return sym
                return slot_symbols[0]

            reels = [_spin_one(), _spin_one(), _spin_one()]
            ids = [r["id"] for r in reels]

            won = False
            mult = 0.0
            win_kind = "none"

            if ids[0] == ids[1] == ids[2]:
                won = True
                mult = payout_table.get(ids[0], 2.0)
                win_kind = "triple"
            elif ids[0] == ids[1] or ids[1] == ids[2] or ids[0] == ids[2]:
                pair_id = ids[0] if ids[0] == ids[1] else (ids[1] if ids[1] == ids[2] else ids[0])
                pair_mults = {
                    "cherry": 1.2,
                    "lemon": 1.3,
                    "diamond": 1.5,
                    "crown": 2.0,
                    "seven": 3.0,
                    "jackpot": 5.0,
                }
                won = True
                mult = pair_mults.get(pair_id, 1.2)
                win_kind = "pair"

            payout = int(math.floor(bet * mult)) if won else 0
            if won and payout > 0:
                pl["balance"] = min(MAX_BALANCE, int(pl.get("balance", 0)) + payout)
                pl["wins"] = int(pl.get("wins", 0)) + 1
                combo_txt = "".join(r["icon"] for r in reels)
                _push_live_event(
                    st,
                    _sanitize_public_nick(pl.get("nick")),
                    "Slots",
                    f"выбил {combo_txt} и забрал +{payout} BSK ({mult:.2f}x) в Royal Slots",
                    payout,
                )

            if pl.get("email") and pl["email"] in st.get("users", {}):
                u = st["users"][pl["email"]]
                u["balance"] = pl["balance"]
                u["rounds"] = pl["rounds"]
                u["wins"] = pl["wins"]

            save_state(st)
            return 200, {
                "ok": True,
                "reels": [{"id": r["id"], "icon": r["icon"], "label": r["label"]} for r in reels],
                "won": won,
                "winKind": win_kind,
                "mult": mult,
                "payout": payout,
                "delta": payout - bet,
                "balance": pl["balance"],
            }

        if path == "/api/games/hilo/start":
            bet = int(body.get("bet") or 0)
            if bet < 1 or bet > MAX_BALANCE:
                return 400, {"ok": False, "error": "Некорректная ставка."}
            if int(pl.get("balance", 0)) < bet:
                return 400, {"ok": False, "error": "Недостаточно BSK для ставки."}
            ranks = [
                {"label": "2", "val": 2}, {"label": "3", "val": 3}, {"label": "4", "val": 4},
                {"label": "5", "val": 5}, {"label": "6", "val": 6}, {"label": "7", "val": 7},
                {"label": "8", "val": 8}, {"label": "9", "val": 9}, {"label": "10", "val": 10},
                {"label": "J", "val": 11}, {"label": "Q", "val": 12}, {"label": "K", "val": 13}, {"label": "A", "val": 14},
            ]
            suits = ["♠", "♥", "♦", "♣"]
            r = random.choice(ranks)
            card = {"label": r["label"], "val": r["val"], "suit": random.choice(suits)}
            pl["balance"] = max(0, min(MAX_BALANCE, int(pl.get("balance", 0)) - bet))
            pl["rounds"] = int(pl.get("rounds") or 0) + 1
            pl["hiloSession"] = {"bet": bet, "mult": 1.0, "card": card}
            pl["lastActive"] = int(_now())
            if user_obj is not None:
                user_obj["balance"] = pl["balance"]
                user_obj["rounds"] = pl["rounds"]
            save_state(st)
            return 200, {"ok": True, "card": card, "mult": 1.0, "balance": pl["balance"]}

        if path == "/api/games/hilo/guess":
            sess = pl.get("hiloSession")
            if not isinstance(sess, dict) or not sess.get("card"):
                return 400, {"ok": False, "error": "Нет активного раунда Hi-Lo."}
            direction = str(body.get("direction") or "").strip().lower()
            if direction not in ("high", "low"):
                return 400, {"ok": False, "error": "Укажите направление (high или low)."}
            ranks = [
                {"label": "2", "val": 2}, {"label": "3", "val": 3}, {"label": "4", "val": 4},
                {"label": "5", "val": 5}, {"label": "6", "val": 6}, {"label": "7", "val": 7},
                {"label": "8", "val": 8}, {"label": "9", "val": 9}, {"label": "10", "val": 10},
                {"label": "J", "val": 11}, {"label": "Q", "val": 12}, {"label": "K", "val": 13}, {"label": "A", "val": 14},
            ]
            suits = ["♠", "♥", "♦", "♣"]
            prev_val = int(sess["card"]["val"])
            r = random.choice(ranks)
            next_card = {"label": r["label"], "val": r["val"], "suit": random.choice(suits)}
            won_step = (int(next_card["val"]) >= prev_val) if direction == "high" else (int(next_card["val"]) <= prev_val)
            bet = int(sess.get("bet") or 0)
            if won_step:
                new_mult = round(float(sess.get("mult") or 1.0) * 1.35, 2)
                pl["hiloSession"] = {"bet": bet, "mult": new_mult, "card": next_card}
                pl["lastActive"] = int(_now())
                save_state(st)
                return 200, {"ok": True, "wonStep": True, "card": next_card, "mult": new_mult, "balance": pl["balance"]}
            pl.pop("hiloSession", None)
            pl["lastActive"] = int(_now())
            save_state(st)
            return 200, {"ok": True, "wonStep": False, "card": next_card, "lost": bet, "balance": pl["balance"]}

        if path == "/api/games/hilo/cashout":
            sess = pl.get("hiloSession")
            if not isinstance(sess, dict) or not sess.get("card"):
                return 400, {"ok": False, "error": "Нет активного раунда Hi-Lo для вывода."}
            bet = int(sess.get("bet") or 0)
            mult = float(sess.get("mult") or 1.0)
            if mult <= 1.0:
                return 400, {"ok": False, "error": "Сначала угадайте хотя бы один ход."}
            payout = max(1, int(bet * mult))
            pl.pop("hiloSession", None)
            pl["balance"] = max(0, min(MAX_BALANCE, int(pl.get("balance", 0)) + payout))
            pl["wins"] = int(pl.get("wins") or 0) + 1
            pl["lastActive"] = int(_now())
            if user_obj is not None:
                user_obj["balance"] = pl["balance"]
                user_obj["wins"] = pl["wins"]
            if payout >= 500:
                _push_live_event(st, _sanitize_public_nick(pl.get("nick")), "Royal Hi-Lo", f"забрал {payout} BSK ({mult:.2f}x) в Royal Hi-Lo!", payout)
            save_state(st)
            return 200, {"ok": True, "payout": payout, "profit": payout - bet, "mult": mult, "balance": pl["balance"]}

        return 404, {"ok": False, "error": "Маршрут не найден."}


def handle_api_post(path: str, body: dict, headers: dict | None = None) -> tuple[int, dict]:
    try:
        if not isinstance(body, dict):
            body = {}
        return _handle_api_post_inner(path, body, headers)
    except Exception as exc:
        return 500, {"ok": False, "error": f"Внутренняя ошибка сервера: {exc}"}


def handle_api_get(path: str, query_params: dict, headers: dict | None = None) -> tuple[int, dict]:
    headers = headers or {}
    req_token = str((query_params.get("token") or [None])[0] or headers.get("X-Session-Token") or headers.get("x-session-token") or "").strip()
    with _state_lock:
        st = _load_state_unlocked()

        if path == "/api/games/crash/state":
            player_id = str((query_params.get("playerId") or ["Guest_anon"])[0]).strip()[:80]
            session_user = _resolve_session_user(st, req_token)
            if session_user and (not player_id or player_id.startswith("Guest_")):
                player_id = f"{session_user['nick']} ({session_user['email']})"
            snap = _build_crash_snapshot(st, player_id)
            save_state(st)
            return 200, {"ok": True, "crash": snap}

        if path == "/api/games/crash/state":
            player_id = str((query_params.get("playerId") or ["Guest_anon"])[0]).strip()[:80]
            session_user = _resolve_session_user(st, req_token)
            if session_user and (not player_id or player_id.startswith("Guest_")):
                player_id = f"{session_user['nick']} ({session_user['email']})"
            snap = _build_crash_snapshot(st, player_id)
            save_state(st)
            return 200, {"ok": True, "crash": snap}

        if path == "/api/sync":
            player_id = str((query_params.get("playerId") or ["Guest_anon"])[0]).strip()[:80]
            session_user = _resolve_session_user(st, req_token)
            if session_user and (not player_id or player_id.startswith("Guest_")):
                player_id = f"{session_user['nick']} ({session_user['email']})"

            pl = get_or_create_player(st, player_id)
            if session_user:
                pl = _sync_player_with_user(st, player_id, session_user)

            now_ts = int(_now())
            real_online = sum(
                1 for p in st.get("players", {}).values()
                if isinstance(p, dict) and (now_ts - int(p.get("lastActive", 0))) <= 25
            )
            pl_clean_nick = _sanitize_public_nick(pl.get("nick") or (session_user.get("nick") if session_user else None)).lower()
            pl_clean_email = str(pl.get("email") or (session_user.get("email") if session_user else "") or "").strip().lower()
            orders_list = [
                o for o in st.get("orders", {}).values()
                if isinstance(o, dict) and (
                    o.get("playerId") == player_id
                    or (pl_clean_email and str(o.get("targetEmail") or "").strip().lower() == pl_clean_email)
                    or (pl_clean_nick and _sanitize_public_nick(o.get("playerId")).lower() == pl_clean_nick)
                )
            ]
            is_banned = bool(pl.get("banned")) or bool(session_user and session_user.get("banned"))
            ban_reason = (session_user or pl).get("banReason") or "Аккаунт заблокирован навсегда за нарушение правил."
            save_state(st)
            return 200, {
                "ok": True,
                "authenticated": bool(session_user),
                "banned": is_banned,
                "banReason": ban_reason if is_banned else "",
                "user": ({"email": session_user["email"], "nick": session_user["nick"]} if session_user else None),
                "balance": pl["balance"],
                "welcomeClaimed": pl["welcomeClaimed"],
                "totalDepositedBsk": pl["totalDepositedBsk"],
                "rounds": pl["rounds"],
                "wins": pl["wins"],
                "orders": orders_list,
                "leaderboard": build_real_leaderboard(st, limit=10),
                "liveFeed": st.get("liveFeed", [])[:12],
                "realOnline": max(1, real_online),
                "siteMode": st.get("siteMode", "open"),
                "siteNotice": st.get("siteNotice", ""),
                "crash": _build_crash_snapshot(st, player_id),
                "crash": _build_crash_snapshot(st, player_id),
            }

        return 404, {"ok": False, "error": "Неизвестный GET-маршрут."}


class BossRoyalHandler(SimpleHTTPRequestHandler):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=str(BASE_DIR), **kwargs)

    def _client_ip(self) -> str:
        xff = self.headers.get("X-Forwarded-For", "")
        if xff:
            return xff.split(",")[0].strip()
        return self.client_address[0] if self.client_address else "unknown"

    def _send_json(self, code: int, payload: dict) -> None:
        raw = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "SAMEORIGIN")
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "Content-Type, X-Session-Token")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
        self.end_headers()
        self.wfile.write(raw)

    def do_OPTIONS(self) -> None:
        self.send_response(204)
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "Content-Type, X-Session-Token")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
        self.end_headers()

    def do_GET(self) -> None:
        ip = self._client_ip()
        if not allow_request(ip):
            self._send_json(429, {"ok": False, "error": "Слишком много запросов. Подождите немного."})
            return

        parsed = urlparse(self.path)
        path = parsed.path

        if path.startswith("/api/"):
            code, data = handle_api_get(path, parse_qs(parsed.query), dict(self.headers))
            self._send_json(code, data)
            return

        if path in (
            "/",
            "/index.html",
            "/BossRoyal-v8_4.html",
            "/BossRoyal-v8_9_2.html",
            "/BossRoyal-v8_9_3.html",
            "/BossRoyal-v8_9_4.html",
            "/BossRoyal-v8_9_4_2.html",
            "/BossRoyal-v8_9_4_3.html",
            "/BossRoyal-v8_9_4_4.html",
            "/BossRoyal-v8_9_4_5.html",
            "/BossRoyal-v8_9_4_6.html",
            "/BossRoyal-v8_4_3_4_2_2.html",
        ):
            if not HTML_FILE.exists():
                self.send_error(404, "BossRoyal HTML not found")
                return
            content = HTML_FILE.read_bytes()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(content)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(content)
            return

        if path == "/favicon.png":
            if FAVICON_FILE.exists():
                data = FAVICON_FILE.read_bytes()
                self.send_response(200)
                self.send_header("Content-Type", "image/png")
                self.send_header("Content-Length", str(len(data)))
                self.send_header("Cache-Control", "public, max-age=3600")
                self.end_headers()
                self.wfile.write(data)
                return

        super().do_GET()

    def do_POST(self) -> None:
        ip = self._client_ip()
        if not allow_request(ip):
            self._send_json(429, {"ok": False, "error": "Слишком много запросов. Подождите немного."})
            return

        parsed = urlparse(self.path)
        length = int(self.headers.get("Content-Length") or "0")
        if length <= 0 or length > 1_000_000:
            self._send_json(400, {"ok": False, "error": "Некорректный размер запроса."})
            return

        try:
            raw = self.rfile.read(length)
            body = json.loads(raw.decode("utf-8"))
            if not isinstance(body, dict):
                body = {}
        except Exception:
            self._send_json(400, {"ok": False, "error": "Невалидный JSON."})
            return

        code, data = handle_api_post(parsed.path, body, dict(self.headers))
        self._send_json(code, data)

    def log_message(self, fmt: str, *args) -> None:
        return


def main() -> None:
    with _state_lock:
        st = _load_state_unlocked()
        save_state(st)

    poller = threading.Thread(target=_tg_polling_loop, daemon=True)
    poller.start()

    server = ThreadingHTTPServer((HOST, PORT), BossRoyalHandler)
    print(f"BOSS ROYAL server running on http://{HOST}:{PORT} | HTML={HTML_FILE.name} | DB={STATE_FILE} | users={len(st.get('users', {}))}")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
