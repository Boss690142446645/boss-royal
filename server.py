import hashlib
import hmac
import json
import math
import os
import random
import secrets
import threading
import time
import urllib.error
import urllib.request
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse

BASE_DIR = Path(__file__).resolve().parent
STATE_FILE = BASE_DIR / "bossroyal_server_state.json"
HTML_FILE = BASE_DIR / "BossRoyal-v8_4.html"
FAVICON_FILE = BASE_DIR / "favicon.png"

HOST = os.environ.get("BR_HOST", "0.0.0.0")
PORT = int(os.environ.get("PORT") or os.environ.get("BR_PORT") or "8080")

TG_BOT_TOKEN = os.environ.get("TG_BOT_TOKEN", "").strip()
TG_ADMIN_ID = str(os.environ.get("TG_ADMIN_ID", "")).strip()

if not TG_BOT_TOKEN or not TG_ADMIN_ID:
    raise RuntimeError(
        "Set TG_BOT_TOKEN and TG_ADMIN_ID in environment variables before starting server.py"
    )

MAX_BALANCE = 10_000_000
MIN_WITHDRAW_BSK = 300
WITHDRAW_FEE_RATE = 0.05
RED_NUMBERS = {1, 3, 5, 7, 9, 12, 14, 16, 18, 19, 21, 23, 25, 27, 30, 32, 34, 36}

RATE_LIMIT_WINDOW = 10.0
RATE_LIMIT_MAX = 40
_rate_buckets: dict[str, list[float]] = {}

LOGIN_FAIL_WINDOW = 300.0
LOGIN_FAIL_MAX = 8
LOGIN_LOCK_SECONDS = 120.0
_login_failures: dict[str, list[float]] = {}
_login_locks: dict[str, float] = {}

ORDER_COOLDOWN_SECONDS = 25.0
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


def _now() -> float:
    return time.time()


def _hash_password(password: str, salt: str) -> str:
    dk = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), salt.encode("utf-8"), 150_000)
    return dk.hex()


def _default_player(player_id: str, nick: str | None = None, email: str | None = None) -> dict:
    clean_nick = (nick or player_id or "Player").strip()[:24] or "Player"
    return {
        "playerId": player_id,
        "nick": clean_nick,
        "email": (email or "").lower(),
        "balance": 0,
        "welcomeClaimed": False,
        "totalDepositedBsk": 0,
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


def load_state() -> dict:
    with _state_lock:
        return _load_state_unlocked()


def _load_state_unlocked() -> dict:
    if not STATE_FILE.exists():
        st = _default_state()
        save_state(st)
        return st
    try:
        raw = json.loads(STATE_FILE.read_text(encoding="utf-8"))
        if not isinstance(raw, dict):
            return _default_state()
        base = _default_state()
        base.update(raw)
        if not base.get("secretKey"):
            base["secretKey"] = secrets.token_hex(32)
        if base.get("siteMode") not in ("open", "maintenance", "updating"):
            base["siteMode"] = "open"
        return base
    except Exception:
        return _default_state()


def save_state(st: dict) -> None:
    with _state_lock:
        tmp = STATE_FILE.with_suffix(".tmp")
        tmp.write_text(json.dumps(st, ensure_ascii=False, indent=2), encoding="utf-8")
        os.replace(tmp, STATE_FILE)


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
        with urllib.request.urlopen(req, timeout=10) as resp:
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
        if isinstance(p, dict) and (now_ts - int(p.get("lastActive", 0))) <= 180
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
    req_id = order["reqId"]
    if order["type"] == "deposit":
        text = (
            f"💰 <b>НОВАЯ ЗАЯВКА НА ПОПОЛНЕНИЕ #{req_id}</b>\n\n"
            f"👤 <b>Игрок:</b> <code>{order['playerId']}</code>\n"
            f"💬 <b>Контакт / TG:</b> {order['senderNote']}\n"
            f"💵 <b>Оплата:</b> {order['payDesc']}\n"
            f"📍 <b>Реквизит:</b> <code>{order['targetAddr']}</code>\n"
            f"🪙 <b>Начислить:</b> <b>{order['coins']} BSK</b>"
        )
        approve_cb = f"dep_ok:{req_id}"
        reject_cb = f"dep_no:{req_id}"
    else:
        text = (
            f"📤 <b>ЗАЯВКА НА ВЫВОД СРЕДСТВ #{req_id}</b>\n\n"
            f"👤 <b>Игрок:</b> <code>{order['playerId']}</code>\n"
            f"🪙 <b>Списано:</b> <b>{order['coins']} BSK</b>\n"
            f"💸 <b>К выплате (после 5%):</b> <b>{order['payoutStr']}</b>\n"
            f"👛 <b>Кошелёк / Сеть:</b> {order['network']}\n"
            f"📍 <b>Адрес:</b> <code>{order['address']}</code>"
        )
        approve_cb = f"wd_ok:{req_id}"
        reject_cb = f"wd_no:{req_id}"

    tg_api_call(
        "sendMessage",
        {
            "chat_id": TG_ADMIN_ID,
            "text": text,
            "parse_mode": "HTML",
            "reply_markup": {
                "inline_keyboard": [
                    [
                        {"text": "✅ Подтвердить", "callback_data": approve_cb},
                        {"text": "❌ Отклонить", "callback_data": reject_cb},
                    ]
                ]
            },
        },
    )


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


def _format_top_players(st: dict) -> str:
    lb = build_real_leaderboard(st, limit=10)
    if not lb:
        return "🏆 <b>Реальных игроков с активностью пока нет.</b>"
    lines = ["🏆 <b>РЕАЛЬНЫЙ ТОП ИГРОКОВ BOSS ROYAL:</b>\n"]
    for idx, item in enumerate(lb, 1):
        lines.append(f"{idx}. <b>{item['nick']}</b> • LVL {item['level']} • {item['balance']} BSK")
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


def process_telegram_updates(st: dict) -> bool:
    res = tg_api_call(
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
                    send_control_dashboard(chat_id, st)
                    continue

                if txt in ("/start", "/admin", "/menu"):
                    _awaiting_notice_chats.discard(chat_id)
                    send_control_dashboard(chat_id, st, ensure_reply_kb=True)
                elif txt == "🎛 Панель управления":
                    _awaiting_notice_chats.discard(chat_id)
                    send_control_dashboard(chat_id, st)
                elif txt in ("🟢 Включить сайт", "🟢 Сайт: ОТКРЫТ"):
                    _awaiting_notice_chats.discard(chat_id)
                    note = _apply_site_mode(st, "open")
                    changed = True
                    send_admin_panel(chat_id, note)
                    send_control_dashboard(chat_id, st)
                elif txt in ("🔴 Выключить сайт", "🔴 Тех. неполадки"):
                    _awaiting_notice_chats.discard(chat_id)
                    note = _apply_site_mode(st, "maintenance")
                    changed = True
                    send_admin_panel(chat_id, note)
                    send_control_dashboard(chat_id, st)
                elif txt in ("🛠 Режим обновления", "🛠 Обновление сайта"):
                    _awaiting_notice_chats.discard(chat_id)
                    note = _apply_site_mode(st, "updating")
                    changed = True
                    send_admin_panel(chat_id, note)
                    send_control_dashboard(chat_id, st)
                elif txt == "✏️ Текст на сайте":
                    _awaiting_notice_chats.add(chat_id)
                    send_admin_panel(
                        chat_id,
                        "✏️ <b>Отправьте новый текст для экрана блокировки сайта</b> (до 240 символов).\n"
                        "Например: <i>«Обновляем игры и баланс, вернёмся через 10 минут!»</i>\n\n"
                        "Напишите <code>отмена</code>, чтобы оставить текущий текст.",
                    )
                elif txt.startswith("/notice "):
                    new_notice = txt[8:].strip()[:240]
                    if new_notice:
                        st["siteNotice"] = new_notice
                        changed = True
                        send_admin_panel(chat_id, f"📢 <b>Текст заглушки обновлён:</b>\n<i>«{new_notice}»</i>")
                        send_control_dashboard(chat_id, st)
                elif txt == "📊 Статистика":
                    send_admin_panel(chat_id, _format_stats_summary(st))
                elif txt in ("⏳ Заявки", "⏳ Ожидающие заявки"):
                    o_txt, o_kb = _format_pending_orders(st)
                    send_admin_panel(chat_id, o_txt, inline_markup=o_kb)
                elif txt == "🏆 Топ игроков":
                    send_admin_panel(chat_id, _format_top_players(st))
            continue

        cq = upd.get("callback_query")
        if not cq:
            continue

        from_user = cq.get("from") or {}
        sender_id = str(from_user.get("id", ""))
        cq_id = cq.get("id")
        data = str(cq.get("data") or "")
        msg_obj = cq.get("message") or {}
        chat_id = str((msg_obj.get("chat") or {}).get("id") or "")
        msg_id = msg_obj.get("message_id")

        if sender_id != TG_ADMIN_ID:
            if cq_id:
                tg_api_call("answerCallbackQuery", {"callback_query_id": cq_id, "text": "Доступ запрещён", "show_alert": True})
            continue

        if ":" not in data:
            continue
        action, arg = data.split(":", 1)

        if action == "site":
            if arg in ("open", "maintenance", "updating"):
                _apply_site_mode(st, arg)
                changed = True
                toast = {
                    "open": "🟢 Сайт включён",
                    "maintenance": "🔴 Сайт выключен (тех. неполадки)",
                    "updating": "🛠 Включён режим обновления",
                }[arg]
                if cq_id:
                    tg_api_call("answerCallbackQuery", {"callback_query_id": cq_id, "text": toast})
                if chat_id and msg_id:
                    p_txt, p_kb = _format_control_panel(st)
                    tg_api_call(
                        "editMessageText",
                        {
                            "chat_id": chat_id,
                            "message_id": msg_id,
                            "text": p_txt,
                            "parse_mode": "HTML",
                            "reply_markup": p_kb,
                        },
                    )
                continue
            if arg == "edit_notice":
                if chat_id:
                    _awaiting_notice_chats.add(chat_id)
                if cq_id:
                    tg_api_call("answerCallbackQuery", {"callback_query_id": cq_id, "text": "Отправьте новый текст сообщением"})
                if chat_id:
                    send_admin_panel(
                        chat_id,
                        "✏️ <b>Отправьте новый текст для экрана блокировки сайта</b> (до 240 символов).\n"
                        "Напишите <code>отмена</code> для отмены.",
                    )
                continue

        if action == "panel":
            if cq_id:
                tg_api_call("answerCallbackQuery", {"callback_query_id": cq_id})
            if not (chat_id and msg_id):
                continue
            if arg == "refresh":
                p_txt, p_kb = _format_control_panel(st)
                tg_api_call(
                    "editMessageText",
                    {"chat_id": chat_id, "message_id": msg_id, "text": p_txt, "parse_mode": "HTML", "reply_markup": p_kb},
                )
            elif arg == "orders":
                o_txt, o_kb = _format_pending_orders(st)
                tg_api_call(
                    "editMessageText",
                    {"chat_id": chat_id, "message_id": msg_id, "text": o_txt, "parse_mode": "HTML", "reply_markup": o_kb},
                )
            elif arg == "stats":
                tg_api_call(
                    "editMessageText",
                    {
                        "chat_id": chat_id,
                        "message_id": msg_id,
                        "text": _format_stats_summary(st),
                        "parse_mode": "HTML",
                        "reply_markup": {"inline_keyboard": [[{"text": "🔙 В панель управления", "callback_data": "panel:refresh"}]]},
                    },
                )
            elif arg == "top":
                tg_api_call(
                    "editMessageText",
                    {
                        "chat_id": chat_id,
                        "message_id": msg_id,
                        "text": _format_top_players(st),
                        "parse_mode": "HTML",
                        "reply_markup": {"inline_keyboard": [[{"text": "🔙 В панель управления", "callback_data": "panel:refresh"}]]},
                    },
                )
            continue

        req_id = arg
        order = st.get("orders", {}).get(req_id)
        if not order:
            if cq_id:
                tg_api_call("answerCallbackQuery", {"callback_query_id": cq_id, "text": "Заявка не найдена"})
            continue

        if order.get("status") != "pending":
            if cq_id:
                tg_api_call("answerCallbackQuery", {"callback_query_id": cq_id, "text": f"Уже обработана: {order.get('status')}"})
            continue

        pid = order.get("playerId")
        player = st.setdefault("players", {}).get(pid)
        if not player:
            player = _default_player(pid)
            st["players"][pid] = player

        coins = int(order.get("coins", 0))

        if action == "dep_ok":
            order["status"] = "done"
            player["balance"] = min(MAX_BALANCE, int(player.get("balance", 0)) + coins)
            player["totalDepositedBsk"] = int(player.get("totalDepositedBsk", 0)) + coins
            changed = True
            note = f"Начислено +{coins} BSK"
        elif action == "dep_no":
            order["status"] = "rejected"
            changed = True
            note = "Пополнение отклонено"
        elif action == "wd_ok":
            order["status"] = "done"
            changed = True
            note = "Вывод подтверждён"
        elif action == "wd_no":
            order["status"] = "rejected"
            player["balance"] = min(MAX_BALANCE, int(player.get("balance", 0)) + coins)
            changed = True
            note = f"Вывод отклонён, возвращено {coins} BSK"
        else:
            continue

        if cq_id:
            tg_api_call("answerCallbackQuery", {"callback_query_id": cq_id, "text": note})

        if chat_id and msg_id:
            old_txt = msg_obj.get("text") or ""
            status_ru = "✅ ПОДТВЕРЖДЕНО" if order["status"] == "done" else "❌ ОТКЛОНЕНО"
            tg_api_call(
                "editMessageText",
                {
                    "chat_id": chat_id,
                    "message_id": msg_id,
                    "text": f"{old_txt}\n\n<b>Статус:</b> {status_ru} ({note})",
                    "parse_mode": "HTML",
                },
            )

    return changed


def build_real_leaderboard(st: dict, limit: int = 10) -> list[dict]:
    players = st.get("players", {})
    items = []
    for pid, p in players.items():
        if not isinstance(p, dict):
            continue
        bal = max(0, int(p.get("balance", 0)))
        rounds = max(0, int(p.get("rounds", 0)))
        wins = max(0, int(p.get("wins", 0)))
        dep = max(0, int(p.get("totalDepositedBsk", 0)))
        # Only real players who actually played at least 1 round or deposited BSK appear
        if rounds <= 0 and dep <= 0:
            continue
        raw_nick = str(p.get("nick") or "").strip()
        if not raw_nick:
            raw_nick = str(pid).split("@")[0]
        nick = raw_nick[:24] or "Player"
        lvl = (dep // 500) + 1
        items.append({
            "nick": nick,
            "level": lvl,
            "balance": bal,
            "score": bal + wins * 25 + dep // 2,
        })
    items.sort(key=lambda x: (x["score"], x["balance"], x["level"]), reverse=True)
    return [
        {"nick": x["nick"], "level": x["level"], "balance": x["balance"]}
        for x in items[:limit]
    ]


def resolve_session(st: dict, token: str | None, fallback_player_id: str | None = None) -> tuple[str, dict | None, dict]:
    now = _now()
    tokens = st.setdefault("tokens", {})
    expired = [k for k, v in tokens.items() if float(v.get("exp", 0)) < now]
    for k in expired:
        tokens.pop(k, None)

    if token:
        if token in tokens:
            t_info = tokens[token]
            email = str(t_info.get("email") or "").strip().lower()
            user_obj = st.get("users", {}).get(email) if email else None
            pid = email if user_obj else t_info["playerId"]
            player = st.setdefault("players", {}).get(pid)
            if not player:
                nick = user_obj.get("nick") if isinstance(user_obj, dict) else None
                player = _default_player(pid, nick=nick, email=email or None)
                st["players"][pid] = player
            player["lastActive"] = int(now)
            return pid, user_obj, player
        # Token provided but invalid/expired: fall back to safe guest ID without trusting arbitrary playerId
        fallback_player_id = None

    pid = (fallback_player_id or "").strip()[:64]
    if not pid or (not pid.startswith("Guest_") and "@" not in pid):
        pid = "Guest_" + secrets.token_hex(4)
    player = st.setdefault("players", {}).get(pid)
    if not player:
        player = _default_player(pid)
        st["players"][pid] = player
    player["lastActive"] = int(now)
    return pid, None, player


def _bj_deck() -> list[dict]:
    suits = ["♠", "♥", "♦", "♣"]
    ranks = ["2", "3", "4", "5", "6", "7", "8", "9", "10", "J", "Q", "K", "A"]
    deck = [{"suit": s, "rank": r} for s in suits for r in ranks]
    random.shuffle(deck)
    return deck


def _bj_score(hand: list[dict]) -> int:
    total = 0
    aces = 0
    for c in hand:
        r = c["rank"]
        if r in ("J", "Q", "K"):
            total += 10
        elif r == "A":
            total += 11
            aces += 1
        else:
            total += int(r)
    while total > 21 and aces > 0:
        total -= 10
        aces -= 1
    return total


def _generate_crash_point() -> float:
    r = random.random()
    if r < 0.05:
        return 1.00
    raw = 0.95 / max(0.001, 1.0 - r)
    return round(min(25.0, max(1.08, raw)), 2)


class BossRoyalHandler(SimpleHTTPRequestHandler):
    extensions_map = {
        **SimpleHTTPRequestHandler.extensions_map,
        ".m4a": "audio/mp4",
        ".mp3": "audio/mpeg",
        ".wav": "audio/wav",
        ".ogg": "audio/ogg",
    }

    def end_headers(self) -> None:
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "SAMEORIGIN")
        self.send_header("Referrer-Policy", "strict-origin-when-cross-origin")
        super().end_headers()

    def translate_path(self, path: str) -> str:
        parsed = urlparse(path)
        clean = parsed.path
        if clean in ("/", "/index.html", "/bossroyal", "/BossRoyal-v8.html", "/BossRoyal-v8_2.html", "/BossRoyal-v8_3.html", "/BossRoyal-v8_4.html"):
            return str(HTML_FILE)
        if clean in ("/favicon.png", "/favicon.ico") and FAVICON_FILE.exists():
            return str(FAVICON_FILE)
        rel = clean.lstrip("/")
        target = (BASE_DIR / rel).resolve()
        if BASE_DIR in target.parents and target.is_file():
            return str(target)
        return str(HTML_FILE)

    def _send_json(self, code: int, payload: dict) -> None:
        raw = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.end_headers()
        self.wfile.write(raw)

    def _read_json_body(self) -> dict | None:
        try:
            length = int(self.headers.get("Content-Length", "0"))
        except ValueError:
            return None
        if length <= 0 or length > 65_536:
            return {}
        try:
            raw = self.rfile.read(length).decode("utf-8")
            data = json.loads(raw)
            return data if isinstance(data, dict) else None
        except Exception:
            return None

    def _client_ip(self) -> str:
        xff = str(self.headers.get("X-Forwarded-For") or "").strip()
        if xff:
            first_ip = xff.split(",")[0].strip()
            if first_ip:
                return first_ip[:64]
        xri = str(self.headers.get("X-Real-IP") or "").strip()
        if xri:
            return xri[:64]
        return self.client_address[0] if self.client_address else "127.0.0.1"

    def do_GET(self) -> None:
        if not allow_request(self._client_ip()):
            self._send_json(429, {"ok": False, "error": "Too many requests"})
            return

        parsed = urlparse(self.path)
        if parsed.path == "/api/sync":
            qs = parse_qs(parsed.query)
            token = self.headers.get("X-Session-Token") or (qs.get("token", [None])[0])
            req_pid = (qs.get("playerId", [""])[0] or "").strip()

            st = load_state()
            tg_changed = process_telegram_updates(st)
            pid, user_obj, player = resolve_session(st, token, req_pid)
            if isinstance(user_obj, dict) and user_obj.get("email"):
                u_em = str(user_obj["email"]).strip().lower()
                u_player = st.setdefault("players", {}).get(u_em)
                if isinstance(u_player, dict):
                    player = u_player
                    pid = u_em
            if tg_changed:
                save_state(st)

            orders = [
                o for o in st.get("orders", {}).values()
                if o.get("playerId") == pid or (user_obj and o.get("email") == user_obj.get("email"))
            ]
            leaderboard = build_real_leaderboard(st, limit=10)
            now_ts = int(_now())
            real_online = sum(
                1 for p in st.get("players", {}).values()
                if isinstance(p, dict) and (now_ts - int(p.get("lastActive", 0))) <= 180
            )
            self._send_json(
                200,
                {
                    "ok": True,
                    "siteMode": st.get("siteMode", "open"),
                    "siteNotice": st.get("siteNotice", ""),
                    "playerId": pid,
                    "authenticated": bool(user_obj),
                    "user": (
                        {"email": user_obj["email"], "nick": user_obj["nick"]}
                        if user_obj
                        else None
                    ),
                    "balance": int(player.get("balance", 0)),
                    "welcomeClaimed": bool(player.get("welcomeClaimed", False)),
                    "totalDepositedBsk": int(player.get("totalDepositedBsk", 0)),
                    "rounds": int(player.get("rounds", 0)),
                    "wins": int(player.get("wins", 0)),
                    "orders": orders[-30:],
                    "leaderboard": leaderboard,
                    "realOnline": max(1, real_online),
                },
            )
            return

        super().do_GET()

    def do_POST(self) -> None:
        if not allow_request(self._client_ip()):
            self._send_json(429, {"ok": False, "error": "Too many requests"})
            return

        body = self._read_json_body()
        if body is None:
            self._send_json(400, {"ok": False, "error": "Invalid JSON"})
            return

        parsed = urlparse(self.path)
        path = parsed.path
        req_path_orig = path
        token = self.headers.get("X-Session-Token") or body.get("token")

        st = load_state()
        process_telegram_updates(st)

        site_mode = st.get("siteMode", "open")
        if site_mode != "open" and path not in ("/api/auth/login", "/api/auth/register"):
            self._send_json(
                503,
                {
                    "ok": False,
                    "siteMode": site_mode,
                    "siteNotice": st.get("siteNotice", ""),
                    "error": "Сайт временно закрыт на технические работы / обновление",
                },
            )
            return

        pid, user_obj, player = resolve_session(st, token, body.get("playerId"))

        if path == "/api/auth/register":
            email = str(body.get("email") or "").strip().lower()
            password = str(body.get("password") or "")
            nick = str(body.get("nick") or "").strip()
            if "@" not in email or "." not in email.split("@")[-1] or len(email) > 120:
                self._send_json(400, {"ok": False, "error": "Введите корректный Email"})
                return
            if len(password) < 6 or len(password) > 128:
                self._send_json(400, {"ok": False, "error": "Пароль от 6 символов"})
                return
            if len(nick) < 2 or len(nick) > 20:
                self._send_json(400, {"ok": False, "error": "Никнейм должен быть от 2 до 20 символов"})
                return

            users = st.setdefault("users", {})
            if email in users:
                self._send_json(409, {"ok": False, "error": "Email уже зарегистрирован"})
                return

            nick_norm = nick.lower()
            for existing_u in users.values():
                if str(existing_u.get("nick") or "").strip().lower() == nick_norm:
                    self._send_json(409, {"ok": False, "error": "Этот никнейм уже занят другим игроком"})
                    return
            for p_key, p_item in st.get("players", {}).items():
                if p_key != email and isinstance(p_item, dict):
                    if str(p_item.get("nick") or "").strip().lower() == nick_norm:
                        self._send_json(409, {"ok": False, "error": "Этот никнейм уже занят другим игроком"})
                        return

            salt = secrets.token_hex(16)
            guest_key = str(body.get("guestId") or "").strip()[:64]
            guest_player = st.get("players", {}).get(guest_key) if guest_key else None
            sources = [p for p in (player, guest_player) if isinstance(p, dict)]

            carried_balance = max([0] + [int(p.get("balance", 0)) for p in sources])
            try:
                cli_bal = int(body.get("clientBalance") or 0)
            except (TypeError, ValueError):
                cli_bal = 0
            if carried_balance == 0 and 0 <= cli_bal <= 500:
                carried_balance = cli_bal
            carried_balance = min(MAX_BALANCE, max(0, carried_balance))

            carried_welcome = bool(isinstance(player, dict) and player.get("email") == email and player.get("welcomeClaimed", False)) or bool(isinstance(guest_player, dict) and guest_player.get("email") == email and guest_player.get("welcomeClaimed", False))
            carried_dep = max([0] + [int(p.get("totalDepositedBsk", 0)) for p in sources])
            carried_rounds = max([0] + [int(p.get("rounds", 0)) for p in sources])
            carried_wins = max([0] + [int(p.get("wins", 0)) for p in sources])

            users[email] = {
                "email": email,
                "nick": nick,
                "salt": salt,
                "passHash": _hash_password(password, salt),
                "playerId": email,
            }
            st.setdefault("players", {})[email] = {
                "playerId": email,
                "nick": nick,
                "email": email,
                "balance": carried_balance,
                "welcomeClaimed": carried_welcome,
                "totalDepositedBsk": carried_dep,
                "rounds": carried_rounds,
                "wins": carried_wins,
                "lastActive": int(_now()),
                "createdAt": int(_now()),
            }
            new_token = secrets.token_urlsafe(32)
            st.setdefault("tokens", {})[new_token] = {
                "playerId": email,
                "email": email,
                "exp": _now() + 86400 * 14,
            }
            save_state(st)
            p_now = st["players"][email]
            self._send_json(
                200,
                {
                    "ok": True,
                    "token": new_token,
                    "user": {"email": email, "nick": nick},
                    "balance": p_now["balance"],
                    "welcomeClaimed": p_now["welcomeClaimed"],
                    "totalDepositedBsk": p_now["totalDepositedBsk"],
                    "rounds": p_now["rounds"],
                    "wins": p_now["wins"],
                },
            )
            return

        if path == "/api/auth/login":
            email = str(body.get("email") or "").strip().lower()
            password = str(body.get("password") or "")
            lock_key = f"{self._client_ip()}:{email}"
            rem_lock = _check_login_lock(lock_key)
            if rem_lock > 0:
                self._send_json(429, {"ok": False, "error": f"Слишком много попыток входа. Подождите {rem_lock} сек."})
                return
            u = st.get("users", {}).get(email)
            if not u:
                locked_sec = _record_login_failure(lock_key)
                err_txt = f"Неверная почта или пароль. Блокировка на {locked_sec} сек." if locked_sec else "Неверная почта или пароль"
                self._send_json(401, {"ok": False, "error": err_txt})
                return
            expected = _hash_password(password, u["salt"])
            if not hmac.compare_digest(expected, u["passHash"]):
                locked_sec = _record_login_failure(lock_key)
                err_txt = f"Неверная почта или пароль. Блокировка на {locked_sec} сек." if locked_sec else "Неверная почта или пароль"
                self._send_json(401, {"ok": False, "error": err_txt})
                return
            _clear_login_failures(lock_key)

            p_now = st.setdefault("players", {}).setdefault(email, _default_player(email, u["nick"], email))
            p_now["lastActive"] = int(_now())
            new_token = secrets.token_urlsafe(32)
            st.setdefault("tokens", {})[new_token] = {
                "playerId": email,
                "email": email,
                "exp": _now() + 86400 * 14,
            }
            save_state(st)
            self._send_json(
                200,
                {
                    "ok": True,
                    "token": new_token,
                    "user": {"email": email, "nick": u["nick"]},
                    "balance": int(p_now.get("balance", 0)),
                    "welcomeClaimed": bool(p_now.get("welcomeClaimed", False)),
                    "totalDepositedBsk": int(p_now.get("totalDepositedBsk", 0)),
                    "rounds": int(p_now.get("rounds", 0)),
                    "wins": int(p_now.get("wins", 0)),
                },
            )
            return
        if path in ("/api/register", "/api/login"):
            mapped_body = dict(body)
            if not mapped_body.get("email") and mapped_body.get("username"):
                raw_u = str(mapped_body.get("username")).strip()
                mapped_body["email"] = raw_u if "@" in raw_u else f"{raw_u}@bossroyal.local"
            if not mapped_body.get("nick"):
                mapped_body["nick"] = str(mapped_body.get("username") or mapped_body.get("email", "Player").split("@")[0]).strip()[:20]
            body = mapped_body
            path = "/api/auth/register" if req_path_orig == "/api/register" else "/api/auth/login"


        if path == "/api/bonus/welcome":
            req_email = str(body.get("email") or "").strip().lower()
            linked_email = str((user_obj.get("email") if isinstance(user_obj, dict) else "") or player.get("email") or req_email or "").strip().lower()
            if not linked_email and not user_obj:
                self._send_json(401, {"ok": False, "error": "Для получения приветственного бонуса необходима регистрация или вход в аккаунт"})
                return
            target_player = st.setdefault("players", {}).get(linked_email) if linked_email else player
            if not isinstance(target_player, dict):
                target_player = _default_player(linked_email or pid, email=linked_email or None)
                st["players"][linked_email or pid] = target_player
            target_player["lastActive"] = int(_now())

            already_claimed = bool(target_player.get("welcomeClaimed"))
            if already_claimed:
                target_player["welcomeClaimed"] = True
                player["welcomeClaimed"] = True
                player["balance"] = int(target_player.get("balance", 0))
                save_state(st)
                self._send_json(200, {"ok": True, "alreadyClaimed": True, "balance": int(target_player.get("balance", 0)), "welcomeClaimed": True})
                return

            target_player["welcomeClaimed"] = True
            target_player["balance"] = min(MAX_BALANCE, int(target_player.get("balance", 0)) + 50)
            player["welcomeClaimed"] = True
            player["balance"] = int(target_player["balance"])
            save_state(st)
            self._send_json(200, {"ok": True, "alreadyClaimed": False, "balance": int(target_player["balance"]), "welcomeClaimed": True})
            return

        if path == "/api/orders/deposit":
            order_key = f"dep:{pid}:{self._client_ip()}"
            elapsed = _now() - _last_order_ts.get(order_key, 0.0)
            if elapsed < ORDER_COOLDOWN_SECONDS:
                wait_s = int(ORDER_COOLDOWN_SECONDS - elapsed) + 1
                self._send_json(429, {"ok": False, "error": f"Слишком частые заявки. Подождите {wait_s} сек."})
                return
            _last_order_ts[order_key] = _now()
            coins = int(body.get("coins") or 0)
            sender_note = str(body.get("senderNote") or "").strip()
            pay_desc = str(body.get("payDesc") or "").strip()
            target_addr = str(body.get("targetAddr") or "").strip()
            if coins <= 0 or coins > 1_000_000:
                self._send_json(400, {"ok": False, "error": "Некорректная сумма пополнения"})
                return
            if len(sender_note) < 2 or sender_note.lower() in ("не указан", "none", "-") or not pay_desc or not target_addr:
                self._send_json(400, {"ok": False, "error": "Заполните все обязательные поля пополнения"})
                return
            req_id = "D" + secrets.token_hex(4).upper()
            order = {
                "reqId": req_id,
                "type": "deposit",
                "playerId": pid,
                "email": user_obj["email"] if user_obj else "",
                "senderNote": sender_note[:120],
                "payDesc": pay_desc[:120],
                "targetAddr": target_addr[:120],
                "coins": coins,
                "status": "pending",
                "createdAt": int(_now()),
            }
            st.setdefault("orders", {})[req_id] = order
            save_state(st)
            send_admin_order_message(order)
            self._send_json(200, {"ok": True, "reqId": req_id, "order": order})
            return

        if path == "/api/orders/withdraw":
            order_key = f"wd:{pid}:{self._client_ip()}"
            elapsed = _now() - _last_order_ts.get(order_key, 0.0)
            if elapsed < ORDER_COOLDOWN_SECONDS:
                wait_s = int(ORDER_COOLDOWN_SECONDS - elapsed) + 1
                self._send_json(429, {"ok": False, "error": f"Слишком частые заявки на вывод. Подождите {wait_s} сек."})
                return
            _last_order_ts[order_key] = _now()
            coins = int(body.get("coins") or 0)
            address = str(body.get("address") or "").strip()
            network = str(body.get("network") or "").strip()
            ton_usd_rate = float(body.get("tonUsdRate") or 0.780796)
            if ton_usd_rate <= 0 or ton_usd_rate > 1000:
                ton_usd_rate = 0.780796

            if coins < MIN_WITHDRAW_BSK or coins > MAX_BALANCE:
                self._send_json(400, {"ok": False, "error": f"Минимум для вывода: {MIN_WITHDRAW_BSK} BSK ($3.00)"})
                return
            if not network or not address:
                self._send_json(400, {"ok": False, "error": "Выберите способ/сеть и введите адрес кошелька"})
                return
            if int(player.get("balance", 0)) < coins:
                self._send_json(400, {"ok": False, "error": "Недостаточно BSK на балансе"})
                return
            if "TRC20" in network and (not address.startswith("T") or len(address) < 25):
                self._send_json(400, {"ok": False, "error": "Некорректный Tron TRC20 адрес"})
                return
            if "TON" in network and len(address) < 20:
                self._send_json(400, {"ok": False, "error": "Некорректный TON адрес"})
                return

            net_coins = coins * (1.0 - WITHDRAW_FEE_RATE)
            net_usd = net_coins * 0.01
            if "TON" in network:
                net_ton = net_usd / ton_usd_rate
                payout_str = f"≈ {net_ton:.4f} TON (${net_usd:.2f}, ком. 5%)"
            else:
                payout_str = f"${net_usd:.2f} USD (ком. 5%)"

            player["balance"] = int(player.get("balance", 0)) - coins
            req_id = "W" + secrets.token_hex(4).upper()
            order = {
                "reqId": req_id,
                "type": "withdraw",
                "playerId": pid,
                "email": user_obj["email"] if user_obj else "",
                "coins": coins,
                "feeBsk": round(coins * WITHDRAW_FEE_RATE, 2),
                "payoutStr": payout_str[:90],
                "network": network[:50],
                "address": address[:120],
                "summary": f"{payout_str} → {address}"[:140],
                "status": "pending",
                "createdAt": int(_now()),
            }
            st.setdefault("orders", {})[req_id] = order
            save_state(st)
            send_admin_order_message(order)
            self._send_json(200, {"ok": True, "reqId": req_id, "balance": player["balance"], "order": order})
            return

        if path == "/api/games/bj/deal":
            stake = int(body.get("bet") or 0)
            if stake <= 0 or stake > int(player.get("balance", 0)):
                self._send_json(400, {"ok": False, "error": "Некорректная ставка или мало BSK"})
                return
            player["balance"] = int(player.get("balance", 0)) - stake
            deck = _bj_deck()
            p_hand = [deck.pop(), deck.pop()]
            d_hand = [deck.pop(), deck.pop()]

            game = {"deck": deck, "pHand": p_hand, "dHand": d_hand, "pot": stake, "doubled": False}
            p_pts = _bj_score(p_hand)
            d_pts = _bj_score(d_hand)

            if p_pts == 21:
                while _bj_score(d_hand) < 17 and deck:
                    d_hand.append(deck.pop())
                d_pts = _bj_score(d_hand)
                player["rounds"] = int(player.get("rounds", 0)) + 1
                if d_pts == 21:
                    player["balance"] = min(MAX_BALANCE, int(player["balance"]) + stake)
                    save_state(st)
                    self._send_json(200, {"ok": True, "finished": True, "outcome": "push", "msg": "Ничья!", "delta": 0, "pHand": p_hand, "dHand": d_hand, "pPts": p_pts, "dPts": d_pts, "balance": player["balance"]})
                    return
                payout = int(math.floor(stake * 2.5))
                player["balance"] = min(MAX_BALANCE, int(player["balance"]) + payout)
                player["wins"] = int(player.get("wins", 0)) + 1
                save_state(st)
                self._send_json(200, {"ok": True, "finished": True, "outcome": "win", "msg": f"Blackjack! +{payout} BSK", "delta": payout - stake, "pHand": p_hand, "dHand": d_hand, "pPts": p_pts, "dPts": d_pts, "balance": player["balance"]})
                return

            _active_bj[pid] = game
            save_state(st)
            self._send_json(200, {"ok": True, "finished": False, "pHand": p_hand, "dHand": [d_hand[0], {"rank": "?", "suit": "?"}], "pPts": p_pts, "dPts": _bj_score([d_hand[0]]), "canDouble": int(player["balance"]) >= stake, "balance": player["balance"]})
            return

        if path == "/api/games/bj/action":
            act = str(body.get("action") or "")
            game = _active_bj.get(pid)
            if not game:
                self._send_json(400, {"ok": False, "error": "Нет активной раздачи"})
                return

            deck = game["deck"]
            p_hand = game["pHand"]
            d_hand = game["dHand"]
            pot = game["pot"]

            if act == "double":
                if game["doubled"] or int(player.get("balance", 0)) < pot:
                    self._send_json(400, {"ok": False, "error": "Удвоение недоступно"})
                    return
                player["balance"] = int(player.get("balance", 0)) - pot
                pot *= 2
                game["pot"] = pot
                game["doubled"] = True
                if deck:
                    p_hand.append(deck.pop())
                p_pts = _bj_score(p_hand)
                if p_pts > 21:
                    _active_bj.pop(pid, None)
                    player["rounds"] = int(player.get("rounds", 0)) + 1
                    save_state(st)
                    self._send_json(200, {"ok": True, "finished": True, "outcome": "lose", "msg": "Перебор при x2!", "delta": -pot, "pHand": p_hand, "dHand": d_hand, "pPts": p_pts, "dPts": _bj_score(d_hand), "balance": player["balance"]})
                    return
                act = "stand"

            if act == "hit":
                if deck:
                    p_hand.append(deck.pop())
                p_pts = _bj_score(p_hand)
                if p_pts > 21:
                    _active_bj.pop(pid, None)
                    player["rounds"] = int(player.get("rounds", 0)) + 1
                    save_state(st)
                    self._send_json(200, {"ok": True, "finished": True, "outcome": "lose", "msg": "Перебор!", "delta": -pot, "pHand": p_hand, "dHand": d_hand, "pPts": p_pts, "dPts": _bj_score(d_hand), "balance": player["balance"]})
                    return
                if p_pts == 21:
                    act = "stand"
                else:
                    save_state(st)
                    self._send_json(200, {"ok": True, "finished": False, "pHand": p_hand, "dHand": [d_hand[0], {"rank": "?", "suit": "?"}], "pPts": p_pts, "dPts": _bj_score([d_hand[0]]), "canDouble": False, "balance": player["balance"]})
                    return

            if act == "stand":
                _active_bj.pop(pid, None)
                while _bj_score(d_hand) < 17 and deck:
                    d_hand.append(deck.pop())
                p_pts = _bj_score(p_hand)
                d_pts = _bj_score(d_hand)
                player["rounds"] = int(player.get("rounds", 0)) + 1
                if d_pts > 21 or p_pts > d_pts:
                    win_amt = pot * 2
                    player["balance"] = min(MAX_BALANCE, int(player["balance"]) + win_amt)
                    player["wins"] = int(player.get("wins", 0)) + 1
                    save_state(st)
                    self._send_json(200, {"ok": True, "finished": True, "outcome": "win", "msg": f"Победа +{win_amt} BSK!", "delta": win_amt - pot, "pHand": p_hand, "dHand": d_hand, "pPts": p_pts, "dPts": d_pts, "balance": player["balance"]})
                    return
                if p_pts < d_pts:
                    save_state(st)
                    self._send_json(200, {"ok": True, "finished": True, "outcome": "lose", "msg": "Дилер победил", "delta": -pot, "pHand": p_hand, "dHand": d_hand, "pPts": p_pts, "dPts": d_pts, "balance": player["balance"]})
                    return
                player["balance"] = min(MAX_BALANCE, int(player["balance"]) + pot)
                save_state(st)
                self._send_json(200, {"ok": True, "finished": True, "outcome": "push", "msg": "Ничья!", "delta": 0, "pHand": p_hand, "dHand": d_hand, "pPts": p_pts, "dPts": d_pts, "balance": player["balance"]})
                return

            self._send_json(400, {"ok": False, "error": "Неизвестное действие"})
            return

        if path == "/api/games/roulette":
            stake = int(body.get("bet") or 0)
            pick = str(body.get("pick") or "red")
            if stake <= 0 or stake > int(player.get("balance", 0)):
                self._send_json(400, {"ok": False, "error": "Некорректная ставка или мало BSK"})
                return
            if pick not in ("red", "black", "even", "zero"):
                self._send_json(400, {"ok": False, "error": "Некорректный выбор"})
                return

            player["balance"] = int(player.get("balance", 0)) - stake
            num = random.randint(0, 36)
            is_zero = num == 0
            is_red = (not is_zero) and (num in RED_NUMBERS)
            is_even = (not is_zero) and (num % 2 == 0)

            won = False
            mult = 0
            if pick == "zero" and is_zero:
                won, mult = True, 14
            elif pick == "red" and is_red:
                won, mult = True, 2
            elif pick == "black" and (not is_zero) and (not is_red):
                won, mult = True, 2
            elif pick == "even" and is_even:
                won, mult = True, 2

            player["rounds"] = int(player.get("rounds", 0)) + 1
            payout = 0
            if won:
                payout = stake * mult
                player["balance"] = min(MAX_BALANCE, int(player["balance"]) + payout)
                player["wins"] = int(player.get("wins", 0)) + 1

            save_state(st)
            color_ru = "Зеленый" if is_zero else ("Красный" if is_red else "Черный")
            self._send_json(200, {"ok": True, "num": num, "won": won, "payout": payout, "delta": payout - stake if won else -stake, "colorRu": color_ru, "balance": player["balance"]})
            return

        if path == "/api/games/mines/start":
            stake = int(body.get("bet") or 0)
            m_count = int(body.get("minesCount") or 5)
            if stake <= 0 or stake > int(player.get("balance", 0)):
                self._send_json(400, {"ok": False, "error": "Некорректная ставка или мало BSK"})
                return
            if m_count not in (3, 5, 8, 10):
                m_count = 5

            player["balance"] = int(player.get("balance", 0)) - stake
            mines = set(random.sample(range(25), m_count))
            _active_mines[pid] = {"bet": stake, "minesCount": m_count, "mines": mines, "opened": [], "mult": 1.0}
            save_state(st)
            self._send_json(200, {"ok": True, "mult": 1.0, "balance": player["balance"]})
            return

        if path == "/api/games/mines/open":
            game = _active_mines.get(pid)
            if not game:
                self._send_json(400, {"ok": False, "error": "Нет активной игры Mines"})
                return
            opened = game["opened"]
            avail = [i for i in range(25) if i not in opened]
            if not avail:
                self._send_json(400, {"ok": False, "error": "Нет свободных клеток"})
                return

            raw_idx = body.get("index")
            if raw_idx is None:
                idx = random.choice(avail)
            else:
                idx = int(raw_idx)
                if idx < 0 or idx >= 25 or idx in opened:
                    self._send_json(400, {"ok": False, "error": "Некорректная клетка"})
                    return

            mines = game["mines"]
            if idx in mines:
                _active_mines.pop(pid, None)
                player["rounds"] = int(player.get("rounds", 0)) + 1
                save_state(st)
                self._send_json(200, {"ok": True, "boom": True, "index": idx, "mines": sorted(mines), "balance": player["balance"]})
                return

            opened.append(idx)
            rem_tiles = 25 - (len(opened) - 1)
            rem_safe = max(1, rem_tiles - len(mines))
            step_factor = (rem_tiles / rem_safe) * 0.96
            game["mult"] = round(max(1.05, game["mult"] * step_factor), 2)
            est = int(math.floor(game["bet"] * game["mult"]))
            save_state(st)
            self._send_json(200, {"ok": True, "boom": False, "index": idx, "mult": game["mult"], "est": est, "balance": player["balance"]})
            return

        if path == "/api/games/mines/cashout":
            game = _active_mines.pop(pid, None)
            if not game or not game["opened"]:
                self._send_json(400, {"ok": False, "error": "Нечего забирать"})
                return
            payout = int(math.floor(game["bet"] * game["mult"]))
            player["balance"] = min(MAX_BALANCE, int(player["balance"]) + payout)
            player["rounds"] = int(player.get("rounds", 0)) + 1
            player["wins"] = int(player.get("wins", 0)) + 1
            save_state(st)
            self._send_json(200, {"ok": True, "payout": payout, "delta": payout - game["bet"], "balance": player["balance"]})
            return

        if path == "/api/games/crash/launch":
            stake = int(body.get("bet") or 0)
            auto_raw = body.get("autoMult")
            try:
                auto_mult = float(auto_raw) if auto_raw is not None else 0.0
            except (TypeError, ValueError):
                auto_mult = 0.0
            if stake <= 0 or stake > int(player.get("balance", 0)):
                self._send_json(400, {"ok": False, "error": "Некорректная ставка или мало BSK"})
                return

            player["balance"] = int(player.get("balance", 0)) - stake
            target_crash = _generate_crash_point()
            _active_crash[pid] = {"bet": stake, "targetCrash": target_crash, "autoMult": auto_mult, "startedAt": _now(), "cashed": False}
            save_state(st)
            self._send_json(200, {"ok": True, "balance": player["balance"]})
            return

        if path == "/api/games/crash/finish":
            c_game = _active_crash.pop(pid, None)
            if not c_game:
                self._send_json(400, {"ok": False, "error": "Нет активного полёта"})
                return
            won = bool(body.get("won"))
            claimed_mult = float(body.get("mult") or 1.0)
            target_crash = float(c_game["targetCrash"])
            stake = int(c_game["bet"])

            player["rounds"] = int(player.get("rounds", 0)) + 1
            if won:
                safe_mult = round(min(max(1.0, claimed_mult), target_crash), 2)
                payout = int(math.floor(stake * safe_mult))
                player["balance"] = min(MAX_BALANCE, int(player["balance"]) + payout)
                player["wins"] = int(player.get("wins", 0)) + 1
                save_state(st)
                self._send_json(200, {"ok": True, "won": True, "mult": safe_mult, "payout": payout, "delta": payout - stake, "balance": player["balance"]})
                return

            save_state(st)
            self._send_json(200, {"ok": True, "won": False, "mult": target_crash, "payout": 0, "delta": -stake, "balance": player["balance"]})
            return

        self._send_json(404, {"ok": False, "error": "Unknown endpoint"})


def _telegram_poll_loop() -> None:
    while True:
        try:
            with _state_lock:
                st = load_state()
                if process_telegram_updates(st):
                    save_state(st)
        except Exception:
            pass
        time.sleep(1.5)


def main() -> None:
    st = load_state()
    save_state(st)
    tg_thread = threading.Thread(target=_telegram_poll_loop, daemon=True)
    tg_thread.start()
    server = ThreadingHTTPServer((HOST, PORT), BossRoyalHandler)
    print(f"======== BOSS ROYAL Running on http://{HOST}:{PORT} ========")
    print("(Press CTRL+C to quit)")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
