import json
import os
import threading
import urllib.parse
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
HTML_FILE = BASE_DIR / "BossRoyal-v8_4.html"
STATE_FILE = BASE_DIR / "bossroyal_server_state.json"

PORT = int(os.environ.get("PORT", "8080"))
TG_BOT_TOKEN = os.environ.get("TG_BOT_TOKEN", "").strip()
TG_ADMIN_ID = os.environ.get("TG_ADMIN_ID", "").strip()

STATE_LOCK = threading.Lock()


def load_state() -> dict:
    if not STATE_FILE.exists():
        return {"users": {}}
    try:
        with STATE_FILE.open("r", encoding="utf-8") as f:
            data = json.load(f)
        if not isinstance(data, dict):
            return {"users": {}}
        if "users" not in data or not isinstance(data["users"], dict):
            data["users"] = {}
        return data
    except Exception:
        return {"users": {}}


def save_state(state: dict) -> None:
    with STATE_FILE.open("w", encoding="utf-8") as f:
        json.dump(state, f, ensure_ascii=False, indent=2)


def notify_admin(text: str) -> None:
    if not TG_BOT_TOKEN or not TG_ADMIN_ID:
        return
    url = f"https://api.telegram.org/bot{TG_BOT_TOKEN}/sendMessage"
    payload = urllib.parse.urlencode({"chat_id": TG_ADMIN_ID, "text": text}).encode("utf-8")
    try:
        req = urllib.request.Request(url, data=payload, method="POST")
        with urllib.request.urlopen(req, timeout=8):
            pass
    except Exception:
        pass


class BossRoyalHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, format: str, *args) -> None:
        print(f"[HTTP] {self.address_string()} - {format % args}")

    def _send_json(self, code: int, payload: dict) -> None:
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def _send_file(self, path: Path, content_type: str) -> None:
        if not path.exists() or not path.is_file():
            self.send_response(404)
            self.send_header("Content-Type", "text/plain; charset=utf-8")
            self.send_header("Content-Length", "9")
            self.end_headers()
            self.wfile.write(b"Not Found")
            return

        data = path.read_bytes()
        self.send_response(200)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(data)))
        if path.suffix.lower() in {".png", ".jpg", ".jpeg", ".webp", ".ico", ".mp3", ".m4a", ".ogg"}:
            self.send_header("Cache-Control", "public, max-age=3600")
        else:
            self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(data)

    def _read_json_body(self) -> dict:
        length = int(self.headers.get("Content-Length", "0") or "0")
        if length <= 0:
            return {}
        raw = self.rfile.read(length)
        return json.loads(raw.decode("utf-8"))

    def do_GET(self) -> None:
        parsed = urllib.parse.urlparse(self.path)
        req_path = urllib.parse.unquote(parsed.path)

        if req_path in ("/", "/index.html", "/BossRoyal-v8_4.html"):
            self._send_file(HTML_FILE, "text/html; charset=utf-8")
            return

        if req_path == "/api/user":
            params = urllib.parse.parse_qs(parsed.query)
            username = (params.get("username", [""])[0] or "").strip()
            if not username:
                self._send_json(400, {"ok": False, "error": "Не указан логин"})
                return
            with STATE_LOCK:
                state = load_state()
                user = state["users"].get(username)
            if not user:
                self._send_json(404, {"ok": False, "error": "Пользователь не найден"})
                return
            self._send_json(200, {
                "ok": True,
                "user": {"username": username, "balance": user.get("balance", 0)}
            })
            return

        clean_rel = req_path.lstrip("/")
        candidate = (BASE_DIR / clean_rel).resolve()
        if BASE_DIR in candidate.parents and candidate.is_file():
            ext = candidate.suffix.lower()
            mime_map = {
                ".png": "image/png",
                ".jpg": "image/jpeg",
                ".jpeg": "image/jpeg",
                ".webp": "image/webp",
                ".ico": "image/x-icon",
                ".mp3": "audio/mpeg",
                ".m4a": "audio/mp4",
                ".ogg": "audio/ogg",
                ".wav": "audio/wav",
                ".json": "application/json; charset=utf-8",
                ".js": "application/javascript; charset=utf-8",
                ".css": "text/css; charset=utf-8",
            }
            self._send_file(candidate, mime_map.get(ext, "application/octet-stream"))
            return

        self._send_file(HTML_FILE, "text/html; charset=utf-8")

    def do_POST(self) -> None:
        parsed = urllib.parse.urlparse(self.path)
        req_path = parsed.path

        try:
            body = self._read_json_body()
        except Exception:
            self._send_json(400, {"ok": False, "error": "Некорректный JSON"})
            return

        if req_path == "/api/register":
            username = str(body.get("username", "")).strip()
            password = str(body.get("password", ""))
            if len(username) < 2 or len(password) < 4:
                self._send_json(400, {"ok": False, "error": "Логин от 2 символов, пароль от 4 символов"})
                return

            with STATE_LOCK:
                state = load_state()
                if username in state["users"]:
                    self._send_json(409, {"ok": False, "error": "Такой логин уже занят"})
                    return
                state["users"][username] = {"password": password, "balance": 0}
                save_state(state)

            self._send_json(200, {"ok": True, "user": {"username": username, "balance": 0}})
            return

        if req_path == "/api/login":
            username = str(body.get("username", "")).strip()
            password = str(body.get("password", ""))
            with STATE_LOCK:
                state = load_state()
                user = state["users"].get(username)
                if not user or user.get("password") != password:
                    self._send_json(401, {"ok": False, "error": "Неверный логин или пароль"})
                    return
                balance = user.get("balance", 0)

            self._send_json(200, {"ok": True, "user": {"username": username, "balance": balance}})
            return

        if req_path in ("/api/deposit", "/api/withdraw"):
            username = str(body.get("username", "")).strip()
            try:
                amount = float(body.get("amount", 0))
            except Exception:
                amount = 0

            if not username or amount <= 0:
                self._send_json(400, {"ok": False, "error": "Укажите корректную сумму"})
                return

            kind = "Пополнение" if req_path == "/api/deposit" else "Вывод"
            notify_admin(f"Boss Royale — {kind}\nИгрок: {username}\nСумма: {amount}")
            self._send_json(200, {"ok": True, "message": f"Заявка на {kind.lower()} ({amount}) отправлена."})
            return

        self._send_json(404, {"ok": False, "error": "Маршрут не найден"})


def main() -> None:
    server = ThreadingHTTPServer(("0.0.0.0", PORT), BossRoyalHandler)
    print(f"Boss Royale server running on 0.0.0.0:{PORT}")
    server.serve_forever()


if __name__ == "__main__":
    main()
