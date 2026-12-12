#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

export BR_DATA_DIR="${BR_DATA_DIR:-/var/data/bossroyal}"
mkdir -p "$BR_DATA_DIR/backups"

if [ -f "bossroyal_server_state.json" ] && [ ! -f "$BR_DATA_DIR/bossroyal_server_state.json" ]; then
  cp "bossroyal_server_state.json" "$BR_DATA_DIR/bossroyal_server_state.json"
fi

if [ -f "$BR_DATA_DIR/bossroyal_server_state.json" ]; then
  cp "$BR_DATA_DIR/bossroyal_server_state.json" "$BR_DATA_DIR/backups/pre_deploy_$(date -u +%Y%m%d_%H%M%S).json"
fi

exec python3 server.py
