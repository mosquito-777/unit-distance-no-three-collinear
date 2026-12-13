#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build
lake env lean Check.lean | tee CHECK.current.txt
python3 audit.py CHECK.current.txt
lake env lean --run Replay.lean | tee REPLAY.current.txt
