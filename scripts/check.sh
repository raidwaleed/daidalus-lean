#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 scripts/diff_test.py
