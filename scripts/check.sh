#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 scripts/diff_test.py

# daidalus_eval must refuse lookahead windows outside the refinement theorem's
# domain (0 <= B, 0 < T) instead of printing an unverified answer.
for bad in \
  "35 1 4000 1 0 1 450 1 -1 1 60 1 0 1 0 1 0 1 0 1 0 1 0 1" \
  "35 1 4000 1 0 1 450 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1" \
  "35 1 4000 1 0 1 450 1 0 1 -5 1 0 1 0 1 0 1 0 1 0 1 0 1"; do
  if out=$(printf '%s\n' "$bad" | .lake/build/bin/daidalus_eval 2>/dev/null); then
    echo "daidalus_eval accepted an out-of-domain window: $bad (printed '$out')" >&2
    exit 1
  fi
done
echo "daidalus_eval rejects out-of-domain lookahead windows."

# The mapped-result list, README table, SOURCE_MAP and stated counts must agree.
python3 scripts/check_docs.py
