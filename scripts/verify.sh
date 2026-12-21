#!/usr/bin/env bash
# Run from the checkout root. The default Lake targets include AlgorithmTests.
set -euo pipefail
lake build
lake env lean Audit.lean
lake env python3 scripts/check-tutorials.py
lake env python3 scripts/frontier-patch.py >/dev/null
libraries=$(python3 -c 'import tomllib
with open("lakefile.toml", "rb") as f:
    print(*tomllib.load(f)["defaultTargets"])')
for library in $libraries
do
  lake env lean --run Replay.lean "$library"
done
