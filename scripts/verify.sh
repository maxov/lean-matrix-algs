#!/usr/bin/env bash
# Run from the checkout root. The default Lake targets include all test roots.
set -euo pipefail
lake build
lake env lean Audit.lean
lake env python3 scripts/check-tutorials.py
for library in RAMLib MatrixAlgorithms GraphAlgorithms BitComplexity Discrepancy UniformCut NonuniformCut
do
  lake env lean --run Replay.lean "$library"
done
