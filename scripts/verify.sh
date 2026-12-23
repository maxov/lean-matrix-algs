#!/usr/bin/env bash
# Run from the checkout root. Replay all local declarations together once.
set -euo pipefail
python3 scripts/roots.py --check
python3 -m unittest discover -s scripts -p 'test_*.py'
lake build
lake env lean Audit.lean
lake env lean scripts/Frontier.lean
lake env lean --run scripts/Catalog.lean --tsv | python3 scripts/import_graph.py --check
lake env lean --run scripts/Catalog.lean --references --tests --all | python3 scripts/proof_graph.py --check-clients >/dev/null
lake env python3 scripts/check-tutorials.py
lake env python3 scripts/frontier-patch.py >/dev/null
lake env lean --run Replay.lean
