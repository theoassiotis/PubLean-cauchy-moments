#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 verification/check.py
mkdir -p .lake/release-verification
lake build
lake build ComparatorChecks.Solution
lake env lean verification/Check.lean > .lake/release-verification/statements-and-axioms.log 2>&1
python3 verification/check.py --axiom-log .lake/release-verification/statements-and-axioms.log
