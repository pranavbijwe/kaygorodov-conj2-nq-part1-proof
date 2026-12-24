#!/usr/bin/env bash
# One-command exact replay for Part 1 of Conjecture 2 (`conj:Nq`).
# Zero floating point: exact SymPy QQ verifier + standalone Lean 4.37.1.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -B verify/verify_conj2_part1.py
lean lean/KaygorodovConj2Nq.lean
echo "REPLAY OK: exact Python+SymPy verifier and Lean 4.37.1 type-check passed."
