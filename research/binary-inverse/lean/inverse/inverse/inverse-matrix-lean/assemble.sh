#!/usr/bin/env bash
# Emit a single standalone Lean source on standard output.
set -euo pipefail
cd "$(dirname "$0")"
while read -r name; do
  awk '/^import Mathlib\./' "$name.lean"
done < modules.txt | awk '!seen[$0]++'
cat <<'LEAN'

/-!
# Ordinary Hankel covariance

Formalization dated 29 December 2026 UTC. Work directed by Sepehr Karimi. OpenAI Codex
(GPT-6.3 Astra) developed the mathematics and the Lean formalization.
The main results are Opposed.covariance and Opposed.ordinary_covariance.
The theorem concerns finite covariance matrices only.
-/
LEAN
while read -r name; do
  printf '\n-- %s.lean\n' "$name"
  awk '!/^import /' "$name.lean"
  printf 'end\n'
done < modules.txt
