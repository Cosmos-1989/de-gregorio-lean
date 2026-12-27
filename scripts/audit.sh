#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
shared=false
for arg in "$@"; do
  case "$arg" in
    --cache) ./scripts/cache.sh ;;
    --shared) shared=true ;;
    *) echo "Usage: $0 [--cache] [--shared]" >&2; exit 2 ;;
  esac
done
python3 scripts/check-layout.py
lake build
./scripts/interface.sh
if "$shared"; then
  ./scripts/shared-replay.sh
else
  # Each replay loads its transitive Mathlib imports. Keep at most one live.
  lake env bash -euc '
    for src in DeGregorio/*.lean Solution.lean; do
      mod=${src%.lean}
      leanchecker --verbose "${mod//\//.}"
    done
  '
fi
lake env lean --stdin <<'LEAN'
import Lean
import Solution
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : Array Name := #[]
  let mut thms : Nat := 0
  let mut defs : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.toString.endsWith "Challenge" then throwError "Statement module imported: {mod}"
    unless (`DeGregorio).isPrefixOf mod || mod == `Solution do continue
    for n in data.constNames, c in data.constants do
      if c.isUnsafe then throwError "Unsafe declaration {n}"
      match c with
      | .axiomInfo _ => throwError "Project axiom {n}"
      | .thmInfo _ => thms := thms + 1
      | .defnInfo _ | .opaqueInfo _ => defs := defs + 1
      | _ => continue
      for a in ← collectAxioms n do
        unless allowed.contains a do throwError "Forbidden dependency {a} of {n}"
        unless seen.contains a do seen := seen.push a
  if thms == 0 then throwError "No project theorems"
  logInfo m!"Checked {thms} theorem and {defs} definition declarations including auxiliaries. Axioms: {seen}"
LEAN
