#!/usr/bin/env bash
# Fast local preflight for independent theorem statements, including their
# auxiliary definitions. Full Comparator export and replay run separately.
set -euo pipefail
cd "$(dirname "$0")/.."
export DG_CLAIMS="$(python3 - <<'PY'
import json
from pathlib import Path
for path in [Path('comparator.json'), *sorted(Path('comparator').glob('*.json'))]:
    cfg = json.loads(path.read_text())
    print(cfg['challenge_module'], *cfg['theorem_names'])
PY
)"
lake env lean --stdin <<'LEAN'
import Lean
open Lean

def interfaceOf (mod : Name) : IO ModuleData := do
  let (data, _) ← readModuleData (← findOLean mod)
  return data

set_option maxHeartbeats 0 in
run_cmd do
  let mut solution : NameMap ConstantInfo := {}
  let mut queue := #[`Solution]
  let mut loaded : NameSet := {}
  repeat
    let some mod := queue.back? | break
    queue := queue.pop
    if loaded.contains mod then continue
    loaded := loaded.insert mod
    let data ← interfaceOf mod
    for c in data.constants do
      solution := solution.insert c.name c
    for dep in data.imports do
      if (`DeGregorio).isPrefixOf dep.module then queue := queue.push dep.module
  for cfg in (← IO.getEnv "DG_CLAIMS").get!.splitOn "\n" do
    let mod :: names := cfg.splitOn " " | throwError "No statement module"
    let targets := names.map String.toName
    let mut challenge : NameMap ConstantInfo := {}
    for c in (← interfaceOf mod.toName).constants do
      challenge := challenge.insert c.name c
    let mut work := targets.toArray
    let mut done : NameSet := {}
    repeat
      let some id := work.back? | break
      work := work.pop
      if done.contains id then continue
      let some stmt := challenge.find? id | throwError "Missing declaration in {mod}: {id}"
      let some proof := solution.find? id | throwError "Missing declaration in Solution: {id}"
      unless stmt.type == proof.type && stmt.levelParams == proof.levelParams do
        throwError "Statement mismatch for {id}"
      let mut deps := stmt.type.getUsedConstants
      if targets.contains id then
        -- Public olean files may hide both bodies in the module system.
        match stmt, proof with
        | .thmInfo _, .thmInfo _ | .axiomInfo _, .axiomInfo _ => pure ()
        | _, _ => throwError "Mismatched declaration kinds for {id}"
      else
        unless stmt == proof do throwError "Definition mismatch for {id}"
        if let some val := stmt.value? (allowOpaque := true) then
          deps := deps ++ val.getUsedConstants
      for d in deps do
        if challenge.contains d || solution.contains d then work := work.push d
      done := done.insert id
    logInfo m!"{mod}: {targets.length} theorem statements checked against Solution."
LEAN
