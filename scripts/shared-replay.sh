#!/usr/bin/env bash
# Use the same kernel replay as leanchecker. Load the union of external
# imports once, then replay every project module in dependency order.
set -euo pipefail
cd "$(dirname "$0")/.."
{
  echo 'import Lean'
  awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print "import " $3}' DeGregorio/*.lean | LC_ALL=C sort -u
  cat <<'LEAN'
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mut env := (← getEnv).toKernelEnv
  let mut seen : NameSet := {}
  let mut stack : Array (Name × Bool) := #[(`Solution,false)]
  let mut total := 0
  repeat
    let some (mod,ready) := stack.back? | break
    stack := stack.pop
    if seen.contains mod then continue
    let path ← findOLean mod
    if !ready then
      let (data,_) ← readModuleData path
      stack := stack.push (mod,true)
      for imp in data.imports do
        if (`DeGregorio).isPrefixOf imp.module then stack := stack.push (imp.module,false)
      continue
    let mut files := #[path]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let p := level.adjustFileName path
      if ← p.pathExists then files := files.push p
    let parts ← readModuleDataParts files
    let some (data,_) := parts.back? | throwError "Missing parts for {mod}"
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for id in data.constNames, ci in data.constants do
      if ci.isUnsafe || ci.isPartial then throwError "Unsupported declaration {id}"
      cs := cs.insert id ci
    env ← env.replay cs
    seen := seen.insert mod
    total := total + cs.size
    IO.println s!"replayed {mod}: {cs.size}"
  logInfo m!"Checked {total} declarations with the Lean kernel."
LEAN
} | lake env lean --stdin
