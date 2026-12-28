"""Check that the library, statement declarations and metadata cover the same selection."""
from pathlib import Path
from graphlib import CycleError, TopologicalSorter
import json
import re
import sys

root = Path(__file__).resolve().parents[1]
sources = {p.relative_to(root).as_posix()[:-5].replace("/", "."): p
           for p in list(root.glob("*.lean")) + list((root / "DeGregorio").glob("*.lean"))}


def require(condition, message):
    if not condition:
        sys.exit(message)


def imports(name):
    return re.findall(r"^(?:public )?import (\S+)", sources[name].read_text(), re.M)


# An incremental build can otherwise read an old interface through a cycle.
graph = {name: tuple(m for m in imports(name) if m in sources) for name in sources}
try:
    TopologicalSorter(graph).prepare()
except CycleError as exc:
    sys.exit("Import cycle: " + " -> ".join(exc.args[1]))


def closure(name):
    seen = set()
    queue = [name]
    while queue:
        here = queue.pop()
        if here in seen:
            continue
        seen.add(here)
        queue.extend(graph[here])
    return seen


for module, path in sources.items():
    lines = path.read_text().splitlines()
    require(not path.is_symlink() and lines[0] == "module", f"Check header of {module}")
    require(len(lines) <= 10000, f"Split {module} into smaller files")

claims = set()
configs = {}
challenges = set()
for path in [root / "comparator.json", *sorted((root / "comparator").glob("*.json"))]:
    cfg = json.loads(path.read_text())
    require(set(cfg["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
            f"Unexpected axiom policy in {path}")
    mod = cfg["challenge_module"]
    require(mod not in challenges, f"Repeated challenge module {mod}")
    challenges.add(mod)
    require(cfg["solution_module"] == "Solution" and mod.endswith("Challenge"), "Check module names")
    require(all(m.startswith("Mathlib.") for m in imports(mod)), f"Unexpected import in {mod}")
    body = sources[mod].read_text()
    require(len(body.encode()) <= 102400 and len(body.splitlines()) <= 1000, f"Split {mod}")
    ns = ""
    names = []
    for line in body.splitlines():
        if line.startswith("namespace "):
            ns = line.split()[1]
        if line.startswith("theorem "):
            names.append(ns + "." + line.split()[1])
    require(names == cfg["theorem_names"] and len(names) == body.count("by sorry"),
            f"Check the declaration list in {path}")
    require(len(set(names)) == len(names) and not claims.intersection(names), "Repeated selection")
    claims.update(names)
    configs.update(dict.fromkeys(names, path.relative_to(root).as_posix()))

require(challenges == {m for m in sources if m.endswith("Challenge")}, "Unregistered challenge")
workflow = (root / ".github/workflows/check.yml").read_text()
ci = re.findall(r'^          - (comparator(?:/\w+)?\.json)$', workflow, re.M)
require(set(ci) == set(configs.values()), "Review CI comparison matrix")
proofs = closure("Solution")
require(proofs == {m for m in sources if not m.endswith("Challenge")}, "Review proof import closure")
for mod in proofs:
    require(not re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b", sources[mod].read_text()),
            f"Forbidden marker in {mod}")
metadata = (root / "formalization.yaml").read_text()
mapped = re.findall(r'^      lean: "([^"]+)"', metadata, re.M)
require(set(mapped) == claims and len(mapped) == len(claims), "Revise formalization.yaml mapping")
for name, rest in re.findall(r'^      lean: "([^"]+)"\n((?:      .*\n)*)', metadata, re.M):
    cfg = re.search(r'comparator_config: "([^"]+)"', rest)
    module = re.search(r'module: "([^"]+)"', rest)
    require(configs[name] == (cfg[1] if cfg else "comparator.json"), f"Wrong config for {name}")
    require(module and module[1] in proofs and
            f"theorem {name.split('.')[-1]} " in sources[module[1]].read_text(), f"Check source of {name}")
print(f"{len(proofs)} proof modules including entry points. {len(claims)} independent statements.")
