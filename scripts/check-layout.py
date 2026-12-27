"""Check that the library, statement declarations and metadata cover the same selection."""
from pathlib import Path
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


def closure(name):
    seen = set()
    queue = [name]
    while queue:
        here = queue.pop()
        if here in seen:
            continue
        seen.add(here)
        queue.extend(m for m in imports(here) if m in sources)
    return seen


for module, path in sources.items():
    lines = path.read_text().splitlines()
    require(not path.is_symlink() and lines[0] == "module", f"Check header of {module}")
    require(len(lines) <= 10000, f"Split {module} into smaller files")

claims = set()
for path in [root / "comparator.json", *sorted((root / "comparator").glob("*.json"))]:
    cfg = json.loads(path.read_text())
    require(set(cfg["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
            f"Unexpected axiom policy in {path}")
    mod = cfg["challenge_module"]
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

proofs = closure("Solution")
require(proofs == {m for m in sources if not m.endswith("Challenge")}, "Review proof import closure")
for mod in proofs:
    require(not re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b", sources[mod].read_text()),
            f"Forbidden marker in {mod}")
mapped = re.findall(r'^      lean: "([^"]+)"', (root / "formalization.yaml").read_text(), re.M)
require(set(mapped) == claims and len(mapped) == len(claims), "Revise formalization.yaml mapping")
print(f"{len(proofs)} proof modules including entry points. {len(claims)} independent statements.")
