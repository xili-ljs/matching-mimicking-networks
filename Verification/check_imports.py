"""Check internal import closure and print an auditable core/optional file inventory."""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
files = {".".join(x.relative_to(ROOT).with_suffix("").parts): x
         for x in [ROOT / "MMN.lean", *(ROOT / "MMN").rglob("*.lean")]}
deps = {m: re.findall(r"^import\s+(MMN(?:\.\w+)?)\s*$", f.read_text(encoding="utf-8-sig"), re.M)
        for m, f in files.items()}


def closure(roots):
    done, active = set(), set()
    def visit(m):
        if m in active:
            raise ValueError(f"Import cycle at {m}")
        if m in done:
            return
        if m not in files:
            raise ValueError(f"Missing project import: {m}")
        active.add(m)
        for d in deps[m]:
            visit(d)
        active.remove(m)
        done.add(m)
    for m in roots:
        visit(m)
    return done


if __name__ == "__main__":
    all_modules = closure(files)
    core = closure(["MMN", "MMN.Results"])
    if not {"MMN", "MMN.Definitions", "MMN.MainTheorems", "MMN.Complete", "MMN.QuadraticLowerBound", "MMN.ConstructionCost"} <= core:
        raise SystemExit("Missing core result import")
    optional = sorted(all_modules - core)
    if optional:
        raise SystemExit(f"Unexpected non-core modules: {optional}")
    print(f"Internal imports: {len(all_modules)} modules, no missing imports or cycles")
    print(f"Core: {len(core)} modules; optional: {len(optional)} modules")
    for m in optional:
        print("  " + m)
