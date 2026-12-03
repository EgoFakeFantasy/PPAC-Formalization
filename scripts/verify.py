"""Check the two public proof certificates against the pinned model trust baseline."""
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
THEOREMS = {
    "PPAC.Migration.CheckerTheoryModel.kernel",
    "PPAC.Migration.InternalConsistency.ppac_consistency",
}


def main(lean=("lake", "env", "lean")):
    subprocess.run([*lean, "--trust=0", "Check.lean"], cwd=ROOT, check=True)
    audit = subprocess.run(
        [*lean, "--trust=0", "Audit.lean"],
        cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True, encoding="utf-8",
    )
    print(audit.stdout, end="")
    baseline = set(json.loads((ROOT / "docs/model-trust.json").read_text(encoding="utf-8"))["axioms"])
    rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", audit.stdout)
    if {name for name, _ in rows} != THEOREMS or len(rows) != len(THEOREMS):
        raise RuntimeError("Missing or duplicate public proof certificate")
    for name, items in rows:
        extra = {item.strip() for item in items.split(",") if item.strip()} - baseline
        if extra:
            raise RuntimeError(f"{name} exceeds the pinned model trust baseline: {sorted(extra)}")


if __name__ == "__main__":
    main()
