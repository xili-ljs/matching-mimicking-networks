"""Check the preserved public source declarations; not a kernel comparator."""
import json
import re
from pathlib import Path
root = Path(__file__).resolve().parent.parent
locks = json.loads((root / "Verification/statement_lock.json").read_text(encoding="utf-8"))
for key, statement in locks.items():
    filename, name = key.rsplit(":", 1)
    text = (root / filename).read_text(encoding="utf-8")
    # A locked theorem header must end immediately at the proof separator.
    # Locked definitions include their complete body and must end at the next
    # top-level command or end of file (rather than merely be a prefix).
    found = False
    for m in re.finditer(r"^" + re.escape(statement), text, re.M):
        tail = text[m.end():]
        if statement.startswith("theorem "):
            found |= bool(re.match(r"\s*:=", tail))
        else:
            found |= bool(re.match(r"[ \t]*(?:\n(?:[ \t]*\n)*)(?=\S|\Z)", tail) or not tail.strip())
    if not found:
        raise SystemExit(f"Statement lock failed: {key}")
print(f"Source statement locks: {len(locks)} passed")

# The audit source itself must not silently omit any public result or query bound.
audit_names = re.findall(r"^#print axioms (\S+)\s*$",
                         (root / "CoreAudit.lean").read_text(encoding="utf-8"), re.M)
required = {"MMN." + name for name in (
    "quartic_exists", "quadratic_lower_bound", "quadraticLowerBound_asymptotic",
    "construct_single_exponential", "construct_parameter_sensitive",
    "construct_parameter_sensitive_translated", "mmn", "quadraticLowerBound_paper",
    "constructOriginal_spec", "constructTranslated_spec",
    "constructOriginal_exponential_queries", "constructOriginal_parameter_queries",
    "constructTranslated_parameter_queries", "stateBudget_eq_sum",
    "stateBudget_le_exponential", "stateBudget_le_polynomial",
    "constructionBudget_cubic_coefficient", "constructTranslated_cubic_queries",
    "Feasible", "Equivalent", "vertexBound", "MatchingOracleFamilyCorrect",
    "constructOriginal", "constructTranslated", "reduceNormalized_spec") }
if len(audit_names) != len(set(audit_names)) or not required <= set(audit_names):
    raise SystemExit("CoreAudit is missing a required declaration or contains duplicates")
print(f"Audit coverage: {len(audit_names)} unique declarations")
