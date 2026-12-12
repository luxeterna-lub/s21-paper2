"""Validate the complete output of 'lake env lean Audit.lean' against the package."""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LINE = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def audit(path):
    expected = []
    for source in sorted((ROOT / "S21Paper2").glob("*.lean")):
        ns = None
        for line in source.read_text(encoding="utf-8").splitlines():
            if line.startswith("namespace "):
                ns = line.split()[1]
            m = re.match(r"(?:@\[ext\] )?theorem ([\w']+)", line)
            if m:
                expected.append(ns + "." + m[1])
        if re.search(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|trustCompiler)\b",
                     source.read_text(encoding="utf-8")):
            raise ValueError(f"Forbidden declaration or proof token in {source.name}")
    requests = re.findall(r"^#print axioms ([\w.']+)$", (ROOT / "Audit.lean").read_text("utf-8"), re.M)
    if expected != requests or len(set(expected)) != len(expected):
        raise ValueError("Audit declarations differ from the public theorem inventory")
    for f in ("Audit.lean","S21Paper2.lean"):
        if re.search(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|trustCompiler)\b",
                     (ROOT/f).read_text("utf-8")):
            raise ValueError("Forbidden token in " + f)
    report = path.read_text(encoding="utf-8")
    if re.search(r"\b(?:sorryAx|ofReduceBool|trustCompiler)\b", report):
        raise ValueError("Forbidden dependency in the kernel report")
    matches = list(LINE.finditer(report))
    if LINE.sub("",report).strip() or [m[1] for m in matches] != requests:
        raise ValueError("Incomplete, duplicated, or unrecognized kernel output")
    used = set()
    for m in matches:
        deps = {x.strip() for x in (m[2] or "").split(",") if x.strip()}
        if deps - ALLOWED:
            raise ValueError(f"{m[1]} depends on {sorted(deps - ALLOWED)}")
        used.update(deps)
    required = ("exact_fiber", "projective", "rank_three", "class_H1", "class_H2", "classA_H3",
                "long_H1", "long_H2", "terminal_count", "terminal_ambiguous", "linear_budget",
                "classify", "classify_one", "mask_injective", "two_iff", "unique0", "unique1")
    if any("Echo."+name not in requests for name in required):
        raise ValueError("Missing principal statement")
    print(f"PASS {len(matches)} public theorems. Axiom union = {', '.join(sorted(used))}.")
    print("Forbidden proof-token findings = 0. Forbidden axiom dependencies = 0.")


if __name__ == "__main__":
    audit(Path(sys.argv[1]))


