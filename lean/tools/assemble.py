#!/usr/bin/env python3
"""Regenerate the three single-file Lean editions from the modular sources.

    python3 -I tools/assemble.py OUTPUT_DIR

writes OUTPUT_DIR/Erdos870.lean, OUTPUT_DIR/Strict870.lean and
OUTPUT_DIR/AllChecks.lean.  The assembly rules are those of the audited
package (release/lean/single-file.py, strict/derive.py and the coordinator's
single-file driver), adapted only to the flat layout of this directory:

* Erdos870.lean  = the 27 modules reachable from Question and Effective, in
                   depth-first import order, below their 13 sorted Mathlib imports;
* Strict870.lean = Erdos870.lean followed by the five distinct-summand modules;
* AllChecks.lean = Strict870.lean followed by ReviewProbe, Robust and OrderCheck.

verify.sh compares the output byte for byte with the committed files.
Only the Python standard library is used.
"""
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Run Python with assertions enabled")

BASE = Path(__file__).resolve().parent.parent
HEADER = (
    "\n/-!\n# Disjoint representations and minimal subbases\n\n"
    "Lean 4.24.0 with mathlib v4.24.0. The final results include\n"
    "`StatementAudit.disjoint_counterexample`,\n"
    "`DisjointBasis.Source.erdos_nathanson`, `DisjointBasis.Source.maximal_quantitative`,\n"
    "`SourceCheck.no_threshold`, `DisjointBasis.Effective.effective_counterexample`,\n"
    "`DisjointBasis.Effective.finite_changes`, and `DisjointBasis.Effective.manuscript`.\n-/\n"
)


def original() -> str:
    ordered, libs, seen = [], set(), set()

    def visit(module: str) -> None:
        if module in seen:
            return
        seen.add(module)
        text = (BASE / (module.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
        for imp in re.findall(r"^import (\S+)$", text, re.MULTILINE):
            if imp.startswith("Mathlib."):
                libs.add(imp)
            else:
                assert imp in ("Disjoint", "StatementAudit", "IntegerChoice") or imp.startswith("Disjoint.")
                visit(imp)
        body = re.sub(r"^import \S+$", "", text, flags=re.MULTILINE).strip()
        ordered.append((module, body))

    visit("Question")
    visit("Effective")
    assert len(ordered) == len(list((BASE / "Disjoint").glob("*.lean"))) + 5 == 27
    return ("".join("import " + dep + "\n" for dep in sorted(libs)) + HEADER
            + "".join("\n/-! ## " + name + " -/\n\n" + body + "\n" for name, body in ordered))


def append(text: str, names, deps) -> str:
    for name, dep in zip(names, deps):
        source = (BASE / (name + ".lean")).read_text(encoding="utf-8")
        assert re.findall(r"^import (.+)$", source, re.MULTILINE) == [dep], name
        text += "\n/-! ## " + name + " -/\n\n" + source.removeprefix("import " + dep + "\n").strip() + "\n"
    return text


def main() -> None:
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    erdos = original()
    strict_order = ["StrictBox", "StrictStage", "StrictEffective", "StrictDeletion", "StrictMain"]
    strict = append(erdos, strict_order, ["Effective"] + strict_order)
    checks = ""
    for name in ("ReviewProbe", "Robust", "OrderCheck"):
        part = (BASE / (name + ".lean")).read_text(encoding="utf-8")
        assert re.findall(r"^import (.+)$", part, re.MULTILINE) == ["StrictMain"], name
        checks += "\n/-! ## " + name + ".lean -/\n\n" + part.removeprefix("import StrictMain\n").strip() + "\n"
    allchecks = strict + checks
    for text in (erdos, strict, allchecks):
        assert len(re.findall(r"^import Mathlib[.]", text, re.MULTILINE)) == 13
    assert len(re.findall(r"^#print axioms ", allchecks, re.MULTILINE)) == 97
    for name, text in (("Erdos870", erdos), ("Strict870", strict), ("AllChecks", allchecks)):
        (out / (name + ".lean")).write_text(text, encoding="utf-8")
    print(f"Assembled 27 + 5 + 3 modules into {out}/{{Erdos870,Strict870,AllChecks}}.lean")


if __name__ == "__main__":
    main()
