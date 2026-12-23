# Paper and verification files

[Hexagon 2612.06338v1](https://hexagonmath.org/abs/2612.06338v1) · [Archival PDF](https://hexagonmath.org/pdf/2612.06338v1) · [TeX archive](https://hexagonmath.org/src/2612.06338v1) · [GitHub revision](https://github.com/georgevenven/erdos-870-disjoint-bases/tree/7f84e17ca24a1826bd24e2038dd36d930858a3fb)

[Disjoint representations in additive bases without minimal subbases](main.pdf) by George Vengrovski. The original version dates from 15 December 2026. The 23 December revision clarifies the interpretation of Problem 3 and cites [Koch’s polynomial total-count construction](https://doi.org/10.5281/zenodo.24667305).

The [source](main.tex) is a self-contained pdfLaTeX file with an inline bibliography of 33 references. Run `bash paper/build.sh` from the repository root to rebuild all six pages. The Lean source, verification logs and arithmetic checks are provided separately in this repository.

The primary subject is number theory, with a cross-listing in combinatorics. The MSC 2020 codes are 11B13, 11B34, 05D05 and 68V15. The [AI and verification disclosure](HEXAGON_AI_DISCLOSURE.md) describes which results the kernel checks and which statements depend on reading the historical sources.

## Lean summary

The repository is https://github.com/georgevenven/erdos-870-disjoint-bases. Run `bash lean/verify.sh` for the standard check or add `--full` for the [complete verification](../verification/lean-replay-v1.log).

| Check | Result |
| --- | --- |
| Toolchain | Lean 4.24.0; Mathlib v4.24.0, revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| Single file `lean/AllChecks.lean` | 6,199 lines and 35 modules, importing only Mathlib; compiles with warnings treated as errors |
| Axioms | 97 `#print axioms` reports, identical in the single-file and modular builds: 95 use exactly `propext`, `Classical.choice`, `Quot.sound`, 1 uses only the first two, and 1 uses none |
| Kernel replay | 1,285 project declarations (1,048 theorems, 0 unsafe), and their closure of 18,471 constants from an empty environment |
| Proof hygiene | 38 proof files with no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `extern`, `partial` or metaprogramming |
| Arithmetic | `scripts/check_intervals.py` rechecks every interval table of Sections 4–6 of `main.tex` in exact arithmetic |

The main declarations are listed below.

| Declaration | What it proves |
| --- | --- |
| `StatementAudit.disjoint_counterexample` | Part (i), and part (ii) for subbases of $A$, with a type that uses library definitions only |
| `SourceCheck.no_threshold` | Problem 3 under the disjoint-count reading, with nondecreasing $h$-tuples |
| `DisjointBasis.Strict.quantitative` and `DisjointBasis.Strict.every_rule` | Parts (i) and (ii) with the constant $c_h$, for every rule $\mathcal P$ |
| `OrderCheck.true_order` | Part (iii) |
| `StrictReview.ent95_strict` | Strict bases in the definitions of Erdős–Nathanson–Tetali (1995) |
