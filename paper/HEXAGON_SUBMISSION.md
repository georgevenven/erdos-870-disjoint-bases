# Hexagon Submission Guide

Metadata ready to paste, and a checklist, for uploading *Disjoint representations in additive bases without minimal subbases* to [hexagonmath.org](https://hexagonmath.org). Nothing has been submitted yet.

## 1. Upload package

Hexagon accepts **pdfLaTeX source files only** (no Typst or LuaLaTeX).

- **Primary source file:** [main.tex](main.tex). It is self-contained:
  - it starts with `\pdfoutput=1`;
  - it uses the `amsart` class and only standard TeX Live packages: `fontenc`, `lmodern`, `geometry`, `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `enumitem`, `microtype`, `xcolor`, `hyperref`;
  - the bibliography is inline in a `thebibliography` environment, so there are no figures, `.bib` files or other inputs.
- **Reference PDF:** [main.pdf](main.pdf) (6 pages, A4).
  - Rebuild it with `bash paper/build.sh`, which runs three pdfLaTeX passes.
  - The log has no warnings and no overfull or underfull boxes.
- **Optional supplementary AI disclosure:** [HEXAGON_AI_DISCLOSURE.md](HEXAGON_AI_DISCLOSURE.md).
- **Which file to upload:** upload `main.tex` directly, or a `.tar.gz` that contains only `main.tex`. Paste `HEXAGON_AI_DISCLOSURE.md` into the supplementary AI field if the form offers one.

## 2. Form metadata (copy and paste)

- **Title:**
  `Disjoint representations in additive bases without minimal subbases`

- **Author:** George Vengrovski

- **Subject categories:**
  - Primary: `math.NT` (Number Theory)
  - Secondary: `math.CO` (Combinatorics)
  - MSC 2020 (as in the manuscript): Primary 11B13; Secondary 11B34, 05D05, 68V15

- **Keywords:** asymptotic basis, minimal basis, disjoint representations, Lean 4

- **Abstract:**
  > For every $h\ge3$ we construct a computable set $A$ of positive integers in which every large $n$ has at least $c_h(\log n/\log\log n)^{h-1}$ pairwise disjoint representations as a sum of $h$ distinct elements, yet every asymptotic basis contained in a finite enlargement of $A$ survives the removal of any finite set, so none is minimal. This holds with exactly or at most $h$ summands, for strict bases and for every rule accepting all sums of $h$ distinct elements, and $h$ is the least order of all these bases. It answers negatively, for every $h\ge3$, Problem 3 of Erdős and Nathanson (1988) and its total-count versions, including Erdős Problem #870. The proof is elementary and formally verified in Lean 4.

- **Comments / verification summary (optional field):**
  `6 pages, 32 references. Theorem 1 is machine-checked in Lean 4.24.0 + Mathlib v4.24.0 (0 sorry; 97 axiom reports, all within propext, Classical.choice, Quot.sound; all 1,285 project declarations replayed by the kernel from an empty environment). Sources, logs and checksums: https://github.com/georgevenven/erdos-870-disjoint-bases`

## 3. Lean summary

The repository is https://github.com/georgevenven/erdos-870-disjoint-bases. Run `bash lean/verify.sh` for the standard check, or add `--full` for every check.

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
| `SourceCheck.no_threshold` | Problem 3 as printed, with nondecreasing $h$-tuples |
| `DisjointBasis.Strict.quantitative` and `DisjointBasis.Strict.every_rule` | Parts (i) and (ii) with the constant $c_h$, for every rule $\mathcal P$ |
| `OrderCheck.true_order` | Part (iii) |
| `StrictReview.ent95_strict` | Strict bases in the definitions of Erdős–Nathanson–Tetali (1995) |

## 4. Before you submit

- [ ] Sign in to [hexagonmath.org](https://hexagonmath.org) with your ORCID iD.
- [ ] Optional: add an affiliation, email or ORCID in `main.tex` (`\address`, `\email`).
- [ ] Choose the AI-generation and human-comprehension disclosure answers that match your own review of the text and proofs. If you like, attach [HEXAGON_AI_DISCLOSURE.md](HEXAGON_AI_DISCLOSURE.md) as supplementary provenance.
- [ ] Choose a paper license (for example CC BY 4.0) and a Hexagon distribution and AI-training option (`nonexclusive-distrib` or `nonexclusive-distrib-no-ai-training`).
- [ ] Check that the PDF preview compiled by Hexagon's pdfLaTeX server matches [main.pdf](main.pdf): 6 pages, with the bibliography ending on page 6 with [Ve26].
