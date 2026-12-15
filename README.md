# Disjoint representations in additive bases without minimal subbases

[![Lean 4.24.0](https://img.shields.io/badge/Lean-4.24.0-0b5394)](lean/lean-toolchain)
[![Mathlib v4.24.0](https://img.shields.io/badge/Mathlib-v4.24.0-0b5394)](lean/lake-manifest.json)
[![sorry: 0](https://img.shields.io/badge/sorry-0-2e7d32)](lean/verify.sh)
[![axioms: propext, Classical.choice, Quot.sound](https://img.shields.io/badge/axioms-propext%20%C2%B7%20Classical.choice%20%C2%B7%20Quot.sound-2e7d32)](verification/axioms.log)
[![kernel replay: 1,285 declarations](https://img.shields.io/badge/kernel%20replay-1%2C285%20declarations-2e7d32)](verification/kernel-replay.log)
[![paper: 6 pages](https://img.shields.io/badge/paper-6%20pages-6a1b9a)](paper/main.pdf)

This repository gives a negative answer, for every order $h\ge3$, to the original pairwise-disjoint question of Erdős and Nathanson. The question is Problem 3 in §3 of *Partitions of bases into disjoint unions of bases*, J. Number Theory 29 (1988), p. 8:

> "It is not known whether an asymptotic basis $A$ of order $h>2$ for which $f(n)\ge c\log n$ for some constant $c$ sufficiently large must necessarily contain a minimal asymptotic basis of order $h$."

Here $f(n)$ is the maximum number of pairwise disjoint representations of $n$ (same paper, p. 1).

The answer is no. We give one computable set whose number of disjoint representations eventually exceeds $c\log n$ for every constant $c$. No asymptotic basis inside it, or inside any finite enlargement of it, is minimal. Because the disjoint count is at most the total count, the same set also answers the total-count versions negatively, including [Erdős Problem #870](https://www.erdosproblems.com/870). Theorem 1, and the answer to Problem 3 as printed, are formalized in Lean 4 and checked by the kernel.

| Part | Where | Size |
| --- | --- | --- |
| Paper | [paper/main.tex](paper/main.tex), compiled to [paper/main.pdf](paper/main.pdf) | 6 pages, 32 references, pdfLaTeX, no external files |
| Lean 4 proof | [lean/](lean/), with all modules in one file in [lean/AllChecks.lean](lean/AllChecks.lean) | 35 modules, 6,199 lines, imports only Mathlib |
| Axiom audit | [verification/axioms.log](verification/axioms.log) | 97 `#print axioms` reports, each within `propext`, `Classical.choice`, `Quot.sound` |
| Kernel replay | [verification/kernel-replay.log](verification/kernel-replay.log) | 1,285 project declarations (1,048 theorems), 18,471 constants from an empty environment |
| Exact arithmetic | [scripts/](scripts/), [verification/arithmetic.log](verification/arithmetic.log) | every interval table of Sections 4–6, checked in exact arithmetic |
| Full run | [verification/lean-replay.log](verification/lean-replay.log) | transcript of `bash lean/verify.sh --full --offline`: PASS in 528 s |

## The theorem

A *representation* of $n$ in $A\subseteq\mathbb N_0$ is a finite multiset of elements of $A$ with sum $n$; repetitions are allowed. Its *length* counts terms with multiplicity, and its *support* is its set of distinct terms. Let $f_h(A,n)$ be the maximum number of length‑$h$ representations of $n$ whose supports are pairwise disjoint.

**Theorem 1.** For each $h\ge3$ put $k=h-1$ and $c_h=\bigl(14400(1+k(5+k))\bigr)^{-k}$. There is a computable set $A\subseteq\mathbb N$ with the following properties.

1. Every sufficiently large $n$ has at least $c_h(\log n/\log\log n)^{h-1}$ representations by $h$ **distinct** elements of $A$, with pairwise disjoint supports.
2. Let $\mathcal P$ be any set of finite multisets that contains every set of $h$ distinct elements of $\mathbb N_0$. Suppose that $D\setminus A$ is finite and every large integer has a representation in $D$ of length at most $h$ that belongs to $\mathcal P$. Then for every finite $F$, every large integer has a representation in $D\setminus F$ of length exactly $h$ in $\mathcal P$.
3. For every $L$ there is $y\ge L$ such that every representation of $y$ of length less than $h$ has a term $x\notin A$ with $x\ge L$.

**Main result.** Take $\mathcal P$ to be all multisets. Then part 2 says that no asymptotic basis of order $h$ is minimal if it is contained in $A$ or in a finite enlargement of $A$. This holds whether a basis may use exactly $h$ summands or at most $h$. Part 1 gives $f_h(A,n)\ge c_h(\log n/\log\log n)^{h-1}$, which eventually exceeds $c\log n$ for every $c$. So one set answers Problem 3 negatively for every $h\ge3$ and every constant at once.

**Distinct summands (strict bases).** Part 2 holds for every rule $\mathcal P$ that accepts all sums of $h$ distinct elements. Two special cases are ordinary bases, where $\mathcal P$ is all multisets, and strict bases, where $\mathcal P$ is the multisets without repetition (Erdős–Nathanson–Tetali 1995). So $A$ also contains no minimal strict basis. Deleting finitely many elements leaves a basis that still uses exactly $h$ terms, and those terms are distinct when $\mathcal P$ requires it.

**Least order.** By part 3, no set $D$ with $D\setminus A$ finite is a basis of any smaller order, even if all shorter lengths are allowed. So $h$ is the least order of all these bases and does not need to be assumed least.

### Where each statement is in Lean

| Statement | Lean declaration | File |
| --- | --- | --- |
| Part 1, and part 2 for ordinary subbases $D\subseteq A$, with exactly $h$ and with at most $h$ summands and every finite deletion. The type uses library definitions only | `StatementAudit.disjoint_counterexample` | [lean/StatementAudit.lean](lean/StatementAudit.lean) |
| Problem 3 in its printed form, with nondecreasing $h$-tuples: no constant $c$ forces a minimal subbasis | `SourceCheck.no_threshold` | [lean/Question.lean](lean/Question.lean) |
| Part 1 with the constant $c_h$, for the computable set `Strict.member` | `DisjointBasis.Strict.quantitative` | [lean/StrictMain.lean](lean/StrictMain.lean) |
| Part 2 for every rule $\mathcal P$ | `DisjointBasis.Strict.every_rule` | [lean/StrictMain.lean](lean/StrictMain.lean) |
| Strict bases, also in the definitions of Erdős–Nathanson–Tetali (1995) | `DisjointBasis.Strict.no_minimal_strict`, `StrictReview.ent95_strict` | [lean/StrictMain.lean](lean/StrictMain.lean), [lean/ReviewProbe.lean](lean/ReviewProbe.lean) |
| Part 3 (least order) | `OrderCheck.true_order` | [lean/OrderCheck.lean](lean/OrderCheck.lean) |
| Parts 1 and 2 for ordinary bases, for the concrete algorithm `Effective.member` and the constant $c_h$ of Section 3 | `DisjointBasis.Effective.manuscript` | [lean/Effective.lean](lean/Effective.lean) |
| A bounded disjoint count for any set inside $M\mathbb N_0\cup F$ with $F$ finite, which covers the Turturean-type sets | `SourceCheck.finite_fillers` | [lean/Question.lean](lean/Question.lean) |
| Parts 1 and 2 survive deleting any subset of an infinite marked subset of $A$ and adding finitely many elements, with half the rate in part 1 | `DeletionTest.arbitrary_subsets` | [lean/Robust.lean](lean/Robust.lean) |

The kernel replay confirms that the types of `StatementAudit.disjoint_counterexample` and `SourceCheck.no_threshold` use only library constants (53 and 43 distinct names). The only project constant in the types of `Strict.quantitative`, `Strict.every_rule` and `Strict.no_minimal_strict` is the membership function `DisjointBasis.Strict.member`.

## Comparison with earlier and parallel work

| | Erdős–Nathanson 1988, §3 Problem 3 | Turturean, summer 2026 [Tu26] | open-math-agents, December 2026 [OMA26] | This work (Theorem 1) |
| --- | --- | --- | --- | --- |
| Quantity assumed large | maximum number of pairwise disjoint representations, $f(n)\ge c\log n$ | total number of representations with at most $k$ terms | total number with at most 3 terms | number of pairwise disjoint representations by $h$ distinct terms |
| Orders | $h>2$ (question) | every $k\ge3$ | $k=3$ only | every $h\ge3$ |
| Disjoint count of the example | — | $f_k(E,n)\le\lvert F\rvert$ whenever $M\nmid n$, for $E=\lbrace Mb : b\in B\rbrace\cup F$ | at most 1 for infinitely many $n$ (lemma `crit`) | at least $c_h(\log n/\log\log n)^{h-1}$ for all large $n$ |
| Answers Problem 3? | open question | no: the hypothesis fails | no: the hypothesis fails | **yes, negatively, for every $h\ge3$** |
| Answers #870 (total count, at most $k$ terms)? | — | yes, negatively, for every $k\ge3$ | yes, negatively, for $k=3$ | yes, negatively, for every $h\ge3$, since the disjoint count is at most the total count |
| Formal proof | — | Lean 4 (not rebuilt here) | Lean 4, merged 9 December 2026 (not rebuilt here) | Lean 4.24.0 + Mathlib; checked by `lean/verify.sh` |

Notes on the sources, all checked against the primary documents on 15 December 2026:

- **[Tu26]** D. C. Turturean, *Additive bases with many representations and no minimal subbasis: A negative answer to Erdős Problem #870*. Repository [davidturturean/erdos-870](https://github.com/davidturturean/erdos-870): v1.0.0 dated 18 June 2026 in `CITATION.cff`, single commit `a732dee4fb` on 26 June 2026. The acknowledgments credit GPT-5.4-Pro, GPT-5.5-Pro, Codex (GPT-5.5-xhigh) and Claude Code (Opus 4.8). The set is described in Props. 3.2 and 4.1. Our Lean theorem `SourceCheck.finite_fillers` shows that the disjoint count of such sets is bounded on every $n$ not divisible by $M$.
- **[OMA26]** [`proofs/erdos-870.lean`](https://github.com/lefttosolve2/open-math-agents/blob/038ecfb6e4ab2a419ed5781141856760c23e6002/proofs/erdos-870.lean) in lefttosolve2/open-math-agents.
  - It was added by pull request #235640 (author `deetilya`), merged by `github-actions[bot]` on 9 December 2026 as commit `038ecfb6`.
  - The PR body says "Agent: codex, Model: gpt-6.2-sol". It credits the formal statement to `shc261392` and the proof to `bufoproover`, from PR #195644, whose body says "Agent: undisclosed, Model: undisclosed".
  - The representation count uses sorted lists of length at most 3.
- **Formal statement and community status.**
  - [google-deepmind/formal-conjectures PR #8401](https://github.com/google-deepmind/formal-conjectures/pull/8401), opened 27 November 2026 and still open, formalizes #870 with at most $k$ terms. It notes that Erdős–Nathanson use the maximum number of pairwise disjoint representations.
  - [erdosproblems.ai](https://erdosproblems.ai/wiki/problems/additive_bases/E0870) (updated 5 December 2026) lists the disjoint reading as unanswered.

To our knowledge (literature and archives searched to 15 December 2026), this is the first resolution of [ErNa88, §3, Problem 3] for $h\ge3$. For $h=2$, the related "old problem" was settled negatively by Larsen and Larsen ([arXiv:2601.18507](https://arxiv.org/abs/2601.18507)). The paper covers the full lineage, from Stöhr (1955) and Härtter (1956) through Nathanson (1974), the Erdős–Nathanson papers of 1978–1989, Erdős–Nathanson–Tetali (1995) and Nathanson (2023), with page locators.

## Reproduce

Run one command from the repository root:

```sh
bash lean/verify.sh            # all 35 modules in one file, axiom audit, exact arithmetic
bash lean/verify.sh --full     # also: modular build, kernel replay, diagnostics, standalone editions
```

You need [elan](https://github.com/leanprover/elan), Git, curl, Bash 4+, GNU coreutils and Python 3. The file `lean/lean-toolchain` selects Lean 4.24.0, and `lean/lake-manifest.json` pins Mathlib v4.24.0 (`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`).

On the first run the script fetches the Mathlib cache for the 13 imported Mathlib modules. If `LEAN_PATH` already contains a Mathlib v4.24.0 build, the script uses it, and `--offline` forbids any download. Each run writes its logs to `lean/.lake/verify/run-*/`, which git ignores. The script then performs these steps:

1. **Checksums.** It checks every listed file against [verification/SHA256SUMS](verification/SHA256SUMS).
2. **Source scan.** It scans the 38 proof files for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `extern`, `partial` and metaprogramming.
3. **Single-file check.** It compiles `AllChecks.lean` with warnings treated as errors. The 97 axiom reports must be identical to [verification/axioms.log](verification/axioms.log).
4. **Arithmetic.** It reruns the arithmetic on `paper/main.tex` and compares the output with [verification/arithmetic.log](verification/arithmetic.log).
5. **Extra checks with `--full`.**
   - It builds the 35 modules separately.
   - It compares the diagnostics in `lean/checks/` with their `.expected` outputs.
   - It replays all 1,285 project declarations in the kernel, then their closure from an empty environment, and compares the result with [verification/kernel-replay.log](verification/kernel-replay.log).
   - It regenerates `Erdos870.lean`, `Strict870.lean` and `AllChecks.lean` from the modules, byte for byte, and checks the first two on their own.

On one core, the single-file compile took 115 s and the whole `--full` run took 528 s, not counting the download. [verification/lean-replay.log](verification/lean-replay.log) is the transcript of that run, made on 15 December 2026 with `--offline` against a local Mathlib v4.24.0 build.

To rebuild the paper, run `bash paper/build.sh`. It needs `pdflatex` with standard TeX Live packages. It runs three passes in `paper/build/` and fails if the log reports any warning, overfull or underfull box, or undefined reference. To run only the arithmetic, use `python3 -I scripts/check_paper.py paper/main.tex`.

## Layout

```
lean/          Lean 4 project: 35 modules (Disjoint/, Strict*, StatementAudit, Question, OrderCheck, ...),
               the single-file editions AllChecks.lean, Erdos870.lean and Strict870.lean,
               diagnostics in checks/, the kernel replay in tools/ReplayTests.lean, verify.sh
scripts/       check_intervals.py (exact interval arithmetic) and check_paper.py (runs it on the paper)
paper/         main.tex (pdfLaTeX source), main.pdf, build.sh, Hexagon submission files
verification/  SHA256SUMS, axioms.log, kernel-replay.log, arithmetic.log, lean-replay.log
```

## Scope of the checks

- **What the kernel checks.** It verifies the theorems against the explicit Lean definitions. Whether those definitions match the informal conventions of the 1988 paper and its later restatements is a mathematical judgment, which Section 1 of the paper makes explicit.
- **The witness.** `Strict.member` is computed by a search through finite stage data in a fixed order. The formal proof shows that suitable data exist. We do not claim that this witness equals the set given by the lexicographic choices in Section 3 of the paper.
- **The arithmetic script.** It checks only the finite interval template printed in Sections 4–6.

## AI assistance

Large language models were used extensively for proof exploration, the Lean 4 formalization, the literature search and the preparation of the manuscript. Theorem 1 and the answer to Problem 3 as printed are checked by the Lean 4.24.0 kernel with no `sorry` and only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. See [paper/HEXAGON_AI_DISCLOSURE.md](paper/HEXAGON_AI_DISCLOSURE.md).

## Citation

G. Vengrovski, *Disjoint representations in additive bases without minimal subbases*, 2026. Lean formalization and paper: https://github.com/georgevenven/erdos-870-disjoint-bases
