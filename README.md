# Disjoint representations in additive bases without minimal subbases

[![Lean 4.24.0](https://img.shields.io/badge/Lean-4.24.0-0b5394)](lean/lean-toolchain)
[![Mathlib v4.24.0](https://img.shields.io/badge/Mathlib-v4.24.0-0b5394)](lean/lake-manifest.json)
[![sorry: 0](https://img.shields.io/badge/sorry-0-2e7d32)](lean/verify.sh)
[![axioms: propext, Classical.choice, Quot.sound](https://img.shields.io/badge/axioms-propext%20%C2%B7%20Classical.choice%20%C2%B7%20Quot.sound-2e7d32)](verification/axioms.log)
[![kernel replay: 1,285 declarations](https://img.shields.io/badge/kernel%20replay-1%2C285%20declarations-2e7d32)](verification/kernel-replay.log)
[![paper: 6 pages](https://img.shields.io/badge/paper-6%20pages-6a1b9a)](paper/main.pdf)

[Hexagon 2612.06338v1](https://hexagonmath.org/abs/2612.06338v1) · [PDF](https://hexagonmath.org/pdf/2612.06338v1) · [TeX](paper/main.tex) · [View the Lean statement](lean/Question.lean) · [Download the single-file proof](https://raw.githubusercontent.com/georgevenven/erdos-870-disjoint-bases/main/lean/AllChecks.lean) · [Reproduce the checks](#reproduce)

**Can a basis have many pairwise disjoint representations of every sufficiently large integer yet contain no minimal basis?** Yes, for every order $h\ge3$. For each such $h$ we construct a computable set for which the number of disjoint representations eventually exceeds $c\log n$ for every fixed $c>0$. Every basis of order $h$ it contains survives every finite deletion. The same holds after adding finitely many elements.

This gives a negative answer to [Erdős and Nathanson (1988), §3, Problem 3, p. 8](https://combinatorica.hu/~p_erdos/1988-25.pdf#page=8) when $f(n)$ is read as the maximum number of pairwise disjoint representations, following their abstract. Different representations can share a summand. That distinction matters because the [catalogue version of Erdős Problem #870](https://www.erdosproblems.com/870) counts **all** representations and already had counterexamples. The [comparison below](#comparison-with-earlier-and-parallel-work) explains why those constructions leave the disjoint-count question separate.

| Part | Where | Size |
| --- | --- | --- |
| Paper | [paper/main.tex](paper/main.tex), compiled to [paper/main.pdf](paper/main.pdf) | 6 pages, 33 references, pdfLaTeX, no external files |
| Lean 4 proof | [lean/](lean/), with all modules in one file in [lean/AllChecks.lean](lean/AllChecks.lean) | 35 modules, 6,199 lines, imports only Mathlib |
| Axiom audit | [verification/axioms.log](verification/axioms.log) | 97 `#print axioms` reports, each within `propext`, `Classical.choice`, `Quot.sound` |
| Kernel replay | [verification/kernel-replay.log](verification/kernel-replay.log) | 1,285 project declarations (1,048 theorems), 18,471 constants from an empty environment |
| Exact arithmetic | [scripts/](scripts/), [verification/arithmetic.log](verification/arithmetic.log) | every interval table of Sections 4–6, checked in exact arithmetic |
| Full run | [Verification transcript](verification/lean-replay-v1.log) | All checks passed in 483 s on a fresh clone of the [23 December revision](https://github.com/georgevenven/erdos-870-disjoint-bases/tree/7f84e17ca24a1826bd24e2038dd36d930858a3fb) |

## The theorem

A *representation* of $n$ in $A\subseteq\mathbb N_0$ is a finite multiset of elements of $A$ with sum $n$; repetitions are allowed. Its *length* counts terms with multiplicity, and its *support* is its set of distinct terms. Let $f_h(A,n)$ be the maximum number of length‑$h$ representations of $n$ whose supports are pairwise disjoint.

**Theorem 1.** For each $h\ge3$ put $k=h-1$ and $c_h=\bigl(14400(1+k(5+k))\bigr)^{-k}$. There is a computable set $A\subseteq\mathbb N$ with the following properties.

1. Every sufficiently large $n$ has at least $c_h(\log n/\log\log n)^{h-1}$ representations by $h$ **distinct** elements of $A$, with pairwise disjoint supports.
2. Let $\mathcal P$ be any set of finite multisets that contains every set of $h$ distinct elements of $\mathbb N_0$. Suppose that $D\setminus A$ is finite and every large integer has a representation in $D$ of length at most $h$ that belongs to $\mathcal P$. Then for every finite $F$, every large integer has a representation in $D\setminus F$ of length exactly $h$ in $\mathcal P$.
3. For every $L$ there is $y\ge L$ such that every representation of $y$ of length less than $h$ has a term $x\notin A$ with $x\ge L$.

**Main result.** Take $\mathcal P$ to be all multisets. Then part 2 says that no asymptotic basis of order $h$ is minimal if it is contained in $A$ or in a finite enlargement of $A$. This holds whether a basis may use exactly $h$ summands or at most $h$. Part 1 gives $f_h(A,n)\ge c_h(\log n/\log\log n)^{h-1}$, which eventually exceeds $c\log n$ for every $c$. For each fixed $h\ge3$, one set works for all constants at once.

**Distinct summands (strict bases).** Part 2 holds for every rule $\mathcal P$ that accepts all sums of $h$ distinct elements. Two special cases are ordinary bases, where $\mathcal P$ is all multisets, and strict bases, where $\mathcal P$ is the multisets without repetition (Erdős–Nathanson–Tetali 1995). So $A$ also contains no minimal strict basis. Deleting finitely many elements leaves a basis that still uses exactly $h$ terms, and those terms are distinct when $\mathcal P$ requires it.

**Least order.** By part 3, no set $D$ with $D\setminus A$ finite is a basis of any smaller order, even if all shorter lengths are allowed. So $h$ is the least order of all these bases and does not need to be assumed least.

### Where each statement is in Lean

| Statement | Lean declaration | File |
| --- | --- | --- |
| Part 1, and part 2 for ordinary subbases $D\subseteq A$, with exactly $h$ and with at most $h$ summands and every finite deletion. The type uses library definitions only | `StatementAudit.disjoint_counterexample` | [lean/StatementAudit.lean](lean/StatementAudit.lean) |
| Problem 3 under the disjoint-count reading, with nondecreasing $h$-tuples: no constant $c$ forces a minimal subbasis | `SourceCheck.no_threshold` | [lean/Question.lean](lean/Question.lean) |
| Part 1 with the constant $c_h$, for the computable set `Strict.member` | `DisjointBasis.Strict.quantitative` | [lean/StrictMain.lean](lean/StrictMain.lean) |
| Part 2 for every rule $\mathcal P$ | `DisjointBasis.Strict.every_rule` | [lean/StrictMain.lean](lean/StrictMain.lean) |
| Strict bases, also in the definitions of Erdős–Nathanson–Tetali (1995) | `DisjointBasis.Strict.no_minimal_strict`, `StrictReview.ent95_strict` | [lean/StrictMain.lean](lean/StrictMain.lean), [lean/ReviewProbe.lean](lean/ReviewProbe.lean) |
| Part 3 (least order) | `OrderCheck.true_order` | [lean/OrderCheck.lean](lean/OrderCheck.lean) |
| Parts 1 and 2 for ordinary bases, for the concrete algorithm `Effective.member` and the constant $c_h$ of Section 3 | `DisjointBasis.Effective.manuscript` | [lean/Effective.lean](lean/Effective.lean) |
| A bounded disjoint count for any set inside $M\mathbb N_0\cup F$ with $F$ finite, which covers the Turturean-type sets | `SourceCheck.finite_fillers` | [lean/Question.lean](lean/Question.lean) |
| Parts 1 and 2 survive deleting any subset of an infinite marked subset of $A$ and adding finitely many elements, with half the rate in part 1 | `DeletionTest.arbitrary_subsets` | [lean/Robust.lean](lean/Robust.lean) |

The kernel replay confirms that the types of `StatementAudit.disjoint_counterexample` and `SourceCheck.no_threshold` use only library constants (53 and 43 distinct names). The only project constant in the types of `Strict.quantitative`, `Strict.every_rule` and `Strict.no_minimal_strict` is the membership function `DisjointBasis.Strict.member`.

## Comparison with earlier and parallel work

For any fixed order $h\ge3$, each construction below gives a counterexample to the total-count question in its stated range. The last column describes how many representations can simultaneously have disjoint supports.

| Construction | Orders | Maximum disjoint count |
| --- | --- | --- |
| [Turturean, June 2026](https://github.com/davidturturean/erdos-870) | $h\ge3$ | At most the size of a fixed finite set whenever $M\nmid n$ |
| [Koch, November 2026](https://doi.org/10.5281/zenodo.24667305) | $h\ge3$ | Lower limit equal to any prescribed positive integer |
| [Open Math Agents, December 2026](https://github.com/lefttosolve2/open-math-agents/blob/038ecfb6e4ab2a419ed5781141856760c23e6002/proofs/erdos-870.lean) | $h=3$ | At most one for infinitely many $n$ |
| [This paper, Theorem 1](paper/main.pdf) | $h\ge3$ | At least $c_h(\log n/\log\log n)^{h-1}$ for all sufficiently large $n$ |

- **[Ko26]** B. L. Koch, [*Polynomially many representations in additive bases without minimal subbases*](https://doi.org/10.5281/zenodo.24667305), v2.0, Theorem 1. For every fixed $0<\gamma<1/(h-1)$ the total count of representations by $h$ distinct terms is at least $n^\gamma$ for all sufficiently large $n$. The disjoint count in the same construction has finite lower limit. The 23 December revision adds this comparison and leaves the mathematical construction and Lean files unchanged.
- **[Tu26]** D. C. Turturean, *Additive bases with many representations and no minimal subbasis: A negative answer to Erdős Problem #870*. Repository [davidturturean/erdos-870](https://github.com/davidturturean/erdos-870): v1.0.0 dated 18 June 2026 in `CITATION.cff`, single commit `a732dee4fb` on 26 June 2026. The acknowledgments credit GPT-5.4-Pro, GPT-5.5-Pro, Codex (GPT-5.5-xhigh) and Claude Code (Opus 4.8). The set is described in Props. 3.2 and 4.1. Our Lean theorem `SourceCheck.finite_fillers` shows that the disjoint count of such sets is bounded on every $n$ not divisible by $M$.
- **[OMA26]** [`proofs/erdos-870.lean`](https://github.com/lefttosolve2/open-math-agents/blob/038ecfb6e4ab2a419ed5781141856760c23e6002/proofs/erdos-870.lean) in lefttosolve2/open-math-agents.
  - It was added by pull request #235640 (author `deetilya`), merged by `github-actions[bot]` on 9 December 2026 as commit `038ecfb6`.
  - The PR body says "Agent: codex, Model: gpt-6.2-sol". It credits the formal statement to `shc261392` and the proof to `bufoproover`, from PR #195644, whose body says "Agent: undisclosed, Model: undisclosed".
  - The representation count uses sorted lists of length at most 3.
- **Conventions.** [Formal Conjectures PR #8401](https://github.com/google-deepmind/formal-conjectures/pull/8401) and the [Erdős Problems discussion of Koch's construction](https://erdosproblems.ai/wiki/problems/additive_bases/E0870/claims/2026_11_30_koch) distinguish the total count from the maximum disjoint count.

The comparison makes no claim of priority. For $h=2$, the related "old problem" was settled negatively by Larsen and Larsen ([arXiv:2601.18507](https://arxiv.org/abs/2601.18507)). The paper discusses earlier work, from Stöhr (1955) and Härtter (1956) through Nathanson (1974), the Erdős–Nathanson papers of 1978–1989, Erdős–Nathanson–Tetali (1995) and Nathanson (2023), with page locators.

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

The [full verification run](verification/lean-replay-v1.log) used a clean checkout of the [23 December revision](https://github.com/georgevenven/erdos-870-disjoint-bases/tree/7f84e17ca24a1826bd24e2038dd36d930858a3fb) with a local Mathlib v4.24.0 build. It passed in 483 s with one Lean thread. It reproduced the recorded axiom list, the kernel replay and the [arithmetic results](verification/arithmetic.log). The [15 December transcript](verification/lean-replay.log) records the TeX hash of the [original manuscript](https://github.com/georgevenven/erdos-870-disjoint-bases/tree/1b0c33ba50c2454e41b5e13c1a4afc878ba9f122).

To rebuild the paper, run `bash paper/build.sh`. It needs `pdflatex` with standard TeX Live packages. It runs three passes in `paper/build/` and fails if the log reports any warning, overfull or underfull box, or undefined reference. To run only the arithmetic, use `python3 -I scripts/check_paper.py paper/main.tex`.

## Layout

```
lean/          Lean 4 project: 35 modules (Disjoint/, Strict*, StatementAudit, Question, OrderCheck, ...),
               the single-file editions AllChecks.lean, Erdos870.lean and Strict870.lean,
               diagnostics in checks/, the kernel replay in tools/ReplayTests.lean, verify.sh
scripts/       check_intervals.py (exact interval arithmetic) and check_paper.py (runs it on the paper)
paper/         main.tex (pdfLaTeX source), main.pdf, build.sh, Hexagon submission files
verification/  SHA256SUMS, axioms.log, kernel-replay.log, arithmetic.log, lean-replay.log, lean-replay-v1.log
```

## Scope of the checks

- **What the kernel checks.** It verifies the theorems against the explicit Lean definitions. Whether those definitions match the informal conventions of the 1988 paper and its later restatements is a mathematical judgment, which Section 1 of the paper makes explicit.
- **The witness.** `Strict.member` is computed by a search through finite stage data in a fixed order. The formal proof shows that suitable data exist. We do not claim that this witness equals the set given by the lexicographic choices in Section 3 of the paper.
- **The arithmetic script.** It checks only the finite interval template printed in Sections 4–6.

## AI assistance

Large language models were used extensively for proof exploration, the Lean 4 formalization, the literature search and the preparation of the manuscript. No human verification is reported. Theorem 1 and the disjoint-count formulation of Problem 3 are checked by the Lean 4.24.0 kernel with no `sorry` and only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. See [paper/HEXAGON_AI_DISCLOSURE.md](paper/HEXAGON_AI_DISCLOSURE.md).

## Citation

George Vengrovski, [*Disjoint representations in additive bases without minimal subbases*](https://hexagonmath.org/abs/2612.06338v1), Hexagon preprint 2612.06338v1 (2026).

[Hexagon BibTeX](https://hexagonmath.org/api/bibtex/2612.06338v1) · [Machine-readable citation](CITATION.cff) · [Source revision](https://github.com/georgevenven/erdos-870-disjoint-bases/tree/7f84e17ca24a1826bd24e2038dd36d930858a3fb)
