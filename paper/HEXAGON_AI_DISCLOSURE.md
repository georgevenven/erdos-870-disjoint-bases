# AI Assistance and Verification Provenance Disclosure

**Manuscript:** *Disjoint representations in additive bases without minimal subbases*
**Author:** George Vengrovski
**Companion repository:** `https://github.com/georgevenven/erdos-870-disjoint-bases`

The manuscript is primarily AI-generated. No human verification is reported. OpenAI Codex prepared the 23 December revision and checked the comparison with Koch’s Theorem 1. The Lean files are unchanged.

## 1. Role of AI systems

Large language models (LLMs) were used extensively throughout this work, including to:

- explore proof strategies, among them:
  - the box lemma with its tree of forced choices (Lemma 2);
  - the stage construction with four rows, pads, and left and right terms (Sections 4–6);
  - the strict extension to every summand rule;
  - the parity argument for the least order;
- write and iterate on the Lean 4.24.0 / Mathlib v4.24.0 formalization, together with its kernel replay and diagnostics;
- write the exact-arithmetic checker `scripts/check_intervals.py`;
- search the literature and check citations against primary sources (scans, publisher pages, arXiv, GitHub);
- write and typeset the manuscript in AMS pdfLaTeX.

## 2. Independent machine verification

`bash lean/verify.sh --full` in the companion repository checks every part of Theorem 1 with the Lean 4.24.0 kernel, against the explicit definitions there. `verification/lean-replay.log` is the transcript of the original run on 15 December 2026. A [fresh run](../verification/lean-replay-v1.log) on the [source revision for Hexagon v1](https://github.com/georgevenven/erdos-870-disjoint-bases/tree/7f84e17ca24a1826bd24e2038dd36d930858a3fb) passed in 483 s with `--offline` and a local Mathlib build.

- **Toolchain:** Lean 4.24.0 and Mathlib v4.24.0, pinned in `lean/lean-toolchain` and `lean/lake-manifest.json` (revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`).
- **Proof hygiene:** none of the 38 proof files contains `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `extern`, `partial` or metaprogramming commands.
- **Axiom audit (`verification/axioms.log`):** there are 97 `#print axioms` reports.
  - 95 depend on exactly `[propext, Classical.choice, Quot.sound]`, 1 (`DisjointBasis.Strict.covers_iff`) on `[propext, Classical.choice]` only, and 1 (`StrictReview.stagger_example`) on no axioms.
  - The reports are identical in the single file `lean/AllChecks.lean` (6,199 lines, compiled with warnings treated as errors) and in the modular build of its 35 modules.
- **Kernel replay (`verification/kernel-replay.log`):** all 1,285 project declarations (1,048 theorems, 0 unsafe) are replayed in the kernel. Their closure of 18,471 constants is then replayed from an empty environment.
- **Statement audit:**
  - The types of `StatementAudit.disjoint_counterexample` and `SourceCheck.no_threshold` use only library constants.
  - The only project constant in the types of the `DisjointBasis.Strict` main theorems is the membership function `DisjointBasis.Strict.member`.
- **Exact arithmetic (`verification/arithmetic.log`):** `scripts/check_intervals.py` reads the interval tables of Sections 4–6 from `main.tex` and rechecks them with integer and rational arithmetic.
- **Integrity:** `verification/SHA256SUMS` lists the Lean sources, the expected outputs, the scripts and `paper/main.tex`.

## 3. What is machine-checked and what is not

To avoid ambiguity during review, here is what the Lean kernel checks and what it does not.

1. **Machine-checked (Lean 4.24.0).**
   - Theorem 1 (i)–(iii) with the explicit constant $c_h=(14400(1+k(5+k)))^{-k}$, for one computable set (`DisjointBasis.Strict.quantitative`, `DisjointBasis.Strict.every_rule`, `OrderCheck.true_order`).
   - The answer to Problem 3 under the disjoint-count reading, with nondecreasing $h$-tuples (`SourceCheck.no_threshold`).
   - The version with library definitions only (`StatementAudit.disjoint_counterexample`).
   - Strict bases in the definitions of Erdős–Nathanson–Tetali (1995) (`StrictReview.ent95_strict`, `StrictReview.ent95_ordinary`).
   - The bounded disjoint count of dilations with finite fillers (`SourceCheck.finite_fillers`).
2. **Paper-level, not formalized in Lean.**
   - The consequences drawn in Section 1 from other papers' theorems and questions: [ErNa87, p. 93], [ErNaTe95, §4 and Thm. 1], [Na90, Thm. 6], [Na89a], [Na89b], [Na23].
   - The comparison with prior work, including Koch’s construction in the revised manuscript. No priority claim is made.
3. **Scope.**
   - Lean checks the theorems relative to the formal definitions. How these match the informal conventions of Erdős–Nathanson (1988) and later formulations is a mathematical judgment; Section 1 makes it explicit.
   - The Lean witness `Strict.member` is computed by a search through finite stage data in a fixed order. We do not claim that it equals the set given by the lexicographic choices described in Section 3.
   - The arithmetic script checks only the finite interval template.
