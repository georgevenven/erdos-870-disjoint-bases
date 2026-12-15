import Disjoint.Maximal

/-!
# Many disjoint representations without minimal subbases

A negative answer to the pairwise-disjoint interpretation of Erdős and
Nathanson, *Partitions of bases into disjoint unions of bases* (1988),
Section 3, Problem 3. The same set works for the exact and at-most versions.

The final statement below exposes all quantifiers used to count
representations. All of them use h distinct terms. In testing the basis
property, repetitions are allowed.
-/

namespace DisjointBasis

theorem counterexample (h : ℕ) (hh : 3 ≤ h) :
    ∃ A : Set ℕ, Counterexample A h :=
  assemble hh (Explicit.supply h hh)

/-- A fully expanded quantitative conclusion with no construction parameters. -/
theorem many_disjoint_no_minimal (h : ℕ) (hh : 3 ≤ h) :
    ∃ A : Set ℕ, (∀ x ∈ A, 0 < x) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
        ∃ F : Finset (List ℕ),
          c * (Real.log n / Real.log (Real.log n))^(h-1) ≤ (F.card:ℝ) ∧
          (∀ l ∈ F, l.length = h ∧ l.sum = n ∧ (∀ x ∈ l, x ∈ A) ∧ l.Nodup) ∧
          ∀ l ∈ F, ∀ q ∈ F, ∀ x ∈ l, x ∈ q → l = q) ∧
      Basis A h h ∧ Basis A 1 h ∧
      (∀ D ⊆ A, Basis D h h → ∀ E : Set ℕ, E.Finite → Basis (D \ E) h h) ∧
      (∀ D ⊆ A, Basis D 1 h → ∀ E : Set ℕ, E.Finite → Basis (D \ E) 1 h) ∧
      (∀ D ⊆ A, ¬ Minimal D h h) ∧ (∀ D ⊆ A, ¬ Minimal D 1 h) := by
  obtain ⟨A,ha⟩ := counterexample h hh
  refine ⟨A,ha.positive,?_,ha.exact_basis,ha.short_basis,ha.exact_deletion,ha.short_deletion,
    ha.no_minimal_exact,ha.no_minimal_short⟩
  obtain ⟨c,hc,N,hN⟩ := ha.count
  refine ⟨c,hc,N,?_⟩
  intro n hn
  obtain ⟨m,hm,F,hF,hv,hd⟩ := hN n hn
  refine ⟨F,hm.trans (by exact_mod_cast hF),?_,hd⟩
  intro l hl
  obtain ⟨⟨hs,he,hmem⟩,hu⟩ := hv l hl
  exact ⟨hs,he,hmem,hu⟩

/-- A single set beats every proposed logarithmic constant. -/
theorem no_logarithmic_threshold (h : ℕ) (hh : 3 ≤ h) :
    ∃ A : Set ℕ, (∀ x ∈ A, 0 < x) ∧ Basis A h h ∧ EveryConstant A h ∧
      (∀ D ⊆ A, ¬ Minimal D h h) ∧ (∀ D ⊆ A, ¬ Minimal D 1 h) := by
  obtain ⟨A,ha⟩ := counterexample h hh
  exact ⟨A,ha.positive,ha.exact_basis,ha.all_constants,ha.no_minimal_exact,ha.no_minimal_short⟩

#print axioms counterexample
#print axioms many_disjoint_no_minimal
#print axioms no_logarithmic_threshold
end DisjointBasis
