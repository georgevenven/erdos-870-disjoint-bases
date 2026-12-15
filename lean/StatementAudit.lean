import Disjoint

/-!
A check of the public statement independent of the project's definitions.
The type of the theorem below uses only library notions. No occurrence of
the construction, its hypotheses or any project predicate appears in it.
-/

namespace StatementAudit

open DisjointBasis

private theorem infinite_of_counterexample {A : Set ℕ} {h : ℕ}
    (hA : Counterexample A h) : A.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := hA.short_deletion A (by exact fun _ h => h) hA.short_basis A hfin
  obtain ⟨l, hlen, _, _, hm⟩ := hN N le_rfl
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos hlen
  exact (hm x hx).2 (hm x hx).1

/-- Quantified over one infinite positive set per order, both basis conventions,
    every subbasis, every finite deletion and every logarithmic constant.
    The exhibited representations have no repeated summands. The basis
    predicates allow all multisets, including those with repeated entries. -/
theorem disjoint_counterexample (h : ℕ) (hh : 3 ≤ h) :
    let exactH := fun D : Set ℕ =>
      ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ,
        u.card = h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ D
    let atMostH := fun D : Set ℕ =>
      ∃ N : ℕ, ∀ n ≥ N, ∃ j : ℕ, 1 ≤ j ∧ j ≤ h ∧ ∃ u : Multiset ℕ,
        u.card = j ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ D
    ∃ A : Set ℕ, A.Infinite ∧ 0 ∉ A ∧ exactH A ∧ atMostH A ∧
      (∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N,
        ∃ F : Finset (Multiset ℕ),
          c * (Real.log n / Real.log (Real.log n))^(h-1) ≤ (F.card : ℝ) ∧
          C * Real.log n ≤ (F.card : ℝ) ∧
          (∀ u ∈ F, u.card = h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ A) ∧
          ∀ u ∈ F, ∀ v ∈ F, ∀ x ∈ u, x ∈ v → u = v) ∧
      (∀ D ⊆ A, exactH D → ∀ E : Set ℕ, E.Finite → exactH (D \ E)) ∧
      (∀ D ⊆ A, atMostH D → ∀ E : Set ℕ, E.Finite → atMostH (D \ E)) ∧
      (∀ D ⊆ A, exactH D → ∃ B ⊂ D, exactH B) ∧
      (∀ D ⊆ A, atMostH D → ∃ B ⊂ D, atMostH B) := by
  classical
  obtain ⟨A,ha⟩ := counterexample h hh
  have hp : 0 < h := by omega
  have ex := Source.transfer (P := fun B => Source.AsymptoticBasis B h) hp
    ha.exact_deletion (fun _ => Source.exact_iff)
  have sh := Source.transfer (P := fun B => Source.AtMostBasis B h) (by decide : 0 < 1)
    ha.short_deletion (fun _ => Source.atMost_iff)
  refine ⟨A, infinite_of_counterexample ha, fun h0 => (lt_irrefl _) (ha.positive _ h0),
    Source.exact_iff.mpr ha.exact_basis, Source.atMost_iff.mpr ha.short_basis,
    ?_, ex.1, sh.1, ?_, ?_⟩
  · obtain ⟨c,hc,N,hN⟩ := ha.count
    refine ⟨c,hc,?_⟩
    intro C hC
    obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp
      (rate_dominates_log hh (show 0 < C/c by positivity))
    refine ⟨max N M,?_⟩
    intro n hn
    obtain ⟨m,hm,pack⟩ := hN n ((le_max_left _ _).trans hn)
    obtain ⟨F,hF,valid,nd⟩ := Source.unordered hp pack
    have hq : c * rate h n ≤ (F.card : ℝ) := hm.trans (by exact_mod_cast hF)
    have hlog := hM n ((le_max_right _ _).trans hn)
    rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm _ c] at hlog
    refine ⟨F,hq,hlog.trans hq,?_,?_⟩
    · intro u hu
      obtain ⟨he,hs,hm'⟩ := valid.1 u hu
      exact ⟨he,hs,nd u hu,hm'⟩
    · intro u hu v hv x hxu hxv
      by_contra hne
      have hd : Disjoint u.toFinset v.toFinset := valid.2 hu hv hne
      exact Finset.disjoint_left.mp hd (Multiset.mem_toFinset.mpr hxu)
        (Multiset.mem_toFinset.mpr hxv)
  · intro D hd hb
    by_contra hno
    exact ex.2 D hd ⟨hb,fun B hs hB => hno ⟨B,hs,hB⟩⟩
  · intro D hd hb
    by_contra hno
    exact sh.2 D hd ⟨hb,fun B hs hB => hno ⟨B,hs,hB⟩⟩

#print axioms disjoint_counterexample
end StatementAudit
