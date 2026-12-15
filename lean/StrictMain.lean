import StrictDeletion

/-!
A single effectively specified set for all repetition rules admitting every
unordered h-term representation by distinct summands. Lower bounds use
disjoint families of internally distinct multisets. The quantifier on P is
inside the theorem for one fixed set. Both main types are fully expanded,
except for the Boolean function defining that set.
-/

namespace DisjointBasis.Strict

theorem quantitative (h : ℕ) (hh : 3 ≤ h) :
    let A := {n : ℕ | member h n = true}
    let k := h-1
    let c : ℝ := ((14400 * (1 + (k:ℝ) * (5 + k)))^k)⁻¹
    A.Infinite ∧ 0 ∉ A ∧ 0 < c ∧
      (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∃ F : Finset (Multiset ℕ),
        c * (Real.log n / Real.log (Real.log n))^k ≤ (F.card : ℝ) ∧
        C * Real.log n ≤ (F.card : ℝ) ∧
        (∀ u ∈ F, u.card = h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ A) ∧
        ∀ u ∈ F, ∀ v ∈ F, ∀ x ∈ u, x ∈ v → u = v) := by
  classical
  intro A k c
  let s := run hh
  have eq : A = s.union := Set.ext (membership hh)
  have hp : 0 < h := by omega
  have hc : c = (factor h)⁻¹ := by
    change ((14400 * cost (h-1))^(h-1))⁻¹ = _
    unfold factor
    rw [← mul_pow]
    ring
  have pos : 0 < c := hc.symm ▸ inv_pos.mpr (factor_pos h)
  have ha := effective_counterexample h hh
  refine ⟨?_, fun h0 => (lt_irrefl _) (ha.positive _ h0),
    pos, ?_⟩
  · intro hf
    obtain ⟨N,hN⟩ := ha.short_deletion A (fun _ he => he) ha.short_basis A hf
    obtain ⟨l, hl, _, _, hm⟩ := hN N le_rfl
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos hl
    exact (hm x hx).2 (hm x hx).1
  · intro C hC
    obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp
      (rate_dominates_log hh (show 0 < C/c by positivity))
    obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp
      ((compare_scales h).and (IntegerChoice.dominates hh))
    refine ⟨max M (max (jump (s.a 0)) (jump (jump L))),?_⟩
    intro n hn
    have hnm := (le_max_left _ _).trans hn
    have hn' := (le_max_right _ _).trans hn
    obtain ⟨a,hl,hu,m,hm,pack⟩ := s.supply hp ((le_max_left _ _).trans hn')
    have hLa : L ≤ a := le_of_not_gt fun hlt =>
      (not_lt_of_ge ((jump_mono (jump_mono hlt.le)).trans ((le_max_right _ _).trans hn'))) hu
    obtain ⟨hupp,hvol⟩ := hL a hLa
    have ha' : c * rate h n ≤ m := by
      rw [hc]
      exact (inv_mul_le_iff₀ (factor_pos h)).mpr (hupp n hl hu m (hvol.trans hm))
    rw [← eq] at pack
    obtain ⟨F,hF,valid,nd⟩ := Source.unordered hp pack
    have hq : c * rate h n ≤ (F.card : ℝ) := ha'.trans (by exact_mod_cast hF)
    have hlog := hM n hnm
    rw [div_mul_eq_mul_div, div_le_iff₀ pos, mul_comm _ c] at hlog
    refine ⟨F,hq,hlog.trans hq,?_,?_⟩
    · intro u hu
      obtain ⟨he,hs,hm'⟩ := valid.1 u hu
      exact ⟨he,hs,nd u hu,hm'⟩
    · intro u hu v hv x hxu hxv
      by_contra hne
      have hd : Disjoint u.toFinset v.toFinset := valid.2 hu hv hne
      exact Finset.disjoint_left.mp hd (Multiset.mem_toFinset.mpr hxu)
        (Multiset.mem_toFinset.mpr hxv)

/-- There is no minimal subbasis even after finitely many elements are adjoined.
P may allow all repetitions, none, or any intermediate pattern. -/
theorem every_rule (h : ℕ) (hh : 3 ≤ h) :
    let A := {n : ℕ | member h n = true}
    let covers := fun (P : Multiset ℕ → Prop) (D : Set ℕ) (lo : ℕ) =>
      ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ, lo ≤ u.card ∧ u.card ≤ h ∧
        u.sum = n ∧ P u ∧ ∀ x ∈ u, x ∈ D
    ∀ P : Multiset ℕ → Prop, (∀ u, u.card = h → u.Nodup → P u) →
      covers P A h ∧
      (∀ D : Set ℕ, (D \ A).Finite → covers P D 1 →
        ∀ F : Set ℕ, F.Finite → covers P (D \ F) h) ∧
      (∀ lo, 1 ≤ lo → lo ≤ h → ∀ D : Set ℕ, (D \ A).Finite → covers P D lo →
        ∃ E ⊂ D, covers P E lo) := by
  intro A covers P acc
  have keep : ∀ D : Set ℕ, (D \ A).Finite → covers P D 1 →
      ∀ F : Set ℕ, F.Finite → covers P (D \ F) h :=
    fun D hd hb F hf => covers_iff.mp (finite_changes h hh P acc D hd (covers_iff.mpr hb) F hf)
  refine ⟨?_,keep,?_⟩
  · obtain ⟨_,_,_,pack⟩ := quantitative h hh
    obtain ⟨N,hN⟩ := pack 1 (by norm_num)
    refine ⟨max N 2,fun n hn => ?_⟩
    obtain ⟨F,_,hlog,hv,_⟩ := hN n ((le_max_left _ _).trans hn)
    have h2 : 2 ≤ n := (le_max_right _ _).trans hn
    have hp : 0 < (F.card : ℝ) :=
      lt_of_lt_of_le (by rw [one_mul]; exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))) hlog
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < F.card by exact_mod_cast hp)
    obtain ⟨hc,hs,hn,hm⟩ := hv u hu
    exact ⟨u,hc.ge,hc.le,hs,acc u hc hn,hm⟩
  · rintro lo hl hu D hd hb
    obtain ⟨N,hN⟩ := hb
    obtain ⟨u,hu',_,_,_,hm⟩ := hN N le_rfl
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < u.card by omega)
    have sub : D \ {x} ⊂ D :=
      (Set.ssubset_iff_of_subset (fun _ h => h.1)).mpr ⟨x,hm x hx,fun h => h.2 rfl⟩
    have short : covers P D 1 := by
      refine ⟨N,fun n hn => ?_⟩
      obtain ⟨v,hv,rest⟩ := hN n hn
      exact ⟨v,hl.trans hv,rest⟩
    obtain ⟨M,hM⟩ := keep D hd short _ (Set.finite_singleton x)
    refine ⟨_,sub,M,fun n hn => ?_⟩
    obtain ⟨v,hv,rest⟩ := hM n hn
    exact ⟨v,hu.trans hv,rest⟩

/-- Specialization to strict bases. Both the premise and conclusion require
distinct summands, and the basis can be tested at any length cutoff. -/
theorem no_minimal_strict (h : ℕ) (hh : 3 ≤ h) :
    let A := {n : ℕ | member h n = true}
    let strict := fun (D : Set ℕ) (lo : ℕ) =>
      ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ, lo ≤ u.card ∧ u.card ≤ h ∧
        u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ D
    strict A h ∧
    (∀ D : Set ℕ, (D \ A).Finite → strict D 1 →
      ∀ F : Set ℕ, F.Finite → strict (D \ F) h) ∧
    (∀ lo, 1 ≤ lo → lo ≤ h →
      ¬∃ D ⊆ A, strict D lo ∧ ∀ E ⊂ D, ¬strict E lo) := by
  intro A strict
  obtain ⟨hb,hk,hn⟩ := every_rule h hh Multiset.Nodup (fun _ _ nd => nd)
  refine ⟨hb,hk,?_⟩
  rintro lo hl hu ⟨D,hd,hd',hmin⟩
  have fin : (D \ A).Finite := Set.finite_empty.subset (fun _ hx => (hx.2 (hd hx.1)).elim)
  obtain ⟨E,he,hb'⟩ := hn lo hl hu D fin hd'
  exact hmin _ he hb'

#print axioms quantitative
#print axioms every_rule
#print axioms no_minimal_strict

end DisjointBasis.Strict
