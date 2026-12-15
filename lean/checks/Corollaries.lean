import Effective

/-!
Independent check of consequences for the explicit set. These two proofs
are from the integration referee. No proof module imports this test.
The first derives both notions of nonminimality from the displayed
statement alone. The second uses the general facts about maximal
families from Disjoint.Source and Disjoint.Maximal as well.
-/

open DisjointBasis

namespace IntegrationProbe

theorem corollaries (h : ℕ) (hh : 3 ≤ h) :
    let A := {n : ℕ | Effective.member h n = true}
    let exactH := fun D : Set ℕ =>
      ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ,
        u.card = h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ D
    let atMostH := fun D : Set ℕ =>
      ∃ N : ℕ, ∀ n ≥ N, ∃ j : ℕ, 1 ≤ j ∧ j ≤ h ∧ ∃ u : Multiset ℕ,
        u.card = j ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ D
    atMostH A ∧
    (∀ D : Set ℕ, (D \ A).Finite → exactH D → ∃ B ⊂ D, exactH B) ∧
    (∀ D : Set ℕ, (D \ A).Finite → atMostH D → ∃ B ⊂ D, atMostH B) ∧
    (∀ D ⊆ A, exactH D → ∀ E : Set ℕ, E.Finite → exactH (D \ E)) ∧
    (∀ D ⊆ A, atMostH D → ∀ E : Set ℕ, E.Finite → atMostH (D \ E)) ∧
    ¬ (∃ D ⊆ A, exactH D ∧ ∀ B ⊂ D, ¬ exactH B) ∧
    ¬ (∃ D ⊆ A, atMostH D ∧ ∀ B ⊂ D, ¬ atMostH B) := by
  intro A exactH atMostH
  obtain ⟨-, -, hexA, -, -, hfin⟩ := Effective.manuscript h hh
  have toM : ∀ D, atMostH D → ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ,
      1 ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ D := by
    rintro D ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨j, hj1, hjh, u, hu, hs, hm⟩ := hN n hn
    exact ⟨u, hu ▸ hj1, hu ▸ hjh, hs, hm⟩
  have ex2at : ∀ D, exactH D → atMostH D := by
    rintro D ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨u, hu, hs, hm⟩ := hN n hn
    exact ⟨h, by omega, le_rfl, u, hu, hs, hm⟩
  have stab : ∀ D : Set ℕ, (D \ A).Finite → atMostH D →
      ∀ E : Set ℕ, E.Finite → exactH (D \ E) :=
    fun D hD hb E hE => hfin D hD (toM D hb) E hE
  have inhabited : ∀ D, atMostH D → ∃ x, x ∈ D := by
    rintro D ⟨N, hN⟩
    obtain ⟨j, hj1, -, u, hu, -, hm⟩ := hN N le_rfl
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < u.card by omega)
    exact ⟨x, hm x hx⟩
  have proper : ∀ D : Set ℕ, (D \ A).Finite → atMostH D → ∃ B ⊂ D, exactH B := by
    intro D hD hb
    obtain ⟨x, hx⟩ := inhabited D hb
    exact ⟨D \ {x}, Set.diff_singleton_ssubset.mpr hx, stab D hD hb {x} (Set.finite_singleton x)⟩
  have sub : ∀ D ⊆ A, (D \ A).Finite := fun D hD => by
    rw [Set.diff_eq_empty.mpr hD]
    exact Set.finite_empty
  refine ⟨ex2at A hexA, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D hD he
    exact proper D hD (ex2at D he)
  · intro D hD ha
    obtain ⟨B, hB, hb⟩ := proper D hD ha
    exact ⟨B, hB, ex2at B hb⟩
  · intro D hD he E hE
    exact stab D (sub D hD) (ex2at D he) E hE
  · intro D hD ha E hE
    exact ex2at _ (stab D (sub D hD) ha E hE)
  · rintro ⟨D, hD, he, hmin⟩
    obtain ⟨B, hB, hb⟩ := proper D (sub D hD) (ex2at D he)
    exact hmin B hB hb
  · rintro ⟨D, hD, ha, hmin⟩
    obtain ⟨B, hB, hb⟩ := proper D (sub D hD) ha
    exact hmin B hB (ex2at B hb)

/-- The "maximal" wording of EN88 Theorems 4-5 for the explicit set: every
inclusion-maximal disjoint family eventually exceeds any constant times log n.
Uses the statement of `manuscript` and the generic lemmas `Source.le_max` and
`Source.maximal_card` (valid for every set A). -/
theorem maximal_reading (h : ℕ) (hh : 3 ≤ h) (C : ℝ) (hC : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ F, Source.MaximalFamily {n : ℕ | Effective.member h n = true} h n F →
      C * Real.log n ≤ (F.card : ℝ) := by
  have hp : 0 < h := by omega
  have hh' : (0:ℝ) < h := by exact_mod_cast hp
  obtain ⟨-, -, -, -, hq, -⟩ := Effective.manuscript h hh
  obtain ⟨N, hN⟩ := hq (C * h) (by positivity)
  refine ⟨N, fun n hn F hF => ?_⟩
  obtain ⟨G, -, hG, hval, hdisj⟩ := hN n hn
  have hfam : Source.Family {n : ℕ | Effective.member h n = true} h n G := by
    refine ⟨fun u hu => ⟨(hval u hu).1, (hval u hu).2.1, (hval u hu).2.2.2⟩, ?_⟩
    intro u hu v hv hne
    show Disjoint u.toFinset v.toFinset
    exact Finset.disjoint_left.mpr fun {x} hxu hxv =>
      hne (hdisj u hu v hv x (Multiset.mem_toFinset.mp hxu) (Multiset.mem_toFinset.mp hxv))
  have hle : (G.card : ℝ) ≤ (F.card : ℝ) * h := by
    exact_mod_cast (Source.le_max hp hfam).trans (Source.maximal_card hp hF)
  have key : (C * Real.log n) * h ≤ (F.card : ℝ) * h :=
    calc (C * Real.log n) * h = C * h * Real.log n := by ring
      _ ≤ G.card := hG
      _ ≤ F.card * h := hle
  exact le_of_mul_le_mul_right key hh'

end IntegrationProbe

#print axioms IntegrationProbe.corollaries
#print axioms IntegrationProbe.maximal_reading
