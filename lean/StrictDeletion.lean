import StrictEffective

/-!
P can impose any restrictions on repeated summands and representations of
length less than h. The only hypothesis is that it permits every h-term
multiset of distinct summands. We use ordinary protection even for those
tests. At exceptional integers, the original P-admissible representation
itself survives and is shown to have length h.
-/

namespace DisjointBasis.Strict
open Finset

def Covers (P : Multiset ℕ → Prop) (D : Set ℕ) (lo h : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∃ l : List ℕ, lo ≤ l.length ∧ l.length ≤ h ∧
    l.sum = n ∧ P l ∧ ∀ x ∈ l, x ∈ D

theorem covers_iff {P : Multiset ℕ → Prop} {D : Set ℕ} {lo h : ℕ} :
    Covers P D lo h ↔ ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ, lo ≤ u.card ∧
      u.card ≤ h ∧ u.sum = n ∧ P u ∧ ∀ x ∈ u, x ∈ D := by
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨l,hl,hu,hs,hP,hm⟩ := hN n hn
    exact ⟨l, by simpa, by simpa, by simpa, hP,fun x hx => hm x (Multiset.mem_coe.mp hx)⟩
  · rintro ⟨N,hN⟩
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨u,hl,hu,hs,hP,hm⟩ := hN n hn
    exact ⟨u.toList,by simpa,by simpa,by rw [← Multiset.sum_coe, Multiset.coe_toList,hs],
      by rw [Multiset.coe_toList]; exact hP,fun x hx => hm x (Multiset.mem_toList.mp hx)⟩

theorem deletion {h : ℕ} {mass : ℕ → ℕ} (s : Run h mass) (hh : 0 < h)
    (strong : ∀ i, StrongStage h (s.a i) (mass (s.a i)) (mass (jump (s.a i)))
      (s.F i) (s.F (i+1)) (s.B i))
    (P : Multiset ℕ → Prop) (admitDistinct : ∀ u, u.card = h → u.Nodup → P u)
    (D : Set ℕ) (hd : (D \ s.union).Finite) (hb : Covers P D 1 h)
    (F : Set ℕ) (hf : F.Finite) : Covers P (D \ F) h h := by
  obtain ⟨N,hN⟩ := hb
  have fin := hf.union hd
  let K := fin.toFinset.sup id + 1
  have avoid : ∀ x, K ≤ x → x ∉ F ∪ (D \ s.union) := by
    intro x hx hx'
    have he : x ≤ fin.toFinset.sup id := le_sup (f := id) (fin.mem_toFinset.mpr hx')
    exact (not_lt_of_ge he) hx
  let A := s.union ∪ {x : ℕ | x < K}
  have incl : D ⊆ A := by
    intro x hx
    by_cases he : x < K
    · exact Or.inr he
    exact Or.inl (Classical.byContradiction fun han => avoid x (by omega) (Or.inr ⟨hx,han⟩))
  have compat (j : ℕ) (hK : K ≤ jump (s.a j)) :
      Compatible (jump (s.a j)) (s.F j) (s.B j) A := by
    have c := s.compat hh j
    refine ⟨fun S hs x hx => Or.inl (c.includes S hs x hx),fun x hx => Or.inl (c.subset hx),?_⟩
    intro x hx hl hu
    exact c.protect x (hx.resolve_right (not_lt_of_ge (hK.trans hl))) hl hu
  let L := max N (K*(300*h))
  refine ⟨max (jump (s.a 0)) (jump (jump L)),?_⟩
  intro n hn
  obtain ⟨i,hl,hu⟩ := s.locate hh (le_trans (le_max_left _ _) hn)
  have hL : L ≤ s.a i := le_of_not_gt (by
    intro hi
    have hx := (jump_mono (jump_mono hi.le)).trans ((le_max_right _ _).trans hn)
    exact (not_lt_of_ge hx) hu)
  have hK : K ≤ safeAt h (s.a i) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 300*h)).mpr ((le_max_right _ _).trans hL)
  have hNa : N ≤ s.a i := (le_max_left _ _).trans hL
  have hK' : K ≤ jump (s.a i) := hK.trans ((Nat.div_le_self _ _).trans (le_jump _))
  rcases ((strong i).handle n hl hu _ (compat i hK')).2 with ordinary | exceptional
  · have hmeet : ∀ S ∈ s.F (i+1), Meets D S := by
      intro S hS
      have hc := compat (i+1) (by rw [s.next]; exact hK'.trans (le_jump _))
      obtain ⟨y,hy,hprotect⟩ := (s.stage (i+1)).incoming _ hc S hS
      have hiy := (le_jump _).trans hy
      rw [s.next] at hiy
      obtain ⟨l,_,hℓ,hs,_,hm⟩ := hN y ((hNa.trans (le_jump _)).trans hiy)
      obtain ⟨x,hx,hxs⟩ := hprotect l hℓ hs (fun x hx => incl (hm x hx))
      exact ⟨x,hxs,hm x hx⟩
    obtain ⟨l,⟨he,hs,hm⟩,hnd⟩ := ordinary D hmeet
    refine ⟨l,he.ge,he.le,hs,admitDistinct _ ((Multiset.coe_card _).trans he)
      (Multiset.coe_nodup.mpr hnd),?_⟩
    intro x hx
    exact ⟨(hm x hx).1,fun hx' => avoid x (hK.trans ((safe_le_floor hh _).trans
      (hm x hx).2)) (Or.inl hx')⟩
  · obtain ⟨l,_,hℓ,hs,hP,hm⟩ := hN n ((hNa.trans (le_jump _)).trans hl)
    have full : h ≤ l.length := by
      by_contra he
      have hz : 0 ∈ A := Or.inr (Nat.zero_lt_succ _)
      have hit := exceptional (0::l) (by simp only [List.length_cons]; omega) (by simp [hs])
        (by simp only [List.forall_mem_cons]; exact ⟨hz,fun x hx => incl (hm x hx)⟩)
        0 (List.mem_cons_self ..)
      exact (Nat.not_succ_le_zero _) (hK.trans hit)
    have clean := exceptional l hℓ hs (fun x hx => incl (hm x hx))
    exact ⟨l,full,hℓ,hs,hP,fun x hx => ⟨hm x hx,fun he => avoid x (hK.trans (clean x hx)) (Or.inl he)⟩⟩

theorem finite_changes (h : ℕ) (hh : 3 ≤ h)
    (P : Multiset ℕ → Prop) (admitDistinct : ∀ u, u.card = h → u.Nodup → P u)
    (D : Set ℕ) (hd : (D \ {n : ℕ | member h n = true}).Finite) (hb : Covers P D 1 h)
    (F : Set ℕ) (hf : F.Finite) : Covers P (D \ F) h h := by
  rw [show {n : ℕ | member h n = true} = (run hh).union from Set.ext (membership hh)] at hd
  exact deletion (run hh) (by omega) (fun i => select_spec hh (invariant hh i).1 (invariant hh i).2)
    P admitDistinct D hd hb F hf

#print axioms covers_iff
#print axioms deletion
#print axioms finite_changes
end DisjointBasis.Strict
