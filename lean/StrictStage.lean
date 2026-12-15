import StrictBox

/-!
The ordinary branch now provides an internally distinct tuple.
The arithmetic layer, the special targets and the packing are exactly the
ones of the original proof. Forgetting distinctness gives an ordinary stage.
-/

namespace DisjointBasis.Strict
open Finset IntegerChoice

def ForcesDistinct (F : Family) (h n cutoff : ℕ) : Prop :=
  ∀ D : Set ℕ, (∀ S ∈ F, Meets D S) →
    ∃ l, Represents {x | x ∈ D ∧ cutoff ≤ x} h n l ∧ l.Nodup

structure StrongStage (h a T T' : ℕ) (F G : Family) (B : Set ℕ) : Prop where
  bounds : ∀ x ∈ B, floorAt h (jump a) ≤ x ∧ x < jump (jump a)
  incoming : ∀ A, Compatible (jump a) F B A → ∀ S ∈ F, Protected A h (jump a) S
  valid : Valid h (jump a) T' G
  own : Includes B G
  handle : ∀ n, jump a ≤ n → n < jump (jump a) →
    ∀ A, Compatible (jump a) F B A → Enough A h n T ∧
      (ForcesDistinct G h n (floorAt h (jump a)) ∨ Clean A h n (safeAt h a))


theorem StrongStage.forget {h a T T' : ℕ} {F G : Family} {B : Set ℕ}
    (st : StrongStage h a T T' F G B) : Stage h a T T' F G B := by
  refine ⟨st.bounds,st.incoming,st.valid,st.own,?_⟩
  intro n hn hu A hc
  obtain ⟨hp,hc'⟩ := st.handle n hn hu A hc
  refine ⟨hp,hc'.imp_left ?_⟩
  intro hf D hit
  obtain ⟨l,rep,_⟩ := hf D hit
  exact ⟨l,rep⟩

theorem buildStage {h a T T' t w : ℕ} {F : Family} {B : Set ℕ}
    (layer : Layer h a T w F B) (hh : 2 ≤ h) (hw : width h T' ≤ w)
    (ht : 0 < t) (htk : T' = t^(h-1)) (hT : T ≤ T')
    (hn : (4*T'+1)^(t*(h-1)) ≤ jump (jump a)) :
    ∃ G : Family, StrongStage h a T T' F G B := by
  classical
  let b := jump a
  let c := jump b
  let Z := InLayer h b B
  have per : ∀ n, ∃ H : Family, H.card ≤ c ∧ (∀ S ∈ H, LargeControl T' (h-1) Z S) ∧
      (b ≤ n → n < c → ∀ A, Compatible b F B A → Enough A h n T ∧
        (ForcesDistinct H h n (floorAt h b) ∨ Clean A h n (safeAt h a))) := by
    intro n
    by_cases hn' : b ≤ n ∧ n < c
    · rcases layer.handle n hn'.1 hn'.2 with hb | hb
      · obtain ⟨H,hc,hv,hD⟩ := controls hb hh hw ht htk
        refine ⟨H,hc.trans hn,hv,?_⟩
        intro _ _ A hA
        have hp : Packing A h n T' := hb.pack (fun _ hx => hA.subset hx.1) hh hw
        refine ⟨⟨T',hT.trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)),hp⟩,
          Or.inl ?_⟩
        intro D hd
        obtain ⟨l,⟨hl,hs,hm⟩,nd⟩ := hD D hd
        exact ⟨l,⟨hl,hs,fun x hx => ⟨(hm x hx).1,(hm x hx).2.2.1⟩⟩,nd⟩
      · refine ⟨∅,by simp,by simp,?_⟩
        intro _ _ A hA
        exact ⟨(hb A hA).1, Or.inr (hb A hA).2⟩
    · exact ⟨∅,by simp,by simp,fun hl hu => (hn' ⟨hl,hu⟩).elim⟩
  choose H hH using per
  let G := (range c).biUnion H
  have hv : ∀ S ∈ G, LargeControl T' (h-1) Z S := by
    intro S hs
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hs
    exact (hH i).2.1 S hi
  refine ⟨G,layer.bounds,layer.incoming,⟨?_,?_⟩,?_,?_⟩
  · have hc := card_biUnion_le_card_mul (range c) H c (fun i _ => (hH i).1)
    rw [card_range, ←pow_two] at hc
    exact hc
  · exact fun S hs => ⟨(hv S hs).1,fun x hx => ((hv S hs).2 x hx).2⟩
  · exact fun S hs x hx => ((hv S hs).2 x hx).1
  · intro n hn1 hn2 A hA
    obtain ⟨hp,ho⟩ := (hH n).2.2 hn1 hn2 A hA
    refine ⟨hp,ho.imp_left ?_⟩
    intro help D hD
    exact help D (fun S hs => hD S (mem_biUnion.mpr ⟨n,mem_range.mpr hn2,hs⟩))

theorem strong_step {h a : ℕ} (hh : 3 ≤ h) (ha : start h ≤ a)
    {F : Family} (v : Valid h a (mass h a) F) :
    ∃ B G, StrongStage h a (mass h a) (mass h (jump a)) F G B := by
  have hab := le_jump a
  have hl := (start_big h).trans ha
  have ht := t_lower (ha.trans hab)
  have hm : mass h a ≤ mass h (jump a) := Nat.pow_le_pow_left (t_mono _ hab) _
  have hs := margin hh ha
  have hw : 0 < width h (mass h (jump a)) := by unfold width; positivity
  have hm' : mass h a ≤ jump a :=
    (hm.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (square hh ha))).trans hab
  have grid : ∃ g : Explicit.Grid, g.r+3 = h ∧
      Explicit.AtScale g a (width h (mass h (jump a))) := by
    obtain ⟨g,hg,sc⟩ := Explicit.grid_exists (r := h-3) (a := a)
      (w := width h (mass h (jump a))) (by omega) hw (by
        rw [show h-3+3 = h by omega, show h-3+5 = h+2 by omega]; exact hs)
    exact ⟨g,by omega,sc⟩
  obtain ⟨g,hg,sc⟩ := grid
  have vv : Valid (g.r+3) a (mass h a) F := hg.symm ▸ v
  have layer := sc.layer vv hm'
  rw [hg] at layer
  exact ⟨_,buildStage layer (by omega) le_rfl (show 0 < t (h-1) (jump a) by omega)
    rfl hm ((budget (k := h-1) (x := jump a) (by omega)).trans (le_jump _))⟩

#print axioms buildStage
#print axioms strong_step
end DisjointBasis.Strict
