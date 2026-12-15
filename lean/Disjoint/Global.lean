import Disjoint.Stage
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
The infinite iteration and the two basis conventions. All auxiliary
parameters disappear from the statement of stability.
-/

namespace DisjointBasis
open Finset

/-- Every sufficiently large integer has a representation of a length
    between lo and h. In particular, lo = h means exactly h terms. -/
def Basis (A : Set ℕ) (lo h : ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, ∃ l : List ℕ, lo ≤ l.length ∧ l.length ≤ h ∧
    l.sum = n ∧ ∀ x ∈ l, x ∈ A

def Minimal (A : Set ℕ) (lo h : ℕ) : Prop :=
  Basis A lo h ∧ ∀ D : Set ℕ, D ⊂ A → ¬ Basis D lo h

def Stable (A : Set ℕ) (lo h : ℕ) : Prop :=
  ∀ D : Set ℕ, D ⊆ A → Basis D lo h →
    ∀ F : Set ℕ, F.Finite → Basis (D \ F) lo h

theorem Stable.no_minimal {A : Set ℕ} {lo h : ℕ} (s : Stable A lo h) (hl : 0 < lo)
    (D : Set ℕ) (hd : D ⊆ A) : ¬ Minimal D lo h := by
  rintro ⟨hb,hmin⟩
  have hb' := hb
  obtain ⟨N,hN⟩ := hb'
  obtain ⟨l, he, _, _, hm⟩ := hN N le_rfl
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (hl.trans_le he)
  have hss : D \ {x} ⊂ D :=
    (Set.ssubset_iff_of_subset (fun _ h => h.1)).mpr ⟨x,hm x hx,fun h => h.2 rfl⟩
  exact hmin _ hss (s D hd hb _ (Set.finite_singleton _))

theorem jump_mono : Monotone jump := fun _ _ h => Nat.pow_le_pow_left h 60

theorem le_jump (a : ℕ) : a ≤ jump a := Nat.le_self_pow (by decide : 60 ≠ 0) a

theorem lt_jump {a : ℕ} (ha : 1 < a) : a < jump a := by
  simpa [jump] using Nat.pow_lt_pow_right ha (by decide : 1 < 60)

theorem safe_le_floor {h : ℕ} (hh : 0 < h) (a : ℕ) : safeAt h a ≤ floorAt h (jump a) :=
  (Nat.div_le_div_left (by omega : 100*h ≤ 300*h) (by omega : 0 < 100*h)).trans
    (Nat.div_le_div_right (le_jump a))

theorem firewall {h b : ℕ} (hh : 0 < h) (hb : 300*h ≤ b) :
    b^55 < floorAt h (jump b) := by
  have hpos : 0 < b := by omega
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 100*h)).mpr
  calc
    _ ≤ (b^55 + b^55) * (100*h) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_left (pow_pos hpos _) _)
    _ = b^55 * (200*h) := by ring
    _ ≤ b^55 * b := Nat.mul_le_mul_left _ (by omega)
    _ = b^56 := (pow_succ b 55).symm
    _ ≤ jump b := Nat.pow_le_pow_right hpos (by decide : 56 ≤ 60)

structure Run (h : ℕ) (mass : ℕ → ℕ) where
  a : ℕ → ℕ
  F : ℕ → Family
  B : ℕ → Set ℕ
  big : ∀ i, 300*h ≤ a i
  first : F 0 = ∅
  next : ∀ i, a (i+1) = jump (a i)
  stage : ∀ i, Stage h (a i) (mass (a i)) (mass (jump (a i))) (F i) (F (i+1)) (B i)

/-- Enough to supply the finite construction for each legal input. -/
def Extendible (h : ℕ) (mass : ℕ → ℕ) : Prop :=
  ∃ L, ∀ a ≥ L, ∀ F : Family, Valid h a (mass a) F →
    ∃ B G, Stage h a (mass a) (mass (jump a)) F G B

theorem make_run {h : ℕ} {mass : ℕ → ℕ} (ext : Extendible h mass) :
    Nonempty (Run h mass) := by
  classical
  obtain ⟨L,he⟩ := ext
  let N := max L (300*h)
  let State := {p : ℕ × Family // N ≤ p.1 ∧ Valid h p.1 (mass p.1) p.2}
  have step : ∀ s : State, ∃ B G, Stage h s.val.1 (mass s.val.1)
      (mass (jump s.val.1)) s.val.2 G B :=
    fun s => he _ ((le_max_left _ _).trans s.property.1) _ s.property.2
  choose terms outgoing hs using step
  let advance : State → State := fun s =>
    ⟨(jump s.val.1,outgoing s),s.property.1.trans (le_jump _),(hs s).valid⟩
  let start : State := ⟨(N, ∅), le_rfl, by simp [Valid]⟩
  let f : ℕ → State := Nat.rec start (fun _ => advance)
  exact ⟨⟨fun i => (f i).val.1, fun i => (f i).val.2, fun i => terms (f i),
    fun i => (le_max_right _ _).trans (f i).property.1,
    rfl,fun _ => rfl, fun i => hs (f i)⟩⟩

namespace Run
variable {h : ℕ} {mass : ℕ → ℕ} (s : Run h mass)

def union : Set ℕ := {x | ∃ i, x ∈ s.B i}

theorem growing (hh : 0 < h) : StrictMono s.a := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [s.next]
  have := s.big i
  exact lt_jump (by omega)

theorem positive (hh : 0 < h) {x : ℕ} (hx : x ∈ s.union) : 0 < x := by
  obtain ⟨i, hi⟩ := hx
  exact lt_of_le_of_lt (Nat.zero_le _) ((firewall hh (s.big i)).trans_le
    ((s.stage i).bounds x hi).1)

theorem compat (hh : 0 < h) (i : ℕ) : Compatible (jump (s.a i)) (s.F i) (s.B i) s.union := by
  refine ⟨?_,fun x hx => ⟨i,hx⟩,?_⟩
  · cases i with
    | zero => simp [s.first,Includes]
    | succ i => exact fun S hS x hx => ⟨i,(s.stage i).own S hS x hx⟩
  · rintro x ⟨j,hj⟩ hx hx'
    obtain ⟨hl, hu⟩ := (s.stage j).bounds x hj
    rcases lt_trichotomy j i with hji | heq | hij
    · have hi := (s.growing hh).monotone (show j+1 ≤ i from hji)
      rw [s.next] at hi
      exact (not_lt_of_ge (hx.trans' (jump_mono hi)) hu).elim
    · exact heq ▸ hj
    · have hj' := (s.growing hh).monotone (show i+1 ≤ j from hij)
      rw [s.next] at hj'
      have hbound : floorAt h (jump (jump (s.a i))) ≤ floorAt h (jump (s.a j)) :=
        Nat.div_le_div_right (jump_mono hj')
      have hf := firewall hh ((s.big i).trans (le_jump _))
      exact (not_lt_of_ge hx' (hf.trans_le (hbound.trans hl))).elim

theorem locate (hh : 0 < h) {n : ℕ} (hn : jump (s.a 0) ≤ n) :
    ∃ i, jump (s.a i) ≤ n ∧ n < jump (jump (s.a i)) := by
  have high : ∃ j, n < jump (s.a j) := by
    have hge : ∀ j, j ≤ s.a j := by
      intro j
      induction j with
      | zero => omega
      | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (s.growing hh (Nat.lt_succ_self _)))
    exact ⟨n+1,(hge (n+1)).trans (le_jump _)⟩
  have hu := Nat.find_spec high
  have hne : Nat.find high ≠ 0 := by
    intro he
    rw [he] at hu
    exact (not_lt_of_ge hn) hu
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨i,le_of_not_gt (Nat.find_min high (by omega : i < Nat.find high)),?_⟩
  rwa [hi,s.next] at hu

theorem supply (hh : 0 < h) {n : ℕ} (hn : jump (s.a 0) ≤ n) :
    ∃ a, jump a ≤ n ∧ n < jump (jump a) ∧ Enough s.union h n (mass a) := by
  obtain ⟨i,hl,hu⟩ := s.locate hh hn
  exact ⟨_,hl,hu,((s.stage i).handle n hl hu _ (s.compat hh i)).1⟩

theorem stable (hh : 0 < h) {lo : ℕ} (hlo : lo ≤ h) : Stable s.union lo h := by
  intro D hd hb F hf
  obtain ⟨N,hN⟩ := hb
  let K := hf.toFinset.sup id + 1
  have havoid : ∀ x, K ≤ x → x ∉ F := by
    intro x hx hfx
    have hx' : x ≤ hf.toFinset.sup id := le_sup (f := id) (hf.mem_toFinset.mpr hfx)
    exact (Nat.not_lt_of_ge hx') hx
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
  rcases ((s.stage i).handle n hl hu _ (s.compat hh i)).2 with ordinary | exceptional
  · have hmeet : ∀ S ∈ s.F (i+1), Meets D S := by
      intro S hS
      obtain ⟨y,hy,hprotect⟩ := (s.stage (i+1)).incoming _ (s.compat hh _) S hS
      have hiy := (le_jump _).trans hy
      rw [s.next] at hiy
      obtain ⟨l,_,hℓ,hs,hm⟩ := hN y ((hNa.trans (le_jump _)).trans hiy)
      obtain ⟨x,hx,hxs⟩ := hprotect l hℓ hs (fun x hx => hd (hm x hx))
      exact ⟨x,hxs,hm x hx⟩
    obtain ⟨l,he,hs,hm⟩ := ordinary D hmeet
    refine ⟨l,by omega,by omega,hs,?_⟩
    intro x hx
    exact ⟨(hm x hx).1,havoid x (hK.trans ((safe_le_floor hh _).trans (hm x hx).2))⟩
  · obtain ⟨l,he,hℓ,hs,hm⟩ := hN n ((hNa.trans (le_jump _)).trans hl)
    have clean := exceptional l hℓ hs (fun x hx => hd (hm x hx))
    exact ⟨l,he,hℓ,hs,fun x hx => ⟨hm x hx,havoid x (hK.trans (clean x hx))⟩⟩

end Run
#print axioms make_run
#print axioms Run.supply
#print axioms Run.stable
#print axioms Stable.no_minimal
end DisjointBasis
