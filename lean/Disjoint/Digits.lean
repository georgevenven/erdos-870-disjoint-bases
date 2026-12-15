import Disjoint.Grid

/-!
Every padding term and the term near 496U has an offset iM+e.
The four ranges of i are separated. Small prescribed sums of coefficients
can only be made from the exact, error-free range, even with repetitions.
-/
namespace DisjointBasis.Explicit.Grid

variable (g : Grid)

def Digit (i e : ℤ) : Prop :=
  -g.w ≤ e ∧ e ≤ g.w ∧
  (i = g.H ∨ i = -g.L ∨ i = g.O ∨ (0 ≤ i ∧ i ≤ g.cap ∧ e = 0))

def Slot (x : ℤ) : Prop := ∃ i e, g.Digit i e ∧ x = i*g.M+e

def Tier (k i e : ℤ) : Prop :=
  -k*g.L ≤ i ∧ i ≤ k*g.H ∧ -k*g.w ≤ e ∧ e ≤ k*g.w ∧
  (g.H-k*g.L ≤ i ∨ i ≤ -g.L+k*g.O ∨
    (g.O ≤ i ∧ i ≤ k*g.O) ∨ (0 ≤ i ∧ i ≤ k*g.cap ∧ e = 0))

theorem digit_bound {i e : ℤ} (hd : g.Digit i e) :
    -g.L ≤ i ∧ i ≤ g.H ∧ -g.w ≤ e ∧ e ≤ g.w := by
  have := g.cap_chain
  have := g.capPos
  unfold Digit at hd
  omega

theorem slot_bound {x : ℤ} (hx : g.Slot x) :
    -(g.L*g.M+g.w) ≤ x ∧ x ≤ g.H*g.M+g.w := by
  obtain ⟨i,e,hd,rfl⟩ := hx
  obtain ⟨hl,hu,he,he'⟩ := g.digit_bound hd
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_right hl g.Mpos.le]
  · exact add_le_add (mul_le_mul_of_nonneg_right hu g.Mpos.le) he'

theorem tier_zero : g.Tier 0 0 0 := by
  simp [Tier]

theorem tier_add {k i e j u : ℤ} (hk : 0 ≤ k) (ht : g.Tier k i e)
    (hd : g.Digit j u) : g.Tier (k+1) (i+j) (e+u) := by
  have hb := g.digit_bound hd
  have hc := g.cap_chain
  have hp := g.capPos
  have hko := mul_le_mul_of_nonneg_left hc.1 hk
  have hkc := mul_nonneg hk hp.le
  have hkl := mul_nonneg hk g.Lpos.le
  unfold Tier at ht ⊢
  unfold Digit at hd
  simp only [add_mul,one_mul,neg_mul] at ht ⊢
  obtain ⟨hi,hi',he,he',kind⟩ := ht
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  rcases kind with H | L | O | S <;> rcases hd.2.2 with h | h | h | h <;> omega

theorem tier_sum (l : List ℤ) (hl : ∀ x ∈ l, g.Slot x) :
    ∃ i e, g.Tier l.length i e ∧ l.sum = i*g.M+e := by
  induction l with
  | nil => exact ⟨0,0,g.tier_zero,by simp⟩
  | cons x xs ih =>
    obtain ⟨i,e,ht,hs⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    obtain ⟨j,u,hd,hx⟩ := hl x (by simp)
    refine ⟨i+j,e+u,?_,?_⟩
    · simpa using g.tier_add (Int.natCast_nonneg _) ht hd
    · rw [List.sum_cons,hx,hs]
      ring

theorem tier_exact {k i e : ℤ} (hk' : k ≤ g.h) (ht : g.Tier k i e)
    (hi : 0 ≤ i) (hi' : i ≤ g.h*g.cap) : e = 0 := by
  have hkl := mul_le_mul_of_nonneg_right hk' g.Lpos.le
  have hko := mul_le_mul_of_nonneg_right hk' g.Opos.le
  have hc : 10*g.h*g.cap ≤ g.O := g.ordinaryLarge
  have ho : 10*g.h*g.O ≤ g.L := g.leftLarge
  have hl : 10*g.h*g.L ≤ g.H := g.rightLarge
  rw [mul_assoc] at hc ho hl
  have hpos := g.Opos
  have hL := g.Lpos
  have hH := g.Hpos
  have := g.cap_chain
  unfold Tier at ht
  omega

theorem tier_bound {k i e : ℤ} (hk : k ≤ g.h) (ht : g.Tier k i e) :
    -g.J ≤ 10*i ∧ 10*i ≤ g.J ∧ -g.narrow ≤ e ∧ e ≤ g.narrow := by
  have hkl := mul_le_mul_of_nonneg_right hk g.Lpos.le
  have hkh := mul_le_mul_of_nonneg_right hk g.Hpos.le
  have hkw := mul_le_mul_of_nonneg_right (show k ≤ g.h+2 by omega) g.wpos.le
  have hb : 10*g.h*g.H ≤ g.J := g.limitLarge
  rw [mul_assoc] at hb
  have hc := mul_le_mul_of_nonneg_left g.cap_chain.2.2.1 g.hpos.le
  unfold narrow
  unfold Tier at ht
  simp only [neg_mul] at ht
  omega

theorem slot_tiny {x : ℤ} (hx : g.Slot x) : -g.U ≤ x ∧ x ≤ g.U := by
  have hb := g.slot_bound hx
  have hl := mul_le_mul_of_nonneg_right g.cap_chain.2.2.1 g.Mpos.le
  have hp := g.pad_bound
  have h1 : 1 ≤ g.h := g.hpos
  have hh := le_mul_of_one_le_left
    (show 0 ≤ g.H*g.M+g.w from add_nonneg (mul_nonneg g.Hpos.le g.Mpos.le) g.wpos.le) h1
  omega

theorem pad_sum {l : List ℤ} (hl : ∀ x ∈ l, g.Slot (x-g.d)) :
    ∃ i e, g.Tier l.length i e ∧ l.sum = (l.length:ℤ)*g.d+i*g.M+e := by
  have he : (l.map (· - g.d)).sum = l.sum - (l.length:ℤ)*g.d := by
    clear hl
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.cast_add,
        Nat.cast_one]; ring
  obtain ⟨i,e,ht,hs⟩ := g.tier_sum (l.map (· - g.d)) (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact hl _ hx)
  exact ⟨i,e,by simpa using ht,by omega⟩

#print axioms tier_exact
#print axioms pad_sum
end DisjointBasis.Explicit.Grid
