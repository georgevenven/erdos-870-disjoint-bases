import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
Double counting for the omitted-set list. Offsets are nonnegative, a restriction
of the symmetric boxes used in the manuscript.
-/

namespace DisjointBasis
open Finset

def shift (b : ℕ) (W : Finset ℕ) : Finset ℕ := W.image (b + ·)

@[simp] theorem mem_shift {x b : ℕ} {W : Finset ℕ} :
    x ∈ shift b W ↔ ∃ w ∈ W, b + w = x := by
  simp [shift]

@[simp] theorem card_shift (b : ℕ) (W : Finset ℕ) : (shift b W).card = W.card :=
  card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)

theorem filter_eq_inter_card (b : ℕ) (W U : Finset ℕ) :
    (shift b W ∩ U).card = (W.filter fun w => b + w ∈ U).card := by
  have e : shift b W ∩ U = shift b (W.filter fun w => b + w ∈ U) := by
    ext x
    simp only [mem_inter, mem_shift, mem_filter]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, h⟩
      exact ⟨w, ⟨hw, h⟩, rfl⟩
    · rintro ⟨w, ⟨hw, h⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, h⟩
  rw [e, card_shift]

theorem translate_budget (B W U : Finset ℕ) :
    ∑ b ∈ B, (shift b W ∩ U).card ≤ W.card * U.card := by
  calc
    _ = ∑ b ∈ B, ∑ w ∈ W, if b + w ∈ U then (1 : ℕ) else 0 := by
      simp_rw [filter_eq_inter_card, ← Finset.sum_filter]
      simp
    _ = ∑ w ∈ W, ∑ b ∈ B, if b + w ∈ U then (1 : ℕ) else 0 := sum_comm
    _ ≤ ∑ _w ∈ W, U.card := by
      refine sum_le_sum fun w _ => ?_
      rw [← Finset.sum_filter]
      simp
      have h : (B.filter fun b => b + w ∈ U).image (· + w) ⊆ U := by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hb).2
      have c := card_le_card h
      rw [card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)] at c
      exact c
    _ = _ := by simp

def goodOffsets (T : ℕ) (W U : Finset ℕ) : Finset ℕ :=
  (range (4*T)).filter fun b => 2 * (shift b W ∩ U).card ≤ W.card

theorem many_good {T : ℕ} {W U : Finset ℕ} (hw : 0 < W.card) (hu : U.card ≤ T) :
    2*T ≤ (goodOffsets T W U).card := by
  let B := range (4*T) \ goodOffsets T W U
  have hbad : B.card * W.card ≤ 2 * U.card * W.card := by
    calc
      _ = ∑ _b ∈ B, W.card := by simp
      _ ≤ ∑ b ∈ B, 2 * (shift b W ∩ U).card := by
        refine sum_le_sum fun b hb => ?_
        have he := mem_sdiff.mp hb
        have hgt : ¬2 * (shift b W ∩ U).card ≤ W.card := by
          exact fun e => he.2 (mem_filter.mpr ⟨he.1, e⟩)
        omega
      _ = 2 * ∑ b ∈ B, (shift b W ∩ U).card := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (W.card * U.card) := Nat.mul_le_mul_left 2 (translate_budget B W U)
      _ = _ := by ring
  have cb : B.card ≤ 2 * U.card := Nat.le_of_mul_le_mul_right hbad hw
  have e : B.card + (goodOffsets T W U).card = 4*T := by
    rw [← card_range (4*T)]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

theorem grow_row {T : ℕ} {W U : Finset ℕ} {b : ℕ} (hb : b ∈ goodOffsets T W U) :
    2 * U.card + W.card ≤ 2 * (U ∪ shift b W).card ∧
    (U ∪ shift b W).card ≤ U.card + W.card := by
  have hf := (mem_filter.mp hb).2
  have he := card_union_add_card_inter U (shift b W)
  rw [inter_comm, card_shift] at he
  omega

#print axioms translate_budget
#print axioms many_good
#print axioms grow_row
end DisjointBasis
