import Disjoint.Count

/-!
A forcing family of size N is a list (without repetitions) of at most N valid
finite sets. Every set meeting all its members must have the required property.
The operation below joins one decision with all its possible continuations.
-/

namespace DisjointBasis
open Finset

def Meets (D : Set ℕ) (S : Finset ℕ) : Prop := ∃ x ∈ S, x ∈ D

def Forces (ok : Finset ℕ → Prop) (n : ℕ) (P : Set ℕ → Prop) : Prop :=
  ∃ F : Finset (Finset ℕ), F.card ≤ n ∧ (∀ S ∈ F, ok S) ∧
    ∀ D : Set ℕ, (∀ S ∈ F, Meets D S) → P D

namespace Forces

variable {ok : Finset ℕ → Prop} {n m : ℕ} {P Q : Set ℕ → Prop}

theorem mono (h : Forces ok n P) (hn : n ≤ m) (hp : ∀ D, P D → Q D) : Forces ok m Q := by
  obtain ⟨F, hF, hv, hf⟩ := h
  exact ⟨F, le_trans hF hn, hv, fun D hD => hp D (hf D hD)⟩

theorem single {S : Finset ℕ} (hs : ok S) (h : ∀ D, Meets D S → P D) :
    Forces ok 1 P := by
  refine ⟨{S}, by simp, ?_, fun D hD => h D (hD S (by simp))⟩
  simpa

theorem branch {S : Finset ℕ} (hs : ok S) (hsn : S.card ≤ n) (hm : 1 ≤ m)
    (children : ∀ x ∈ S, Forces ok m (fun D => x ∈ D → P D)) :
    Forces ok ((n + 1) * m) P := by
  classical
  let validChild := fun (x : ℕ) (F : Finset (Finset ℕ)) =>
    F.card ≤ m ∧ (∀ T ∈ F, ok T) ∧
      ∀ D : Set ℕ, (∀ T ∈ F, Meets D T) → x ∈ D → P D
  have he : ∀ x, ∃ F, x ∈ S → validChild x F := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨F, hF⟩ := children x hx
      exact ⟨F, fun _ => hF⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose f hf using he
  refine ⟨insert S (S.biUnion f), ?_, ?_, ?_⟩
  · have h := card_biUnion_le_card_mul S f m (fun x hx => (hf x hx).1)
    have hin := card_insert_le S (S.biUnion f)
    rw [Nat.add_mul, one_mul]
    have hh := Nat.mul_le_mul_right m hsn
    omega
  · intro T ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hs
    · obtain ⟨x, hx, hxt⟩ := mem_biUnion.mp ht
      exact (hf x hx).2.1 T hxt
  · intro D hD
    obtain ⟨x, hx, xd⟩ := hD S (mem_insert_self _ _)
    exact (hf x hx).2.2 D
      (fun T hT => hD T (mem_insert_of_mem (mem_biUnion.mpr ⟨x, hx, hT⟩))) xd
end Forces

/-- Every offset in U comes from a point chosen in D in the current row,
    and an offset in W from the preceding rows. -/
def Row (T a : ℕ) (W U : Finset ℕ) (D : Set ℕ) : Prop :=
  ∀ u ∈ U, ∃ b < 4*T, a + b ∈ D ∧ ∃ w ∈ W, b + w = u

theorem Row.extend {T a b : ℕ} {W U : Finset ℕ} {D : Set ℕ} (h : Row T a W U D)
    (hb : b < 4*T) (hd : a+b ∈ D) : Row T a W (U ∪ shift b W) D := by
  intro u hu
  rcases mem_union.mp hu with hu | hu
  · exact h u hu
  · exact ⟨b, hb, hd, mem_shift.mp hu⟩

/-- The full branching process in a single row. The continuation is available
    for any output U that reaches the prescribed size and has bounded offsets. -/
theorem row_forcing {T a t R M : ℕ} {W : Finset ℕ}
    {ok : Finset ℕ → Prop} {P : Set ℕ → Prop}
    (hw : 0 < W.card) (hwR : ∀ w ∈ W, w ≤ R) (ht : t * W.card ≤ T)
    (hvalid : ∀ S ⊆ range (4*T), 2*T ≤ S.card → ok (shift a S))
    (hm : 1 ≤ M)
    (continueAt : ∀ V : Finset ℕ, V.card ≤ t * W.card → t * W.card ≤ 2 * V.card →
      (∀ v ∈ V, v ≤ R + 4*T) → Forces ok M (fun D => Row T a W V D → P D)) :
    Forces ok ((4*T + 1)^t * M) P := by
  have go : ∀ (k : ℕ) (U : Finset ℕ), k ≤ t →
      U.card ≤ (t-k) * W.card → (t-k) * W.card ≤ 2 * U.card →
      (∀ u ∈ U, u ≤ R + 4*T) →
      Forces ok ((4*T + 1)^k * M) (fun D => Row T a W U D → P D) := by
    intro k
    induction k with
    | zero =>
      intro U _ hub hlb hr
      simpa using continueAt U (by simpa using hub) (by simpa using hlb) hr
    | succ k ih =>
      intro U hk hub hlb hr
      have hu : U.card ≤ T :=
        le_trans hub (le_trans (Nat.mul_le_mul_right W.card (Nat.sub_le _ _)) ht)
      have hg := many_good hw hu
      have hsub : goodOffsets T W U ⊆ range (4*T) := filter_subset _ _
      have hsz : (shift a (goodOffsets T W U)).card ≤ 4*T := by
        rw [card_shift]
        simpa using card_le_card hsub
      rw [pow_succ', Nat.mul_assoc]
      apply Forces.branch (hvalid _ hsub hg) hsz (by exact Nat.succ_le_of_lt (Nat.mul_pos (pow_pos (Nat.succ_pos _) _) hm))
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_shift.mp hx
      have hgrowth := grow_row hb
      have hn : (t-k)*W.card = (t-(k+1))*W.card + W.card := by
        have he : t-k = t-(k+1)+1 := by omega
        rw [he, Nat.add_mul, one_mul]
      have hbt := mem_range.mp (hsub hb)
      have hstep := ih (U ∪ shift b W) (by omega) (by omega) (by omega) (by
        intro u hu'
        rcases mem_union.mp hu' with hu' | hu'
        · exact hr u hu'
        · obtain ⟨w, hw', rfl⟩ := mem_shift.mp hu'
          have := hwR w hw'
          omega)
      exact hstep.mono le_rfl (fun _ hp hd hu' => hp (hu'.extend hbt hd))
  exact (go t ∅ le_rfl (by simp) (by simp) (by simp)).mono le_rfl
    (fun _ h => h (by simp [Row]))

#print axioms Forces.branch
#print axioms row_forcing
end DisjointBasis
