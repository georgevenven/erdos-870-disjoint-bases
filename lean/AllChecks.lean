import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjoint representations and minimal subbases

Lean 4.24.0 with mathlib v4.24.0. The final results include
`StatementAudit.disjoint_counterexample`,
`DisjointBasis.Source.erdos_nathanson`, `DisjointBasis.Source.maximal_quantitative`,
`SourceCheck.no_threshold`, `DisjointBasis.Effective.effective_counterexample`,
`DisjointBasis.Effective.finite_changes`, and `DisjointBasis.Effective.manuscript`.
-/

/-! ## Disjoint.Count -/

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

/-! ## Disjoint.Forcing -/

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

/-! ## Disjoint.Box -/

/-!
The finite omitted-set list, for any number of rows. A prefix row only uses
nonnegative offsets, compensated at the final row. A zone can encode the union
of box intervals together with lower and upper bounds on the summands.
-/

namespace DisjointBasis
open Finset

def LargeControl (T k : ℕ) (zone : ℕ → Prop) (S : Finset ℕ) : Prop :=
  T ≤ 2^k * S.card ∧ ∀ a ∈ S, zone a

def Reach (zone : ℕ → Prop) (D : Set ℕ) (W : Finset ℕ) (r n : ℕ) : Prop :=
  ∃ w ∈ W, ∃ l : List ℕ, l.length = r ∧ (∀ x ∈ l, x ∈ D ∧ zone x) ∧ l.sum + w = n

theorem reach_extend {zone : ℕ → Prop} {D : Set ℕ} {W U : Finset ℕ} {r n T a : ℕ}
    (hz : ∀ b < 4*T, zone (a+b)) (hRow : Row T a W U D)
    (hReach : Reach zone D U r n) : Reach zone D W (r+1) (a+n) := by
  obtain ⟨u, hu, l, hl, hmem, hsum⟩ := hReach
  obtain ⟨b, hb, hd, w, hw, he⟩ := hRow u hu
  refine ⟨w, hw, (a+b)::l, by simp [hl], ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hd, hz b hb⟩
    · exact hmem x hx
  · rw [List.sum_cons]
    omega

private theorem box_finish {T k a : ℕ} {W : Finset ℕ} {zone : ℕ → Prop}
    (ha : 4*T*k ≤ a) (hza : ∀ w ≤ 4*T*k, zone (a-w))
    (hw : T ≤ 2^k * W.card) (hr : ∀ w ∈ W, w ≤ 4*T*k) :
    Forces (LargeControl T k zone) 1 (fun D => Reach zone D W 1 a) := by
  let S := W.image (fun w => a - w)
  have cardS : S.card = W.card := by
    apply card_image_iff.mpr
    intro u hu v hv he
    have hu' := hr u hu
    have hv' := hr v hv
    change a - u = a - v at he
    omega
  apply Forces.single (S := S)
  · refine ⟨by rw [cardS]; exact hw, ?_⟩
    intro x hx
    obtain ⟨w, hw', rfl⟩ := mem_image.mp hx
    exact hza w (hr w hw')
  · rintro D ⟨x, hx, hd⟩
    obtain ⟨w, hw', rfl⟩ := mem_image.mp hx
    have hwle := hr w hw'
    exact ⟨w, hw', [a-w], rfl, by simpa using And.intro hd (hza w hwle),
      by simp only [List.sum_singleton]; omega⟩

theorem force_box_aux {zone : ℕ → Prop} {k t a T : ℕ}
    (ht : 0 < t) (htk : T = t^k) (ha : 4*T*k ≤ a)
    (hza : ∀ w ≤ 4*T*k, zone (a-w))
    (bs : List ℕ) (hbs : ∀ b ∈ bs, ∀ v < 4*T, zone (b+v))
    (i : ℕ) (hi : i + bs.length = k)
    (W : Finset ℕ) (hw : W.card ≤ t^i) (hl : t^i ≤ 2^i * W.card)
    (hr : ∀ w ∈ W, w ≤ 4*T*i) :
    Forces (LargeControl T k zone) ((4*T+1)^(t*bs.length))
      (fun D => Reach zone D W (bs.length+1) (bs.sum+a)) := by
  induction bs generalizing i W with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hi
    subst i
    have hfinal : T ≤ 2^k * W.card := by rw [htk]; exact hl
    simpa using box_finish ha hza hfinal hr
  | cons b bs ih =>
    simp only [List.length_cons] at hi
    have hstep : i + 1 + bs.length = k := by omega
    have hb := hbs b (by simp)
    have htail : ∀ c ∈ bs, ∀ v < 4*T, zone (c+v) :=
      fun c hc => hbs c (List.mem_cons_of_mem _ hc)
    have hwn : 0 < W.card := by
      by_contra! hh
      have z : W.card = 0 := by omega
      rw [z, mul_zero] at hl
      exact (Nat.not_lt.mpr hl) (pow_pos ht i)
    have hbnd : t * W.card ≤ T := by
      calc
        _ ≤ t * t^i := Nat.mul_le_mul_left _ hw
        _ = t^(i+1) := (pow_succ' _ _).symm
        _ ≤ t^k := Nat.pow_le_pow_right ht (by omega)
        _ = T := htk.symm
    have hvalid : ∀ S ⊆ range (4*T), 2*T ≤ S.card →
        LargeControl T k zone (shift b S) := by
      intro S hs hsize
      constructor
      · rw [card_shift]
        have hle : 1 ≤ 2^k := Nat.succ_le_of_lt (pow_pos (by decide) _)
        exact le_trans (by omega : T ≤ S.card) (Nat.le_mul_of_pos_left _ hle)
      · intro y hy
        obtain ⟨v, hv, rfl⟩ := mem_shift.mp hy
        exact hb v (mem_range.mp (hs hv))
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm (t * bs.length) t, pow_add,
      List.sum_cons, Nat.add_assoc b bs.sum a]
    apply row_forcing hwn hr hbnd hvalid (Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _))
    intro V hv hv' hvR
    have hvhi : V.card ≤ t^(i+1) := by
      rw [pow_succ']
      exact le_trans hv (Nat.mul_le_mul_left _ hw)
    have hvlo : t^(i+1) ≤ 2^(i+1) * V.card := by
      calc
        _ = t*t^i := pow_succ' _ _
        _ ≤ t*(2^i*W.card) := Nat.mul_le_mul_left _ hl
        _ = 2^i * (t * W.card) := by ring
        _ ≤ 2^i * (2 * V.card) := Nat.mul_le_mul_left _ hv'
        _ = _ := by rw [pow_succ, Nat.mul_assoc]
    have hvbound : ∀ v ∈ V, v ≤ 4*T*(i+1) := by
      simpa only [Nat.mul_succ] using hvR
    exact (ih htail (i+1) hstep V hvhi hvlo hvbound).mono le_rfl
      (fun _ hrep hrow => reach_extend hb hrow hrep)

/-- The finite control theorem used in the construction, with an explicit
    upper bound on the number of sets and a lower bound on every set size. -/
theorem force_box {zone : ℕ → Prop} {t a T : ℕ} (bs : List ℕ)
    (ht : 0 < t) (htk : T = t^bs.length)
    (ha : 4*T*bs.length ≤ a) (hza : ∀ w ≤ 4*T*bs.length, zone (a-w))
    (hbs : ∀ b ∈ bs, ∀ v < 4*T, zone (b+v)) :
    Forces (LargeControl T bs.length zone) ((4*T+1)^(t*bs.length))
      (fun D => ∃ l : List ℕ, l.length = bs.length + 1 ∧
        (∀ x ∈ l, x ∈ D ∧ zone x) ∧ l.sum = bs.sum + a) := by
  have h := force_box_aux ht htk ha hza bs hbs 0 (by simp) {0}
    (by simp) (by simp) (by simp)
  simpa [Reach] using h

#print axioms force_box
end DisjointBasis

/-! ## Disjoint.Matching -/

/-!
A representation is a list of naturals with the indicated length and sum.
When testing the basis property, repeated summands are allowed. The lower bound
uses a family whose lists are internally repetition-free and are pairwise
disjoint even as sets of summands.
-/

namespace DisjointBasis
open Finset

def Represents (A : Set ℕ) (h n : ℕ) (l : List ℕ) : Prop :=
  l.length = h ∧ l.sum = n ∧ ∀ x ∈ l, x ∈ A

def Packing (A : Set ℕ) (h n m : ℕ) : Prop :=
  ∃ F : Finset (List ℕ), m ≤ F.card ∧
    (∀ l ∈ F, Represents A h n l ∧ l.Nodup) ∧
    ∀ l ∈ F, ∀ q ∈ F, ∀ x ∈ l, x ∈ q → l = q

theorem Packing.mono {A B : Set ℕ} {h n m k : ℕ}
    (p : Packing A h n m) (hs : A ⊆ B) (hk : k ≤ m) : Packing B h n k := by
  obtain ⟨F, hf, hv, hd⟩ := p
  refine ⟨F, hk.trans hf, ?_, hd⟩
  intro l hl
  obtain ⟨⟨he, hq, hm⟩, hu⟩ := hv l hl
  exact ⟨⟨he, hq, fun x hx => hs (hm x hx)⟩, hu⟩

theorem Packing.witness {A : Set ℕ} {h n m : ℕ}
    (p : Packing A h n m) (hm : 0 < m) : ∃ l, Represents A h n l := by
  obtain ⟨F, hf, hv, _⟩ := p
  obtain ⟨l, hl⟩ := card_pos.mp (lt_of_lt_of_le hm hf)
  exact ⟨l, (hv l hl).1⟩

/-- Packing by repeated avoidance of the union of all previous supports. -/
theorem pack_of_avoid {A : Set ℕ} {h n m : ℕ} (hh : 0 < h)
    (ha : ∀ S : Finset ℕ, S.card < m*h →
      ∃ l, Represents A h n l ∧ l.Nodup ∧ ∀ x ∈ l, x ∉ S) :
    Packing A h n m := by
  induction m with
  | zero => exact ⟨∅, Nat.zero_le _, by simp, by simp⟩
  | succ m ih =>
    have hp : m * h < (m+1) * h := by rw [Nat.succ_mul]; omega
    obtain ⟨F,hf,hv,hd⟩ := ih (fun S hS => ha S (hS.trans hp))
    by_cases hbig : m+1 ≤ F.card
    · exact ⟨F,hbig,hv,hd⟩
    have he : F.card = m := by omega
    have hc := card_biUnion_le_card_mul F List.toFinset h (fun l hl => by
      rw [List.toFinset_card_of_nodup (hv l hl).2, (hv l hl).1.1])
    rw [he] at hc
    obtain ⟨q, hq, hu, dis⟩ := ha _ (lt_of_le_of_lt hc hp)
    have sep : ∀ l ∈ F, ∀ x ∈ q, x ∉ l := by
      intro l hl x hx hx'
      exact dis x hx (mem_biUnion.mpr ⟨l, hl, List.mem_toFinset.mpr hx'⟩)
    have hnew : q ∉ F := by
      intro hc'
      have hqpos : 0 < q.length := hq.1.symm ▸ hh
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hqpos
      exact sep q hc' x hx hx
    refine ⟨insert q F, by rw [card_insert_of_notMem hnew, he], ?_, ?_⟩
    · intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · exact ⟨hq,hu⟩
      · exact hv l hl
    · intro l hl r hr x hx hx'
      rcases mem_insert.mp hl with rfl | hlf <;> rcases mem_insert.mp hr with rfl | hrf
      · rfl
      · exact (sep _ hrf x hx hx').elim
      · exact (sep _ hlf x hx' hx).elim
      · exact hd _ hlf _ hrf x hx hx'

/-- The symmetric integer window of radius w about a lies inside the zone. -/
def Window (zone : ℕ → Prop) (w a : ℕ) : Prop :=
  w ≤ a ∧ ∀ x, a ≤ x+w → x ≤ a+w → zone x

def FullBox (zone : ℕ → Prop) (w h n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length = h ∧ l.sum = n ∧ ∀ a ∈ l, Window zone w a

def width (h T : ℕ) : ℕ := 4 * (h * (T+1) + 1) * h

private theorem fresh_pair {S : Finset ℕ} {V a b : ℕ}
    (hV : 2*S.card + 1 < V) (ha : V ≤ a) :
    ∃ v < V, b+v ∉ S ∧ a-v ∉ S ∧ b+v ≠ a-v := by
  let L := S.image (fun x => x-b)
  let R := S.image (fun x => a-x)
  have hL : L.card ≤ S.card := card_image_le
  have hR : R.card ≤ S.card := card_image_le
  have hu := card_union_le L R
  have hi := card_insert_le ((a-b)/2) (L ∪ R)
  have he : (insert ((a-b)/2) (L ∪ R)).card < (range V).card := by
    rw [card_range]
    omega
  obtain ⟨v, hv, hb⟩ := exists_mem_notMem_of_card_lt_card he
  have hv' := mem_range.mp hv
  simp only [mem_insert, mem_union, not_or] at hb
  refine ⟨v, hv', ?_, ?_, by omega⟩
  · intro hm
    exact hb.2.1 (mem_image.mpr ⟨b+v, hm, by simp⟩)
  · intro hm
    exact hb.2.2 (mem_image.mpr ⟨a-v, hm, by omega⟩)

/-- Choose distinct points using only rightward offsets in the prefix.
    The last row compensates for the sum of the offsets. -/
private theorem fresh_rows {zone : ℕ → Prop} {V : ℕ} (bs : List ℕ) (a : ℕ)
    (S : Finset ℕ) (hn : bs ≠ []) (hV : 2*(S.card+bs.length)+1 < V)
    (ha : V*bs.length ≤ a)
    (hza : ∀ u ≤ V*bs.length, zone (a-u))
    (hz : ∀ b ∈ bs, ∀ v < V, zone (b+v)) :
    ∃ l : List ℕ, l.length = bs.length+1 ∧ l.sum = bs.sum+a ∧
      l.Nodup ∧ ∀ x ∈ l, zone x ∧ x ∉ S := by
  induction bs generalizing a S with
  | nil => contradiction
  | cons b bs ih =>
    simp only [List.length_cons, Nat.mul_succ] at ha hza hV
    obtain ⟨v, hv, h1, h2, hd⟩ := fresh_pair (b := b) (S := S) (V := V) (a := a)
      (by omega) (by omega)
    have hzb := hz b (by simp) v hv
    by_cases he : bs = []
    · subst bs
      refine ⟨[b+v,a-v], rfl, by simp; omega, by simpa using hd, ?_⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hzb,h1⟩
      · exact ⟨hza v (by omega),h2⟩
    have hs := card_insert_le (b+v) S
    have hz' : ∀ u ≤ V*bs.length, zone (a-v-u) := by
      intro u hu
      rw [Nat.sub_sub]
      exact hza _ (by omega)
    obtain ⟨l, hl, hsum, hn', hm⟩ := ih (a-v) (insert (b+v) S) he (by omega)
      (by omega) hz' (fun c hc => hz c (List.mem_cons_of_mem _ hc))
    refine ⟨(b+v)::l, by simp [hl], by simp only [List.sum_cons]; omega,
      List.nodup_cons.mpr ⟨?_,hn'⟩, ?_⟩
    · intro hx
      exact (hm _ hx).2 (mem_insert_self _ _)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hzb,h1⟩
      · exact ⟨(hm x hx).1, fun hs' => (hm x hx).2 (mem_insert_of_mem hs')⟩

theorem FullBox.pack {A : Set ℕ} {zone : ℕ → Prop} {w h n T : ℕ}
    (box : FullBox zone w h n) (hz : ∀ x, zone x → x ∈ A)
    (hh : 2 ≤ h) (hw : width h T ≤ w) : Packing A h n T := by
  obtain ⟨l,hl,hs,hm⟩ := box
  cases l with
  | nil => simp at hl; omega
  | cons a bs =>
    rw [List.length_cons] at hl
    rw [List.sum_cons, Nat.add_comm] at hs
    have ha := hm a (by simp)
    let V := 4*(h*(T+1)+1)
    have hV : V*h ≤ w := hw
    have hw' := le_trans (Nat.mul_le_mul_left V (by omega : bs.length ≤ h)) hV
    apply pack_of_avoid (by omega)
    intro S hS
    have hbs : bs ≠ [] := by intro e; simp [e] at hl; omega
    have hv : 2*(S.card+bs.length)+1 < V := by
      dsimp [V]
      rw [Nat.mul_succ h T, Nat.mul_comm h T]
      omega
    obtain ⟨q,hq,he,hu,hd⟩ := fresh_rows bs a S hbs hv (le_trans hw' ha.1)
      (fun u hu => ha.2 (a-u) (by omega) (by omega))
      (fun b hb v hv => (hm b (List.mem_cons_of_mem _ hb)).2 (b+v) (by
        have := Nat.le_mul_of_pos_right V (show 0 < h by omega)
        omega) (by
        have := Nat.le_mul_of_pos_right V (show 0 < h by omega)
        omega))
    exact ⟨q,⟨hq.trans hl, he.trans hs, fun x hx => hz x (hd x hx).1⟩,hu,
      fun x hx => (hd x hx).2⟩

#print axioms FullBox.pack
end DisjointBasis

/-! ## Disjoint.Stage -/

/-!
A finite stage. Adjacent endpoints are a, b = a^60 and c = b^60. Integers in
[b,c) are served now. Incoming finite sets are subsets of the preceding layer.
Only membership on [b,b^55] needs to be protected from the other stages.
-/

namespace DisjointBasis
open Finset

def jump (a : ℕ) := a ^ 60
def floorAt (h a : ℕ) := a / (100*h)
def safeAt (h a : ℕ) := a / (300*h)
def Enough (A : Set ℕ) (h n T : ℕ) : Prop :=
  ∃ m, T ≤ 2^(h-1) * m ∧ Packing A h n m

abbrev Family := Finset (Finset ℕ)

def Valid (h a T : ℕ) (F : Family) : Prop :=
  F.card ≤ (jump a)^2 ∧
  ∀ S ∈ F, LargeControl T (h-1) (fun x => floorAt h a ≤ x ∧ x < jump a) S

def Includes (A : Set ℕ) (F : Family) : Prop := ∀ S ∈ F, ∀ x ∈ S, x ∈ A

structure Compatible (b : ℕ) (F : Family) (B A : Set ℕ) : Prop where
  includes : Includes A F
  subset : B ⊆ A
  protect : ∀ x ∈ A, b ≤ x → x ≤ b^55 → x ∈ B

def Protected (A : Set ℕ) (h b : ℕ) (S : Finset ℕ) : Prop :=
  ∃ y ≥ b, ∀ l : List ℕ, l.length ≤ h → l.sum = y → (∀ x ∈ l, x ∈ A) →
    ∃ x ∈ l, x ∈ S

def Clean (A : Set ℕ) (h n cutoff : ℕ) : Prop :=
  ∀ l : List ℕ, l.length ≤ h → l.sum = n → (∀ x ∈ l, x ∈ A) → ∀ x ∈ l, cutoff ≤ x

def InLayer (h b : ℕ) (B : Set ℕ) (x : ℕ) : Prop :=
  x ∈ B ∧ floorAt h b ≤ x ∧ x < jump b

/-- Arithmetic conditions needed from a single new layer. -/
structure Layer (h a T w : ℕ) (F : Family) (B : Set ℕ) : Prop where
  bounds : ∀ x ∈ B, floorAt h (jump a) ≤ x ∧ x < jump (jump a)
  incoming : ∀ A, Compatible (jump a) F B A → ∀ S ∈ F, Protected A h (jump a) S
  handle : ∀ n, jump a ≤ n → n < jump (jump a) →
    FullBox (InLayer h (jump a) B) w h n ∨
    ∀ A, Compatible (jump a) F B A → Enough A h n T ∧ Clean A h n (safeAt h a)

/-- Requests made now, for protection in the next layer. -/
def Compels (F : Family) (h n cutoff : ℕ) : Prop :=
  ∀ D : Set ℕ, (∀ S ∈ F, Meets D S) →
    ∃ l, Represents {x | x ∈ D ∧ cutoff ≤ x} h n l

structure Stage (h a T T' : ℕ) (F G : Family) (B : Set ℕ) : Prop where
  bounds : ∀ x ∈ B, floorAt h (jump a) ≤ x ∧ x < jump (jump a)
  incoming : ∀ A, Compatible (jump a) F B A → ∀ S ∈ F, Protected A h (jump a) S
  valid : Valid h (jump a) T' G
  own : Includes B G
  handle : ∀ n, jump a ≤ n → n < jump (jump a) →
    ∀ A, Compatible (jump a) F B A → Enough A h n T ∧
      (Compels G h n (floorAt h (jump a)) ∨ Clean A h n (safeAt h a))

theorem FullBox.controls {zone : ℕ → Prop} {w h n T t : ℕ}
    (box : FullBox zone w h n) (hh : 2 ≤ h) (hw : width h T ≤ w)
    (ht : 0 < t) (htk : T = t^(h-1)) :
    Forces (LargeControl T (h-1) zone) ((4*T+1)^(t*(h-1)))
      (fun D => ∃ l, Represents {x | x ∈ D ∧ zone x} h n l) := by
  obtain ⟨l,hl,hs,hm⟩ := box
  cases l with
  | nil => simp at hl; omega
  | cons a bs =>
    rw [List.length_cons] at hl
    rw [List.sum_cons, Nat.add_comm] at hs
    have hk : bs.length = h-1 := by omega
    have ht' : 4*T ≤ 4*(h*(T+1)+1) := by
      have := Nat.le_mul_of_pos_left (T+1) (by omega : 0 < h)
      omega
    have hw' : 4*T*bs.length ≤ w := (Nat.mul_le_mul ht' (by omega : bs.length ≤ h)).trans hw
    have ba := hm a (by simp)
    have h4 : 4*T ≤ w :=
      (Nat.le_mul_of_pos_right (4*T) (by omega : 0 < bs.length)).trans hw'
    rw [←hk] at htk ⊢
    have hf := force_box (a := a) (zone := zone) bs ht htk (hw'.trans ba.1)
      (fun u hu => ba.2 _ (by omega) (by omega))
      (fun b hb v hv => (hm b (List.mem_cons_of_mem _ hb)).2 _ (by omega) (by omega))
    apply hf.mono le_rfl
    rintro D ⟨q,hq,hz,he⟩
    exact ⟨q,hq.trans hl,he.trans hs,hz⟩

theorem Layer.toStage {h a T T' t w : ℕ} {F : Family} {B : Set ℕ}
    (layer : Layer h a T w F B) (hh : 2 ≤ h) (hw : width h T' ≤ w)
    (ht : 0 < t) (htk : T' = t^(h-1)) (hT : T ≤ T')
    (hn : (4*T'+1)^(t*(h-1)) ≤ jump (jump a)) :
    ∃ G : Family, Stage h a T T' F G B := by
  classical
  let b := jump a
  let c := jump b
  let Z := InLayer h b B
  have per : ∀ n, ∃ H : Family, H.card ≤ c ∧ (∀ S ∈ H, LargeControl T' (h-1) Z S) ∧
      (b ≤ n → n < c → ∀ A, Compatible b F B A → Enough A h n T ∧
        (Compels H h n (floorAt h b) ∨ Clean A h n (safeAt h a))) := by
    intro n
    by_cases hn' : b ≤ n ∧ n < c
    · rcases layer.handle n hn'.1 hn'.2 with hb | hb
      · obtain ⟨H,hc,hv,hD⟩ := hb.controls hh hw ht htk
        refine ⟨H,hc.trans hn,hv,?_⟩
        intro _ _ A hA
        have hp : Packing A h n T' := hb.pack (fun _ hx => hA.subset hx.1) hh hw
        refine ⟨⟨T',hT.trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)),hp⟩,
          Or.inl ?_⟩
        intro D hd
        obtain ⟨l,hl,hs,hm⟩ := hD D hd
        exact ⟨l,hl,hs,fun x hx => ⟨(hm x hx).1,(hm x hx).2.2.1⟩⟩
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

#print axioms FullBox.controls
#print axioms Layer.toStage
end DisjointBasis

/-! ## Disjoint.Grid -/

/-!
A finite construction on an integer grid. Fields are separated rather than
expanded into large powers during the combinatorial argument. At the end we
instantiate the grid by powers of the stage parameter.
-/

namespace DisjointBasis
namespace Explicit

structure Grid where
  r : ℕ
  w : ℤ
  b : ℤ
  c : ℤ
  f : ℤ
  old : ℤ
  safe : ℤ
  P : ℤ
  W : ℤ
  Z : ℤ
  M : ℤ
  cap : ℤ
  O : ℤ
  L : ℤ
  H : ℤ
  J : ℤ
  U : ℤ
  wpos : 0 < w
  safePos : 0 < safe
  margin : safe + 10 * ((r:ℤ)+5) * w ≤ old
  late : old ≤ f
  low : 100 * ((r:ℤ)+3) * f ≤ b
  pLarge : 10000*b ≤ P
  wLarge : 10*b*b*P ≤ W
  zLarge : 10000*(b+2)*W ≤ Z
  mLarge : 10000*Z ≤ M
  capLarge : ((r:ℤ)+3)*(2*Z+1) ≤ cap
  ordinaryLarge : 10*((r:ℤ)+3)*cap ≤ O
  leftLarge : 10*((r:ℤ)+3)*O ≤ L
  rightLarge : 10*((r:ℤ)+3)*L ≤ H
  limitLarge : 10*((r:ℤ)+3)*H ≤ J
  unitLarge : 1000*J*M ≤ U
  endLarge : 10000*((r:ℤ)+3)*U ≤ c

namespace Grid
variable (g : Grid)

def h := (g.r : ℤ)+3
def d := 3328*g.U
def Y := (g.r : ℤ)*g.d+1664*g.U
def narrow := (g.h+2)*g.w
def highCut := (g.r : ℤ)*(g.H*g.M+g.w)+3*g.W
def lowCut := (g.r : ℤ)*(g.L*g.M+g.w)+3*g.W

theorem hge : 3 ≤ g.h := by unfold h; omega
theorem hpos : 0 < g.h := by have := g.hge; omega
theorem w_le_narrow : g.w ≤ g.narrow := by
  exact le_mul_of_one_le_left g.wpos.le (by have := g.hge; omega)

theorem edge : g.safe + 10*g.narrow ≤ g.old := by
  simpa only [narrow,h,show (3:ℤ)+2=5 from rfl,add_assoc,mul_assoc] using g.margin

theorem w_le_f : 10*g.w ≤ g.f := by
  have := g.safePos
  have := g.edge
  have := g.late
  have := g.w_le_narrow
  omega

theorem fpos : 0 < g.f := by have := g.w_le_f; have := g.wpos; omega

theorem f_le_b : 100*g.f ≤ g.b := by
  have hl : 100*g.h*g.f ≤ g.b := g.low
  have he := mul_le_mul_of_nonneg_right (show 100 ≤ 100*g.h by have := g.hge; omega) g.fpos.le
  exact he.trans hl

theorem bpos : 0 < g.b := by have := g.f_le_b; have := g.fpos; omega
theorem ppos : 0 < g.P := by have := g.bpos; have := g.pLarge; omega

theorem p_le_W : 10*g.P ≤ g.W := by
  have hb : 1 ≤ g.b := g.bpos
  exact (mul_le_mul_of_nonneg_right (by nlinarith : 10 ≤ 10*g.b*g.b) g.ppos.le).trans g.wLarge

theorem Wpos : 0 < g.W := by have := g.p_le_W; have := g.ppos; omega

theorem W_le_Z : 10000*g.W ≤ g.Z := by
  have := g.bpos
  exact (mul_le_mul_of_nonneg_right (by omega : 10000 ≤ 10000*(g.b+2)) g.Wpos.le).trans g.zLarge

theorem Zpos : 0 < g.Z := by have := g.W_le_Z; have := g.Wpos; omega
theorem Mpos : 0 < g.M := by have := g.Zpos; have := g.mLarge; omega

theorem Z_le_cap : 2*g.Z+1 ≤ g.cap :=
  (le_mul_of_one_le_left (by have := g.Zpos; omega : 0 ≤ 2*g.Z+1)
    (by have := g.hge; omega : 1 ≤ g.h)).trans g.capLarge

theorem capPos : 0 < g.cap := by have := g.Z_le_cap; have := g.Zpos; omega

private theorem ladder {x y : ℤ} (hp : 0 < x) (he : 10*g.h*x ≤ y) : 10*x ≤ y :=
  (mul_le_mul_of_nonneg_right (by have := g.hge; omega : 10 ≤ 10*g.h) hp.le).trans he

theorem cap_le_O : 10*g.cap ≤ g.O := g.ladder g.capPos g.ordinaryLarge
theorem Opos : 0 < g.O := by have := g.cap_le_O; have := g.capPos; omega
theorem O_le_L : 10*g.O ≤ g.L := g.ladder g.Opos g.leftLarge
theorem Lpos : 0 < g.L := by have := g.O_le_L; have := g.Opos; omega
theorem L_le_H : 10*g.L ≤ g.H := g.ladder g.Lpos g.rightLarge
theorem Hpos : 0 < g.H := by have := g.L_le_H; have := g.Lpos; omega
theorem H_le_J : 10*g.H ≤ g.J := g.ladder g.Hpos g.limitLarge
theorem Jpos : 0 < g.J := by have := g.H_le_J; have := g.Hpos; omega

theorem M_le_U : 1000*g.M ≤ g.U := by
  have := g.Jpos
  exact (mul_le_mul_of_nonneg_right (by omega : 1000 ≤ 1000*g.J) g.Mpos.le).trans g.unitLarge

theorem Upos : 0 < g.U := by have := g.M_le_U; have := g.Mpos; omega

theorem small : g.w ≤ g.narrow ∧ g.narrow ≤ g.f ∧ g.f ≤ g.b ∧ 100*g.b ≤ g.P ∧
    10*g.P ≤ g.W ∧ 100*g.W ≤ g.Z ∧ 100*g.Z ≤ g.M ∧ 100*g.M ≤ g.U := by
  have := g.w_le_narrow
  have := g.late
  have := g.edge
  have := g.safePos
  have := g.fpos
  have := g.f_le_b
  have := g.pLarge
  have := g.p_le_W
  have := g.W_le_Z
  have := g.mLarge
  have := g.M_le_U
  omega

theorem cap_chain : g.cap ≤ g.O ∧ g.O ≤ g.L ∧ g.L ≤ g.H ∧ g.H ≤ g.J := by
  have := g.cap_le_O
  have := g.O_le_L
  have := g.L_le_H
  have := g.H_le_J
  have := g.capPos
  omega

theorem low_mass : 100*g.h*g.f ≤ g.b := g.low

theorem cuts : 3*g.W ≤ g.lowCut ∧ g.lowCut ≤ g.highCut ∧ 10*g.highCut ≤ g.U := by
  have hs := g.small
  have hwp := g.wpos
  have hr : (0:ℤ) ≤ g.r := by positivity
  have hmul : (g.r:ℤ)*g.w ≤ g.narrow :=
    mul_le_mul_of_nonneg_right (by unfold h; omega : (g.r:ℤ) ≤ g.h+2) hwp.le
  have hh : 10*(g.r:ℤ)*g.H ≤ g.J :=
    (mul_le_mul_of_nonneg_right (by omega : 10*(g.r:ℤ) ≤ 10*((g.r:ℤ)+3)) g.Hpos.le).trans g.limitLarge
  have hb := mul_le_mul_of_nonneg_right hh g.Mpos.le
  have hu := g.unitLarge
  have hl : g.L*g.M ≤ g.H*g.M := mul_le_mul_of_nonneg_right g.cap_chain.2.2.1 g.Mpos.le
  unfold highCut lowCut
  refine ⟨le_add_of_nonneg_left (by have := g.Lpos; have := g.Mpos; positivity),?_,?_⟩
  · gcongr
  · linarith only [hu,hb,hmul,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,
      hs.2.2.2.2.2.1,hs.2.2.2.2.2.2.1,hs.2.2.2.2.2.2.2,g.Wpos]

theorem room : g.Y+100*g.U < g.c := by
  unfold Y d
  linarith only [g.endLarge,g.Upos,mul_nonneg (Int.natCast_nonneg g.r) g.Upos.le]

theorem zero_lower : 1000*g.f ≤ g.U := by have := g.small; have := g.fpos; omega
theorem pad_bound : g.h * (g.H*g.M + g.w) ≤ g.U := by
  have hp := g.wpos
  have hn : g.h*g.w ≤ g.narrow :=
    mul_le_mul_of_nonneg_right (show g.h ≤ g.h+2 by omega) hp.le
  have hb := mul_le_mul_of_nonneg_right (show 10*g.h*g.H ≤ g.J from g.limitLarge) g.Mpos.le
  have hs := g.small
  have hz := g.zero_lower
  linarith only [g.unitLarge,hb,hn,hs.2.1,hz,g.fpos]

end Grid
end Explicit
end DisjointBasis

/-! ## Disjoint.Digits -/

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

/-! ## Disjoint.Zones -/

/-! The precise finite set. Past points below b are left unrestricted. -/

namespace DisjointBasis.Explicit

def Near (x y t : ℤ) : Prop := y-t ≤ x ∧ x ≤ y+t
theorem Near.self {x t : ℤ} (ht : 0 ≤ t) : Near x x t := by unfold Near; omega

namespace Grid
variable (g : Grid)

def target (i : ℤ) := g.Y+i*g.P
def Broad (x : ℤ) : Prop := Near x g.Y (4*g.W)
def seed (i : ℤ) := g.Z+16*i*g.W
def Isolated (s : ℤ) : Prop := ∃ i, 1 ≤ i ∧ i ≤ g.b ∧ s = g.seed i

/-- The three kinds of gaps allowed in the low row. -/
def Clear (x : ℤ) : Prop :=
  (∀ i : ℤ, 1 ≤ i → i ≤ g.b*g.b → ¬ Near x (i*g.P) (2*g.b)) ∧
  (g.Z-16*g.W ≤ x → x ≤ g.Z+16*(g.b+1)*g.W →
    Near x g.Z g.w ∨ g.Isolated x) ∧
  (∀ j : ℤ, 1 ≤ j → j ≤ g.J → ¬ Near x (j*g.M) (4*g.Z))

def Low (x : ℤ) : Prop := 0 ≤ x ∧ x ≤ 128*g.U-g.highCut ∧ g.Clear x

def Raw (x : ℤ) : Prop :=
  g.Low x ∨ (256*g.U+g.lowCut ≤ x ∧ x ≤ 320*g.U) ∨
    (704*g.U ≤ x ∧ x ≤ 768*g.U) ∨ (968*g.U ≤ x ∧ x ≤ 1024*g.U-g.highCut)

def Pad (x : ℤ) : Prop := g.Slot (x-g.d)
def LeftTerm (x : ℤ) : Prop := g.Slot (x-496*g.U)

theorem target_bounds {i : ℤ} (hi : 1 ≤ i) (hi' : i ≤ g.b*g.b) :
    g.Y ≤ g.target i ∧ 10*(g.target i - g.Y) ≤ g.W := by
  have hb := mul_le_mul_of_nonneg_right hi' g.ppos.le
  have hx := mul_nonneg (show 0 ≤ i by omega) g.ppos.le
  unfold target
  constructor
  · omega
  · linarith only [hb,g.wLarge]

theorem seed_bounds {s : ℤ} (hi : g.Isolated s) :
    g.Z+16*g.W ≤ s ∧ s ≤ g.Z+16*g.b*g.W ∧ s ≤ 2*g.Z := by
  obtain ⟨i,h1,h2,rfl⟩ := hi
  have hl := mul_le_mul_of_nonneg_right h1 g.Wpos.le
  have hu := mul_le_mul_of_nonneg_right h2 g.Wpos.le
  unfold seed
  constructor
  · linarith
  constructor
  · linarith
  · linarith only [hu,g.zLarge,g.Wpos,g.Zpos]

theorem before_clear {x : ℤ} (hx : x ≤ g.b) : g.Clear x := by
  have h := g.small
  have := g.bpos
  refine ⟨?_,?_,?_⟩
  · intro i hi _ he
    have := le_mul_of_one_le_left g.ppos.le hi
    unfold Near at he
    omega
  · intro hl
    omega
  · intro i hi _ he
    have := le_mul_of_one_le_left g.Mpos.le hi
    unfold Near at he
    omega

theorem before_low {x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ g.b) : g.Low x := by
  have := g.small
  have := g.cuts
  exact ⟨hx,by omega,g.before_clear hx'⟩

theorem raw_bound {x : ℤ} (hx : g.Raw x) : 0 ≤ x ∧ x ≤ 1024*g.U := by
  have := g.Upos
  have := g.Wpos
  have := g.cuts
  unfold Raw Low at hx
  omega

theorem pad_range {x : ℤ} (hx : g.Pad x) :
    g.d-(g.L*g.M+g.w) ≤ x ∧ x ≤ g.d+(g.H*g.M+g.w) := by
  have := g.slot_bound hx
  omega

theorem pad_large {x : ℤ} (hx : g.Pad x) : 3327*g.U ≤ x ∧ x ≤ 3329*g.U := by
  have h := g.slot_tiny hx
  unfold d at h
  omega

theorem left_range {x : ℤ} (hx : g.LeftTerm x) : 495*g.U ≤ x ∧ x ≤ 497*g.U := by
  have := g.slot_tiny hx
  omega

theorem y_lower : 1664*g.U ≤ g.Y := by
  unfold Y
  exact le_add_of_nonneg_left (mul_nonneg (Int.natCast_nonneg _) (by
    unfold d; have := g.Upos; omega))

end Grid

/-- A partially occupied list of indices. Each active index names one
    incoming set, and every member of that set is a permanent old point. -/
structure Table (g : Grid) where
  active : ℤ → Prop
  cell : ℤ → ℤ → Prop
  idx : ∀ i, active i → 1 ≤ i ∧ i ≤ g.b*g.b
  val : ∀ i, active i → ∀ s, cell i s → g.old ≤ s ∧ s ≤ g.b

namespace Table
variable {g : Grid} (t : Table g)

def Center (n : ℤ) : Prop := ∃ i, t.active i ∧ n = g.target i
def Exceptional (n : ℤ) : Prop := ∃ i, t.active i ∧ Near n (g.target i) g.narrow

def Special (n s : ℤ) : Prop :=
  (∃ i, t.active i ∧ n = g.target i ∧ t.cell i s) ∨ (g.Isolated s ∧ ¬t.Center n)

def Permit (n s j e : ℤ) : Prop :=
  g.Broad n ∧ 0 ≤ j ∧ j ≤ g.h*g.O ∧ -g.w ≤ e ∧ e ≤ g.w ∧
  ((t.Special n s ∧ j ≤ g.h*g.cap ∧ e = 0) ∨ (¬ t.Exceptional n ∧ s = g.Z))

def RightTerm (x : ℤ) : Prop :=
  ∃ n s j e, t.Permit n s j e ∧ x = 1168*g.U+(n-g.Y)-s-j*g.M+e

def Minor (x : ℤ) : Prop := g.Raw x ∨ g.LeftTerm x ∨ t.RightTerm x

def Allowed (x : ℤ) : Prop := t.Minor x ∨ g.Pad x ∨ g.Y+16*g.U ≤ x

def Zone (x : ℤ) : Prop := g.f ≤ x ∧ x < g.c ∧ t.Allowed x

def terms : Set ℕ := {x | t.Zone (x:ℤ)}

theorem exceptional_bound {n : ℤ} (hn : t.Exceptional n) : Near n g.Y g.W := by
  obtain ⟨i,ha,hi⟩ := hn
  have := g.target_bounds (t.idx i ha).1 (t.idx i ha).2
  have := g.small
  have := g.bpos
  unfold Near at *
  omega

theorem center_exceptional {n : ℤ} (hn : t.Center n) : t.Exceptional n := by
  obtain ⟨i,ha,rfl⟩ := hn
  exact ⟨i,ha,Near.self (g.wpos.le.trans g.w_le_narrow)⟩

theorem special_bounds {n s : ℤ} (hs : t.Special n s) : g.old ≤ s ∧ s ≤ 2*g.Z := by
  have := g.small
  have := g.late
  have := g.wpos
  rcases hs with ⟨i,ha,_,hs⟩ | ⟨hs,_⟩
  · have := t.val i ha s hs
    omega
  · have := g.seed_bounds hs
    omega

theorem permit_bounds {n s j e : ℤ} (hp : t.Permit n s j e) :
    0 ≤ s ∧ s ≤ 2*g.Z ∧ 0 ≤ j ∧ 10*j ≤ g.J ∧ -g.w ≤ e ∧ e ≤ g.w := by
  obtain ⟨_,hj,hj',he,he',hkind⟩ := hp
  have hs : 0 ≤ s ∧ s ≤ 2*g.Z := by
    rcases hkind with ⟨h,_,_⟩ | ⟨_,h⟩
    · have := t.special_bounds h
      have := g.edge
      have := g.safePos
      have := g.wpos
      have := g.w_le_narrow
      omega
    · have := g.Zpos
      omega
  have hb : 10*g.h*g.O ≤ g.L := g.leftLarge
  rw [mul_assoc] at hb
  have := g.cap_chain
  exact ⟨hs.1,hs.2,hj,by omega,he,he'⟩

theorem right_range {x : ℤ} (hx : t.RightTerm x) : 1167*g.U ≤ x ∧ x ≤ 1169*g.U := by
  obtain ⟨n,s,j,e,hp,rfl⟩ := hx
  obtain ⟨hs,hs',hj,hj',he,he'⟩ := t.permit_bounds hp
  have hm := mul_le_mul_of_nonneg_right hj' g.Mpos.le
  have hp' := hp.1
  have h := g.small
  have := g.unitLarge
  have := mul_nonneg hj g.Mpos.le
  rw [mul_assoc] at hm
  unfold Grid.Broad Near at hp'
  have hu : 1000*(g.J*g.M) ≤ g.U := by simpa [mul_assoc] using g.unitLarge
  omega

theorem minor_range {x : ℤ} (hx : t.Minor x) : 0 ≤ x ∧ x ≤ 1216*g.U := by
  have := g.Upos
  rcases hx with h | h | h
  · have := g.raw_bound h
    omega
  · have := g.left_range h
    omega
  · have := t.right_range h
    omega

theorem past {x : ℤ} (hl : 0 ≤ x) (hu : x ≤ g.b) : t.Allowed x :=
  Or.inl (Or.inl (Or.inl (g.before_low hl hu)))

end Table
end DisjointBasis.Explicit

/-! ## Disjoint.Geometry -/

/-!
The interval arithmetic behind the construction. At a protected integer any
representation, padded to length h by zeros, has r terms near 3328U. The
three remaining terms must be one low point and one of each inserted kind.
-/

namespace DisjointBasis.Explicit

namespace Grid
variable (g : Grid)

def Fits (z : ℤ) : Prop :=
  1664*g.U+2*g.W-g.highCut ≤ z ∧ z ≤ 1664*g.U-2*g.W+g.lowCut

def RawRange (x : ℤ) : Prop :=
  (0 ≤ x ∧ x ≤ 128*g.U-g.highCut) ∨ (256*g.U+g.lowCut ≤ x ∧ x ≤ 320*g.U) ∨
    (704*g.U ≤ x ∧ x ≤ 768*g.U) ∨ (968*g.U ≤ x ∧ x ≤ 1024*g.U-g.highCut)

theorem raw_range {x : ℤ} (h : g.Raw x) : g.RawRange x := by
  unfold Raw Low at h
  unfold RawRange
  omega

set_option maxHeartbeats 1200000 in
theorem raw_three {x y z : ℤ} (hx : g.Raw x) (hy : g.Raw y) (hz : g.Raw z) :
    ¬ g.Fits (x+y+z) := by
  have h1 := g.raw_range hx
  have h2 := g.raw_range hy
  have h3 := g.raw_range hz
  have hw := g.Wpos
  have hu := g.Upos
  have hc := g.cuts
  clear hx hy hz
  unfold RawRange at h1 h2 h3
  unfold Fits
  omega

theorem raw_two {x y z : ℤ} (hx : g.Raw x) (hy : g.Raw y)
    (hz : (495*g.U ≤ z ∧ z ≤ 497*g.U) ∨ (1167*g.U ≤ z ∧ z ≤ 1169*g.U)) :
    ¬ g.Fits (x+y+z) := by
  have h1 := g.raw_range hx
  have h2 := g.raw_range hy
  have hw := g.Wpos
  have hu := g.Upos
  have hc := g.cuts
  clear hx hy
  unfold RawRange at h1 h2
  unfold Fits
  omega

theorem raw_left_left {x y z : ℤ} (hx : g.Raw x) (hy : g.LeftTerm y) (hz : g.LeftTerm z) :
    ¬ g.Fits (x+y+z) := by
  have := g.raw_range hx
  have h1 := g.left_range hy
  have h2 := g.left_range hz
  have hw := g.Wpos
  have hu := g.Upos
  have hc := g.cuts
  unfold RawRange at this
  unfold Fits
  omega

end Grid

namespace Table
variable {g : Grid} (t : Table g)

theorem identify_low {v p q : ℤ} (hv : t.Minor v) (hp : g.LeftTerm p) (hq : t.RightTerm q)
    (hf : g.Fits (v+p+q)) : g.Low v := by
  have := g.left_range hp
  have := t.right_range hq
  have := g.cuts
  have := g.Wpos
  have := g.Upos
  unfold Grid.Fits at hf
  rcases hv with h | h | h
  · rcases h with h | h | h | h
    · exact h
    all_goals omega
  · have := g.left_range h
    omega
  · have := t.right_range h
    omega

theorem two_right {x y z : ℤ} (hx : t.RightTerm x) (hy : t.RightTerm y) (hz : t.Minor z) :
    ¬ g.Fits (x+y+z) := by
  have := t.right_range hx
  have := t.right_range hy
  have := t.minor_range hz
  have := g.cuts
  have := g.Wpos
  have := g.Upos
  unfold Grid.Fits
  omega

theorem three_left {x y z : ℤ} (hx : g.LeftTerm x) (hy : g.LeftTerm y) (hz : g.LeftTerm z) :
    ¬ g.Fits (x+y+z) := by
  have := g.left_range hx
  have := g.left_range hy
  have := g.left_range hz
  have := g.cuts
  have := g.Wpos
  have := g.Upos
  unfold Grid.Fits
  omega

def Recognized (l : List ℤ) : Prop :=
  ∃ v p q, l.Perm [v,p,q] ∧ g.Low v ∧ g.LeftTerm p ∧ t.RightTerm q

private theorem recognize_aux {v p q : ℤ} {l : List ℤ} (hl : l.Perm [v,p,q])
    (hv : t.Minor v) (hp : g.LeftTerm p) (hq : t.RightTerm q)
    (hf : g.Fits (v+p+q)) : t.Recognized l :=
  ⟨v,p,q,hl,t.identify_low hv hp hq hf,hp,hq⟩

theorem recognize {x y z : ℤ} (hx : t.Minor x) (hy : t.Minor y) (hz : t.Minor z)
    (hf : g.Fits (x+y+z)) : t.Recognized [x,y,z] := by
  have h1 : g.Fits (x+z+y) := by rw [add_right_comm]; exact hf
  have h2 : g.Fits (y+x+z) := by rw [add_comm y x]; exact hf
  have h3 : g.Fits (y+z+x) := by rw [add_right_comm]; exact h2
  have h4 : g.Fits (z+x+y) := by rw [add_comm z x]; exact h1
  have h5 : g.Fits (z+y+x) := by rw [add_right_comm]; exact h4
  have xy : [x,y,z].Perm [y,x,z] := List.Perm.swap _ _ _
  have yz : [x,y,z].Perm [x,z,y] := List.Perm.cons _ (List.Perm.swap _ _ _)
  have yzx : [x,y,z].Perm [y,z,x] := xy.trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  have zxy : [x,y,z].Perm [z,x,y] := yz.trans (List.Perm.swap _ _ _)
  have zyx : [x,y,z].Perm [z,y,x] := zxy.trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  rcases hx with a | a | a <;> rcases hy with b | b | b <;> rcases hz with c | c | c
  · exact (g.raw_three a b c hf).elim
  · exact (g.raw_two a b (.inl (g.left_range c)) hf).elim
  · exact (g.raw_two a b (.inr (t.right_range c)) hf).elim
  · exact (g.raw_two a c (.inl (g.left_range b)) h1).elim
  · exact (g.raw_left_left a b c hf).elim
  · exact t.recognize_aux (.refl _) (.inl a) b c hf
  · exact (g.raw_two a c (.inr (t.right_range b)) h1).elim
  · exact t.recognize_aux yz (.inl a) c b h1
  · exact (t.two_right b c (.inl a) h3).elim
  · exact (g.raw_two b c (.inl (g.left_range a)) h3).elim
  · exact (g.raw_left_left b a c h2).elim
  · exact t.recognize_aux xy (.inl b) a c h2
  · exact (g.raw_left_left c a b h4).elim
  · exact (three_left a b c hf).elim
  · exact t.recognize_aux (.refl _) (.inr (.inl a)) b c hf
  · exact t.recognize_aux zxy (.inl c) a b h4
  · exact t.recognize_aux yz (.inr (.inl a)) c b h1
  · exact (t.two_right b c (.inr (.inl a)) h3).elim
  · exact (g.raw_two b c (.inr (t.right_range a)) h3).elim
  · exact t.recognize_aux yzx (.inl b) c a h3
  · exact (t.two_right a c (.inl b) h1).elim
  · exact t.recognize_aux zyx (.inl c) b a h5
  · exact t.recognize_aux yzx (.inr (.inl b)) c a h3
  · exact (t.two_right a c (.inr (.inl b)) h1).elim
  · exact (t.two_right a b (.inl c) hf).elim
  · exact (t.two_right a b (.inr (.inl c)) hf).elim
  · exact (t.two_right a b (.inr (.inr c)) hf).elim

private theorem split_terms (l : List ℤ) (hl : ∀ x ∈ l, t.Minor x ∨ g.Pad x) :
    ∃ u v : List ℤ, l.Perm (u ++ v) ∧ (∀ x ∈ u, t.Minor x) ∧ (∀ x ∈ v, g.Pad x) := by
  induction l with
  | nil => exact ⟨[],[],.refl _,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨u,v,hp,hu,hv⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    rcases hl x (by simp) with hx | hx
    · exact ⟨x::u,v,hp.cons x,by simpa using And.intro hx hu,hv⟩
    · exact ⟨u,x::v,(hp.cons x).trans List.perm_middle.symm,hu,by simpa using And.intro hx hv⟩

private theorem pad_count {u v : List ℤ} (hu : ∀ x ∈ u, t.Minor x) (hv : ∀ x ∈ v, g.Pad x)
    (hlen : u.length + v.length = g.r+3)
    (hs : Near (u.sum+v.sum) g.Y g.W) : v.length = g.r ∧ g.Fits u.sum := by
  have hl := v.card_nsmul_le_sum _ (fun x hx => (g.pad_range (hv x hx)).1)
  have hr := v.sum_le_card_nsmul _ (fun x hx => (g.pad_range (hv x hx)).2)
  have hu1 := u.card_nsmul_le_sum _ (fun x hx => (t.minor_range (hu x hx)).1)
  have hu2 := u.sum_le_card_nsmul _ (fun x hx => (t.minor_range (hu x hx)).2)
  simp only [nsmul_eq_mul,mul_zero] at hl hr hu1 hu2
  have hp := g.pad_bound
  have hn : (v.length:ℤ) ≤ g.h := by unfold Grid.h; omega
  have hm : (v.length:ℤ)*(g.H*g.M+g.w) ≤ g.U :=
    (mul_le_mul_of_nonneg_right hn (add_nonneg (mul_nonneg g.Hpos.le g.Mpos.le) g.wpos.le)).trans hp
  have hm' : (v.length:ℤ)*(g.L*g.M+g.w) ≤ g.U :=
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right g.cap_chain.2.2.1 g.Mpos.le) le_rfl)
      (Int.natCast_nonneg _)).trans hm
  have hwu : g.W ≤ g.U := by have := g.small; have := g.Wpos; omega
  unfold Near Grid.Y at hs
  have he : v.length = g.r := by
    unfold Grid.d at hs hl hr
    have hlen' : (u.length:ℤ)+v.length = (g.r:ℤ)+3 := by omega
    rcases lt_trichotomy v.length g.r with h | h | h
    · have hlt := mul_le_mul_of_nonneg_right (by omega : (v.length:ℤ)+1 ≤ g.r) g.Upos.le
      linarith only [hs.1,hr,hm,hwu,hu2,hlt,congrArg (· * g.U) hlen',g.Upos]
    · exact h
    · have hlt := mul_le_mul_of_nonneg_right (by omega : (g.r:ℤ)+1 ≤ v.length) g.Upos.le
      linarith only [hs.2,hl,hm',hwu,hu1,hlt,g.Upos]
  rw [he] at hl hr
  refine ⟨he,?_⟩
  unfold Grid.Fits Grid.highCut Grid.lowCut
  constructor <;> linarith only [hs.1,hs.2,hl,hr]

theorem decompose {l : List ℤ} (hlen : l.length = g.r+3)
    (hs : Near l.sum g.Y g.W) (hl : ∀ x ∈ l, t.Allowed x ∧ 0 ≤ x) :
    ∃ v p q ws, l.Perm (v::p::q::ws) ∧ g.Low v ∧ g.LeftTerm p ∧ t.RightTerm q ∧
      ws.length = g.r ∧ ∀ x ∈ ws, g.Pad x := by
  have hu : ∀ x ∈ l, t.Minor x ∨ g.Pad x := by
    intro x hx
    rcases (hl x hx).1 with h | h | h
    · exact .inl h
    · exact .inr h
    · have := List.single_le_sum (fun y hy => (hl y hy).2) x hx
      have := g.small
      have := g.Upos
      unfold Near at hs
      omega
  obtain ⟨u,w,hp,h1,h2⟩ := t.split_terms l hu
  rw [hp.sum_eq,List.sum_append] at hs
  rw [hp.length_eq,List.length_append] at hlen
  obtain ⟨hk,hf⟩ := t.pad_count h1 h2 hlen hs
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp (show u.length = 3 by omega)
  rw [List.sum_cons,List.sum_cons,List.sum_singleton,←add_assoc] at hf
  obtain ⟨v,p,q,hperm,hv,hp',hq⟩ := t.recognize (h1 x (by simp))
    (h1 y (by simp)) (h1 z (by simp)) hf
  exact ⟨v,p,q,w,hp.trans (hperm.append_right w),hv,hp',hq,hk,h2⟩

#print axioms decompose
end Table
end DisjointBasis.Explicit

/-! ## Disjoint.Separation -/

/-!
Eliminate mixed sums. The first gaps enforce the index of a target. The
isolated seeds serve other integers in its neighborhood. The last gaps
force exact agreement of the coefficients of M.
-/

namespace DisjointBasis.Explicit
namespace Grid
variable (g : Grid)

theorem multiple_gap {v j : ℤ} (hv : g.Low v) (hj : j ≤ g.J)
    (he : Near v (j*g.M) (4*g.Z)) : j = 0 := by
  rcases lt_trichotomy j 0 with hn | hn | hn
  · have hh := mul_le_mul_of_nonneg_right (show j ≤ -1 by omega) g.Mpos.le
    have := g.mLarge
    have := g.Zpos
    have := hv.1
    unfold Near at he
    omega
  · exact hn
  · exact (hv.2.2.2.2 j hn hj he).elim

theorem near_seed {v s : ℤ} (hv : g.Low v) (hs : g.Isolated s)
    (he : Near v s (6*g.W)) : v = s := by
  have hb := g.seed_bounds hs
  have hw := g.Wpos
  have hd : 16*(g.b+1)*g.W = 16*g.b*g.W + 16*g.W := by ring
  unfold Near at he
  rcases hv.2.2.2.1 (by omega) (by omega) with h | h
  · have := g.small
    have := g.wpos
    unfold Near at h
    omega
  · obtain ⟨i,_,_,rfl⟩ := hs
    obtain ⟨j,_,_,rfl⟩ := h
    suffices i = j by rw [this]
    unfold seed at he
    rcases lt_trichotomy i j with hlt | hlt | hlt
    · have h := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) hw.le
      linarith
    · exact hlt
    · have h := mul_le_mul_of_nonneg_right (show j+1 ≤ i by omega) hw.le
      linarith

theorem near_dense {v : ℤ} (hv : g.Low v) (he : Near v g.Z (6*g.W)) :
    Near v g.Z g.w := by
  have hw := g.Wpos
  have hb := mul_nonneg g.bpos.le hw.le
  have hd : 16*(g.b+1)*g.W = 16*(g.b*g.W) + 16*g.W := by ring
  unfold Near at he
  rcases hv.2.2.2.1 (by omega) (by omega) with h | h
  · exact h
  · have := g.seed_bounds h
    omega

end Grid

namespace Table
variable {g : Grid} (t : Table g)

/-- A contribution from the right term prescribed for another target cannot
    change which old set is met at the current target. -/
theorem cross_target {i j n s v : ℤ} (hi : t.active i) (hj : t.active j)
    (hn : Near n (g.target i) g.narrow) (hs : t.cell j s) (hv : g.Low v)
    (he : v = s+n-g.target j) :
    g.safe ≤ v ∧ (n = g.target i → t.cell i v) := by
  have hval := t.val j hj s hs
  have h0 := hv.1
  have hm := g.edge
  have hw := g.w_le_narrow
  have hw' := g.wpos
  have hp := g.pLarge
  have hsm := g.small
  have hlo := g.safePos
  unfold Near at hn
  rcases lt_trichotomy i j with h | h | h
  · have hlt := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) g.ppos.le
    rw [add_mul,one_mul] at hlt
    unfold Grid.target at hn he
    omega
  · subst j
    constructor
    · omega
    · intro heq
      rwa [show v = s by omega]
  · have hlt := mul_le_mul_of_nonneg_right (show j+1 ≤ i by omega) g.ppos.le
    rw [add_mul,one_mul] at hlt
    constructor
    · unfold Grid.target at hn he
      omega
    · intro heq
      have hi' := t.idx i hi
      have hj' := t.idx j hj
      apply False.elim
      apply hv.2.2.1 (i-j) (by omega) (by omega)
      unfold Near
      rw [sub_mul]
      unfold Grid.target at he heq
      omega

private theorem special_case {i n n₀ s v : ℤ} (hi : t.active i)
    (hn : Near n (g.target i) g.narrow) (hn' : Near n g.Y g.W)
    (h₀ : g.Broad n₀) (kind : t.Special n₀ s) (hv : g.Low v)
    (he : v = s+n-n₀) :
    g.safe ≤ v ∧ (n = g.target i → t.cell i v) := by
  rcases kind with ⟨j,hj,rfl,hs⟩ | ⟨hs,hc⟩
  · exact t.cross_target hi hj hn hs hv he
  · have hw := g.Wpos
    unfold Grid.Broad Near at h₀
    unfold Near at hn'
    have eq := g.near_seed hv hs (by unfold Near; omega)
    have := g.seed_bounds hs
    have := g.small
    have := g.edge
    have := g.w_le_narrow
    have := g.late
    have := g.wpos
    refine ⟨by omega,?_⟩
    intro h
    exact (hc ⟨i,hi,by omega⟩).elim

theorem resolve_low {i n n₀ s j e k u v : ℤ} (hi : t.active i)
    (hn : Near n (g.target i) g.narrow) (hv : g.Low v)
    (ht : g.Tier ((g.r:ℤ)+1) k u) (hp : t.Permit n₀ s j e)
    (he : v = s+n-n₀+(j-k)*g.M-e-u) :
    g.safe ≤ v ∧ (n = g.target i → t.cell i v) := by
  have hn' := t.exceptional_bound (show t.Exceptional n from ⟨i,hi,hn⟩)
  have hk : (g.r:ℤ)+1 ≤ g.h := by unfold Grid.h; omega
  obtain ⟨hs,hs',hj,hj',he₁,he₂⟩ := t.permit_bounds hp
  obtain ⟨hkl,hku,hu₁,hu₂⟩ := g.tier_bound hk ht
  have h0 := hp.1
  have hsm := g.small
  have hw := g.wpos
  have hJ := g.Jpos
  have hmatch : j-k = 0 := by
    apply g.multiple_gap hv (by omega)
    unfold Grid.Broad Near at h0
    unfold Near at hn' ⊢
    omega
  rw [hmatch,zero_mul] at he
  rcases hp.2.2.2.2.2 with ⟨hspec,hcap,ee⟩ | ⟨hfar,eq⟩
  · have hu := g.tier_exact hk ht (by omega) (by omega)
    exact t.special_case hi hn hn' h0 hspec hv (by omega)
  · have hv' : Near v g.Z (6*g.W) := by
      unfold Grid.Broad Near at h0
      unfold Near at hn' ⊢
      omega
    have hsmall := g.near_dense hv hv'
    have hx := g.edge
    have := g.late
    unfold Near at hsmall
    refine ⟨by omega,?_⟩
    intro hc
    have huw := ht.2.2.1
    have huw' := ht.2.2.2.1
    have bound : g.narrow = ((g.r:ℤ)+1)*g.w+4*g.w := by
      unfold Grid.narrow Grid.h
      ring
    rw [neg_mul] at huw
    exact (hfar ⟨i,hi,by unfold Near; omega⟩).elim

theorem analyze {i n : ℤ} {l : List ℤ} (hi : t.active i)
    (hn : Near n (g.target i) g.narrow) (hlen : l.length = g.r+3) (hs : l.sum = n)
    (hl : ∀ x ∈ l, t.Allowed x ∧ 0 ≤ x) :
    (∀ x ∈ l, g.safe ≤ x) ∧ (n = g.target i → ∃ x ∈ l, t.cell i x) := by
  have hn' := t.exceptional_bound (show t.Exceptional n from ⟨i,hi,hn⟩)
  obtain ⟨v,p,q,ws,perm,hv,hp,hq,hw,hws⟩ := t.decompose hlen (by rwa [hs]) hl
  have hqr := t.right_range hq
  have hpr := g.left_range hp
  obtain ⟨n₀,s,j,e,hperm,hq⟩ := hq
  obtain ⟨k₀,u₀,ht₀,hsum⟩ := g.pad_sum hws
  rw [hw] at ht₀ hsum
  obtain ⟨kp,up,hd,hp⟩ := hp
  have htotal := g.tier_add (Int.natCast_nonneg _) ht₀ hd
  have hsum' := perm.sum_eq
  simp only [List.sum_cons] at hsum'
  have he : v = s+n-n₀+(j-(k₀+kp))*g.M-e-(u₀+up) := by
    unfold Grid.Y at hq
    linarith only [hs,hsum,hsum',hp,hq]
  obtain ⟨hmin,hcell⟩ := t.resolve_low hi hn hv htotal hperm he
  refine ⟨?_,fun hc => ⟨v,perm.mem_iff.mpr (by simp),hcell hc⟩⟩
  intro x hx
  have hsmall : g.safe ≤ g.U := by
    have := g.small
    have := g.safePos
    have := g.late
    have := g.edge
    have := g.wpos
    omega
  have hx' := perm.mem_iff.mp hx
  simp only [List.mem_cons] at hx'
  rcases hx' with rfl | rfl | rfl | hx'
  · exact hmin
  · have := g.Upos
    omega
  · have := g.Upos
    omega
  · have := g.pad_large (hws x hx')
    have := g.Upos
    omega

/-- Zeros may be used to pad short lists. The positive conclusion eliminates
    them automatically. -/
theorem analyze_short {i n : ℤ} {l : List ℤ} (hi : t.active i)
    (hn : Near n (g.target i) g.narrow) (hlen : l.length ≤ g.r+3) (hs : l.sum = n)
    (hl : ∀ x ∈ l, t.Allowed x ∧ 0 ≤ x) :
    (∀ x ∈ l, g.safe ≤ x) ∧ (n = g.target i → ∃ x ∈ l, t.cell i x) := by
  let u := l ++ List.replicate (g.r+3-l.length) (0:ℤ)
  have hu : u.length = g.r+3 := by simp only [u,List.length_append,List.length_replicate]; omega
  have hs' : u.sum = n := by simp [u,List.sum_replicate,hs]
  have hu' : ∀ x ∈ u, t.Allowed x ∧ 0 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hl x h
    · rw [(List.mem_replicate.mp h).2]
      exact ⟨t.past le_rfl g.bpos.le,le_rfl⟩
  obtain ⟨hm,hc⟩ := t.analyze hi hn hu hs' hu'
  refine ⟨fun x hx => hm x (List.mem_append_left _ hx),?_⟩
  intro hn'
  obtain ⟨x,hx,hc'⟩ := hc hn'
  refine ⟨x,?_,hc'⟩
  have hpos := g.safePos.trans_le (hm x hx)
  rcases List.mem_append.mp hx with h | h
  · exact h
  · have := (List.mem_replicate.mp h).2
    omega

#print axioms analyze_short
end Table
end DisjointBasis.Explicit

/-! ## Disjoint.Intervals -/

/-! Integer box calculus and the reduction to the natural-number list of rows. -/
namespace DisjointBasis.Explicit.Table
variable {g : Grid} (t : Table g)

def WindowI (x : ℤ) : Prop := ∀ y, Near y x g.w → t.Zone y

def BoxI (m : ℕ) (n : ℤ) : Prop :=
  ∃ l : List ℤ, l.length = m ∧ l.sum = n ∧ ∀ x ∈ l, t.WindowI x

def Covers (m : ℕ) (l u : ℤ) : Prop := l ≤ u ∧ ∀ x, l ≤ x → x ≤ u → t.BoxI m x

theorem two_add {a b : ℕ} {x y : ℤ} (hx : t.BoxI a x) (hy : t.BoxI b y) :
    t.BoxI (a+b) (x+y) := by
  obtain ⟨l,hl,hs,hw⟩ := hx
  obtain ⟨r,hr,hs',hw'⟩ := hy
  refine ⟨l ++ r,by simp [hl,hr],by simp [hs,hs'],?_⟩
  intro z hz
  exact (List.mem_append.mp hz).elim (hw z) (hw' z)

theorem one_term {x : ℤ} (hx : t.WindowI x) : t.BoxI 1 x :=
  ⟨[x],rfl,by simp,by simpa using hx⟩

theorem copies (m : ℕ) {x : ℤ} (hx : t.WindowI x) : t.BoxI m (m*x) := by
  refine ⟨List.replicate m x,by simp,by simp [List.sum_replicate],?_⟩
  intro y hy
  rwa [(List.mem_replicate.mp hy).2]

theorem Covers.trim {t : Table g} {a b x y : ℤ} {m : ℕ}
    (h : t.Covers m a b) (hl : a ≤ x) (hu : y ≤ b) (he : x ≤ y) : t.Covers m x y :=
  ⟨he,fun z hx hy => h.2 z (hl.trans hx) (hy.trans hu)⟩

theorem Covers.join {t : Table g} {a b x y : ℤ} {m : ℕ}
    (h : t.Covers m a b) (k : t.Covers m x y) (hl : x ≤ b) (hu : a ≤ y) :
    t.Covers m a y := by
  refine ⟨hu,?_⟩
  intro z hz hz'
  by_cases he : z ≤ b
  · exact h.2 z hz he
  · exact k.2 z (by omega) hz'

theorem Covers.add {t : Table g} {a b x y : ℤ} {m n : ℕ}
    (h : t.Covers m a b) (k : t.Covers n x y) : t.Covers (m+n) (a+x) (b+y) := by
  refine ⟨add_le_add h.1 k.1,?_⟩
  intro z hl hu
  have := h.1
  have := k.1
  let v := min b (z-x)
  have hv : a ≤ v ∧ v ≤ b ∧ x ≤ z-v ∧ z-v ≤ y := by dsimp [v]; omega
  have he := t.two_add (h.2 _ hv.1 hv.2.1) (k.2 _ hv.2.2.1 hv.2.2.2)
  rwa [show v+(z-v) = z by omega] at he

theorem Covers.plus {t : Table g} {a b x : ℤ} {m n : ℕ}
    (h : t.Covers m a b) (k : t.BoxI n x) : t.Covers (m+n) (a+x) (b+x) :=
  h.add (x := x) (y := x) ⟨le_rfl,fun _ hl hu => (le_antisymm hu hl).symm ▸ k⟩

theorem window_zone {x : ℤ} (h : t.WindowI x) : g.w ≤ x ∧ t.Zone x := by
  have hf := (h (x-g.w) (by unfold Near; have := g.wpos; omega)).1
  have := g.fpos
  exact ⟨by omega,h _ (Near.self g.wpos.le)⟩

theorem toFullBox {h w n m b : ℕ} (hw : (w:ℤ) = g.w) (hm : (m:ℤ) = g.f)
    (hb : (b:ℤ) = g.c) (hbox : t.BoxI h n) :
    FullBox (fun x => x ∈ t.terms ∧ m ≤ x ∧ x < b) w h n := by
  obtain ⟨l,hl,hs,hz⟩ := hbox
  let r := l.map Int.toNat
  have he : r.map (Nat.cast : ℕ → ℤ) = l := by
    rw [show r = _ from rfl,List.map_map]
    apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
    intro x hx
    exact Int.toNat_of_nonneg (g.wpos.le.trans (t.window_zone (hz x hx)).1)
  refine ⟨r,by simp [r,hl],?_,?_⟩
  · have e : (r.sum:ℤ) = n := by rw [Nat.cast_list_sum,he,hs]
    omega
  · intro x hx
    have hx' : (x:ℤ) ∈ l := he ▸ (List.mem_map.mpr ⟨x,hx,rfl⟩ : (x:ℤ) ∈ r.map Nat.cast)
    have hi := hz _ hx'
    have := (t.window_zone hi).1
    refine ⟨by omega,?_⟩
    intro y h1 h2
    have ha := hi y (by unfold Near; omega)
    exact ⟨ha,by have := ha.1; omega,by have := ha.2.1; omega⟩

/-- Raw rows are all below the upper endpoint, also when h=3. -/
theorem low_zone {x : ℤ} (hf : g.f ≤ x) (hx : g.Low x) : t.Zone x := by
  have hb := hx.2.1
  have := g.cuts
  have := g.Wpos
  have := g.room
  have := g.y_lower
  have := g.Upos
  exact ⟨hf,by omega,.inl (.inl (.inl hx))⟩

theorem raw_zone {x : ℤ} (hf : g.f ≤ x) (hx : g.Raw x) : t.Zone x := by
  have := g.raw_bound hx
  have := g.room
  have := g.y_lower
  have := g.Upos
  exact ⟨hf,by omega,.inl (.inl hx)⟩

theorem left_zone {x : ℤ} (hx : g.LeftTerm x) : t.Zone x := by
  have := g.left_range hx
  have := g.room
  have := g.y_lower
  have := g.Upos
  have := g.zero_lower
  exact ⟨by omega,by omega,.inl (.inr (.inl hx))⟩

theorem right_zone {x : ℤ} (hx : t.RightTerm x) : t.Zone x := by
  have := t.right_range hx
  have := g.room
  have := g.y_lower
  have := g.Upos
  have := g.zero_lower
  exact ⟨by omega,by omega,.inl (.inr (.inr hx))⟩

theorem pad_zone {x : ℤ} (hx : g.Pad x) : t.Zone x := by
  have := g.pad_large hx
  have := g.Upos
  have := g.zero_lower
  have hc : 10000*g.h*g.U ≤ g.c := g.endLarge
  have hd := mul_le_mul_of_nonneg_right g.hge g.Upos.le
  exact ⟨by omega,by linarith, .inr (.inl hx)⟩

theorem repeat_small : t.WindowI (4*g.f) := by
  intro y hy
  have := g.w_le_f
  have := g.f_le_b
  have := g.wpos
  unfold Near at hy
  exact t.low_zone (by omega) (g.before_low (by omega) (by omega))

#print axioms toFullBox
end DisjointBasis.Explicit.Table

/-! ## Disjoint.Low -/

/-!
Three alternative shifts suffice to avoid all the gaps when making a sum
below 64U. On each scale at most one type of gap can meet the variable rows.
-/
namespace DisjointBasis.Explicit

def Threat (x Q Δ : ℤ) : Prop := ∃ j : ℤ, 4*(j*Q-x) ≤ Δ ∧ 4*(x-j*Q) ≤ Δ

private theorem distinct_shifts {x y Q Δ : ℤ} (hΔ : 0 < Δ) (hQ : 4*Δ < Q)
    (h1 : x+Δ ≤ y) (h2 : y ≤ x+2*Δ) (hx : Threat x Q Δ) (hy : Threat y Q Δ) : False := by
  obtain ⟨i,hi,hi'⟩ := hx
  obtain ⟨j,hj,hj'⟩ := hy
  have hq : 0 ≤ Q := by omega
  by_cases h : j ≤ i
  · have := mul_le_mul_of_nonneg_right h hq
    omega
  · have := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) hq
    rw [add_mul,one_mul] at this
    omega

theorem choose_shift {Q Δ : ℤ} (hΔ : 0 < Δ) (hQ : 4*Δ < Q) (u v : ℤ) :
    ∃ s, 0 ≤ s ∧ s ≤ 2*Δ ∧ ¬ Threat (u+s) Q Δ ∧ ¬ Threat (v-s) Q Δ := by
  classical
  by_cases h1 : Threat u Q Δ
  · by_cases h2 : Threat (v-Δ) Q Δ
    · exact ⟨2*Δ,by omega,le_rfl,
        fun h => distinct_shifts hΔ hQ (by omega) (by omega) h1 h,
        fun h => distinct_shifts hΔ hQ (by omega) (by omega) h h2⟩
    · exact ⟨Δ,hΔ.le,by omega,fun h => distinct_shifts hΔ hQ (by omega) (by omega) h1 h,h2⟩
  · by_cases h0 : Threat v Q Δ
    · by_cases h2 : Threat (u+Δ) Q Δ
      · exact ⟨2*Δ,by omega,le_rfl,
          fun h => distinct_shifts hΔ hQ (by omega) (by omega) h2 h,
          fun h => distinct_shifts hΔ hQ (by omega) (by omega) h h0⟩
      · exact ⟨Δ,hΔ.le,by omega,h2,fun h => distinct_shifts hΔ hQ (by omega) (by omega) h h0⟩
    · exact ⟨0,le_rfl,by omega,by simpa,by simpa⟩

namespace Grid
variable (g : Grid)

/-- If one of the deleted intervals reaches the window at x, then x
    approaches a multiple of the period appropriate for n. -/
theorem choose_period {n : ℤ} (hn : g.b ≤ n) :
    ∃ Q Δ : ℤ, 0 < Δ ∧ 4*Δ < Q ∧ 20*Δ ≤ n ∧
    ∀ x : ℤ, n ≤ 8*x → x ≤ n → ¬ Threat x Q Δ →
      ∀ y, Near y x g.w → g.Clear y := by
  have hb := g.bpos
  have hp := g.pLarge
  have hw := g.Wpos
  have hsm := g.small
  have hwp := g.wpos
  have hW : 10*(g.b*g.b*g.P) ≤ g.W := by linarith only [g.wLarge]
  have hZ := g.zLarge
  have hZ' : 10000*((g.b+2)*g.W) ≤ g.Z := by linarith only [hZ]
  have hz0 : g.W ≤ (g.b+2)*g.W :=
    le_mul_of_one_le_left hw.le (by omega)
  have hz1 : 16*(g.b+1)*g.W = 16*((g.b+2)*g.W)-16*g.W := by ring
  have hM := g.mLarge
  have hb' := g.f_le_b
  have hF := g.fpos
  by_cases hp0 : 2*n < g.P
  · refine ⟨g.P,1,by omega,by omega,by omega,?_⟩
    intro x _ hu _ y hy
    unfold Near at hy
    refine ⟨?_,by intro; omega,?_⟩
    · intro i hi _ h
      have := le_mul_of_one_le_left g.ppos.le hi
      unfold Near at h
      omega
    · intro i hi _ h
      have := le_mul_of_one_le_left g.Mpos.le hi
      unfold Near at h
      omega
  by_cases hz0' : 2*n < g.Z
  · refine ⟨g.P,100*g.b,by omega,by omega,by omega,?_⟩
    intro x _ hu hsafe y hy
    unfold Near at hy
    refine ⟨?_,by intro; omega,?_⟩
    · intro i _ _ h
      unfold Near at h
      exact hsafe ⟨i,by omega,by omega⟩
    · intro i hi _ h
      have := le_mul_of_one_le_left g.Mpos.le hi
      unfold Near at h
      omega
  by_cases hm0 : 2*n < g.M
  · refine ⟨g.Z,100*((g.b+2)*g.W),by omega,by omega,by omega,?_⟩
    intro x hl hu hsafe y hy
    unfold Near at hy
    refine ⟨?_,?_,?_⟩
    · intro i _ hi h
      have := mul_le_mul_of_nonneg_right hi g.ppos.le
      unfold Near at h
      omega
    · intro hy1 hy2
      exfalso
      apply hsafe
      exact ⟨1,by rw [one_mul]; omega,by rw [one_mul]; omega⟩
    · intro i hi _ h
      have := le_mul_of_one_le_left g.Mpos.le hi
      unfold Near at h
      omega
  · refine ⟨g.M,100*g.Z,by omega,by omega,by omega,?_⟩
    intro x hl hu hsafe y hy
    unfold Near at hy
    refine ⟨?_,by intro _ _; omega,?_⟩
    · intro i _ hi h
      have := mul_le_mul_of_nonneg_right hi g.ppos.le
      unfold Near at h
      omega
    · intro i _ _ h
      unfold Near at h
      exact hsafe ⟨i,by omega,by omega⟩

theorem after_clear {x : ℤ} (hx : g.U ≤ x) : g.Clear x := by
  have hsm := g.small
  have hwp := g.wpos
  have hW : 10*(g.b*g.b*g.P) ≤ g.W := by linarith only [g.wLarge]
  have hZ := g.zLarge
  have hZ' : 16*(g.b+1)*g.W ≤ g.Z := by linarith only [hZ,g.Wpos,g.Zpos]
  have hU : 1000*(g.J*g.M) ≤ g.U := by linarith only [g.unitLarge]
  refine ⟨?_,by intro _ _; omega,?_⟩
  · intro i _ hi h
    have := mul_le_mul_of_nonneg_right hi g.ppos.le
    unfold Near at h
    omega
  · intro i _ hi h
    have := mul_le_mul_of_nonneg_right hi g.Mpos.le
    unfold Near at h
    omega

theorem center_clear {x : ℤ} (hx : Near x g.Z g.w ∨ g.Isolated x) : g.Clear x := by
  have hsm := g.small
  have hwp := g.wpos
  have hW : 10*(g.b*g.b*g.P) ≤ g.W := by linarith only [g.wLarge]
  have he : g.Z-g.w ≤ x ∧ x ≤ 2*g.Z := by
    rcases hx with h | h
    · unfold Near at h
      omega
    · have := g.seed_bounds h
      omega
  refine ⟨?_,fun _ _ => hx,?_⟩
  · intro i _ hi h
    have := mul_le_mul_of_nonneg_right hi g.ppos.le
    unfold Near at h
    omega
  · intro i hi _ h
    have := le_mul_of_one_le_left g.Mpos.le hi
    unfold Near at h
    omega

end Grid
namespace Table
variable {g : Grid} (t : Table g)

theorem seed_zone {x : ℤ} (hx : Near x g.Z g.w ∨ g.Isolated x) : t.Zone x := by
  have h := g.center_clear hx
  have hsm := g.small
  have hwp := g.wpos
  have := g.cuts
  have he : g.f ≤ x ∧ x ≤ 2*g.Z := by
    rcases hx with h | h
    · unfold Near at h
      omega
    · have := g.seed_bounds h
      omega
  exact t.low_zone he.1 ⟨by omega, by omega,h⟩

theorem bottom_box {n : ℤ} (hn : g.b ≤ n) (hn' : n ≤ 64*g.U) :
    t.BoxI (g.r+3) n := by
  obtain ⟨Q,Δ,hΔ,hQ,hΔ',hsafe⟩ := g.choose_period hn
  let m := (g.r+1) * (4*g.f)
  let u := n/3
  let v := n-m-u
  have hb : 25*m ≤ g.b := by
    dsimp [m]
    have hl := g.low_mass
    unfold Grid.h at hl
    linarith only [hl,g.fpos]
  have hm : 0 ≤ m := by dsimp [m]; have := g.fpos; positivity
  obtain ⟨s,hl,hu,hx,hy⟩ := choose_shift hΔ hQ u v
  have hw := g.w_le_f
  have hb' := g.f_le_b
  have hp := g.wpos
  have hbox : ∀ x : ℤ, n ≤ 8*x → x ≤ n → ¬ Threat x Q Δ → t.WindowI x := by
    intro x hx1 hx2 hx3 y h
    have := hsafe x hx1 hx2 hx3 y h
    have := g.cuts
    have := g.zero_lower
    unfold Near at h
    exact t.low_zone (by omega) ⟨by omega,by omega,hsafe x hx1 hx2 hx3 y h⟩
  have h1 := t.one_term (hbox (u+s) (by dsimp [u]; omega) (by dsimp [u]; omega) hx)
  have h2 := t.one_term (hbox (v-s) (by dsimp [v,u]; omega) (by dsimp [v,u]; omega) hy)
  have h3 := t.copies (g.r+1) t.repeat_small
  have hlen : ((g.r+1:ℕ):ℤ)*(4*g.f) = m := by simp [m]
  rw [hlen] at h3
  have result := t.two_add (t.two_add h3 h1) h2
  rwa [show m+(u+s)+(v-s)=n by dsimp [v]; omega] at result

#print axioms bottom_box
end Table
end DisjointBasis.Explicit

/-! ## Disjoint.MainRange -/

/-!
The sum intervals below and above the protected range. The same four rows
work for every h. Four-row sums bridge a step of length 3328U when the
number of padding terms changes by one.
-/

namespace DisjointBasis.Explicit.Table

variable {g : Grid} (t : Table g)

theorem row0 : t.Covers 1 (8*g.U) (128*g.U-g.highCut-g.w) := by
  have := g.cuts
  have := g.Upos
  have := g.zero_lower
  have := g.w_le_f
  have := g.wpos
  refine ⟨by omega,?_⟩
  intro x hl hu
  apply t.one_term
  intro y hy
  unfold Near at hy
  exact t.low_zone (by omega) ⟨by omega,by omega,g.after_clear (by omega)⟩

theorem row1 : t.Covers 1 (256*g.U+g.lowCut+g.w) (319*g.U) := by
  have := g.cuts
  have := g.Wpos
  have := g.Upos
  have := g.zero_lower
  have := g.w_le_f
  have := g.wpos
  refine ⟨by omega,?_⟩
  intro x hl hu
  apply t.one_term
  intro y hy
  unfold Near at hy
  exact t.raw_zone (by omega) (.inr (.inl ⟨by omega,by omega⟩))

theorem row2 : t.Covers 1 (704*g.U+g.w) (768*g.U-g.w) := by
  have := g.Upos
  have := g.zero_lower
  have := g.w_le_f
  have := g.wpos
  refine ⟨by omega,?_⟩
  intro x hl hu
  apply t.one_term
  intro y hy
  unfold Near at hy
  exact t.raw_zone (by omega) (.inr (.inr (.inl ⟨by omega,by omega⟩)))

theorem row3 : t.Covers 1 (969*g.U) (1023*g.U) := by
  have := g.cuts
  have := g.Upos
  have := g.zero_lower
  have := g.w_le_f
  have := g.wpos
  refine ⟨by omega,?_⟩
  intro x hl hu
  apply t.one_term
  intro y hy
  unfold Near at hy
  exact t.raw_zone (by omega) (.inr (.inr (.inr ⟨by omega,by omega⟩)))

theorem high_pad : t.WindowI (g.d+g.H*g.M) := by
  intro x hx
  unfold Near at hx
  exact t.pad_zone ⟨g.H,x-g.d-g.H*g.M,⟨by omega,by omega,.inl rfl⟩,by omega⟩

theorem low_pad : t.WindowI (g.d-g.L*g.M) := by
  intro x hx
  unfold Near at hx
  exact t.pad_zone ⟨-g.L,x-g.d+g.L*g.M,⟨by omega,by omega,.inr (.inl rfl)⟩,by ring⟩

private theorem inner :
    t.Covers 1 (8*g.U) (127*g.U) ∧ t.Covers 1 (257*g.U) (319*g.U) ∧
    t.Covers 1 (705*g.U) (767*g.U) := by
  have := g.cuts
  have := g.Upos
  have := g.zero_lower
  have := g.w_le_f
  have := g.wpos
  exact ⟨t.row0.trim le_rfl (by omega) (by omega),t.row1.trim (by omega) le_rfl (by omega),
    t.row2.trim (by omega) (by omega) (by omega)⟩

theorem lower_triples : t.Covers 3 (24*g.U) (1661*g.U) := by
  obtain ⟨a,b,c⟩ := t.inner
  have d := t.row3
  have hu := g.Upos
  have h1 := ((a.add a).add a).join ((a.add a).add b) (by omega) (by omega)
  have h2 := h1.join ((a.add b).add b) (by omega) (by omega)
  have h3 := h2.join ((a.add a).add c) (by omega) (by omega)
  have h4 := h3.join ((a.add a).add d) (by omega) (by omega)
  have h5 := h4.join ((a.add b).add d) (by omega) (by omega)
  have h6 := h5.join ((a.add c).add c) (by omega) (by omega)
  exact h6.trim (by omega) (by omega) (by omega)

theorem quadruples : t.Covers 4 (32*g.U) (3580*g.U) := by
  obtain ⟨a,b,c⟩ := t.inner
  have d := t.row3
  have hu := g.Upos
  have left := t.lower_triples
  have right := (b.add c).add c
  have h1 := (left.add a).join (right.add a) (by omega) (by omega)
  have h2 := h1.join (left.add d) (by omega) (by omega)
  have h3 := h2.join (right.add d) (by omega) (by omega)
  have h4 := h3.join (((a.add c).add d).add d) (by omega) (by omega)
  have h5 := h4.join (((a.add d).add d).add d) (by omega) (by omega)
  have h6 := h5.join (((b.add d).add d).add d) (by omega) (by omega)
  have h7 := h6.join (((c.add c).add d).add d) (by omega) (by omega)
  exact h7.trim (by omega) (by omega) (by omega)

private theorem high_small : g.H*g.M ≤ g.U := by
  have := g.pad_bound
  have := le_mul_of_one_le_left (mul_nonneg g.Hpos.le g.Mpos.le) g.hpos
  have he := mul_nonneg g.hpos.le g.wpos.le
  linarith

theorem stack (m : ℕ) :
    t.Covers (m+3) (32*g.U+(m:ℤ)*(4*g.f)) (1661*g.U+(m:ℤ)*(g.d+g.H*g.M)) := by
  have hp := g.Upos
  have hf := g.zero_lower
  have hfp := g.fpos
  have hd : g.d = 3328*g.U := rfl
  have hm := high_small (g := g)
  have hmp := mul_nonneg g.Hpos.le g.Mpos.le
  induction m with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact t.lower_triples.trim (by omega) le_rfl (by omega)
  | succ m ih =>
    have low := t.quadruples.plus (t.copies m t.repeat_small)
    have high := ih.plus (t.one_term t.high_pad)
    have hge := ih.1
    rw [show 4+m = m+3+1 by omega] at low
    have hjoin := low.join high (by omega) (by omega)
    rw [show m+1+3 = m+3+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_mul,one_mul]
    exact hjoin.trim (by omega) (by omega) (by omega)

private theorem repeat_mass {j : ℕ} (hj : j ≤ g.r+3) :
    0 ≤ (j:ℤ)*(4*g.f) ∧ (j:ℤ)*(4*g.f) ≤ g.b := by
  have hj' : (j:ℤ) ≤ g.h := by unfold Grid.h; omega
  have hb := mul_le_mul_of_nonneg_right hj' g.fpos.le
  have hn := mul_nonneg (Int.natCast_nonneg j) g.fpos.le
  constructor <;> linarith only [hb,hn,g.low_mass]

private theorem row_margin : ((g.r:ℤ)+3)*g.w ≤ g.W := by
  have hx : g.h*g.w ≤ g.narrow := mul_le_mul_of_nonneg_right (by omega : g.h ≤ g.h+2) g.wpos.le
  have := g.small
  have := g.wpos
  change g.h*g.w ≤ _
  omega

theorem left_of_band {n : ℤ} (hl : 64*g.U ≤ n) (hu : n ≤ g.Y-4*g.W) :
    t.BoxI (g.r+3) n := by
  have base := t.stack g.r
  have top := ((t.row0.add t.row2).add t.row2).plus (t.copies g.r t.high_pad)
  rw [Nat.add_comm (1+1+1) g.r] at top
  have h1 := repeat_mass (g := g) (j := g.r) (by omega)
  have hr := row_margin (g := g)
  have hw := g.small
  have hf := g.zero_lower
  have hw' := g.w_le_f
  have hwp := g.wpos
  by_cases h : n ≤ 1661*g.U+(g.r:ℤ)*(g.d+g.H*g.M)
  · exact base.2 n (by omega) h
  · apply top.2 n (by omega)
    unfold Grid.Y at hu
    unfold Grid.highCut
    linarith only [hu,hr]

theorem right_of_band {n : ℤ} (hl : g.Y+4*g.W ≤ n) (hu : n ≤ g.Y+64*g.U) :
    t.BoxI (g.r+3) n := by
  have main := ((t.row1.add t.row2).add t.row2).plus (t.copies g.r t.low_pad)
  rw [Nat.add_comm (1+1+1) g.r] at main
  have hr := row_margin (g := g)
  have hw := g.small
  have hwp := g.wpos
  unfold Grid.Y at hl hu
  apply main.2
  · unfold Grid.lowCut
    linarith only [hl,hr]
  · have he : (g.r:ℤ)*(g.L*g.M) ≤ g.lowCut := by
      unfold Grid.lowCut
      linarith only [mul_nonneg (Int.natCast_nonneg g.r) g.wpos.le,g.Wpos]
    have hcut := g.cuts
    have hb : g.w ≤ g.U := by omega
    linarith only [hu,he,hcut.2.1,hcut.2.2,hb,g.Upos]

theorem top_end {n : ℤ} (hl : g.Y+64*g.U ≤ n) (hu : n < g.c) :
    t.BoxI (g.r+3) n := by
  have hm := repeat_mass (g := g) (j := g.r+2) (by omega)
  have hmin : g.w ≤ ((g.r+2:ℕ):ℤ)*(4*g.f) := by
    have hb := g.w_le_f
    have := g.wpos
    have := le_mul_of_one_le_left (by omega : 0 ≤ 4*g.f) (by omega : (1:ℤ) ≤ ((g.r+2:ℕ):ℤ))
    omega
  let x := n - ((g.r+2:ℕ):ℤ)*(4*g.f)
  have hx : t.WindowI x := by
    intro y hy
    dsimp only [x] at hy
    unfold Near at hy
    have := g.small
    have := g.y_lower
    have := g.wpos
    exact ⟨by omega,by omega,.inr (.inr (by omega))⟩
  have result := t.two_add (t.copies (g.r+2) t.repeat_small) (t.one_term hx)
  rwa [show ((g.r+2:ℕ):ℤ)*(4*g.f)+x = n by dsimp [x]; omega] at result

theorem outside_box {n : ℤ} (hl : g.b ≤ n) (hu : n < g.c) (ho : ¬g.Broad n) :
    t.BoxI (g.r+3) n := by
  unfold Grid.Broad Near at ho
  by_cases h1 : n ≤ 64*g.U
  · exact t.bottom_box hl h1
  by_cases h2 : n ≤ g.Y-4*g.W
  · exact t.left_of_band (by omega) h2
  by_cases h3 : n ≤ g.Y+64*g.U
  · exact t.right_of_band (by omega) h3
  exact t.top_end (by omega) hu

#print axioms outside_box
end DisjointBasis.Explicit.Table

/-! ## Disjoint.Middle -/

/-!
Ordinary integers in the middle range receive full boxes. For exceptional
integers, prescribe one tuple per earlier point, using exact multiples of M.
-/
namespace DisjointBasis.Explicit

namespace Grid
variable (g : Grid)

def debit (n s j : ℤ) := 1168*g.U+(n-g.Y)-s-j*g.M

def digits (s : ℤ) : List ℤ :=
  (List.range g.r).map fun i : ℕ => g.h*s + ((i:ℤ)+1)

def charge (s : ℤ) : ℤ := g.h*s + (g.digits s).sum

def pads (s : ℤ) : List ℤ := (g.digits s).map fun j => g.d+j*g.M
def front (s : ℤ) := 496*g.U+g.h*s*g.M
def back (n s : ℤ) := g.debit n s (g.charge s)
def tuple (n s : ℤ) : List ℤ := s :: g.front s :: g.back n s :: g.pads s

theorem digits_range {s j : ℤ} (hj : j ∈ g.digits s) :
    g.h*s+1 ≤ j ∧ j ≤ g.h*s+(g.r:ℤ) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  have := List.mem_range.mp hi
  omega

theorem digit_control {s : ℤ} (hs : 0 ≤ s) (hu : s ≤ 2*g.Z) :
    0 ≤ g.h*s ∧ g.h*s+(g.r:ℤ) ≤ g.cap := by
  have hh := mul_le_mul_of_nonneg_left hu g.hpos.le
  have hc : g.h*(2*g.Z+1) ≤ g.cap := g.capLarge
  have hr : (g.r:ℤ) ≤ g.h := by unfold h; omega
  exact ⟨mul_nonneg g.hpos.le hs,by linarith⟩

theorem charge_control {s : ℤ} (hs : 0 ≤ s) (hu : s ≤ 2*g.Z) :
    0 ≤ g.charge s ∧ g.charge s ≤ g.h*g.cap := by
  have h := g.digit_control hs hu
  have h1 := (g.digits s).card_nsmul_le_sum (0:ℤ) (by
    intro j hj
    have := g.digits_range hj
    omega)
  have h2 := (g.digits s).sum_le_card_nsmul g.cap (by
    intro j hj
    have := g.digits_range hj
    omega)
  have e : (g.digits s).length = g.r := by simp [digits]
  rw [e,nsmul_eq_mul,mul_zero] at h1
  rw [e,nsmul_eq_mul] at h2
  unfold charge
  have h3 : (g.r:ℤ)+1 ≤ g.h := by unfold Grid.h; omega
  have h4 := mul_le_mul_of_nonneg_right h3 g.capPos.le
  rw [add_mul,one_mul] at h4
  omega

theorem pads_sum (s : ℤ) :
    (g.pads s).sum = (g.r:ℤ)*g.d+(g.digits s).sum*g.M := by
  unfold pads
  rw [List.sum_map_add,List.sum_map_mul_right _ (fun x : ℤ => x) g.M]
  have hlen : (g.digits s).length = g.r := by simp [digits]
  rw [List.map_const',List.sum_replicate,nsmul_eq_mul,hlen]
  have hid : (g.digits s).map (fun x => x) = g.digits s := List.map_id _
  rw [hid]

theorem tuple_sum (n s : ℤ) : (g.tuple n s).sum = n := by
  simp only [tuple,List.sum_cons,pads_sum,front,back,debit,charge,Y]
  ring

theorem tuple_length (n s : ℤ) : (g.tuple n s).length = g.r+3 := by
  simp [tuple,pads,digits]

theorem front_injective : Function.Injective g.front := by
  intro s s' he
  unfold front at he
  exact mul_left_cancel₀ g.hpos.ne' (mul_right_cancel₀ g.Mpos.ne' (add_left_cancel he))

theorem back_injective (n : ℤ) : Function.Injective (g.back n) := by
  have rev : StrictAnti (g.back n) := by
    intro s u h
    have he := mul_lt_mul_of_pos_left h g.hpos
    have hm : (g.digits s).sum ≤ (g.digits u).sum := by
      apply List.sum_le_sum
      intro i _
      exact add_le_add he.le le_rfl
    have hc : g.charge s < g.charge u := add_lt_add_of_lt_of_le he hm
    have hx := mul_lt_mul_of_pos_right hc g.Mpos
    unfold back debit
    omega
  exact rev.injective

theorem pads_identify {x s u : ℤ} (hs : x ∈ g.pads s) (hu : x ∈ g.pads u) : s = u := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
  obtain ⟨k,hk,he⟩ := List.mem_map.mp hu
  have h1 := g.digits_range hj
  have h2 := g.digits_range hk
  have heq := mul_right_cancel₀ g.Mpos.ne' (add_left_cancel he)
  have hr : (g.r:ℤ)+3 = g.h := rfl
  rcases lt_trichotomy s u with h | h | h
  · have hh := mul_le_mul_of_nonneg_left (by omega : s+1 ≤ u) g.hpos.le
    rw [mul_add,mul_one] at hh
    omega
  · exact h
  · have hh := mul_le_mul_of_nonneg_left (by omega : u+1 ≤ s) g.hpos.le
    rw [mul_add,mul_one] at hh
    omega

theorem pads_nodup (s : ℤ) : (g.pads s).Nodup := by
  apply List.Nodup.map
  · intro i j e
    exact mul_right_cancel₀ g.Mpos.ne' (add_left_cancel e)
  · apply List.Nodup.map
    · intro i j e
      dsimp at e
      omega
    · exact List.nodup_range

theorem point_slot {j : ℤ} (hl : 0 ≤ j) (hu : j ≤ g.cap) : g.Slot (j*g.M) := by
  have := g.wpos
  exact ⟨j,0,⟨by omega,by omega,.inr (.inr (.inr ⟨hl,hu,rfl⟩))⟩,by simp⟩

theorem front_ok {s : ℤ} (hs : 0 ≤ s) (hu : s ≤ 2*g.Z) : g.LeftTerm (g.front s) := by
  have h := g.digit_control hs hu
  unfold LeftTerm front
  rw [add_sub_cancel_left]
  exact g.point_slot h.1 (by omega)

theorem pads_ok {s x : ℤ} (hs : 0 ≤ s) (hu : s ≤ 2*g.Z) (hx : x ∈ g.pads s) : g.Pad x := by
  have := g.digit_control hs hu
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  have := g.digits_range hj
  unfold Pad
  rw [add_sub_cancel_left]
  exact g.point_slot (by omega) (by omega)

end Grid

namespace Table
variable {g : Grid} (t : Table g)

theorem middle_box {n : ℤ} (hn : g.Broad n) (hfar : ¬ t.Exceptional n) :
    t.BoxI (g.r+3) n := by
  let j := ((g.r:ℤ)+1)*g.O
  have ho : 0 ≤ j := mul_nonneg (by omega) g.Opos.le
  have ho' : j ≤ g.h*g.O :=
    mul_le_mul_of_nonneg_right (by unfold Grid.h; omega : (g.r:ℤ)+1 ≤ g.h) g.Opos.le
  have hz : t.WindowI g.Z := fun _ hy => t.seed_zone (.inl hy)
  have hw : t.WindowI (g.d+g.O*g.M) := by
    intro x hx
    unfold Near at hx
    exact t.pad_zone ⟨g.O,x-g.d-g.O*g.M,⟨by omega,by omega,.inr (.inr (.inl rfl))⟩,by omega⟩
  have hp : t.WindowI (496*g.U+g.O*g.M) := by
    intro x hx
    unfold Near at hx
    exact t.left_zone ⟨g.O,x-496*g.U-g.O*g.M,⟨by omega,by omega,.inr (.inr (.inl rfl))⟩,by omega⟩
  have hq : t.WindowI (g.debit n g.Z j) := by
    intro x hx
    unfold Near at hx
    exact t.right_zone ⟨n,g.Z,j,x-g.debit n g.Z j,⟨hn,ho,ho',by omega,by omega,
      .inr ⟨hfar,rfl⟩⟩,by unfold Grid.debit; omega⟩
  have h := t.two_add (t.two_add (t.two_add (t.copies g.r hw) (t.one_term hz))
    (t.one_term hp)) (t.one_term hq)
  have he : (g.r:ℤ)*(g.d+g.O*g.M)+g.Z+(496*g.U+g.O*g.M)+g.debit n g.Z j = n := by
    unfold Grid.debit Grid.Y j
    ring
  rwa [he] at h

theorem ordinary {n : ℤ} (hl : g.b ≤ n) (hu : n < g.c) (ho : ¬ t.Exceptional n) :
    t.BoxI (g.r+3) n := by
  by_cases h : g.Broad n
  · exact t.middle_box h ho
  · exact t.outside_box hl hu h

theorem special_positive {n s : ℤ} (hs : t.Special n s) : 0 ≤ s ∧ s ≤ 2*g.Z := by
  have := t.special_bounds hs
  have := g.edge
  have := g.w_le_narrow
  have := g.wpos
  have := g.safePos
  omega

theorem back_ok {n s : ℤ} (hn : g.Broad n) (hs : t.Special n s) : t.RightTerm (g.back n s) := by
  have hv := t.special_positive hs
  obtain ⟨hl,hu⟩ := g.charge_control hv.1 hv.2
  have := g.wpos
  have hh := hu.trans (mul_le_mul_of_nonneg_left g.cap_chain.1 g.hpos.le)
  exact ⟨n,s,g.charge s,0,⟨hn,hl,hh,by omega,by omega,.inl ⟨hs,hu,rfl⟩⟩,
    by simp [Grid.back,Grid.debit]⟩

theorem tuple_ranges {n s : ℤ} (hn : g.Broad n) (hs : t.Special n s) :
    (0 ≤ s ∧ s ≤ g.U) ∧
    (495*g.U ≤ g.front s ∧ g.front s ≤ 497*g.U) ∧
    (1167*g.U ≤ g.back n s ∧ g.back n s ≤ 1169*g.U) ∧
    (∀ x ∈ g.pads s, 3327*g.U ≤ x ∧ x ≤ 3329*g.U) := by
  have hv := t.special_positive hs
  have := g.small
  exact ⟨by omega,g.left_range (g.front_ok hv.1 hv.2),t.right_range (t.back_ok hn hs),
    fun _ hx => g.pad_large (g.pads_ok hv.1 hv.2 hx)⟩

theorem tuple_nodup {n s : ℤ} (hn : g.Broad n) (hs : t.Special n s) :
    (g.tuple n s).Nodup := by
  obtain ⟨hl,hf,hb,hp⟩ := t.tuple_ranges hn hs
  have := g.Upos
  have hfar : ∀ x ≤ 1169*g.U, x ∉ g.pads s := by
    intro x hx he
    have := hp x he
    omega
  simp only [Grid.tuple,List.nodup_cons,List.mem_cons,not_or]
  exact ⟨⟨by omega,by omega,hfar _ (by omega)⟩,⟨by omega,hfar _ (by omega)⟩,
    hfar _ (by omega),g.pads_nodup s⟩

theorem tuple_disjoint {n s u x : ℤ} (hn : g.Broad n) (hs : t.Special n s)
    (hu : t.Special n u) (hxs : x ∈ g.tuple n s) (hxu : x ∈ g.tuple n u) : s = u := by
  obtain ⟨hl,hf,hb,hp⟩ := t.tuple_ranges hn hs
  obtain ⟨hl',hf',hb',hp'⟩ := t.tuple_ranges hn hu
  have hx := g.Upos
  simp only [Grid.tuple,List.mem_cons] at hxs hxu
  by_cases h1 : x ∈ g.pads s
  · have := hp x h1
    exact g.pads_identify h1 (by rcases hxu with h | h | h | h <;> first | assumption | omega)
  have xs : x = s ∨ x = g.front s ∨ x = g.back n s :=
    hxs.imp_right (fun h => h.imp_right (fun e => e.resolve_right h1))
  by_cases h2 : x ∈ g.pads u
  · have := hp' x h2
    omega
  have xu : x = u ∨ x = g.front u ∨ x = g.back n u :=
    hxu.imp_right (fun h => h.imp_right (fun e => e.resolve_right h2))
  have he : s = u ∨ g.front s = g.front u ∨ g.back n s = g.back n u := by omega
  exact he.elim id (fun h => h.elim (fun e => g.front_injective e) (fun e => g.back_injective n e))

#print axioms ordinary
#print axioms tuple_disjoint
end Table
end DisjointBasis.Explicit

/-! ## Disjoint.PackSpecial -/

/-! Convert the explicit tuples, indexed by the earlier set or by distinct
isolated seeds, to a packing of lists of naturals. -/

namespace DisjointBasis.Explicit
open Finset

namespace Grid
def ntuple (g : Grid) (n : ℕ) (s : ℤ) := (g.tuple n s).map Int.toNat
end Grid

namespace Table
variable {g : Grid} (t : Table g)

theorem zone_nat {x : ℤ} (hx : t.Zone x) : 0 ≤ x ∧ x.toNat ∈ t.terms := by
  have he := g.fpos.le.trans hx.1
  exact ⟨he,by change t.Zone (x.toNat:ℤ); rwa [Int.toNat_of_nonneg he]⟩

theorem tuple_mem {A : Set ℕ} (hA : t.terms ⊆ A) {n s : ℤ} (hn : g.Broad n)
    (hs : t.Special n s) (hin : s.toNat ∈ A) :
    ∀ x ∈ g.tuple n s, 0 ≤ x ∧ x.toNat ∈ A := by
  have hv := t.special_positive hs
  have from_zone : ∀ y, t.Zone y → 0 ≤ y ∧ y.toNat ∈ A :=
    fun y hy => ⟨(t.zone_nat hy).1,hA (t.zone_nat hy).2⟩
  intro x hx
  simp only [Grid.tuple,List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | h
  · exact ⟨hv.1,hin⟩
  · exact from_zone _ (t.left_zone (g.front_ok hv.1 hv.2))
  · exact from_zone _ (t.right_zone (t.back_ok hn hs))
  · exact from_zone _ (t.pad_zone (g.pads_ok hv.1 hv.2 h))

theorem tuple_cast {n : ℕ} {s : ℤ} (hn : g.Broad n) (hs : t.Special n s) :
    (g.ntuple n s).map (Nat.cast : ℕ → ℤ) = g.tuple n s := by
  rw [Grid.ntuple,List.map_map]
  apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
  intro x hx
  exact Int.toNat_of_nonneg (t.tuple_mem (A := Set.univ) (fun _ _ => trivial)
    hn hs trivial x hx).1

theorem ntuple_info {A : Set ℕ} (hA : t.terms ⊆ A) {n : ℕ} {s : ℤ} (hn : g.Broad n)
    (hs : t.Special n s) (hin : s.toNat ∈ A) :
    Represents A (g.r+3) n (g.ntuple n s) ∧ (g.ntuple n s).Nodup := by
  have hc := t.tuple_cast hn hs
  refine ⟨⟨by simp [Grid.ntuple,Grid.tuple_length],?_,?_⟩,?_⟩
  · have hsum : ((g.ntuple n s).sum:ℤ) = n := by
      rw [Nat.cast_list_sum,hc,Grid.tuple_sum]
    omega
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (t.tuple_mem hA hn hs hin y hy).2
  · apply List.Nodup.of_map (Nat.cast : ℕ → ℤ)
    rw [hc]
    exact t.tuple_nodup hn hs

theorem pack_special {A : Set ℕ} (hA : t.terms ⊆ A) {n : ℕ} (hn : g.Broad n)
    (S : Finset ℤ) (hs : ∀ s ∈ S, t.Special n s ∧ s.toNat ∈ A) :
    Packing A (g.r+3) n S.card := by
  have inj : ∀ s ∈ S, ∀ u ∈ S, ∀ x ∈ g.ntuple n s, x ∈ g.ntuple n u → s = u := by
    intro s h1 u h2 x hx hx'
    apply t.tuple_disjoint (x := (x:ℤ)) hn (hs s h1).1 (hs u h2).1
    · rw [←t.tuple_cast hn (hs s h1).1]
      exact List.mem_map.mpr ⟨x,hx,rfl⟩
    · rw [←t.tuple_cast hn (hs u h2).1]
      exact List.mem_map.mpr ⟨x,hx',rfl⟩
  refine ⟨S.image (g.ntuple n),?_,?_,?_⟩
  · apply le_of_eq
    symm
    apply card_image_iff.mpr
    intro s h1 u h2 he
    have hmem : s.toNat ∈ g.ntuple n s := List.mem_map.mpr ⟨s,by simp [Grid.tuple],rfl⟩
    exact inj s h1 u h2 _ hmem (he ▸ hmem)
  · intro l hl
    obtain ⟨s,h,rfl⟩ := mem_image.mp hl
    exact t.ntuple_info hA hn (hs s h).1 (hs s h).2
  · intro l hl q hq x hx hx'
    obtain ⟨s,h1,rfl⟩ := mem_image.mp hl
    obtain ⟨u,h2,rfl⟩ := mem_image.mp hq
    rw [inj s h1 u h2 x hx hx']

theorem pack_center {A : Set ℕ} (hA : t.terms ⊆ A) {n : ℕ} (hn : g.Broad n)
    {i : ℤ} (hi : t.active i) (he : (n:ℤ) = g.target i)
    (S : Finset ℕ) (hs : ∀ s ∈ S, t.cell i s ∧ s ∈ A) :
    Packing A (g.r+3) n S.card := by
  let E := S.image (Nat.cast : ℕ → ℤ)
  have hc : E.card = S.card :=
    card_image_of_injective _ (by intro x y h; omega : Function.Injective (Nat.cast : ℕ → ℤ))
  rw [←hc]
  apply t.pack_special hA hn
  intro s hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  exact ⟨.inl ⟨i,hi,he,(hs x hx).1⟩,by simpa using (hs x hx).2⟩

theorem pack_seeds {A : Set ℕ} (hA : t.terms ⊆ A) {n : ℕ} (hn : g.Broad n)
    (he : ¬ t.Center n) (m : ℕ) (hm : (m:ℤ) ≤ g.b) :
    Packing A (g.r+3) n m := by
  let f := fun j : ℕ => g.seed ((j:ℤ)+1)
  have hinj : Function.Injective f := by
    intro a b h
    unfold f Grid.seed at h
    have hc := mul_right_cancel₀ g.Wpos.ne' (add_left_cancel h)
    omega
  let S := (range m).image f
  have hc : S.card = m := (card_image_of_injective _ hinj).trans (card_range m)
  rw [←hc]
  apply t.pack_special hA hn
  intro s hs
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
  have hj' := mem_range.mp hj
  have hi : g.Isolated (f j) := ⟨(j:ℤ)+1,by omega,by omega,rfl⟩
  exact ⟨.inr ⟨hi,he⟩,hA (t.zone_nat (t.seed_zone (.inr hi))).2⟩

#print axioms pack_center
#print axioms pack_seeds
end Table
end DisjointBasis.Explicit

/-! ## Disjoint.Local -/

/-!
Assign incoming sets to indices. The union of the integer zones meets the
abstract finite-stage interface. This argument works for any ambient set
which respects the protected interval.
-/

namespace DisjointBasis.Explicit
open Finset

structure AtScale (g : Grid) (a w : ℕ) : Prop where
  b : g.b = (jump a : ℤ)
  c : g.c = (jump (jump a) : ℤ)
  f : g.f = (floorAt (g.r+3) (jump a) : ℤ)
  old : g.old = (floorAt (g.r+3) a : ℤ)
  safe : g.safe = (safeAt (g.r+3) a : ℤ)
  radius : g.w = (w:ℤ)
  protectedRange : g.Y+g.W ≤ ((jump a)^55 : ℤ)

noncomputable def rank (F : Family) (S : Finset ℕ) : ℤ :=
  if h : S ∈ F then ((F.equivFin ⟨S,h⟩).val : ℤ)+1 else 0

theorem rank_inj {F : Family} {S T : Finset ℕ} (hS : S ∈ F) (hT : T ∈ F)
    (he : rank F S = rank F T) : S = T := by
  rw [rank,dif_pos hS,rank,dif_pos hT] at he
  have h : F.equivFin ⟨S,hS⟩ = F.equivFin ⟨T,hT⟩ := Fin.ext (by omega)
  exact congrArg Subtype.val (F.equivFin.injective h)

namespace AtScale

variable {g : Grid} {a w T : ℕ} {F : Family} (sc : AtScale g a w)

noncomputable def book (sc : AtScale g a w) (v : Valid (g.r+3) a T F) : Table g where
  active i := ∃ S ∈ F, rank F S = i
  cell i s := ∃ S ∈ F, rank F S = i ∧ ∃ x ∈ S, (x:ℤ) = s
  idx := by
    rintro i ⟨S,hS,rfl⟩
    have h := (F.equivFin ⟨S,hS⟩).isLt
    have hh : (F.card:ℤ) ≤ g.b*g.b := by
      rw [sc.b,←pow_two]
      exact_mod_cast v.1
    rw [rank,dif_pos hS]
    omega
  val := by
    rintro i _ s ⟨S,hS,_,x,hx,rfl⟩
    have := (v.2 S hS).2 x hx
    rw [sc.old,sc.b]
    omega

theorem analyze_nat (sc : AtScale g a w) {t : Table g} {A : Set ℕ}
    (hc : Compatible (jump a) F t.terms A) {i : ℤ} {n : ℕ} (hi : t.active i)
    (hn : Near n (g.target i) g.narrow)
    (l : List ℕ) (hl : l.length ≤ g.r+3) (hs : l.sum = n) (hm : ∀ x ∈ l, x ∈ A) :
    (∀ x ∈ l, safeAt (g.r+3) a ≤ x) ∧ ((n:ℤ) = g.target i → ∃ x ∈ l, t.cell i x) := by
  have hn' := t.exceptional_bound (show t.Exceptional n from ⟨i,hi,hn⟩)
  have lim : (n:ℤ) ≤ ((jump a)^55:ℤ) := hn'.2.trans sc.protectedRange
  have hr : ∀ x ∈ l.map (Nat.cast : ℕ → ℤ), t.Allowed x ∧ 0 ≤ x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hy' : y ≤ n := (List.le_sum_of_mem hy).trans_eq hs
    refine ⟨?_,Int.natCast_nonneg _⟩
    by_cases he : jump a ≤ y
    · have hu : (y:ℤ) ≤ ((jump a)^55:ℤ) :=
        (show (y:ℤ) ≤ n by exact_mod_cast hy').trans lim
      exact (hc.protect y (hm y hy) he (by exact_mod_cast hu)).2.2
    · exact t.past (Int.natCast_nonneg y) (by rw [sc.b]; omega)
  obtain ⟨clean,hit⟩ := t.analyze_short hi hn (by simpa using hl :
    (l.map (Nat.cast : ℕ → ℤ)).length ≤ g.r+3) (by rw [←Nat.cast_list_sum,hs]) hr
  constructor
  · intro x hx
    have hx' := clean x (List.mem_map.mpr ⟨x,hx,rfl⟩)
    rw [sc.safe] at hx'
    exact_mod_cast hx'
  · intro he
    obtain ⟨x,hx,hc'⟩ := hit he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨y,hy,hc'⟩

theorem protects (sc : AtScale g a w) (v : Valid (g.r+3) a T F) {A : Set ℕ}
    (hc : Compatible (jump a) F (sc.book v).terms A) :
    ∀ S ∈ F, Protected A (g.r+3) (jump a) S := by
  intro S hS
  let t := sc.book v
  let i := rank F S
  have hi : t.active i := ⟨S,hS,rfl⟩
  have he := g.target_bounds (t.idx i hi).1 (t.idx i hi).2
  have hb : (jump a : ℤ) ≤ g.target i := by
    rw [← sc.b]
    have := g.small
    have := g.y_lower
    have := g.bpos
    omega
  let n := (g.target i).toNat
  have hn : (n:ℤ) = g.target i := Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans hb)
  have hnear : Near n (g.target i) g.narrow := hn.symm ▸ Near.self (g.wpos.le.trans g.w_le_narrow)
  refine ⟨n,by omega,?_⟩
  intro l hl hs hm
  obtain ⟨x,hx,hcell⟩ := (sc.analyze_nat hc hi hnear l hl hs hm).2 hn
  obtain ⟨S',hS',hi',y,hy,he'⟩ := hcell
  have eq := rank_inj hS' hS hi'
  have hy' : y = x := by omega
  exact ⟨x,hx,by rwa [←eq,←hy']⟩

theorem enough (sc : AtScale g a w) (v : Valid (g.r+3) a T F) (hT : T ≤ jump a)
    {A : Set ℕ} (hc : Compatible (jump a) F (sc.book v).terms A) {n : ℕ}
    (hn : (sc.book v).Exceptional n) : Enough A (g.r+3) n T := by
  let t := sc.book v
  have hnear := t.exceptional_bound hn
  have hb : g.Broad n := by
    have := g.Wpos
    unfold Grid.Broad Near
    unfold Near at hnear
    omega
  by_cases he : t.Center n
  · obtain ⟨i,hi,hn'⟩ := he
    obtain ⟨S,hS,hidx⟩ := hi
    have hs : ∀ x ∈ S, t.cell i x ∧ x ∈ A := fun x hx =>
      ⟨⟨S,hS,hidx,x,hx,rfl⟩,hc.includes S hS x hx⟩
    have hi' : t.active i := ⟨S,hS,hidx⟩
    exact ⟨S.card,(v.2 S hS).1,t.pack_center hc.subset hb hi' hn' S hs⟩
  · exact ⟨T,Nat.le_mul_of_pos_left _ (pow_pos (by decide) _),
      t.pack_seeds hc.subset hb he T (by rw [sc.b]; exact_mod_cast hT)⟩

theorem layer (sc : AtScale g a w) (v : Valid (g.r+3) a T F) (hT : T ≤ jump a) :
    Layer (g.r+3) a T w F (sc.book v).terms := by
  refine ⟨?_,fun A hc => sc.protects v hc,?_⟩
  · intro x hx
    have h1 := hx.1
    have h2 := hx.2.1
    rw [sc.f] at h1
    rw [sc.c] at h2
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  · intro n hl hu
    let t := sc.book v
    by_cases he : t.Exceptional n
    · right
      intro A hc
      refine ⟨sc.enough v hT hc he,?_⟩
      obtain ⟨i,hi,hn⟩ := he
      exact fun l h1 h2 h3 => (sc.analyze_nat hc hi hn l h1 h2 h3).1
    · left
      have hn1 : g.b ≤ (n:ℤ) := by rw [sc.b]; exact_mod_cast hl
      have hn2 : (n:ℤ) < g.c := by rw [sc.c]; exact_mod_cast hu
      exact t.toFullBox sc.radius.symm sc.f.symm sc.c.symm (t.ordinary hn1 hn2 he)

#print axioms layer
end AtScale
end DisjointBasis.Explicit

/-! ## Disjoint.Global -/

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

/-! ## Disjoint.Rate -/

/-!
Choose the row parameter on scale a. The constant is deliberately generous.
All estimates here are eventually uniform in the stage variable.
-/

namespace DisjointBasis
open Real Filter
noncomputable section

def cost (k : ℕ) : ℝ := 1 + (k:ℝ) * (5 + k)
def rowSize (k a : ℕ) : ℕ := ⌊log a / (cost k * log (log a))⌋₊
def volume (h a : ℕ) : ℕ := (rowSize (h-1) a)^(h-1)
def rate (h n : ℕ) : ℝ := (log n / log (log n))^(h-1)

theorem cost_ge (k : ℕ) : 1 ≤ cost k := by
  unfold cost
  exact le_add_of_nonneg_right (by positivity)

theorem cost_pos (k : ℕ) : 0 < cost k := lt_of_lt_of_le zero_lt_one (cost_ge k)

theorem log_power_bound (k : ℕ) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ u : ℝ in atTop, C * log u ^ k ≤ u := by
  filter_upwards [(isLittleO_pow_log_id_atTop (n := k)).bound (by positivity : 0 < 1/C),
    eventually_ge_atTop (1 : ℝ)] with u hu h1
  rw [Real.norm_of_nonneg (pow_nonneg (log_nonneg h1) _),
    Real.norm_of_nonneg (show 0 ≤ id u from zero_le_one.trans h1)] at hu
  change log u ^ k ≤ 1/C * u at hu
  rw [one_div, inv_mul_eq_div] at hu
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp hu

theorem cast_log_jump (a : ℕ) : log (jump a) = 60 * log a := by
  rw [jump,Nat.cast_pow,log_pow]
  norm_num

theorem jump_top : Tendsto jump atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (eventually_ge_atTop b).mono (fun a ha => ha.trans (le_jump a))

theorem nat_log_top : Tendsto (fun a : ℕ => log a) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem nat_loglog_top : Tendsto (fun a : ℕ => log (log a)) atTop atTop :=
  tendsto_log_atTop.comp nat_log_top

/-- Useful two-sided inequalities with the floor already absorbed. -/
theorem row_size_bounds (k : ℕ) :
    ∀ᶠ a : ℕ in atTop, 0 < rowSize k a ∧
      (rowSize k a : ℝ) ≤ log a ∧
      (rowSize k a : ℝ) * (cost k * log (log a)) ≤ log a ∧
      log a ≤ 2 * (rowSize k a : ℝ) * (cost k * log (log a)) := by
  filter_upwards [nat_loglog_top.eventually_ge_atTop 1,
    nat_log_top.eventually (log_power_bound 1 (cost_pos k))] with a hlg hbound
  rw [pow_one] at hbound
  have hc := cost_ge k
  have hd : 1 ≤ cost k * log (log a) := one_le_mul_of_one_le_of_one_le hc hlg
  have hp : 0 < cost k * log (log a) := zero_lt_one.trans_le hd
  have he : 1 ≤ log a / (cost k * log (log a)) := (one_le_div hp).mpr hbound
  have ht : 1 ≤ rowSize k a := (Nat.one_le_floor_iff _).mpr he
  have hcast : 1 ≤ (rowSize k a : ℝ) := by exact_mod_cast ht
  have hh : (rowSize k a : ℝ) * (cost k * log (log a)) ≤ log a :=
    (le_div_iff₀ hp).mp (Nat.floor_le (zero_le_one.trans he))
  refine ⟨ht,le_trans (le_mul_of_one_le_right (by positivity) hd) hh,hh,?_⟩
  apply (div_le_iff₀ hp).mp
  exact (Nat.lt_floor_add_one _).le.trans (by change (rowSize k a : ℝ) + 1 ≤ _; linarith)

theorem row_size_jump (k : ℕ) :
    ∀ᶠ a : ℕ in atTop, rowSize k a ≤ rowSize k (jump a) := by
  filter_upwards [nat_log_top.eventually_ge_atTop 1,
    nat_loglog_top.eventually_ge_atTop 1] with a h1 h2
  have hc := cost_pos k
  have hp : 0 < log a := zero_lt_one.trans_le h1
  have h60 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 60)
  have hp60 : 0 ≤ log 60 := log_nonneg (by norm_num)
  apply Nat.floor_mono
  rw [cast_log_jump, log_mul (by norm_num : (60:ℝ) ≠ 0) hp.ne']
  have h2' : 0 < log (log a) := zero_lt_one.trans_le h2
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ log a * (cost k * (60 * log (log a))) := by
      gcongr
      linarith
    _ = _ := by ring

theorem list_budget (k : ℕ) :
    ∀ᶠ a : ℕ in atTop, (4*(rowSize k a)^k + 1)^(rowSize k a * k) ≤ a := by
  filter_upwards [row_size_bounds k, nat_loglog_top.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with a ht hlg ha
  obtain ⟨ht,htl,hb,_⟩ := ht
  have h1 : (1:ℝ) ≤ rowSize k a := by exact_mod_cast ht
  have hp : (0:ℝ) < rowSize k a := zero_lt_one.trans_le h1
  have hl : log (4*(rowSize k a : ℝ)^k+1) ≤ (5+(k:ℝ))*log (log a) := by
    calc
      _ ≤ log (5*(rowSize k a : ℝ)^k) := by
        apply log_le_log (by positivity)
        linarith [one_le_pow₀ h1 (n := k)]
      _ = log 5 + (k:ℝ) * log (rowSize k a) := by
        rw [log_mul (by norm_num) (by positivity),log_pow]
      _ ≤ 5 * log (log a) + (k:ℝ)*log (log a) := by
        apply add_le_add
        · linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]
        · exact mul_le_mul_of_nonneg_left (log_le_log hp htl) (by positivity)
      _ = _ := by ring
  have hreal : (4*(rowSize k a : ℝ)^k+1)^(rowSize k a*k) ≤ (a:ℝ) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,Nat.cast_mul]
    calc
      _ ≤ (rowSize k a : ℝ) * k * ((5+(k:ℝ)) * log (log a)) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (rowSize k a : ℝ) * (((k:ℝ)*(5+k)) * log (log a)) := by ring
      _ ≤ (rowSize k a : ℝ) * (cost k * log (log a)) := by
        have hlg' : 0 ≤ log (log a) := zero_le_one.trans hlg
        gcongr
        unfold cost
        linarith
      _ ≤ _ := hb
  exact_mod_cast hreal

theorem volume_mono (h : ℕ) :
    ∀ᶠ a : ℕ in atTop, volume h a ≤ volume h (jump a) :=
  (row_size_jump (h-1)).mono fun _ hle => Nat.pow_le_pow_left hle _

theorem volume_pos (h : ℕ) : ∀ᶠ a : ℕ in atTop, 0 < volume h a :=
  (row_size_bounds (h-1)).mono fun _ hlo => pow_pos hlo.1 _

theorem volume_small (h C : ℕ) :
    ∀ᶠ a : ℕ in atTop, C * volume h (jump a) ≤ a := by
  let k := h-1
  filter_upwards [jump_top.eventually (row_size_bounds k),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (log_power_bound k (by positivity : 0 < ((C:ℝ)+1)*60^k))] with a ht hb
  have hle := ht.2.1
  rw [cast_log_jump] at hle
  have hh : (C:ℝ) * (rowSize k (jump a) : ℝ)^k ≤ (a:ℝ) := by
    calc
      _ ≤ ((C:ℝ)+1) * (60*log a)^k := by gcongr; linarith
      _ = ((C:ℝ)+1)*60^k * (log a)^k := by rw [mul_pow,mul_assoc]
      _ ≤ (a:ℝ) := hb
  unfold volume
  exact_mod_cast hh

theorem width_small (h C : ℕ) :
    ∀ᶠ a : ℕ in atTop, C * width h (volume h (jump a)) ≤ a := by
  filter_upwards [jump_top.eventually (volume_pos h),
    volume_small h (C * 4 * (h*2+1) * h)] with a hp ha
  refine le_trans ?_ ha
  unfold width
  calc
    _ ≤ C * (4 * (h * (volume h (jump a)*2) + volume h (jump a)) * h) := by
      gcongr <;> omega
    _ = _ := by ring

#print axioms row_size_bounds
#print axioms list_budget
#print axioms width_small
end
end DisjointBasis

/-! ## Disjoint.Conclusion -/

/-!
The main logical reduction. Only a deterministic finite-layer existence
statement remains as input. There is no compactness hypothesis, and there is
no consistency hypothesis connecting choices at distinct scales.
-/

namespace DisjointBasis
open Filter Real
noncomputable section

def LocalSupply (h : ℕ) : Prop :=
  ∀ᶠ a : ℕ in atTop, ∀ F : Family, Valid h a (volume h a) F →
    ∃ B, Layer h a (volume h a) (width h (volume h (jump a))) F B

theorem LocalSupply.extendible {h : ℕ} (localH : LocalSupply h) (hh : 2 ≤ h) :
    Extendible h (volume h) := by
  apply eventually_atTop.mp
  filter_upwards [localH, jump_top.eventually (row_size_bounds (h-1)),
    volume_mono h, jump_top.eventually (list_budget (h-1))] with a hs ht hv hb
  intro F hF
  obtain ⟨B,hl⟩ := hs F hF
  exact ⟨B,hl.toStage hh le_rfl ht.1 rfl hv (hb.trans (le_jump _))⟩

def factor (h : ℕ) : ℝ := (7200 * cost (h-1))^(h-1) * 2^(h-1)

theorem factor_pos (h : ℕ) : 0 < factor h := by
  have := cost_pos (h-1)
  unfold factor
  positivity

theorem compare_scales (h : ℕ) :
    ∀ᶠ a : ℕ in atTop, ∀ n : ℕ, jump a ≤ n → n < jump (jump a) →
      ∀ m : ℕ, volume h a ≤ 2^(h-1)*m → rate h n ≤ factor h * m := by
  filter_upwards [row_size_bounds (h-1),nat_loglog_top.eventually_ge_atTop 1,
    nat_log_top.eventually_ge_atTop 1, eventually_gt_atTop 0] with a ht hll hl ha
  intro n hn hn' m hm
  let k := h-1
  have hlpos : 0 < log a := zero_lt_one.trans_le hl
  have ha' : 0 < (a:ℝ) := by positivity
  have han := (le_jump a).trans hn
  have hln := log_le_log ha' (by exact_mod_cast han : (a:ℝ) ≤ n)
  have hdn := log_le_log hlpos hln
  have hdpos : 0 < log (log n) := (zero_lt_one.trans_le hll).trans_le hdn
  have haN : 0 < (n:ℝ) := ha'.trans_le (by exact_mod_cast han)
  have hupper := log_le_log haN (by exact_mod_cast hn'.le : (n:ℝ) ≤ jump (jump a))
  rw [cast_log_jump,cast_log_jump] at hupper
  have hcomp : log n / log (log n) ≤ 7200 * cost k * rowSize k a := by
    apply (div_le_iff₀ hdpos).mpr
    have hc := cost_pos k
    calc
      _ ≤ 3600 * log a := by linarith
      _ ≤ 3600 * (2 * (rowSize k a : ℝ) * (cost k * log (log a))) :=
        mul_le_mul_of_nonneg_left ht.2.2.2 (by norm_num)
      _ = 7200 * cost k * rowSize k a * log (log a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdn (by positivity)
  have hm' : (rowSize k a : ℝ)^k ≤ 2^k * (m:ℝ) := by
    change (rowSize k a)^k ≤ 2^k*m at hm
    exact_mod_cast hm
  calc
    rate h n ≤ (7200 * cost k * (rowSize k a:ℝ))^k :=
      pow_le_pow_left₀ (div_nonneg (log_natCast_nonneg _) hdpos.le) hcomp _
    _ = (7200 * cost k)^k * (rowSize k a : ℝ)^k := mul_pow _ _ _
    _ ≤ (7200 * cost k)^k * (2^k * m) :=
      mul_le_mul_of_nonneg_left hm' (by have := cost_pos k; positivity)
    _ = factor h * m := (mul_assoc _ _ _).symm

theorem rate_dominates_log {h : ℕ} (hh : 3 ≤ h) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * log n ≤ rate h n := by
  filter_upwards [nat_loglog_top.eventually_ge_atTop 1,
    nat_log_top.eventually_ge_atTop 1,
    nat_log_top.eventually (log_power_bound 2 hc)] with n hll hl hb
  have hpp : 0 < log (log n) := zero_lt_one.trans_le hll
  have hlp : 0 < log n := zero_lt_one.trans_le hl
  have he : 1 ≤ log n / log (log n) := (one_le_div hpp).mpr (by
    linarith [log_le_sub_one_of_pos hlp])
  calc
    _ ≤ (log n / log (log n))^2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      calc
        _ = C * log (log n)^2 * log n := by ring
        _ ≤ log n * log n := mul_le_mul_of_nonneg_right hb hlp.le
        _ = _ := (pow_two _).symm
    _ ≤ rate h n := pow_le_pow_right₀ he (by omega : 2 ≤ h-1)

def Quantitative (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N, ∀ n ≥ N, ∃ m : ℕ, c * rate h n ≤ m ∧ Packing A h n m

def EveryConstant (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → ∃ m : ℕ, C * log n ≤ m ∧ Packing A h n m

theorem Quantitative.every {A : Set ℕ} {h : ℕ} (q : Quantitative A h) (hh : 3 ≤ h) :
    EveryConstant A h := by
  obtain ⟨c,hc,N,hN⟩ := q
  intro C hC
  apply eventually_atTop.mp
  filter_upwards [rate_dominates_log hh (show 0 < C/c by positivity),
    eventually_ge_atTop N] with n he hn
  obtain ⟨m,hm,hp⟩ := hN n hn
  refine ⟨m,le_trans ?_ hm,hp⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hc] at he
  exact he.trans_eq (mul_comm _ _)

theorem EveryConstant.basis {A : Set ℕ} {h : ℕ} (q : EveryConstant A h)
    {lo : ℕ} (hl : lo ≤ h) : Basis A lo h := by
  obtain ⟨N,hN⟩ := q 1 zero_lt_one
  apply eventually_atTop.mp
  filter_upwards [nat_log_top.eventually_ge_atTop 1,eventually_ge_atTop N] with n hu hn
  obtain ⟨m,hm,hp⟩ := hN n hn
  have hm' : 0 < (m:ℝ) := by linarith
  obtain ⟨l,he,hs,hmem⟩ := hp.witness (by exact_mod_cast hm')
  exact ⟨l,by omega,he.le,hs,hmem⟩

theorem Run.quantitative {h : ℕ} (s : Run h (volume h)) (hh : 0 < h) :
    Quantitative s.union h := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (compare_scales h)
  refine ⟨(factor h)⁻¹,inv_pos.mpr (factor_pos h),max (jump (s.a 0)) (jump (jump L)),?_⟩
  intro n hn
  obtain ⟨a,hl,hu,m,hm,hp⟩ := s.supply hh ((le_max_left _ _).trans hn)
  have ha : L ≤ a := le_of_not_gt (by
    intro hh'
    exact (not_lt_of_ge ((jump_mono (jump_mono hh'.le)).trans
      ((le_max_right _ _).trans hn))) hu)
  exact ⟨m,(inv_mul_le_iff₀ (factor_pos h)).mpr (hL a ha n hl hu m hm),hp⟩

structure Counterexample (A : Set ℕ) (h : ℕ) : Prop where
  positive : ∀ x ∈ A, 0 < x
  count : Quantitative A h
  all_constants : EveryConstant A h
  exact_basis : Basis A h h
  short_basis : Basis A 1 h
  exact_deletion : Stable A h h
  short_deletion : Stable A 1 h
  no_minimal_exact : ∀ D ⊆ A, ¬ Minimal D h h
  no_minimal_short : ∀ D ⊆ A, ¬ Minimal D 1 h

theorem assemble {h : ℕ} (hh : 3 ≤ h) (localH : LocalSupply h) :
    ∃ A : Set ℕ, Counterexample A h := by
  obtain ⟨s⟩ := make_run (localH.extendible (by omega))
  have hp : 0 < h := by omega
  have hq := s.quantitative hp
  have he := hq.every hh
  have hd := s.stable hp le_rfl
  have hs := s.stable hp (by omega : 1 ≤ h)
  exact ⟨s.union,fun _ => s.positive hp,hq,he,he.basis le_rfl,he.basis (by omega),
    hd,hs,hd.no_minimal hp,hs.no_minimal (by decide)⟩

#print axioms compare_scales
#print axioms rate_dominates_log
#print axioms assemble
end
end DisjointBasis

/-! ## Disjoint.Parameters -/

/-!
Instantiation of the finite arithmetic grid. The sizes below are fixed
integer powers of the stage endpoint. No search or numerical oracle is used.
-/
namespace DisjointBasis.Explicit
open Filter

private theorem stretch {b d : ℤ} {k l : ℕ} (hb : 1 ≤ b) (hd : d ≤ b) (h : k < l) :
    d*b^k ≤ b^l := by
  calc
    _ ≤ b*b^k := mul_le_mul_of_nonneg_right hd (pow_nonneg (by omega) _)
    _ = b^(k+1) := (pow_succ' _ _).symm
    _ ≤ b^l := pow_le_pow_right₀ hb h

private theorem wide {b : ℤ} {r : ℕ} (hb : 100000*((r:ℤ)+5) ≤ b) :
    (r:ℤ)*(3328*b^50)+1664*b^50+b^7 ≤ b^55 := by
  have hp : 1 ≤ b := by omega
  have hh := stretch (k := 50) (l := 55) hp
    (by omega : 10000*((r:ℤ)+3) ≤ b) (by decide)
  have hh' := pow_le_pow_right₀ hp (by decide : 7 ≤ 50)
  have hx : 0 ≤ b^50 := pow_nonneg (by omega) _
  linarith only [hh,hh',hx,mul_nonneg (Int.natCast_nonneg r) hx]

private theorem floor_inequalities {r a w : ℕ} (ha : 100000*(r+5) ≤ a)
    (hw : 3000*(r+3)*(r+5)*w ≤ a) :
    0 < safeAt (r+3) a ∧
    safeAt (r+3) a + 10*(r+5)*w ≤ floorAt (r+3) a ∧
    floorAt (r+3) a ≤ floorAt (r+3) (jump a) ∧
    100*(r+3)*floorAt (r+3) (jump a) ≤ jump a := by
  have hs : 10*(r+5)*w ≤ safeAt (r+3) a := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 300*(r+3))).mpr
    convert hw using 1
    ring
  have hpos : 1 ≤ safeAt (r+3) a := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 300*(r+3))).mpr
    omega
  have hd : 3*safeAt (r+3) a ≤ floorAt (r+3) a := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 100*(r+3))).mpr
    have hm := Nat.mul_div_le a (300*(r+3))
    unfold safeAt
    convert hm using 1
    ring
  exact ⟨hpos,by omega,Nat.div_le_div_right (le_jump _),Nat.mul_div_le _ _⟩

theorem grid_exists {r a w : ℕ} (ha : 100000*(r+5) ≤ a) (hw : 0 < w)
    (hsmall : 3000*(r+3)*(r+5)*w ≤ a) :
    ∃ g : Grid, g.r = r ∧ AtScale g a w := by
  let b : ℤ := (jump a:ℤ)
  have hb : 100000*((r:ℤ)+5) ≤ b := by dsimp only [b]; exact_mod_cast ha.trans (le_jump a)
  have hp : 1 ≤ b := by omega
  have hp' : 0 ≤ b := by omega
  obtain ⟨hs,hm,hl,hg⟩ := floor_inequalities ha hsmall
  let g : Grid := {
    r := r
    w := w
    b := b
    c := b^60
    f := floorAt (r+3) (jump a)
    old := floorAt (r+3) a
    safe := safeAt (r+3) a
    P := b^4
    W := b^7
    Z := b^10
    M := b^16
    cap := b^12
    O := b^14
    L := b^18
    H := b^22
    J := b^25
    U := b^50
    wpos := by exact_mod_cast hw
    safePos := by exact_mod_cast hs
    margin := by exact_mod_cast hm
    late := by exact_mod_cast hl
    low := by dsimp only [b]; exact_mod_cast hg
    pLarge := by
      simpa using stretch (k := 1) (l := 4) hp (by omega : 10000 ≤ b) (by decide)
    wLarge := by
      convert stretch (k := 6) (l := 7) hp (by omega : 10 ≤ b) (by decide) using 1
      ring
    zLarge := by
      calc
        _ ≤ 30000*b*b^7 := mul_le_mul_of_nonneg_right (by omega) (pow_nonneg hp' _)
        _ = 30000*b^8 := by ring
        _ ≤ b^10 := stretch hp (by omega) (by decide)
    mLarge := stretch hp (by omega) (by decide)
    capLarge := by
      have hpow : 1 ≤ b^10 := one_le_pow₀ hp
      calc
        _ ≤ ((r:ℤ)+3)*(3*b^10) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        _ = (3*((r:ℤ)+3))*b^10 := by ring
        _ ≤ b^12 := stretch hp (by omega) (by decide)
    ordinaryLarge := stretch hp (by omega) (by decide)
    leftLarge := stretch hp (by omega) (by decide)
    rightLarge := stretch hp (by omega) (by decide)
    limitLarge := stretch hp (by omega) (by decide)
    unitLarge := by
      rw [mul_assoc,←pow_add]
      exact stretch hp (by omega) (by decide)
    endLarge := stretch hp (by omega) (by decide)
  }
  refine ⟨g,rfl,⟨rfl,?_,rfl,rfl,rfl,rfl,?_⟩⟩
  · change (jump a:ℤ)^60 = ((jump a ^ 60 : ℕ):ℤ)
    rw [Nat.cast_pow]
  · exact wide hb

theorem supply (h : ℕ) (hh : 3 ≤ h) : LocalSupply h := by
  let r := h-3
  have he : h = r+3 := by omega
  rw [he]
  unfold LocalSupply
  filter_upwards [eventually_ge_atTop (100000*(r+5)),
    width_small (r+3) (3000*(r+3)*(r+5)), volume_small (r+3) 1,
    volume_mono (r+3)] with a ha hs hv hm
  intro F v
  rw [one_mul] at hv
  have hT := hm.trans (hv.trans (le_jump a))
  have hw : 0 < width (r+3) (volume (r+3) (jump a)) := by unfold width; positivity
  obtain ⟨g,hg,sc⟩ := grid_exists ha hw hs
  have vv : Valid (g.r+3) a (volume (r+3) a) F := hg.symm ▸ v
  have hl := sc.layer vv hT
  rw [hg] at hl
  exact ⟨_,hl⟩

#print axioms grid_exists
#print axioms supply
end DisjointBasis.Explicit

/-! ## Disjoint.Source -/

/-!
Statement in the unordered convention of Erdős and Nathanson (1988), pp. 1,
5–6 and 8. Multisets allow repetitions. Disjointness is imposed on supports.
The maximum is taken over actual finite families, is bounded and is attained.
-/
namespace DisjointBasis.Source
open Finset
noncomputable section

def Represents (A : Set ℕ) (h n : ℕ) (u : Multiset ℕ) : Prop :=
  u.card = h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ A

def Family (A : Set ℕ) (h n : ℕ) (F : Finset (Multiset ℕ)) : Prop :=
  (∀ u ∈ F, Represents A h n u) ∧
  (F : Set (Multiset ℕ)).PairwiseDisjoint Multiset.toFinset

def sizes (A : Set ℕ) (h n : ℕ) : Set ℕ :=
  {m | ∃ F : Finset (Multiset ℕ), Family A h n F ∧ F.card = m}

/-- Maximum number of disjoint representations, including those with repeated entries. -/
def f (A : Set ℕ) (h n : ℕ) : ℕ := sSup (sizes A h n)

def AsymptoticBasis (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, ∃ u : Multiset ℕ, Represents A h n u

def AtMostBasis (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, ∃ j, 1 ≤ j ∧ j ≤ h ∧ ∃ u : Multiset ℕ, Represents A j n u

def MinimalFor (P : Set ℕ → Prop) (D : Set ℕ) : Prop :=
  P D ∧ ∀ E : Set ℕ, E ⊂ D → ¬ P E

variable {A : Set ℕ} {h n m : ℕ} {F : Finset (Multiset ℕ)}

theorem from_list {l : List ℕ} (hl : DisjointBasis.Represents A h n l) :
    Represents A h n l :=
  ⟨(Multiset.coe_card _).trans hl.1,(Multiset.sum_coe _).trans hl.2.1,
    fun x hx => hl.2.2 x (Multiset.mem_coe.mp hx)⟩

theorem to_list {u : Multiset ℕ} (hu : Represents A h n u) :
    DisjointBasis.Represents A h n u.toList := by
  refine ⟨u.length_toList.trans hu.1,?_,fun x hx => hu.2.2 x (Multiset.mem_toList.mp hx)⟩
  rw [←Multiset.sum_coe,Multiset.coe_toList,hu.2.1]

theorem exact_iff : AsymptoticBasis A h ↔ Basis A h h := by
  constructor
  · rintro ⟨N,hh⟩
    refine ⟨N,?_⟩
    intro x hx
    obtain ⟨u,hu⟩ := hh _ hx
    obtain ⟨he,hs,hm⟩ := to_list hu
    exact ⟨u.toList,he.ge,he.le,hs,hm⟩
  · rintro ⟨N,hh⟩
    refine ⟨N,?_⟩
    intro x hx
    obtain ⟨l,hl,hu,hs,hm⟩ := hh _ hx
    exact ⟨l,from_list ⟨hu.antisymm hl,hs,hm⟩⟩

theorem atMost_iff : AtMostBasis A h ↔ Basis A 1 h := by
  constructor
  · rintro ⟨N,hh⟩
    refine ⟨N,?_⟩
    intro x hx
    obtain ⟨j,h1,h2,u,hu⟩ := hh _ hx
    obtain ⟨he,hs,hm⟩ := to_list hu
    exact ⟨u.toList,by omega,by omega,hs,hm⟩
  · rintro ⟨N,hh⟩
    refine ⟨N,?_⟩
    intro x hx
    obtain ⟨l,hl,hu,hs,hm⟩ := hh _ hx
    exact ⟨l.length,hl,hu,l,from_list ⟨rfl,hs,hm⟩⟩

theorem Family.bound (hf : Family A h n F) (S : Finset ℕ)
    (hit : ∀ u ∈ F, ∃ x ∈ u, x ∈ S) : F.card ≤ S.card := by
  classical
  have pick : ∀ u, ∃ x, u ∈ F → x ∈ u ∧ x ∈ S := by
    intro u
    by_cases hu : u ∈ F
    · obtain ⟨x,hx,hx'⟩ := hit u hu
      exact ⟨x,fun _ => ⟨hx,hx'⟩⟩
    · exact ⟨0,fun h => (hu h).elim⟩
  choose p hp using pick
  apply card_le_card_of_injOn p (fun u hu => (hp u hu).2)
  intro u hu v hv he
  by_contra hne
  have hdis : Disjoint u.toFinset v.toFinset := hf.2 hu hv hne
  exact disjoint_left.mp hdis (Multiset.mem_toFinset.mpr (hp u hu).1)
    (Multiset.mem_toFinset.mpr (he.symm ▸ (hp v hv).1))

theorem bounded_sizes (hh : 0 < h) (A : Set ℕ) (n : ℕ) : BddAbove (sizes A h n) := by
  refine ⟨n+1,?_⟩
  rintro m ⟨F,hf,rfl⟩
  rw [←card_range (n+1)]
  apply hf.bound
  intro u hu
  obtain ⟨he,hs,_⟩ := hf.1 u hu
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero
    (Multiset.card_pos.mp (show 0 < u.card by omega))
  have := Multiset.le_sum_of_mem hx
  exact ⟨x,hx,mem_range.mpr (by omega)⟩

theorem attained (hh : 0 < h) (A : Set ℕ) (n : ℕ) :
    ∃ F : Finset (Multiset ℕ), Family A h n F ∧ F.card = f A h n := by
  have h0 : 0 ∈ sizes A h n :=
    ⟨∅,⟨by simp,by intro u hu; exact (notMem_empty _ hu).elim⟩,rfl⟩
  exact Nat.sSup_mem ⟨0,h0⟩ (bounded_sizes hh A n)

theorem le_max (hh : 0 < h) (hf : Family A h n F) : F.card ≤ f A h n :=
  le_csSup (bounded_sizes hh A n) ⟨F,hf,rfl⟩

theorem unordered (hh : 0 < h) (p : Packing A h n m) :
    ∃ F : Finset (Multiset ℕ), m ≤ F.card ∧ Family A h n F ∧ ∀ u ∈ F, u.Nodup := by
  obtain ⟨L,hL,hv,hd⟩ := p
  let toM := fun l : List ℕ => (l : Multiset ℕ)
  have inj : Set.InjOn toM (L : Set (List ℕ)) := by
    intro l hl q hq he
    have hpos := (hv l hl).1.1
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < l.length by omega)
    have hx' : x ∈ toM q := he ▸ (Multiset.mem_coe.mpr hx : x ∈ toM l)
    exact hd l hl q hq x hx (Multiset.mem_coe.mp hx')
  refine ⟨L.image toM,by rw [card_image_iff.mpr inj]; exact hL,⟨?_,?_⟩,?_⟩
  · intro u hu
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
    exact from_list (hv l hl).1
  · intro u hu v hv' hne
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv'
    apply disjoint_left.mpr
    intro x hx hx'
    exact hne (congrArg toM (hd l hl q hq x (Multiset.mem_coe.mp (Multiset.mem_toFinset.mp hx))
      (Multiset.mem_coe.mp (Multiset.mem_toFinset.mp hx'))))
  · intro u hu
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
    exact Multiset.coe_nodup.mpr (hv l hl).2

theorem packing_le_f (hh : 0 < h) (p : Packing A h n m) : m ≤ f A h n := by
  obtain ⟨_,hm,hf,_⟩ := unordered hh p
  exact hm.trans (le_max hh hf)

theorem transfer {P : Set ℕ → Prop} {lo : ℕ} (hl : 0 < lo) (s : Stable A lo h)
    (e : ∀ D, P D ↔ Basis D lo h) :
    (∀ D ⊆ A, P D → ∀ E : Set ℕ, E.Finite → P (D \ E)) ∧
      (∀ D ⊆ A, ¬MinimalFor P D) := by
  constructor
  · exact fun D hd hb E he => (e _).mpr (s D hd ((e D).mp hb) E he)
  · rintro D hd ⟨hb,hmin⟩
    exact s.no_minimal hl D hd ⟨(e D).mp hb,fun E hE he => hmin E hE ((e E).mpr he)⟩

/-- One positive set for each order. Quantifiers for all large integers,
    all constants, all subbases and all finite deletions are external to the
    construction. The symbol f is the attained maximum defined above. -/
theorem erdos_nathanson (h : ℕ) (hh : 3 ≤ h) :
    ∃ A : Set ℕ, (∀ x ∈ A, 0 < x) ∧ AsymptoticBasis A h ∧ AtMostBasis A h ∧
      (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
        c * (Real.log n / Real.log (Real.log n))^(h-1) ≤ (f A h n : ℝ)) ∧
      (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, C * Real.log n ≤ (f A h n : ℝ)) ∧
      (∀ D ⊆ A, AsymptoticBasis D h → ∀ E : Set ℕ, E.Finite → AsymptoticBasis (D \ E) h) ∧
      (∀ D ⊆ A, AtMostBasis D h → ∀ E : Set ℕ, E.Finite → AtMostBasis (D \ E) h) ∧
      (∀ D ⊆ A, ¬MinimalFor (fun B => AsymptoticBasis B h) D) ∧
      (∀ D ⊆ A, ¬MinimalFor (fun B => AtMostBasis B h) D) := by
  obtain ⟨A,ha⟩ := assemble hh (Explicit.supply h hh)
  have hp : 0 < h := by omega
  have ex := transfer (P := fun B => AsymptoticBasis B h) hp ha.exact_deletion (fun _ => exact_iff)
  have sh := transfer (P := fun B => AtMostBasis B h) (by decide : 0 < 1) ha.short_deletion
    (fun _ => atMost_iff)
  refine ⟨A,ha.positive,exact_iff.mpr ha.exact_basis,atMost_iff.mpr ha.short_basis,
    ?_,?_,ex.1,sh.1,ex.2,sh.2⟩
  · obtain ⟨c,hc,N,hN⟩ := ha.count
    refine ⟨c,hc,N,?_⟩
    intro n hn
    obtain ⟨m,hm,pack⟩ := hN n hn
    exact hm.trans (by exact_mod_cast packing_le_f hp pack)
  · intro C hC
    obtain ⟨N,hN⟩ := ha.all_constants C hC
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨m,hm,pack⟩ := hN n hn
    exact hm.trans (by exact_mod_cast packing_le_f hp pack)

#print axioms attained
#print axioms erdos_nathanson
end
end DisjointBasis.Source

/-! ## Disjoint.Maximal -/

/-!
The abstract in the 1988 paper uses a maximum. Its Theorems 4 and 5 use
the word maximal. The lower bound holds for every inclusion-maximal family.
-/
namespace DisjointBasis.Source
open Finset
noncomputable section

def MaximalFamily (A : Set ℕ) (h n : ℕ) (F : Finset (Multiset ℕ)) : Prop :=
  Family A h n F ∧ ∀ G : Finset (Multiset ℕ), F ⊆ G → Family A h n G → G = F

variable {A : Set ℕ} {h n : ℕ} {F : Finset (Multiset ℕ)}

theorem exists_maximal (hh : 0 < h) (A : Set ℕ) (n : ℕ) :
    ∃ F, MaximalFamily A h n F ∧ F.card = f A h n := by
  obtain ⟨G,hg,hc⟩ := attained hh A n
  refine ⟨G,⟨hg,?_⟩,hc⟩
  intro H hgh hh'
  exact (eq_of_subset_of_card_le hgh ((le_max hh hh').trans hc.ge)).symm

theorem maximal_hits (hh : 0 < h) (hm : MaximalFamily A h n F)
    {u : Multiset ℕ} (hu : Represents A h n u) :
    ∃ x ∈ u, x ∈ F.biUnion Multiset.toFinset := by
  by_contra hmiss
  have hnot : u ∉ F := by
    intro hf
    have hp := hu.1
    obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero
      (Multiset.card_pos.mp (show 0 < u.card by omega))
    exact hmiss ⟨x,hx,mem_biUnion.mpr ⟨u,hf,Multiset.mem_toFinset.mpr hx⟩⟩
  have hd : ∀ v ∈ F, Disjoint u.toFinset v.toFinset := by
    intro v hv
    exact disjoint_left.mpr (fun {x} hx hx' =>
      hmiss ⟨x,Multiset.mem_toFinset.mp hx,mem_biUnion.mpr ⟨v,hv,hx'⟩⟩)
  have he : Family A h n (insert u F) := by
    constructor
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact hu
      · exact hm.1.1 v hv
    · intro v hv w hw hne
      rcases mem_insert.mp hv with rfl | hv' <;> rcases mem_insert.mp hw with rfl | hw'
      · exact (hne rfl).elim
      · exact hd _ hw'
      · exact (hd _ hv').symm
      · exact hm.1.2 hv' hw' hne
  have hi := hm.2 _ (subset_insert _ _) he
  exact hnot (hi ▸ mem_insert_self u F)

theorem maximal_card (hh : 0 < h) (hm : MaximalFamily A h n F) :
    f A h n ≤ F.card*h := by
  obtain ⟨G,hg,hc⟩ := attained hh A n
  rw [← hc]
  have he := hg.bound (F.biUnion Multiset.toFinset) (fun u h => maximal_hits hh hm (hg.1 u h))
  exact he.trans (card_biUnion_le_card_mul _ _ _ (fun v hv =>
    v.toFinset_card_le.trans_eq (hm.1.1 v hv).1))

theorem maximal_quantitative (h : ℕ) (hh : 3 ≤ h) :
    ∃ A : Set ℕ, AsymptoticBasis A h ∧ (∀ D ⊆ A, ¬MinimalFor (fun B => AsymptoticBasis B h) D) ∧
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ F, MaximalFamily A h n F →
        c * (Real.log n / Real.log (Real.log n))^(h-1) ≤ (F.card:ℝ) := by
  obtain ⟨A,_,ha,_,⟨c,hc,N,hN⟩,_,_,_,hmin,_⟩ := erdos_nathanson h hh
  have hp : 0 < h := by omega
  have hp' : (0:ℝ) < h := by exact_mod_cast hp
  refine ⟨A,ha,hmin,c/h,by positivity,N,?_⟩
  intro n hn F hf
  rw [div_mul_eq_mul_div,div_le_iff₀ hp']
  exact (hN n hn).trans (by exact_mod_cast maximal_card hp hf)

#print axioms exists_maximal
#print axioms maximal_card
#print axioms maximal_quantitative
end
end DisjointBasis.Source

/-! ## Disjoint -/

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

/-! ## StatementAudit -/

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

/-! ## Question -/

/-!
A second formulation of Erdős–Nathanson (1988), Part 3, Problem 3.

The question below has no project-specific symbols in its type. It uses
nondecreasing lists, including repeated terms, just as on page 1. The
lower bound on the maximum means that there exists a disjoint family
of at least the given size. This avoids any convention for suprema.

The second theorem isolates the finite-filler obstruction in the
comparison with Turturean. It does not depend on a result of his paper.
-/

namespace SourceCheck

/-- Even if we restrict attention to infinite sets of positive integers,
there is no logarithmic threshold entailing a minimal subbasis. -/
theorem no_threshold (h : ℕ) (hh : 3 ≤ h) :
    let rep := fun (A : Set ℕ) (n : ℕ) (l : List ℕ) =>
      l.length = h ∧ l.Pairwise (· ≤ ·) ∧ l.sum = n ∧ ∀ x ∈ l, x ∈ A
    let basis := fun A => ∃ N : ℕ, ∀ n ≥ N, ∃ l, rep A n l
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, A.Infinite → 0 ∉ A → basis A →
      (∃ N : ℕ, ∀ n ≥ N, ∃ L : Finset (List ℕ),
        c * Real.log n ≤ (L.card : ℝ) ∧ (∀ l ∈ L, rep A n l) ∧
        ∀ l ∈ L, ∀ m ∈ L, l ≠ m → List.Disjoint l m) →
      ∃ D ⊆ A, basis D ∧ ∀ B ⊂ D, ¬basis B := by
  classical
  intro rep basis
  let order : Multiset ℕ → List ℕ := Multiset.sort (· ≤ ·)
  have convert (A : Set ℕ) (n : ℕ) (u : Multiset ℕ)
      (hu : u.card = h) (hs : u.sum = n) (ha : ∀ x ∈ u, x ∈ A) :
      rep A n (order u) := by
    refine ⟨(Multiset.length_sort (s := u) (· ≤ ·)).trans hu, Multiset.sort_sorted _ u, ?_, ?_⟩
    · rw [← Multiset.sum_coe]
      exact (congrArg Multiset.sum (Multiset.sort_eq (· ≤ ·) u)).trans hs
    · exact fun x hx => ha x ((Multiset.mem_sort (· ≤ ·)).mp hx)
  have agree (A : Set ℕ) : basis A ↔
      ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ, u.card = h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ A := by
    constructor
    · rintro ⟨N,hN⟩
      refine ⟨N,?_⟩
      intro n hn
      obtain ⟨l,hl,_,hs,ha⟩ := hN n hn
      exact ⟨l,(Multiset.coe_card _).trans hl,(Multiset.sum_coe _).trans hs,
        fun x hx => ha x (Multiset.mem_coe.mp hx)⟩
    · rintro ⟨N,hN⟩
      refine ⟨N,?_⟩
      intro n hn
      obtain ⟨u,hu,hs,ha⟩ := hN n hn
      exact ⟨order u,convert A n u hu hs ha⟩
  rintro ⟨c,hc,claim⟩
  obtain ⟨A,hinf,hpos,hA,_,⟨_,_,many⟩,_,_,smaller,_⟩ :=
    StatementAudit.disjoint_counterexample h hh
  obtain ⟨N,hN⟩ := many c hc
  have pack : ∀ n ≥ N, ∃ L : Finset (List ℕ), c * Real.log n ≤ (L.card : ℝ) ∧
      (∀ l ∈ L, rep A n l) ∧ ∀ l ∈ L, ∀ m ∈ L, l ≠ m → List.Disjoint l m := by
    intro n hn
    obtain ⟨F,_,hf,valid,separate⟩ := hN n hn
    refine ⟨F.image order,?_,?_,?_⟩
    · have injective : Function.Injective order := by
        intro u v he
        exact (Multiset.sort_eq (· ≤ ·) u).symm.trans
          ((congrArg (fun l : List ℕ => (l : Multiset ℕ)) he).trans
            (Multiset.sort_eq (· ≤ ·) v))
      rw [Finset.card_image_of_injective _ injective]
      exact hf
    · intro l hl
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨he,hs,_,ha⟩ := valid u hu
      exact convert A n u he hs ha
    · intro l hl m hm hne
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
      intro x hx hy
      exact hne (congrArg order (separate u hu v hv x
        ((Multiset.mem_sort (· ≤ ·)).mp hx) ((Multiset.mem_sort (· ≤ ·)).mp hy)))
  obtain ⟨D,hd,hbasis,hmin⟩ := claim A hinf hpos ((agree A).mpr hA) ⟨N,pack⟩
  obtain ⟨B,hsub,hB⟩ := smaller D hd ((agree D).mp hbasis)
  exact hmin B hsub ((agree B).mpr hB)

open DisjointBasis.Source

/-- For A contained in a dilation by M together with a finite filler F,
the disjoint count is bounded on all nonmultiples and hence on an
unbounded arithmetic progression. -/
theorem finite_fillers {h M : ℕ} (hh : 0 < h) (hM : 2 ≤ M)
    (A : Set ℕ) (F : Finset ℕ) (ha : ∀ x ∈ A, M ∣ x ∨ x ∈ F) :
    (∀ n : ℕ, ¬ M ∣ n → f A h n ≤ F.card) ∧
      ∀ N : ℕ, ∃ n ≥ N, f A h n ≤ F.card := by
  have bound (n : ℕ) (hn : ¬ M ∣ n) : f A h n ≤ F.card := by
    obtain ⟨G,hg,eq⟩ := attained hh A n
    rw [← eq]
    apply hg.bound
    intro u hu
    by_contra hit
    obtain ⟨_,hs,he⟩ := hg.1 u hu
    apply hn
    rw [← hs]
    exact Multiset.dvd_sum fun x hx => (ha x (he x hx)).resolve_right
      fun hF => hit ⟨x,hx,hF⟩
  refine ⟨bound,?_⟩
  intro N
  have := Nat.le_mul_of_pos_left N (show 0 < M by omega)
  refine ⟨M*N+1,by omega,bound _ ?_⟩
  intro hdiv
  have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right M N)).mpr hdiv)
  omega

/-- The same obstruction with no length restriction. In particular it
bounds disjoint families whose members can have different lengths ≤ h. -/
theorem finite_fillers_any_length {M n : ℕ} (hn : ¬ M ∣ n)
    (A : Set ℕ) (F : Finset ℕ) (ha : ∀ x ∈ A, M ∣ x ∨ x ∈ F)
    (U : Finset (Multiset ℕ))
    (valid : ∀ u ∈ U, u.sum = n ∧ ∀ x ∈ u, x ∈ A)
    (separate : ∀ u ∈ U, ∀ v ∈ U, ∀ x ∈ u, x ∈ v → u = v) :
    U.card ≤ F.card := by
  classical
  have pick : ∀ u : Multiset ℕ, ∃ x, u ∈ U → x ∈ u ∧ x ∈ F := by
    intro u
    by_cases hu : u ∈ U
    · have hit : ∃ x ∈ u, x ∈ F := by
        by_contra hno
        apply hn
        rw [← (valid u hu).1]
        exact Multiset.dvd_sum fun x hx => (ha x ((valid u hu).2 x hx)).resolve_right
          fun hF => hno ⟨x,hx,hF⟩
      obtain ⟨x,hx,hF⟩ := hit
      exact ⟨x,fun _ => ⟨hx,hF⟩⟩
    · exact ⟨0,fun h => (hu h).elim⟩
  choose p hp using pick
  apply Finset.card_le_card_of_injOn p (fun u hu => (hp u hu).2)
  intro u hu v hv he
  exact separate u hu v hv _ (hp u hu).1 (he.symm ▸ (hp v hv).1)

#print axioms no_threshold
#print axioms finite_fillers
#print axioms finite_fillers_any_length
end SourceCheck

/-! ## IntegerChoice -/

/-!
An alternative instantiation using the integer parameters of Section 3.
All budgets and the starting scale are specified by natural numbers.
No logarithm is used for choosing a stage. The asymptotic comparison
with the floor rule only enters after the sequence has been built.
-/

namespace DisjointBasis.IntegerChoice
open Filter

def price (k t : ℕ) := (4*t^k+1)^(t*k)
def t (k x : ℕ) := Nat.findGreatest (fun u => price k u ≤ x) x
def mass (h x : ℕ) := t (h-1) x ^ (h-1)
def bound (h : ℕ) := 100000*(h+2)^4
def start (h : ℕ) := max (bound h ^ 2) (price (h-1) 60)

theorem start_big (h : ℕ) : 100000*(h+2) ≤ start h := by
  have hl : 100000*(h+2) ≤ bound h :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  exact (hl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans (le_max_left _ _)

theorem budget {x k : ℕ} (hx : 1 ≤ x) : price k (t k x) ≤ x := by
  unfold t
  exact Nat.findGreatest_spec (P := fun u => price k u ≤ x) (Nat.zero_le x) (show price k 0 ≤ x by simpa [price] using hx)

theorem t_mono (k : ℕ) : Monotone (t k) := by
  intro a b hab
  exact Nat.findGreatest_mono (fun _ hu => le_trans hu hab) hab

theorem t_lower {h x : ℕ} (hx : start h ≤ x) : 60 ≤ t (h-1) x := by
  have := start_big h
  exact Nat.le_findGreatest (by omega : 60 ≤ x) (le_trans (le_max_right _ _) hx)

theorem square {h a : ℕ} (hh : 3 ≤ h) (ha : start h ≤ a) :
    mass h (jump a) ^ 2 ≤ a := by
  have hx := ha.trans (le_jump a)
  have ht := t_lower hx
  have hk : 2 ≤ h-1 := by omega
  have hexp : 120 ≤ t (h-1) (jump a) * (h-1) := Nat.mul_le_mul ht hk
  have hs := (start_big h).trans hx
  apply (Nat.pow_le_pow_iff_left (by decide : 60 ≠ 0)).mp
  rw [← pow_mul]
  calc
    _ ≤ (4*mass h (jump a)+1)^120 := Nat.pow_le_pow_left (by omega) 120
    _ ≤ (4*mass h (jump a)+1)^(t (h-1) (jump a)*(h-1)) :=
      Nat.pow_le_pow_right (by omega) hexp
    _ ≤ jump a := budget (by omega)

theorem margin {h a : ℕ} (hh : 3 ≤ h) (ha : start h ≤ a) :
    3000*h*(h+2)*width h (mass h (jump a)) ≤ a := by
  let T := mass h (jump a)
  have ht : 0 < t (h-1) (jump a) := lt_of_lt_of_le (by decide) (t_lower (ha.trans (le_jump a)))
  have hT : 0 < T := pow_pos ht _
  have h₁ : 1 ≤ (h+2)*T := Nat.mul_pos (by omega) hT
  have h₂ : h*(T+1) + 1 ≤ 3*((h+2)*T) := by
    have := Nat.mul_le_mul (by omega : h ≤ h+2) (show T+1 ≤ 2*T by omega)
    rw [show (h+2)*(2*T) = 2*((h+2)*T) by ring] at this
    omega
  have ht' : bound h*T ≤ a := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow, pow_two a]
    exact Nat.mul_le_mul (le_trans (le_max_left _ _) ha) (square hh ha)
  calc
    _ ≤ 3000*(h+2)*(h+2)*(4*(3*((h+2)*T))*(h+2)) := by
      change 3000*h*(h+2)*(4*(h*(T+1)+1)*h) ≤ _
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₂) (by omega))
    _ = 36000*((h+2)^4*T) := by ring
    _ ≤ 100000*((h+2)^4*T) := Nat.mul_le_mul_right _ (by decide)
    _ = bound h*T := by unfold bound; ring
    _ ≤ a := ht'

theorem step {h a : ℕ} (hh : 3 ≤ h) (ha : start h ≤ a)
    {F : Family} (v : Valid h a (mass h a) F) :
    ∃ B G, Stage h a (mass h a) (mass h (jump a)) F G B := by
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
  exact ⟨_,layer.toStage (by omega) le_rfl (show 0 < t (h-1) (jump a) by omega)
    rfl hm ((budget (k := h-1) (x := jump a) (by omega)).trans (le_jump _))⟩

theorem dominates {h : ℕ} (hh : 3 ≤ h) :
    ∀ᶠ a : ℕ in atTop, volume h a ≤ mass h a := by
  filter_upwards [list_budget (h-1), row_size_bounds (h-1)] with a hb hr
  have ht := hr.1
  have hp : 0 < rowSize (h-1) a * (h-1) := Nat.mul_pos ht (by omega)
  have ha : rowSize (h-1) a ≤ a := by
    have h₁ := Nat.le_self_pow (by omega : h-1 ≠ 0) (rowSize (h-1) a)
    have h₂ := (Nat.le_self_pow hp.ne' (4*(rowSize (h-1) a)^(h-1)+1)).trans hb
    omega
  exact Nat.pow_le_pow_left (Nat.le_findGreatest ha hb) _

/-- With this specified initial scale all finite stages are feasible. -/
theorem fixed_start {h : ℕ} (hh : 3 ≤ h) :
    ∃ s : Run h (mass h), s.a 0 = start h := by
  classical
  let State := {p : ℕ × Family // start h ≤ p.1 ∧ Valid h p.1 (mass h p.1) p.2}
  have advance (s : State) : ∃ B G, Stage h s.val.1 (mass h s.val.1)
      (mass h (jump s.val.1)) s.val.2 G B := step hh s.property.1 s.property.2
  choose terms outgoing valid using advance
  let next : State → State := fun s =>
    ⟨(jump s.val.1,outgoing s),s.property.1.trans (le_jump _),(valid s).valid⟩
  let initial : State := ⟨(start h, ∅), le_rfl, by simp [Valid]⟩
  let states : ℕ → State := Nat.rec initial (fun _ => next)
  have hbig : 300*h ≤ start h := by have := start_big h; omega
  let run : Run h (mass h) := {
    a := fun i => (states i).val.1
    F := fun i => (states i).val.2
    B := fun i => terms (states i)
    big := fun i => hbig.trans (states i).property.1
    first := rfl
    next := fun _ => rfl
    stage := fun i => valid (states i)
  }
  exact ⟨run,rfl⟩

theorem every_run {h : ℕ} (hh : 3 ≤ h) (s : Run h (mass h)) :
    Counterexample s.union h := by
  have hp : 0 < h := by omega
  have hq : Quantitative s.union h := by
    obtain ⟨L,hL⟩ := eventually_atTop.mp ((compare_scales h).and (dominates hh))
    refine ⟨(factor h)⁻¹,inv_pos.mpr (factor_pos h),max (jump (s.a 0)) (jump (jump L)),?_⟩
    intro n hn
    obtain ⟨a,hl,hu,m,hm,pack⟩ := s.supply hp ((le_max_left _ _).trans hn)
    have ha : L ≤ a := le_of_not_gt fun hlt =>
      (not_lt_of_ge ((jump_mono (jump_mono hlt.le)).trans ((le_max_right _ _).trans hn))) hu
    obtain ⟨hc,hv⟩ := hL a ha
    exact ⟨m,(inv_mul_le_iff₀ (factor_pos h)).mpr (hc n hl hu m (hv.trans hm)),pack⟩
  have he := hq.every hh
  have hd := s.stable hp le_rfl
  have hs := s.stable hp (by omega : 1 ≤ h)
  exact ⟨fun _ => s.positive hp,hq,he,he.basis le_rfl,he.basis (by omega),
    hd,hs,hd.no_minimal hp,hs.no_minimal (by decide)⟩

theorem integer_counterexample (h : ℕ) (hh : 3 ≤ h) :
    ∃ s : Run h (mass h), s.a 0 = start h ∧ Counterexample s.union h := by
  obtain ⟨s,hs⟩ := fixed_start hh
  exact ⟨s,hs,every_run hh s⟩

#print axioms step
#print axioms dominates
#print axioms integer_counterexample
end DisjointBasis.IntegerChoice

/-! ## Effective -/

/-!
An effective example, via an exhaustive search of finite certificates.
The complexity of this algorithm is prohibitive. It serves to specify
one set by finite enumeration. Classical choice occurs in proofs only.

The search uses two extreme completions of a stage. The smallest one
contains the new block and all incoming requirements. The largest one
contains every number outside the protected interval. These suffice for
the positive and negative tests, respectively.
-/

namespace DisjointBasis.Effective
open Finset IntegerChoice

def words (n h : ℕ) : Finset (List ℕ) :=
  Nat.rec (motive := fun _ => Finset (List ℕ)) {[]}
    (fun _ R => insert [] ((range (n+1)).biUnion fun v => R.image (v :: ·))) h

theorem mem_words {l : List ℕ} {n h : ℕ} (hl : l.length ≤ h) (hs : l.sum ≤ n) :
    l ∈ words n h := by
  induction h generalizing l with
  | zero =>
    have := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    simp [this, words]
  | succ h ih =>
    cases l with
    | nil => simp [words]
    | cons a l =>
      rw [List.sum_cons] at hs
      rw [List.length_cons] at hl
      change a::l ∈ insert [] ((range (n+1)).biUnion fun v => (words n h).image (v :: ·))
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨a, mem_range.mpr (by omega),
        mem_image.mpr ⟨l, ih (by omega) (by omega), rfl⟩⟩)

def small (B : Finset ℕ) (F : Family) := B ∪ F.biUnion id
def large (b : ℕ) (B : Finset ℕ) : Set ℕ := {x | x < b ∨ b^55 < x ∨ x ∈ B}

instance (x b : ℕ) (B : Finset ℕ) : Decidable (x ∈ large b B) := by
  change Decidable (x < b ∨ b^55 < x ∨ x ∈ B)
  infer_instance

theorem small_compatible {h a T : ℕ} {F : Family} (v : Valid h a T F) (B : Finset ℕ) :
    Compatible (jump a) F B (small B F) := by
  constructor
  · intro S hS x hx
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨S,hS,hx⟩))
  · intro x hx
    exact mem_union.mpr (.inl hx)
  · intro x hx hb _
    rcases mem_union.mp hx with hb' | hf
    · exact hb'
    obtain ⟨S,hS,hs⟩ := mem_biUnion.mp hf
    exact (not_lt_of_ge hb ((v.2 S hS).2 x hs).2).elim

theorem large_compatible {h a T : ℕ} {F : Family} (v : Valid h a T F) (B : Finset ℕ) :
    Compatible (jump a) F B (large (jump a) B) := by
  constructor
  · exact fun S hS x hx => Or.inl ((v.2 S hS).2 x hx).2
  · exact fun _ hx => Or.inr (Or.inr hx)
  · intro x hx hl hu
    exact (hx.resolve_left (not_lt_of_ge hl)).resolve_left (not_lt_of_ge hu)

theorem sandwich {b : ℕ} {F : Family} {B : Finset ℕ} {A : Set ℕ}
    (hc : Compatible b F B A) : (small B F : Set ℕ) ⊆ A ∧ A ⊆ large b B := by
  constructor
  · intro x hx
    rcases mem_union.mp hx with hb | hf
    · exact hc.subset hb
    obtain ⟨S,hS,hs⟩ := mem_biUnion.mp hf
    exact hc.includes S hS x hs
  · intro x hx
    by_cases hl : x < b
    · exact Or.inl hl
    by_cases hu : b^55 < x
    · exact Or.inr (Or.inl hu)
    exact Or.inr (Or.inr (hc.protect _ hx (by omega) (by omega)))

def Many (A : Finset ℕ) (h n T : ℕ) : Prop :=
  ∃ U ∈ (words n h).powerset, T ≤ 2^(h-1)*U.card ∧
    (∀ l ∈ U, (l.length = h ∧ l.sum = n ∧ ∀ x ∈ l, x ∈ A) ∧ l.Nodup) ∧
    ∀ l ∈ U, ∀ q ∈ U, ∀ x ∈ l, x ∈ q → l = q

instance (A : Finset ℕ) (h n T : ℕ) : Decidable (Many A h n T) := by
  unfold Many
  infer_instance

theorem many_iff {A : Finset ℕ} {h n T : ℕ} : Many A h n T ↔ Enough A h n T := by
  constructor
  · rintro ⟨U,_,hU,hv,hd⟩
    exact ⟨U.card,hU,U,le_rfl,hv,hd⟩
  · rintro ⟨m,hm,U,hU,hv,hd⟩
    refine ⟨U,mem_powerset.mpr ?_,hm.trans (Nat.mul_le_mul_left _ hU),hv,hd⟩
    intro l hl
    exact mem_words (hv l hl).1.1.le (hv l hl).1.2.1.le

def Safe (B : Finset ℕ) (b h n cutoff : ℕ) : Prop :=
  ∀ l ∈ words n h, l.length ≤ h → l.sum = n → (∀ x ∈ l, x ∈ large b B) →
    ∀ x ∈ l, cutoff ≤ x

instance (B : Finset ℕ) (b h n cutoff : ℕ) : Decidable (Safe B b h n cutoff) := by
  unfold Safe
  infer_instance

theorem safe_iff {B : Finset ℕ} {b h n cutoff : ℕ} :
    Safe B b h n cutoff ↔ Clean (large b B) h n cutoff :=
  ⟨fun hS l hl hs => hS l (mem_words hl hs.le) hl hs, fun hS l _ => hS l⟩

def Shield (B S : Finset ℕ) (b h : ℕ) : Prop :=
  ∃ y ∈ range (b^55+1), b ≤ y ∧ ∀ l ∈ words y h, l.length ≤ h →
    l.sum = y → (∀ x ∈ l, x ∈ large b B) → ∃ x ∈ l, x ∈ S

instance (B S : Finset ℕ) (b h : ℕ) : Decidable (Shield B S b h) := by
  unfold Shield
  infer_instance

theorem shield_iff {B S : Finset ℕ} {b h : ℕ} (hh : 0 < h) (hs : ∀ x ∈ S, x < b) :
    Shield B S b h ↔ Protected (large b B) h b S := by
  constructor
  · rintro ⟨y,_,hy,hp⟩
    exact ⟨y,hy,fun l hl he => hp l (mem_words hl he.le) hl he⟩
  · rintro ⟨y,hy,hp⟩
    have hu : y ≤ b^55 := by
      by_contra eh
      have hy' : y ∈ large b B := Or.inr (Or.inl (by omega))
      obtain ⟨x,hx,hS⟩ := hp [y] (by simpa using hh) (by simp) (by simpa using hy')
      have : x = y := List.mem_singleton.mp hx
      have := hs x hS
      omega
    exact ⟨y,mem_range.mpr (by omega),hy,fun l _ => hp l⟩

def Force (G : Family) (c h n cutoff : ℕ) : Prop :=
  ∀ D ∈ (range c).powerset, (∀ S ∈ G, ∃ x ∈ S, x ∈ D) →
    ∃ l ∈ words n h, l.length = h ∧ l.sum = n ∧ ∀ x ∈ l, x ∈ D ∧ cutoff ≤ x

instance (G : Family) (c h n cutoff : ℕ) : Decidable (Force G c h n cutoff) := by
  unfold Force
  infer_instance

theorem force_iff {G : Family} {c h n cutoff : ℕ} (hg : ∀ S ∈ G, ∀ x ∈ S, x < c) :
    Force G c h n cutoff ↔ Compels G h n cutoff := by
  constructor
  · intro hf D hd
    classical
    let d := (range c).filter (· ∈ D)
    have hit : ∀ S ∈ G, ∃ x ∈ S, x ∈ d := by
      intro S hs
      obtain ⟨x,hx,hy⟩ := hd S hs
      exact ⟨x,hx,mem_filter.mpr ⟨mem_range.mpr (hg S hs x hx),hy⟩⟩
    obtain ⟨l,_,hl,hs,hm⟩ := hf d (mem_powerset.mpr (filter_subset _ _)) hit
    exact ⟨l,hl,hs,fun x hx => ⟨(mem_filter.mp (hm x hx).1).2,(hm x hx).2⟩⟩
  · intro hf D _ hd
    obtain ⟨l,hl,he,hm⟩ := hf D hd
    exact ⟨l,mem_words hl.le he.le,hl,he,hm⟩

abbrev Candidate := Finset ℕ × Family

def Test (h a : ℕ) (F : Family) (q : Candidate) : Prop :=
  let b := jump a
  let c := jump b
  (∀ x ∈ q.1, floorAt h b ≤ x ∧ x < c) ∧
  (∀ S ∈ F, Shield q.1 S b h) ∧
  Valid h b (mass h b) q.2 ∧
  (∀ S ∈ q.2, ∀ x ∈ S, x ∈ q.1) ∧
  ∀ n ∈ range c, b ≤ n → Many (small q.1 F) h n (mass h a) ∧
    (Force q.2 c h n (floorAt h b) ∨ Safe q.1 b h n (safeAt h a))

instance (h a : ℕ) (F : Family) (q : Candidate) : Decidable (Test h a F q) := by
  unfold Test Valid LargeControl
  infer_instance

theorem test_iff {h a : ℕ} {F : Family} {q : Candidate}
    (hh : 3 ≤ h) (v : Valid h a (mass h a) F) :
    Test h a F q ↔ Stage h a (mass h a) (mass h (jump a)) F q.2 q.1 := by
  have lo (S) (hs : S ∈ F) : ∀ x ∈ S, x < jump a := fun x hx => ((v.2 S hs).2 x hx).2
  constructor
  · rintro ⟨hb,hp,hg,ho,hn⟩
    refine ⟨fun x hx => hb x hx, ?_, hg, ho, ?_⟩
    · intro A hc S hs
      obtain ⟨y,hy,protect⟩ := (shield_iff (by omega) (lo S hs)).mp (hp S hs)
      exact ⟨y,hy,fun l hl he ha => protect l hl he (fun x hx => (sandwich hc).2 (ha x hx))⟩
    · intro n hl hu A hc
      obtain ⟨many,other⟩ := hn n (mem_range.mpr hu) hl
      obtain ⟨m,hm,pack⟩ := many_iff.mp many
      refine ⟨⟨m,hm,pack.mono (sandwich hc).1 le_rfl⟩,?_⟩
      rcases other with hf | hs
      · exact Or.inl ((force_iff (fun S he x hx => ((hg.2 S he).2 x hx).2)).mp hf)
      · exact Or.inr (fun l ht he ha => safe_iff.mp hs l ht he (fun x hx => (sandwich hc).2 (ha x hx)))
  · intro st
    refine ⟨fun x hx => st.bounds x hx, ?_, st.valid, st.own, ?_⟩
    · exact fun S hs => (shield_iff (by omega) (lo S hs)).mpr
        (st.incoming _ (large_compatible v q.1) S hs)
    · intro n hu hl
      have up := mem_range.mp hu
      have hm := (st.handle n hl up _ (small_compatible v q.1)).1
      have ho := (st.handle n hl up _ (large_compatible v q.1)).2
      exact ⟨many_iff.mpr hm, ho.imp
        (force_iff (fun S he x hx => ((st.valid.2 S he).2 x hx).2)).mpr safe_iff.mpr⟩

def subsets {α : Type} [DecidableEq α] (u : List α) := u.sublists.map List.toFinset

theorem mem_subsets {α : Type} [DecidableEq α] {u : List α} {s : Finset α}
    (h : ∀ x ∈ s, x ∈ u) : s ∈ subsets u := by
  refine List.mem_map.mpr ⟨u.filter (· ∈ s),List.mem_sublists.mpr List.filter_sublist,?_⟩
  ext x
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun hx => ⟨h x hx,hx⟩⟩

def choices (a : ℕ) : List Candidate :=
  let sets := subsets (List.range (jump (jump a)))
  sets ×ˢ subsets sets

/-- The fallback is unreachable for every stage used below. -/
def select (h a : ℕ) (F : Family) : Candidate :=
  ((choices a).find? fun q => decide (Test h a F q)).getD (∅,∅)

theorem select_spec {h a : ℕ} {F : Family} (hh : 3 ≤ h) (ha : start h ≤ a)
    (v : Valid h a (mass h a) F) :
    Stage h a (mass h a) (mass h (jump a)) F (select h a F).2 (select h a F).1 := by
  obtain ⟨B,G,st⟩ := IntegerChoice.step hh ha v
  have found : ∃ q ∈ choices a, Test h a F q := by
    classical
    let C := (range (jump (jump a))).filter (· ∈ B)
    have eq : (C : Set ℕ) = B := by
      ext x
      exact ⟨fun hx => (mem_filter.mp hx).2,fun hx =>
        mem_filter.mpr ⟨mem_range.mpr (st.bounds x hx).2,hx⟩⟩
    refine ⟨(C,G),List.mem_product.mpr ⟨?_,?_⟩,(test_iff hh v).mpr ?_⟩
    · exact mem_subsets (fun x hx => List.mem_range.mpr (mem_range.mp (mem_filter.mp hx).1))
    · exact mem_subsets (fun S hs => mem_subsets (fun x hx =>
        List.mem_range.mpr ((st.valid.2 S hs).2 x hx).2))
    · change Stage h a _ _ F G (C : Set ℕ)
      rwa [eq]
  apply (test_iff hh v).mp
  unfold select
  cases he : (choices a).find? (fun q => decide (Test h a F q)) with
  | none =>
    obtain ⟨q,hq,hg⟩ := found
    exact (List.find?_eq_none.mp he q hq (decide_eq_true hg)).elim
  | some q =>
    have picked : decide (Test h a F q) = true := List.find?_some (p := fun p => decide (Test h a F p)) he
    exact of_decide_eq_true picked

def state (h i : ℕ) : ℕ × Family :=
  Nat.rec (motive := fun _ => ℕ × Family) (start h,∅)
    (fun _ p => (jump p.1,(select h p.1 p.2).2)) i

def block (h i : ℕ) := (select h (state h i).1 (state h i).2).1

theorem invariant {h : ℕ} (hh : 3 ≤ h) (i : ℕ) :
    start h ≤ (state h i).1 ∧
    Valid h (state h i).1 (mass h (state h i).1) (state h i).2 := by
  induction i with
  | zero => exact ⟨le_rfl,by simp [state,Valid]⟩
  | succ i ih => exact ⟨ih.1.trans (le_jump _),(select_spec hh ih.1 ih.2).valid⟩

def run {h : ℕ} (hh : 3 ≤ h) : Run h (mass h) where
  a i := (state h i).1
  F i := (state h i).2
  B i := block h i
  big i := le_trans (by have := start_big h; omega : 300*h ≤ start h) (invariant hh i).1
  first := rfl
  next _ := rfl
  stage i := select_spec hh (invariant hh i).1 (invariant hh i).2

/-- The decisions for all candidates and the iteration are by finite search.
The bound excludes all later blocks using their left endpoints. -/
def member (h n : ℕ) : Bool :=
  decide (floorAt h (jump (start h)) ≤ n) &&
    (List.range ((n+1)*(100*h))).any (fun i => decide (n ∈ block h i))

theorem membership {h : ℕ} (hh : 3 ≤ h) (n : ℕ) :
    member h n = true ↔ n ∈ (run hh).union := by
  simp only [member,Bool.and_eq_true,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨_,i,_,hx⟩
    exact ⟨i,hx⟩
  · rintro ⟨i,hx⟩
    have hi : i ≤ (run hh).a i := (run hh).growing (by omega) |>.id_le i
    have hl := ((run hh).stage i).bounds n hx
    have hu : jump ((run hh).a i) < (n+1)*(100*h) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < 100*h)).mp (Nat.lt_succ_of_le hl.1)
    have hb : start h ≤ (run hh).a i := (invariant hh i).1
    exact ⟨(Nat.div_le_div_right (jump_mono hb)).trans hl.1,i,(hi.trans (le_jump _)).trans_lt hu,hx⟩

theorem effective_counterexample (h : ℕ) (hh : 3 ≤ h) :
    Counterexample {n : ℕ | member h n = true} h := by
  have he : {n : ℕ | member h n = true} = (run hh).union := Set.ext (membership hh)
  rw [he]
  exact every_run hh _

#print axioms test_iff
#print axioms select_spec
#print axioms membership
#print axioms effective_counterexample
end DisjointBasis.Effective
namespace DisjointBasis
open Finset

/-- Even if finitely many extra elements, including zero, are offered, every
asymptotic basis for lengths 1 through h is already an exact-h basis after
any finite deletion. The ambient set is enlarged below K to permit padding
a hypothetical short exceptional representation by a single zero. -/
theorem Run.finite_changes {h : ℕ} {mass : ℕ → ℕ} (s : Run h mass) (hh : 0 < h)
    (D : Set ℕ) (hd : (D \ s.union).Finite) (hb : Basis D 1 h)
    (F : Set ℕ) (hf : F.Finite) : Basis (D \ F) h h := by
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
  rcases ((s.stage i).handle n hl hu _ (compat i hK')).2 with ordinary | exceptional
  · have hmeet : ∀ S ∈ s.F (i+1), Meets D S := by
      intro S hS
      have hc := compat (i+1) (by rw [s.next]; exact hK'.trans (le_jump _))
      obtain ⟨y,hy,hprotect⟩ := (s.stage (i+1)).incoming _ hc S hS
      have hiy := (le_jump _).trans hy
      rw [s.next] at hiy
      obtain ⟨l,_,hℓ,hs,hm⟩ := hN y ((hNa.trans (le_jump _)).trans hiy)
      obtain ⟨x,hx,hxs⟩ := hprotect l hℓ hs (fun x hx => incl (hm x hx))
      exact ⟨x,hxs,hm x hx⟩
    obtain ⟨l,he,hs,hm⟩ := ordinary D hmeet
    refine ⟨l,he.ge,he.le,hs,?_⟩
    intro x hx
    exact ⟨(hm x hx).1,fun hx' => avoid x (hK.trans ((safe_le_floor hh _).trans
      (hm x hx).2)) (Or.inl hx')⟩
  · obtain ⟨l,_,hℓ,hs,hm⟩ := hN n ((hNa.trans (le_jump _)).trans hl)
    have full : h ≤ l.length := by
      by_contra he
      have hz : 0 ∈ A := Or.inr (Nat.zero_lt_succ _)
      have hit := exceptional (0::l) (by simp only [List.length_cons]; omega) (by simp [hs])
        (by simp only [List.forall_mem_cons]; exact ⟨hz,fun x hx => incl (hm x hx)⟩)
        0 (List.mem_cons_self ..)
      exact (Nat.not_succ_le_zero _) (hK.trans hit)
    have clean := exceptional l hℓ hs (fun x hx => incl (hm x hx))
    exact ⟨l,full,hℓ,hs,fun x hx => ⟨hm x hx,fun he => avoid x (hK.trans (clean x hx)) (Or.inl he)⟩⟩

theorem Effective.finite_changes (h : ℕ) (hh : 3 ≤ h) (D : Set ℕ)
    (hd : (D \ {n : ℕ | Effective.member h n = true}).Finite) (hb : Basis D 1 h)
    (F : Set ℕ) (hf : F.Finite) : Basis (D \ F) h h := by
  rw [show {n : ℕ | Effective.member h n = true} = (Effective.run hh).union from
    Set.ext (Effective.membership hh)] at hd
  exact (Effective.run hh).finite_changes (by omega) D hd hb F hf

#print axioms Effective.finite_changes
end DisjointBasis

namespace DisjointBasis.Effective

/-- Theorem 1 with the concrete algorithm and the constant printed in Section 3.
Apart from the function being certified, only library notions occur here.
All bases allow repetitions. The large disjoint families use distinct terms. -/
theorem manuscript (h : ℕ) (hh : 3 ≤ h) :
    let A := {n : ℕ | member h n = true}
    let k := h-1
    let c : ℝ := ((14400 * (1 + (k:ℝ) * (5 + k)))^k)⁻¹
    let exactH := fun D : Set ℕ =>
      ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ,
        u.card = h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ D
    let atMostH := fun D : Set ℕ =>
      ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ,
        1 ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ D
    A.Infinite ∧ 0 ∉ A ∧ exactH A ∧ 0 < c ∧
      (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∃ F : Finset (Multiset ℕ),
        c * (Real.log n / Real.log (Real.log n))^k ≤ (F.card : ℝ) ∧
        C * Real.log n ≤ (F.card : ℝ) ∧
        (∀ u ∈ F, u.card = h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ A) ∧
        ∀ u ∈ F, ∀ v ∈ F, ∀ x ∈ u, x ∈ v → u = v) ∧
      ∀ D : Set ℕ, (D \ A).Finite → atMostH D → ∀ E : Set ℕ, E.Finite → exactH (D \ E) := by
  classical
  intro A k c exactH atMostH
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
    Source.exact_iff.mpr ha.exact_basis, pos, ?_, ?_⟩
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
  · rintro D hd ⟨N,hN⟩ E hE
    apply Source.exact_iff.mpr
    apply finite_changes h hh D hd _ E hE
    apply Source.atMost_iff.mp
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨u,h₁,h₂,hs,hm⟩ := hN n hn
    exact ⟨u.card,h₁,h₂,u,rfl,hs,hm⟩

#print axioms manuscript
end DisjointBasis.Effective

/-! ## StrictBox -/

/-!
Separate the forward windows by translating their starting points. The
compensating coordinate is the least center, shifted down by the total
translation. The list budget and the required radius do not change.
-/

namespace DisjointBasis.Strict
open Finset

/-- Forward centers are already sorted. Stagger them by d, d+e, d+2e, ... . -/
noncomputable def stagger (e d : ℕ) : List ℕ → List ℕ
  | [] => []
  | b :: bs => (b+d) :: stagger e (d+e) bs

@[simp] theorem len_stagger (e d : ℕ) (bs : List ℕ) :
    (stagger e d bs).length = bs.length := by
  induction bs generalizing d <;> simp_all [stagger]

theorem stagger_mem (e d : ℕ) {bs : List ℕ} {x : ℕ} (hx : x ∈ stagger e d bs) :
    ∃ b ∈ bs, b+d ≤ x ∧ x+e ≤ b+d+e*bs.length := by
  induction bs generalizing d with
  | nil => simp [stagger] at hx
  | cons b bs ih =>
    rw [stagger, List.mem_cons] at hx
    rw [List.length_cons, Nat.mul_succ]
    rcases hx with rfl | he
    · exact ⟨b, by simp, le_rfl, by omega⟩
    obtain ⟨a,ha,lo,hi⟩ := ih (d+e) he
    exact ⟨a,List.mem_cons_of_mem _ ha,by omega, by omega⟩

theorem stagger_spaced (e d : ℕ) {bs : List ℕ} (hs : bs.Pairwise (· ≤ ·)) :
    (stagger e d bs).Pairwise (fun a b => a + e ≤ b) := by
  induction bs generalizing d with
  | nil => simp [stagger]
  | cons b bs ih =>
    obtain ⟨lo,tail⟩ := List.pairwise_cons.mp hs
    rw [stagger, List.pairwise_cons]
    refine ⟨?_,ih (d+e) tail⟩
    intro x hx
    obtain ⟨a,ha,low,_⟩ := stagger_mem _ _ hx
    have := lo a ha
    omega

theorem stagger_sum (e d : ℕ) (bs : List ℕ) :
    bs.sum ≤ (stagger e d bs).sum ∧
    (stagger e d bs).sum ≤ bs.sum + bs.length * (d+e*bs.length) := by
  induction bs generalizing d with
  | nil => simp [stagger]
  | cons b bs ih =>
    obtain ⟨lo,hi⟩ := ih (d+e)
    have hn : bs.length * (d+e+e*bs.length) + d ≤
        (bs.length+1) * (d+e*(bs.length+1)) := by
      rw [Nat.succ_mul, Nat.mul_succ, show d + (e*bs.length+e) = d+e+e*bs.length by omega]
      omega
    rw [stagger, List.sum_cons, List.sum_cons, List.length_cons]
    omega

/-- The extra support condition lets the next row be prepended without
repeating any value, including the final compensating term. -/
def Reach (zone : ℕ → Prop) (D : Set ℕ) (W : Finset ℕ) (a : ℕ) (bs : List ℕ) : Prop :=
  ∃ w ∈ W, ∃ l : List ℕ, l.length = bs.length+1 ∧ (∀ x ∈ l, x ∈ D ∧ zone x) ∧
    l.sum + w = bs.sum+a ∧ l.Nodup ∧ (∀ x ∈ l, x ≤ a ∨ ∃ b ∈ bs, b ≤ x)

theorem reach_extend {zone : ℕ → Prop} {D : Set ℕ} {W U : Finset ℕ} {T a b : ℕ}
    {bs : List ℕ} (hz : ∀ v < 4*T, zone (b+v))
    (ha : a < b) (hb : ∀ d ∈ bs, b+4*T ≤ d) (hRow : Row T b W U D)
    (hReach : Reach zone D U a bs) : Reach zone D W a (b::bs) := by
  obtain ⟨u, hu, l, hl, hm, hs, hnd, hloc⟩ := hReach
  obtain ⟨v, hv, hd, w, hw, he⟩ := hRow u hu
  refine ⟨w, hw, (b+v)::l, by simp [hl], ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hd, hz v hv⟩
    · exact hm x hx
  · rw [List.sum_cons,List.sum_cons]
    omega
  · refine List.nodup_cons.mpr ⟨?_,hnd⟩
    intro hx
    rcases hloc (b+v) hx with le | ⟨d,hmem,le⟩
    · omega
    have := hb d hmem
    omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr ⟨b,by simp,by omega⟩
    rcases hloc x hx with le | ⟨d,hd',le⟩
    · exact Or.inl le
    exact Or.inr ⟨d, List.mem_cons_of_mem _ hd',le⟩

private theorem box_finish {T k a : ℕ} {W : Finset ℕ} {zone : ℕ → Prop}
    (ha : 4*T*k ≤ a) (hza : ∀ w ≤ 4*T*k, zone (a-w))
    (hw : T ≤ 2^k * W.card) (hr : ∀ w ∈ W, w ≤ 4*T*k) :
    Forces (LargeControl T k zone) 1 (fun D => Reach zone D W a []) := by
  let S := W.image (fun w => a - w)
  have cardS : S.card = W.card := by
    apply card_image_iff.mpr
    intro u hu v hv he
    have hu' := hr u hu
    have hv' := hr v hv
    change a - u = a - v at he
    omega
  apply Forces.single (S := S)
  · refine ⟨by rw [cardS]; exact hw, ?_⟩
    intro x hx
    obtain ⟨w, hw', rfl⟩ := mem_image.mp hx
    exact hza w (hr w hw')
  · rintro D ⟨x, hx, hd⟩
    obtain ⟨w, hw', rfl⟩ := mem_image.mp hx
    have hwle := hr w hw'
    exact ⟨w, hw', [a-w], rfl, by simpa using And.intro hd (hza w hwle),
      by simp only [List.sum_singleton,List.sum_nil,Nat.zero_add]; omega, by simp,
      by simp⟩

theorem force_box_aux {zone : ℕ → Prop} {k t a T : ℕ}
    (ht : 0 < t) (htk : T = t^k) (ha : 4*T*k ≤ a)
    (hza : ∀ w ≤ 4*T*k, zone (a-w))
    (bs : List ℕ) (hbs : ∀ b ∈ bs, ∀ v < 4*T, zone (b+v))
    (hlo : ∀ b ∈ bs, a < b) (hsep : bs.Pairwise (fun b c => b+4*T ≤ c))
    (i : ℕ) (hi : i + bs.length = k)
    (W : Finset ℕ) (hw : W.card ≤ t^i) (hl : t^i ≤ 2^i * W.card)
    (hr : ∀ w ∈ W, w ≤ 4*T*i) :
    Forces (LargeControl T k zone) ((4*T+1)^(t*bs.length))
      (fun D => Reach zone D W a bs) := by
  induction bs generalizing i W with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hi
    subst i
    have hfinal : T ≤ 2^k * W.card := by rw [htk]; exact hl
    simpa using box_finish ha hza hfinal hr
  | cons b bs ih =>
    simp only [List.length_cons] at hi
    have hstep : i + 1 + bs.length = k := by omega
    have hb := hbs b (by simp)
    have htail : ∀ c ∈ bs, ∀ v < 4*T, zone (c+v) :=
      fun c hc => hbs c (List.mem_cons_of_mem _ hc)
    have hwn : 0 < W.card := by
      by_contra! hh
      have z : W.card = 0 := by omega
      rw [z, mul_zero] at hl
      exact (Nat.not_lt.mpr hl) (pow_pos ht i)
    have hbnd : t * W.card ≤ T := by
      calc
        _ ≤ t * t^i := Nat.mul_le_mul_left _ hw
        _ = t^(i+1) := (pow_succ' _ _).symm
        _ ≤ t^k := Nat.pow_le_pow_right ht (by omega)
        _ = T := htk.symm
    have hvalid : ∀ S ⊆ range (4*T), 2*T ≤ S.card →
        LargeControl T k zone (shift b S) := by
      intro S hs hsize
      constructor
      · rw [card_shift]
        have hle : 1 ≤ 2^k := Nat.succ_le_of_lt (pow_pos (by decide) _)
        exact le_trans (by omega : T ≤ S.card) (Nat.le_mul_of_pos_left _ hle)
      · intro y hy
        obtain ⟨v, hv, rfl⟩ := mem_shift.mp hy
        exact hb v (mem_range.mp (hs hv))
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp hsep
    have hlo' : ∀ c ∈ bs, a < c := fun c hc => hlo c (List.mem_cons_of_mem _ hc)
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm (t * bs.length) t, pow_add]
    apply row_forcing hwn hr hbnd hvalid (Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _))
    intro V hv hv' hvR
    have hvhi : V.card ≤ t^(i+1) := by
      rw [pow_succ']
      exact le_trans hv (Nat.mul_le_mul_left _ hw)
    have hvlo : t^(i+1) ≤ 2^(i+1) * V.card := by
      calc
        _ = t*t^i := pow_succ' _ _
        _ ≤ t*(2^i*W.card) := Nat.mul_le_mul_left _ hl
        _ = 2^i * (t * W.card) := by ring
        _ ≤ 2^i * (2 * V.card) := Nat.mul_le_mul_left _ hv'
        _ = _ := by rw [pow_succ, Nat.mul_assoc]
    have hvbound : ∀ v ∈ V, v ≤ 4*T*(i+1) := by
      simpa only [Nat.mul_succ] using hvR
    exact (ih htail hlo' tail (i+1) hstep V hvhi hvlo hvbound).mono le_rfl
      (fun _ hrep hrow => reach_extend hb (hlo b (by simp)) head hrow hrep)

#print axioms force_box_aux

/-- An enhanced version of FullBox.controls. The range, size of each
control set, and number of control sets are the original ones. -/
theorem controls {zone : ℕ → Prop} {w h n T t : ℕ}
    (box : FullBox zone w h n) (hh : 2 ≤ h) (hw : width h T ≤ w)
    (ht : 0 < t) (htk : T = t^(h-1)) :
    Forces (LargeControl T (h-1) zone) ((4*T+1)^(t*(h-1)))
      (fun D => ∃ l, Represents {x | x ∈ D ∧ zone x} h n l ∧ l.Nodup) := by
  obtain ⟨l,hl,hs,hm⟩ := box
  let r := (l : Multiset ℕ).sort (· ≤ ·)
  have hr : r.length = h := by simpa [r] using hl
  have sn : r.sum = n := by
    unfold r
    rw [← Multiset.sum_coe, Multiset.sort_eq, Multiset.sum_coe, hs]
  have windows : ∀ b ∈ r, Window zone w b :=
    fun b hb => hm b ((Multiset.mem_sort _).mp hb)
  have ordered : r.Pairwise (· ≤ ·) := Multiset.sort_sorted _ _
  clear_value r
  cases r with
  | nil => simp at hr; omega
  | cons a bs =>
    obtain ⟨lead,tail⟩ := List.pairwise_cons.mp ordered
    rw [List.length_cons] at hr
    rw [List.sum_cons] at sn
    have ha := windows a (by simp)
    let e := 4*T
    let rows := stagger e e bs
    let k := bs.length
    have he : 0 < e := Nat.mul_pos (by decide) (htk.symm ▸ pow_pos ht (h-1))
    have hk : k = h-1 := by unfold k; omega
    have len : rows.length = k := len_stagger e e bs
    have bound : k*(e+e*k) + e*k ≤ w := by
      have eq : h = k+1 := hr.symm
      calc
        _ ≤ e*(k+1)*(k+1) := by
          rw [show e*(k+1)*(k+1) = k*(e+e*k)+e*k+e by ring]
          omega
        _ = e*h*h := by rw [← eq]
        _ ≤ width h T := by
          unfold width e
          apply Nat.mul_le_mul_right
          rw [show 4*T*h = 4*(h*T) by ring, Nat.mul_succ h T]
          omega
        _ ≤ w := hw
    have hkpos : 0 < k := by omega
    have room : e+e*k ≤ w := (Nat.le_mul_of_pos_left _ hkpos).trans (by omega)
    obtain ⟨slo,shi⟩ := stagger_sum e e bs
    change bs.sum ≤ rows.sum at slo
    change rows.sum ≤ bs.sum + k*(e+e*k) at shi
    let back := a - (rows.sum - bs.sum)
    have low : e*k ≤ back := by
      have := ha.1
      unfold back
      omega
    have htgt : rows.sum + back = n := by
      have := ha.1
      unfold back
      omega
    have zlast : ∀ u ≤ e*k, zone (back-u) := by
      intro u hu
      apply ha.2
      · unfold back; omega
      · unfold back; omega
    have zrow : ∀ b ∈ rows, ∀ v < e, zone (b+v) := by
      intro b hb v hv
      obtain ⟨c,hc,lo,hi⟩ := stagger_mem e e hb
      change b+e ≤ c+e+e*k at hi
      apply (windows c (List.mem_cons_of_mem a hc)).2 <;> omega
    have front : ∀ b ∈ rows, back < b := by
      intro b hb
      obtain ⟨c,hc,lo,_⟩ := stagger_mem e e hb
      have := lead c hc
      unfold back
      omega
    have hf := force_box_aux (k := k) (a := back) ht (show T = t^k by rw [hk]; exact htk)
      low zlast rows zrow front (stagger_spaced e e tail) 0 (by omega) {0}
      (by simp) (by simp) (by simp)
    rw [len, hk] at hf
    apply hf.mono le_rfl
    rintro D ⟨u,hu,q,hq,hz,hsm,nd,_⟩
    have hu' : u = 0 := mem_singleton.mp hu
    have hqs : q.sum = n := by omega
    refine ⟨q,⟨?_,hqs,hz⟩,nd⟩
    omega

#print axioms controls
end DisjointBasis.Strict

/-! ## StrictStage -/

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

/-! ## StrictEffective -/

/-!
This search requires distinct terms in the forcing test. It uses the same
integer start, candidate enumeration and computable bounds as Effective.
It defines a new witness. No equality with the earlier witness is assumed.
-/

namespace DisjointBasis.Strict
open Finset IntegerChoice
open DisjointBasis.Effective (words mem_words Candidate choices mem_subsets
  Shield shield_iff Many many_iff Safe safe_iff small sandwich large_compatible small_compatible)

def Force (G : Family) (c h n cutoff : ℕ) : Prop :=
  ∀ D ∈ (range c).powerset, (∀ S ∈ G, ∃ x ∈ S, x ∈ D) →
    ∃ l ∈ words n h, l.length = h ∧ l.sum = n ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ D ∧ cutoff ≤ x

instance (G : Family) (c h n cutoff : ℕ) : Decidable (Force G c h n cutoff) := by
  unfold Force
  infer_instance

theorem force_iff {G : Family} {c h n cutoff : ℕ} (hg : ∀ S ∈ G, ∀ x ∈ S, x < c) :
    Force G c h n cutoff ↔ ForcesDistinct G h n cutoff := by
  constructor
  · intro hf D hd
    classical
    let d := (range c).filter (· ∈ D)
    have hit : ∀ S ∈ G, ∃ x ∈ S, x ∈ d := by
      intro S hs
      obtain ⟨x,hx,hy⟩ := hd S hs
      exact ⟨x,hx,mem_filter.mpr ⟨mem_range.mpr (hg S hs x hx),hy⟩⟩
    obtain ⟨l,_,hl,hs,nd,hm⟩ := hf d (mem_powerset.mpr (filter_subset _ _)) hit
    exact ⟨l,⟨hl,hs,fun x hx => ⟨(mem_filter.mp (hm x hx).1).2,(hm x hx).2⟩⟩,nd⟩
  · intro hf D _ hd
    obtain ⟨l,⟨hl,he,hm⟩,nd⟩ := hf D hd
    exact ⟨l,mem_words hl.le he.le,hl,he,nd,hm⟩

def Test (h a : ℕ) (F : Family) (q : Candidate) : Prop :=
  let b := jump a
  let c := jump b
  (∀ x ∈ q.1, floorAt h b ≤ x ∧ x < c) ∧
  (∀ S ∈ F, Shield q.1 S b h) ∧
  Valid h b (mass h b) q.2 ∧
  (∀ S ∈ q.2, ∀ x ∈ S, x ∈ q.1) ∧
  ∀ n ∈ range c, b ≤ n → Many (small q.1 F) h n (mass h a) ∧
    (Force q.2 c h n (floorAt h b) ∨ Safe q.1 b h n (safeAt h a))

instance (h a : ℕ) (F : Family) (q : Candidate) : Decidable (Test h a F q) := by
  unfold Test Valid LargeControl
  infer_instance

theorem test_iff {h a : ℕ} {F : Family} {q : Candidate}
    (hh : 3 ≤ h) (v : Valid h a (mass h a) F) :
    Test h a F q ↔ StrongStage h a (mass h a) (mass h (jump a)) F q.2 q.1 := by
  have lo (S) (hs : S ∈ F) : ∀ x ∈ S, x < jump a := fun x hx => ((v.2 S hs).2 x hx).2
  constructor
  · rintro ⟨hb,hp,hg,ho,hn⟩
    refine ⟨fun x hx => hb x hx, ?_, hg, ho, ?_⟩
    · intro A hc S hs
      obtain ⟨y,hy,protect⟩ := (shield_iff (by omega) (lo S hs)).mp (hp S hs)
      exact ⟨y,hy,fun l hl he ha => protect l hl he (fun x hx => (sandwich hc).2 (ha x hx))⟩
    · intro n hl hu A hc
      obtain ⟨many,other⟩ := hn n (mem_range.mpr hu) hl
      obtain ⟨m,hm,pack⟩ := many_iff.mp many
      refine ⟨⟨m,hm,pack.mono (sandwich hc).1 le_rfl⟩,?_⟩
      rcases other with hf | hs
      · exact Or.inl ((force_iff (fun S he x hx => ((hg.2 S he).2 x hx).2)).mp hf)
      · exact Or.inr (fun l ht he ha => safe_iff.mp hs l ht he (fun x hx => (sandwich hc).2 (ha x hx)))
  · intro st
    refine ⟨fun x hx => st.bounds x hx, ?_, st.valid, st.own, ?_⟩
    · exact fun S hs => (shield_iff (by omega) (lo S hs)).mpr
        (st.incoming _ (large_compatible v q.1) S hs)
    · intro n hu hl
      have up := mem_range.mp hu
      have hm := (st.handle n hl up _ (small_compatible v q.1)).1
      have ho := (st.handle n hl up _ (large_compatible v q.1)).2
      exact ⟨many_iff.mpr hm, ho.imp
        (force_iff (fun S he x hx => ((st.valid.2 S he).2 x hx).2)).mpr safe_iff.mpr⟩

/-- The fallback is unreachable for every stage used below. -/
def select (h a : ℕ) (F : Family) : Candidate :=
  ((choices a).find? fun q => decide (Test h a F q)).getD (∅,∅)

theorem select_spec {h a : ℕ} {F : Family} (hh : 3 ≤ h) (ha : start h ≤ a)
    (v : Valid h a (mass h a) F) :
    StrongStage h a (mass h a) (mass h (jump a)) F (select h a F).2 (select h a F).1 := by
  obtain ⟨B,G,st⟩ := strong_step hh ha v
  have found : ∃ q ∈ choices a, Test h a F q := by
    classical
    let C := (range (jump (jump a))).filter (· ∈ B)
    have eq : (C : Set ℕ) = B := by
      ext x
      exact ⟨fun hx => (mem_filter.mp hx).2,fun hx =>
        mem_filter.mpr ⟨mem_range.mpr (st.bounds x hx).2,hx⟩⟩
    refine ⟨(C,G),List.mem_product.mpr ⟨?_,?_⟩,(test_iff hh v).mpr ?_⟩
    · exact mem_subsets (fun x hx => List.mem_range.mpr (mem_range.mp (mem_filter.mp hx).1))
    · exact mem_subsets (fun S hs => mem_subsets (fun x hx =>
        List.mem_range.mpr ((st.valid.2 S hs).2 x hx).2))
    · change StrongStage h a _ _ F G (C : Set ℕ)
      rwa [eq]
  apply (test_iff hh v).mp
  unfold select
  cases he : (choices a).find? (fun q => decide (Test h a F q)) with
  | none =>
    obtain ⟨q,hq,hg⟩ := found
    exact (List.find?_eq_none.mp he q hq (decide_eq_true hg)).elim
  | some q =>
    have picked : decide (Test h a F q) = true := List.find?_some (p := fun p => decide (Test h a F p)) he
    exact of_decide_eq_true picked

def state (h i : ℕ) : ℕ × Family :=
  Nat.rec (motive := fun _ => ℕ × Family) (start h,∅)
    (fun _ p => (jump p.1,(select h p.1 p.2).2)) i

def block (h i : ℕ) := (select h (state h i).1 (state h i).2).1

theorem invariant {h : ℕ} (hh : 3 ≤ h) (i : ℕ) :
    start h ≤ (state h i).1 ∧
    Valid h (state h i).1 (mass h (state h i).1) (state h i).2 := by
  induction i with
  | zero => exact ⟨le_rfl,by simp [state,Valid]⟩
  | succ i ih => exact ⟨ih.1.trans (le_jump _),(select_spec hh ih.1 ih.2).valid⟩

def run {h : ℕ} (hh : 3 ≤ h) : Run h (mass h) where
  a i := (state h i).1
  F i := (state h i).2
  B i := block h i
  big i := le_trans (by have := start_big h; omega : 300*h ≤ start h) (invariant hh i).1
  first := rfl
  next _ := rfl
  stage i := (select_spec hh (invariant hh i).1 (invariant hh i).2).forget

/-- The decisions for all candidates and the iteration are by finite search.
The bound excludes all later blocks using their left endpoints. -/
def member (h n : ℕ) : Bool :=
  decide (floorAt h (jump (start h)) ≤ n) &&
    (List.range ((n+1)*(100*h))).any (fun i => decide (n ∈ block h i))

theorem membership {h : ℕ} (hh : 3 ≤ h) (n : ℕ) :
    member h n = true ↔ n ∈ (run hh).union := by
  simp only [member,Bool.and_eq_true,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨_,i,_,hx⟩
    exact ⟨i,hx⟩
  · rintro ⟨i,hx⟩
    have hi : i ≤ (run hh).a i := (run hh).growing (by omega) |>.id_le i
    have hl := ((run hh).stage i).bounds n hx
    have hu : jump ((run hh).a i) < (n+1)*(100*h) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < 100*h)).mp (Nat.lt_succ_of_le hl.1)
    have hb : start h ≤ (run hh).a i := (invariant hh i).1
    exact ⟨(Nat.div_le_div_right (jump_mono hb)).trans hl.1,i,(hi.trans (le_jump _)).trans_lt hu,hx⟩

theorem effective_counterexample (h : ℕ) (hh : 3 ≤ h) :
    Counterexample {n : ℕ | member h n = true} h := by
  have he : {n : ℕ | member h n = true} = (run hh).union := Set.ext (membership hh)
  rw [he]
  exact every_run hh _

#print axioms test_iff
#print axioms select_spec
#print axioms membership
#print axioms effective_counterexample
end DisjointBasis.Strict

/-! ## StrictDeletion -/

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

/-! ## StrictMain -/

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

/-! ## ReviewProbe.lean -/

/-!
Independent review probe for the strict extension (audits/strict-review).

It loads the compiled strict modules and the compiled original modules
read-only and derives consequences in the conventions of Erdős, Nathanson and
Tetali, Acta Arith. 69 (1995):
* p. 243 `r'_A(n)`: strict representations `0 < a₁ < ⋯ < a_k`, counted here
  as k-element finite sets of positive elements of A with sum n;
* p. 243 strict and ordinary asymptotic bases of order k, with exactly k terms;
* pp. 243–244 minimality: removing any single element destroys the property.
It also checks the order of the quantifiers on P, the growth clause shared with
the frozen theorem, and two small kernel decisions of the new finite search.
-/

namespace StrictReview
open DisjointBasis

/-- The new witness. -/
def A (h : ℕ) : Set ℕ := {n : ℕ | Strict.member h n = true}

theorem nodup_sum {u : Multiset ℕ} (hu : u.Nodup) : u.toFinset.sum id = u.sum := by
  rw [← Finset.sum_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hu]

/-! ## 1. Strict counts (ENT95 p. 243, the hypothesis on p. 257) -/

/-- `r'_A(n)`: k-element sets of positive elements of A with sum n. -/
def strictCount (h n : ℕ) : ℕ :=
  (((Finset.range (n+1)).powersetCard h).filter
    (fun s => s.sum id = n ∧ ∀ x ∈ s, 0 < x ∧ Strict.member h x = true)).card

/-- The strict count beats every multiple of log n, with strict inequality. -/
theorem strict_counts (h : ℕ) (hh : 3 ≤ h) :
    ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, C * Real.log n < (strictCount h n : ℝ) := by
  intro C hC
  obtain ⟨-, h0, -, pack⟩ := Strict.quantitative h hh
  obtain ⟨N, hN⟩ := pack (2*C) (by positivity)
  refine ⟨max N 2, fun n hn => ?_⟩
  obtain ⟨F, -, hlog, hval, -⟩ := hN n ((le_max_left _ _).trans hn)
  have hle : F.card ≤ strictCount h n := by
    unfold strictCount
    refine Finset.card_le_card_of_injOn (fun u => u.toFinset) ?_ ?_
    · intro u hu
      obtain ⟨hc, hs, hnd, hm⟩ := hval u (Finset.mem_coe.mp hu)
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro x hx
        rw [Multiset.mem_toFinset] at hx
        have := Multiset.le_sum_of_mem hx
        rw [Finset.mem_range]
        omega
      · rw [Multiset.toFinset_card_of_nodup hnd, hc]
      · rw [nodup_sum hnd, hs]
      · intro x hx
        have hxA := hm x (Multiset.mem_toFinset.mp hx)
        exact ⟨Nat.pos_of_ne_zero fun e => h0 (e ▸ hxA), hxA⟩
    · intro u hu v hv he
      have hnu := (hval u (Finset.mem_coe.mp hu)).2.2.1
      have hnv := (hval v (Finset.mem_coe.mp hv)).2.2.1
      have e : u.toFinset.val = v.toFinset.val := congrArg Finset.val he
      rwa [Multiset.toFinset_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnu,
        Multiset.dedup_eq_self.mpr hnv] at e
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hpos : 0 < Real.log n := Real.log_pos hn1
  have hcast : (F.card : ℝ) ≤ strictCount h n := by exact_mod_cast hle
  nlinarith [mul_pos hC hpos]

/-! ## 2. Strict bases and minimality (ENT95 pp. 243–244) -/

/-- Strict asymptotic basis of order k: k distinct positive summands from D. -/
def StrictBasis (D : Set ℕ) (k : ℕ) : Prop :=
  ∃ n₁ : ℕ, ∀ n ≥ n₁, ∃ s : Finset ℕ, s.card = k ∧ s.sum id = n ∧ ∀ x ∈ s, 0 < x ∧ x ∈ D

/-- Minimal strict basis: removing any one element destroys the property. -/
def MinimalStrict (D : Set ℕ) (k : ℕ) : Prop :=
  StrictBasis D k ∧ ∀ a ∈ D, ¬ StrictBasis (D \ {a}) k

theorem ent95_strict (h : ℕ) (hh : 3 ≤ h) :
    StrictBasis (A h) h ∧ ¬ ∃ D ⊆ A h, MinimalStrict D h := by
  obtain ⟨-, h0, -, -⟩ := Strict.quantitative h hh
  obtain ⟨hb, hdel, -⟩ := Strict.no_minimal_strict h hh
  have conv : ∀ D : Set ℕ, D ⊆ A h → ∀ N : ℕ, (∀ n ≥ N, ∃ u : Multiset ℕ, h ≤ u.card ∧
      u.card ≤ h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ D) → StrictBasis D h := by
    intro D hD N hN
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨u, h1, h2, hs, hnd, hm⟩ := hN n hn
    refine ⟨u.toFinset, ?_, ?_, fun x hx => ?_⟩
    · rw [Multiset.toFinset_card_of_nodup hnd]; omega
    · rw [nodup_sum hnd, hs]
    · have hxD := hm x (Multiset.mem_toFinset.mp hx)
      exact ⟨Nat.pos_of_ne_zero fun e => h0 (e ▸ hD hxD), hxD⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨N, hN⟩ := hb
    exact conv _ subset_rfl N hN
  · rintro ⟨D, hD, ⟨N, hN⟩, hmin⟩
    obtain ⟨s, hs, -, hm⟩ := hN N le_rfl
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    have haD := (hm a ha).2
    have hfin : (D \ {n : ℕ | Strict.member h n = true}).Finite :=
      Set.finite_empty.subset (fun x hx => (hx.2 (hD hx.1)).elim)
    have short : ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ, 1 ≤ u.card ∧ u.card ≤ h ∧
        u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ D := by
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨t, ht, hts, htm⟩ := hN n hn
      exact ⟨t.val, show 1 ≤ t.card by omega, show t.card ≤ h by omega,
        (Finset.sum_val t).trans hts, t.nodup, fun x hx => (htm x hx).2⟩
    obtain ⟨M, hM⟩ := hdel D hfin short {a} (Set.finite_singleton a)
    exact hmin a haD (conv (D \ {a}) (fun x hx => hD hx.1) M hM)

/-! ## 3. Ordinary bases with nondecreasing tuples (ENT95 p. 243), same set -/

def OrdinaryBasis (D : Set ℕ) (k : ℕ) : Prop :=
  ∃ n₁ : ℕ, ∀ n ≥ n₁, ∃ l : List ℕ, l.length = k ∧ l.Pairwise (· ≤ ·) ∧ l.sum = n ∧
    ∀ x ∈ l, 0 < x ∧ x ∈ D

def MinimalOrdinary (D : Set ℕ) (k : ℕ) : Prop :=
  OrdinaryBasis D k ∧ ∀ a ∈ D, ¬ OrdinaryBasis (D \ {a}) k

theorem ent95_ordinary (h : ℕ) (hh : 3 ≤ h) :
    OrdinaryBasis (A h) h ∧ ¬ ∃ D ⊆ A h, MinimalOrdinary D h := by
  obtain ⟨-, h0, -, -⟩ := Strict.quantitative h hh
  obtain ⟨hb, hdel, -⟩ := Strict.every_rule h hh (fun _ => True) (fun _ _ _ => trivial)
  have conv : ∀ D : Set ℕ, D ⊆ A h → ∀ N : ℕ, (∀ n ≥ N, ∃ u : Multiset ℕ, h ≤ u.card ∧
      u.card ≤ h ∧ u.sum = n ∧ True ∧ ∀ x ∈ u, x ∈ D) → OrdinaryBasis D h := by
    intro D hD N hN
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨u, h1, h2, hs, -, hm⟩ := hN n hn
    refine ⟨u.sort (· ≤ ·), ?_, Multiset.sort_sorted _ u, ?_, fun x hx => ?_⟩
    · rw [Multiset.length_sort]; omega
    · rw [← Multiset.sum_coe, Multiset.sort_eq, hs]
    · have hxD := hm x ((Multiset.mem_sort _).mp hx)
      exact ⟨Nat.pos_of_ne_zero fun e => h0 (e ▸ hD hxD), hxD⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨N, hN⟩ := hb
    exact conv _ subset_rfl N hN
  · rintro ⟨D, hD, ⟨N, hN⟩, hmin⟩
    obtain ⟨l, hl, -, -, hm⟩ := hN N le_rfl
    obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (show 0 < l.length by omega)
    have haD := (hm a ha).2
    have hfin : (D \ {n : ℕ | Strict.member h n = true}).Finite :=
      Set.finite_empty.subset (fun x hx => (hx.2 (hD hx.1)).elim)
    have short : ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ, 1 ≤ u.card ∧ u.card ≤ h ∧
        u.sum = n ∧ True ∧ ∀ x ∈ u, x ∈ D := by
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨q, hq, -, hqs, hqm⟩ := hN n hn
      exact ⟨q, by rw [Multiset.coe_card]; omega, by rw [Multiset.coe_card]; omega,
        by rw [Multiset.sum_coe]; exact hqs, trivial,
        fun x hx => (hqm x (Multiset.mem_coe.mp hx)).2⟩
    obtain ⟨M, hM⟩ := hdel D hfin short {a} (Set.finite_singleton a)
    exact hmin a haD (conv (D \ {a}) (fun x hx => hD hx.1) M hM)

/-! ## 4. One set before every rule P (order of quantifiers) -/

theorem one_set_all_rules (h : ℕ) (hh : 3 ≤ h) :
    ∃ S : Set ℕ, (∀ x ∈ S, 0 < x) ∧ ∀ P : Multiset ℕ → Prop,
      (∀ u, u.card = h → u.Nodup → P u) →
      ∀ D : Set ℕ, (D \ S).Finite →
        (∃ N, ∀ n ≥ N, ∃ u : Multiset ℕ, 1 ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧ P u ∧
          ∀ x ∈ u, x ∈ D) →
        ∀ F : Set ℕ, F.Finite →
          ∃ N, ∀ n ≥ N, ∃ u : Multiset ℕ, u.card = h ∧ u.sum = n ∧ P u ∧
            ∀ x ∈ u, x ∈ D \ F := by
  refine ⟨A h, ?_, fun P hP D hD hb F hF => ?_⟩
  · obtain ⟨-, h0, -, -⟩ := Strict.quantitative h hh
    intro x hx
    exact Nat.pos_of_ne_zero fun e => h0 (e ▸ hx)
  · obtain ⟨-, hdel, -⟩ := Strict.every_rule h hh P hP
    obtain ⟨N, hN⟩ := hdel D hD hb F hF
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨u, h1, h2, rest⟩ := hN n hn
    exact ⟨u, le_antisymm h2 h1, rest⟩

/-- An intermediate rule: each summand at most twice. -/
theorem at_most_twice (h : ℕ) (hh : 3 ≤ h) (D : Set ℕ) (hD : (D \ A h).Finite)
    (hb : ∃ N, ∀ n ≥ N, ∃ u : Multiset ℕ, 1 ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧
      (∀ x ∈ u, u.count x ≤ 2) ∧ ∀ x ∈ u, x ∈ D)
    (F : Set ℕ) (hF : F.Finite) :
    ∃ N, ∀ n ≥ N, ∃ u : Multiset ℕ, h ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧
      (∀ x ∈ u, u.count x ≤ 2) ∧ ∀ x ∈ u, x ∈ D \ F := by
  obtain ⟨-, hdel, -⟩ := Strict.every_rule h hh (fun u => ∀ x ∈ u, u.count x ≤ 2)
    (fun _ _ hn x _ => (Multiset.nodup_iff_count_le_one.mp hn x).trans (by norm_num))
  exact hdel D hD hb F hF

/-- ENT95's strict rule also forbids the summand 0, so it is not literally an
admissible P: it rejects distinct h-multisets containing 0. For finite
enlargements of A that contain 0, the deletion result still follows by
applying every_rule to D \ {0} with P = Nodup. -/
theorem positive_strict_rule (h : ℕ) (hh : 3 ≤ h) (D : Set ℕ) (hD : (D \ A h).Finite)
    (hb : ∃ N, ∀ n ≥ N, ∃ u : Multiset ℕ, 1 ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧
      (u.Nodup ∧ 0 ∉ u) ∧ ∀ x ∈ u, x ∈ D)
    (F : Set ℕ) (hF : F.Finite) :
    ∃ N, ∀ n ≥ N, ∃ u : Multiset ℕ, h ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧
      (u.Nodup ∧ 0 ∉ u) ∧ ∀ x ∈ u, x ∈ D \ F := by
  obtain ⟨-, hdel, -⟩ := Strict.every_rule h hh Multiset.Nodup (fun _ _ nd => nd)
  have hD' : ((D \ {0}) \ A h).Finite := hD.subset (fun x hx => ⟨hx.1.1, hx.2⟩)
  obtain ⟨N, hN⟩ := hb
  have hb' : ∃ N, ∀ n ≥ N, ∃ u : Multiset ℕ, 1 ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧
      u.Nodup ∧ ∀ x ∈ u, x ∈ D \ {0} := by
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨u, h1, h2, hs, ⟨hnd, h0⟩, hm⟩ := hN n hn
    exact ⟨u, h1, h2, hs, hnd, fun x hx => ⟨hm x hx, fun e => h0 (e ▸ hx)⟩⟩
  obtain ⟨M, hM⟩ := hdel (D \ {0}) hD' hb' F hF
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨u, h1, h2, hs, hnd, hm⟩ := hM n hn
  exact ⟨u, h1, h2, hs, ⟨hnd, fun h0 => (hm 0 h0).1.2 rfl⟩,
    fun x hx => ⟨(hm x hx).1.1, (hm x hx).2⟩⟩

/-! ## 5. Same growth clause as the frozen theorem -/

def Growth (S : Set ℕ) (h : ℕ) : Prop :=
  let k := h-1
  let c : ℝ := ((14400 * (1 + (k:ℝ) * (5 + k)))^k)⁻¹
  S.Infinite ∧ 0 ∉ S ∧ 0 < c ∧
    (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∃ F : Finset (Multiset ℕ),
      c * (Real.log n / Real.log (Real.log n))^k ≤ (F.card : ℝ) ∧
      C * Real.log n ≤ (F.card : ℝ) ∧
      (∀ u ∈ F, u.card = h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ S) ∧
      ∀ u ∈ F, ∀ v ∈ F, ∀ x ∈ u, x ∈ v → u = v)

theorem growth_new (h : ℕ) (hh : 3 ≤ h) : Growth (A h) h := Strict.quantitative h hh

theorem growth_frozen (h : ℕ) (hh : 3 ≤ h) : Growth {n | Effective.member h n = true} h := by
  obtain ⟨h1, h2, -, h4, h5, -⟩ := Effective.manuscript h hh
  exact ⟨h1, h2, h4, h5⟩

/-- The whole frozen Theorem 1 (Effective.manuscript) with the set abstracted. -/
def Manuscript (S : Set ℕ) (h : ℕ) : Prop :=
  let k := h-1
  let c : ℝ := ((14400 * (1 + (k:ℝ) * (5 + k)))^k)⁻¹
  let exactH := fun D : Set ℕ =>
    ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ,
      u.card = h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ D
  let atMostH := fun D : Set ℕ =>
    ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ,
      1 ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ D
  S.Infinite ∧ 0 ∉ S ∧ exactH S ∧ 0 < c ∧
    (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∃ F : Finset (Multiset ℕ),
      c * (Real.log n / Real.log (Real.log n))^k ≤ (F.card : ℝ) ∧
      C * Real.log n ≤ (F.card : ℝ) ∧
      (∀ u ∈ F, u.card = h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ S) ∧
      ∀ u ∈ F, ∀ v ∈ F, ∀ x ∈ u, x ∈ v → u = v) ∧
    ∀ D : Set ℕ, (D \ S).Finite → atMostH D → ∀ E : Set ℕ, E.Finite → exactH (D \ E)

/-- Shape check: the frozen theorem is exactly this statement for the old set. -/
theorem manuscript_frozen (h : ℕ) (hh : 3 ≤ h) :
    Manuscript {n | Effective.member h n = true} h := Effective.manuscript h hh

/-- The new set satisfies the entire frozen statement as well (P = True). -/
theorem manuscript_new (h : ℕ) (hh : 3 ≤ h) : Manuscript (A h) h := by
  obtain ⟨h1, h2, h3, h4⟩ := Strict.quantitative h hh
  obtain ⟨hb, hdel, -⟩ := Strict.every_rule h hh (fun _ => True) (fun _ _ _ => trivial)
  refine ⟨h1, h2, ?_, h3, h4, ?_⟩
  · obtain ⟨N, hN⟩ := hb
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨u, a1, a2, a3, -, a5⟩ := hN n hn
    exact ⟨u, le_antisymm a2 a1, a3, a5⟩
  · rintro D hD ⟨N, hN⟩ E hE
    have hb' : ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ, 1 ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧
        True ∧ ∀ x ∈ u, x ∈ D := by
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨u, a1, a2, a3, a5⟩ := hN n hn
      exact ⟨u, a1, a2, a3, trivial, a5⟩
    obtain ⟨M, hM⟩ := hdel D hD hb' E hE
    refine ⟨M, fun n hn => ?_⟩
    obtain ⟨u, a1, a2, a3, -, a5⟩ := hM n hn
    exact ⟨u, le_antisymm a2 a1, a3, a5⟩

/-! ## 6. Kernel decisions of the finite search -/

/-- With the single requirement {1}, the old search accepts 2 = 1+1 ... -/
theorem old_force_accepts : Effective.Force ({{1}} : Family) 2 2 2 0 := by decide
/-- ... and the new search rejects it, since the two terms must be distinct. -/
theorem new_force_rejects : ¬ Strict.Force ({{1}} : Family) 2 2 2 0 := by decide
/-- The new search accepts 3 = 1+2 when both {1} and {2} must be met. -/
theorem new_force_accepts : Strict.Force ({{1}, {2}} : Family) 3 2 3 0 := by decide
/-- Small integers lie below the first cutoff. -/
theorem member_small : Strict.member 3 5 = false := by decide
/-- Staggered row starts for sorted centers 10, 10, 12 with e = 4. -/
theorem stagger_example : Strict.stagger 4 4 [10, 10, 12] = [14, 18, 24] := by decide
/-- A toy run of the whole new stage test at a = 1 (b = c = 1), which evaluates
the Shield search for one incoming set. Larger a are out of reach. -/
theorem toy_test : Strict.Test 3 1 ({{0}} : Family) (∅, ∅) := by decide
/-- The first candidate of the enumeration is selected in the toy case. -/
theorem toy_select : Strict.select 3 1 ({{0}} : Family) = (∅, ∅) := by decide

end StrictReview

set_option pp.fullNames true in
#check @DisjointBasis.Strict.every_rule
set_option pp.fullNames true in
#print DisjointBasis.Strict.Test
set_option pp.fullNames true in
#check @DisjointBasis.Strict.quantitative
set_option pp.fullNames true in
#check @DisjointBasis.Strict.no_minimal_strict

#print axioms StrictReview.strict_counts
#print axioms StrictReview.ent95_strict
#print axioms StrictReview.ent95_ordinary
#print axioms StrictReview.one_set_all_rules
#print axioms StrictReview.at_most_twice
#print axioms StrictReview.growth_new
#print axioms StrictReview.growth_frozen
#print axioms StrictReview.old_force_accepts
#print axioms StrictReview.new_force_rejects
#print axioms StrictReview.new_force_accepts
#print axioms StrictReview.member_small
#print axioms StrictReview.stagger_example
#print axioms StrictReview.positive_strict_rule
#print axioms StrictReview.toy_test
#print axioms StrictReview.toy_select
#print axioms StrictReview.manuscript_frozen
#print axioms StrictReview.manuscript_new

/-! ## Robust.lean -/

/-!
An independent consequence of the two expanded statements of the supplement.
Delete even infinitely many terms if, on every sufficiently long initial
interval, the number removed is at most half the guaranteed disjoint count.
Also allow any finite additions. The rule and lower length cutoff may be
arbitrary as in the supplement. This file is not used by the construction.
-/
namespace DeletionTest
open Finset
variable {A B : Set ℕ} {h n lo : ℕ} {G : Finset (Multiset ℕ)}

/-- The retained strict family loses at most one member per deleted integer.
Only deletions up to n matter. -/
theorem retain (hg : DisjointBasis.Source.Family A h n G)
    (nd : ∀ u ∈ G, u.Nodup) (W : Finset ℕ)
    (gone : ∀ x ∈ A, x ≤ n → x ∉ B → x ∈ W) :
    ∃ R : Finset (Multiset ℕ), DisjointBasis.Source.Family B h n R ∧
      (∀ u ∈ R, u.Nodup) ∧ G.card ≤ R.card + W.card := by
  classical
  let ok := fun u : Multiset ℕ => ∀ x ∈ u, x ∈ B
  let R := G.filter ok
  let L := G.filter (fun u => ¬ ok u)
  have ht : DisjointBasis.Source.Family A h n L := by
    refine ⟨fun u hu => hg.1 u (mem_filter.mp hu).1, ?_⟩
    intro u hu v hv hn
    exact hg.2 (mem_filter.mp hu).1 (mem_filter.mp hv).1 hn
  have hl : L.card ≤ W.card := by
    apply ht.bound W
    intro u hu
    obtain ⟨_,hs,hm⟩ := ht.1 u hu
    have hmiss : ¬∀ x ∈ u, x ∈ B := (mem_filter.mp hu).2
    push_neg at hmiss
    obtain ⟨x,hx,hxb⟩ := hmiss
    exact ⟨x,hx,gone x (hm x hx) ((Multiset.le_sum_of_mem hx).trans_eq hs) hxb⟩
  refine ⟨R,⟨?_,?_⟩,fun u hu => nd u (mem_filter.mp hu).1,?_⟩
  · intro u hu
    obtain ⟨hu,hb⟩ := mem_filter.mp hu
    exact ⟨(hg.1 u hu).1,(hg.1 u hu).2.1,hb⟩
  · intro u hu v hv hn
    exact hg.2 (mem_filter.mp hu).1 (mem_filter.mp hv).1 hn
  · exact (G.filter_card_add_filter_neg_card_eq_card ok).symm.le.trans (Nat.add_le_add_left hl _)

def accepted (P : Multiset ℕ → Prop) (B : Set ℕ) (lo h n : ℕ)
    (R : Finset (Multiset ℕ)) : Prop :=
  (∀ u ∈ R, lo ≤ u.card ∧ u.card ≤ h ∧ u.sum = n ∧ P u ∧ ∀ x ∈ u, x ∈ B) ∧
    (R : Set (Multiset ℕ)).PairwiseDisjoint Multiset.toFinset

/-- The comparison applies even to mixed-length families. -/
theorem hit_bound (hp : 0 < h) (hl : lo ≤ h)
    (P : Multiset ℕ → Prop) (acc : ∀ u, u.card = h → u.Nodup → P u)
    (hg : DisjointBasis.Source.Family B h n G) (nd : ∀ u ∈ G, u.Nodup)
    {R : Finset (Multiset ℕ)} (hr : accepted P B lo h n R)
    (maximal : ∀ S, R ⊆ S → accepted P B lo h n S → S = R) :
    G.card ≤ R.card * h := by
  classical
  refine (hg.bound (R.biUnion Multiset.toFinset) ?_).trans
    (card_biUnion_le_card_mul _ _ _ fun v hv =>
      v.toFinset_card_le.trans (hr.1 v hv).2.1)
  intro u hu
  obtain ⟨he,hs,hm⟩ := hg.1 u hu
  by_contra miss
  have free : ∀ v ∈ R, Disjoint u.toFinset v.toFinset := by
    intro v hv
    exact disjoint_left.mpr fun {x} hx hy =>
      miss ⟨x,Multiset.mem_toFinset.mp hx,mem_biUnion.mpr ⟨v,hv,hy⟩⟩
  have ok : accepted P B lo h n (insert u R) := by
    constructor
    · intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact ⟨hl.trans he.ge,he.le,hs,acc _ he (nd _ hu),hm⟩
      · exact hr.1 _ h
    · intro v hv w hw hne
      rcases mem_insert.mp hv with rfl|hv' <;> rcases mem_insert.mp hw with rfl|hw'
      · exact (hne rfl).elim
      · exact free _ hw'
      · exact (free _ hv').symm
      · exact hr.2 hv' hw' hne
  have inside : u ∈ R := (maximal _ (subset_insert _ _) ok) ▸ mem_insert_self _ _
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (hp.trans_eq he.symm)
  exact miss ⟨x,hx,mem_biUnion.mpr ⟨u,inside,Multiset.mem_toFinset.mpr hx⟩⟩

/-- The maximum is attained. No positivity assumption on the summands is needed. -/
theorem largest (P : Multiset ℕ → Prop) (B : Set ℕ) (lo h n : ℕ) (hl : 1 ≤ lo) :
    ∃ R, accepted P B lo h n R ∧
      (∀ S, accepted P B lo h n S → S.card ≤ R.card) ∧
      ∀ S, R ⊆ S → accepted P B lo h n S → S = R := by
  classical
  let sizes := {m : ℕ | ∃ R, accepted P B lo h n R ∧ R.card = m}
  have emp : 0 ∈ sizes :=
    ⟨∅, ⟨by simp, by intro v hv; exact (notMem_empty _ hv).elim⟩, rfl⟩
  have bdd : BddAbove sizes := by
    refine ⟨n+1,?_⟩
    rintro m ⟨F,hf,rfl⟩
    have pick : ∀ u : Multiset ℕ, ∃ x, u ∈ F → x ∈ u ∧ x ∈ range (n+1) := by
      intro u
      by_cases hu : u ∈ F
      · obtain ⟨he,_,hs,_⟩ := hf.1 u hu
        obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (hl.trans he)
        have hle : x ≤ n := (Multiset.le_sum_of_mem hx).trans_eq hs
        exact ⟨x,fun _ => ⟨hx,mem_range.mpr (Nat.lt_succ_of_le hle)⟩⟩
      · exact ⟨0,fun h => (hu h).elim⟩
    choose p hp using pick
    rw [← card_range (n+1)]
    apply card_le_card_of_injOn p (fun u hu => (hp u hu).2)
    intro u hu v hv he
    by_contra hne
    have hdis : Disjoint u.toFinset v.toFinset := hf.2 hu hv hne
    exact disjoint_left.mp hdis (Multiset.mem_toFinset.mpr (hp u hu).1)
      (Multiset.mem_toFinset.mpr (he.symm ▸ (hp v hv).1))
  obtain ⟨R,hh,eq⟩ := Nat.sSup_mem ⟨0,emp⟩ bdd
  have maxR : ∀ S, accepted P B lo h n S → S.card ≤ R.card := by
    intro S hs
    rw [eq]
    exact le_csSup bdd ⟨S,hs,rfl⟩
  exact ⟨R,hh,maxR,fun S hsub hs => (eq_of_subset_of_card_le hsub (maxR _ hs)).symm⟩

/-- The bound is simultaneous over rules and cutoffs. Even the deleted
values in [0,n] can depend on n. No upper bound on the number of additions
is needed for this count. -/
theorem packing_after_deletions (h : ℕ) (hh : 3 ≤ h) :
    let A := {x : ℕ | DisjointBasis.Strict.member h x = true}
    let k := h-1
    let c : ℝ := ((14400 * (1 + (k:ℝ) * (5 + k)))^k)⁻¹
    let r := fun n : ℕ => c * (Real.log n / Real.log (Real.log n))^k
    ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∀ B : Set ℕ, ∀ W : Finset ℕ,
      (∀ x ∈ A, x ≤ n → x ∉ B → x ∈ W) → 2 * (W.card : ℝ) ≤ r n →
      ∃ G : Finset (Multiset ℕ),
        DisjointBasis.Source.Family B h n G ∧ (∀ u ∈ G, u.Nodup) ∧
        r n ≤ (G.card : ℝ) + W.card ∧ (0 < G.card) ∧ C * Real.log n ≤ (G.card : ℝ) ∧
        ∀ P : Multiset ℕ → Prop, (∀ u, u.card = h → u.Nodup → P u) →
          ∀ lo, 1 ≤ lo → lo ≤ h →
          (∃ R, accepted P B lo h n R ∧ ∀ S, accepted P B lo h n S → S.card ≤ R.card) ∧
          ∀ R, accepted P B lo h n R →
            (∀ S, R ⊆ S → accepted P B lo h n S → S = R) →
             C * Real.log n ≤ (R.card : ℝ) ∧
             r n ≤ (R.card : ℝ) * h + W.card := by
  intro A k c r C hC
  have hp : 0 < h := by omega
  have hp' : 0 < (h : ℝ) := by exact_mod_cast hp
  obtain ⟨_,_,_,pack⟩ := DisjointBasis.Strict.quantitative h hh
  obtain ⟨N,hN⟩ := pack (2 * C * h) (by positivity)
  refine ⟨max 2 N,fun n hn B W gone small => ?_⟩
  obtain ⟨F,hq,hbig,hval,disj⟩ := hN n ((le_max_right _ _).trans hn)
  have hf : DisjointBasis.Source.Family A h n F := by
    refine ⟨fun u hu => ⟨(hval u hu).1,(hval u hu).2.1,(hval u hu).2.2.2⟩,?_⟩
    intro u hu v hv hne
    exact disjoint_left.mpr fun {x} hxu hxv =>
      hne (disj u hu v hv x (Multiset.mem_toFinset.mp hxu) (Multiset.mem_toFinset.mp hxv))
  obtain ⟨G,hg,nd,hsize⟩ := retain hf (fun u hu => (hval u hu).2.2.1) W gone
  have hc : r n ≤ (F.card : ℝ) := hq
  have loss : (F.card : ℝ) ≤ (G.card : ℝ) + W.card := by exact_mod_cast hsize
  have lower : (C * Real.log n) * h ≤ (G.card : ℝ) := by
    have half : 2 * (W.card : ℝ) ≤ (F.card : ℝ) := small.trans hc
    linarith
  have hl : (0:ℝ) < Real.log n := Real.log_pos (by exact_mod_cast
    (show 1 < n from (le_max_left 2 N).trans hn))
  have gpos : 0 < (G.card : ℝ) := lt_of_lt_of_le (by positivity) lower
  have ge : (1:ℝ) ≤ h := by exact_mod_cast hp
  refine ⟨G,hg,nd,hc.trans loss,by exact_mod_cast gpos,
    (le_mul_of_one_le_right (mul_pos hC hl).le ge).trans lower,?_⟩
  intro P acc lo hlb hub
  obtain ⟨S,hs,best,-⟩ := largest P B lo h n hlb
  refine ⟨⟨S,hs,best⟩,?_⟩
  intro R hr maxR
  have comp : (G.card : ℝ) ≤ R.card * (h : ℝ) := by
    exact_mod_cast hit_bound hp hub P acc hg nd hr maxR
  exact ⟨le_of_mul_le_mul_right (lower.trans comp) hp',
         (hc.trans loss).trans (add_le_add_right comp _)⟩

/-- A new set B can be obtained by infinitely many deletions plus finitely
many additions. The type uses library notions apart from Strict.member.
Any one B satisfying the prefix bound works for all rules and cutoffs. -/
theorem sparse_deletion (h : ℕ) (hh : 3 ≤ h) :
    let A := {x : ℕ | DisjointBasis.Strict.member h x = true}
    let k := h-1
    let c : ℝ := ((14400 * (1 + (k:ℝ) * (5 + k)))^k)⁻¹
    let r := fun n : ℕ => c * (Real.log n / Real.log (Real.log n))^k
    let covers := fun (P : Multiset ℕ → Prop) (D : Set ℕ) (lo : ℕ) =>
      ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ, lo ≤ u.card ∧ u.card ≤ h ∧
        u.sum = n ∧ P u ∧ ∀ x ∈ u, x ∈ D
    ∀ B : Set ℕ, (B \ A).Finite →
      (∃ M : ℕ, ∀ n ≥ M, ∃ W : Finset ℕ, (∀ x ∈ A, x ≤ n → x ∉ B → x ∈ W) ∧
        2 * (W.card : ℝ) ≤ r n) →
      (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∃ G : Finset (Multiset ℕ),
        r n / 2 ≤ (G.card : ℝ) ∧ C * Real.log n ≤ (G.card : ℝ) ∧
        (∀ u ∈ G, u.card = h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ B) ∧
        ∀ u ∈ G, ∀ v ∈ G, ∀ x ∈ u, x ∈ v → u = v) ∧
      (∀ P : Multiset ℕ → Prop, (∀ u, u.card = h → u.Nodup → P u) →
        covers P B h ∧
        (∀ D ⊆ B, covers P D 1 → ∀ F : Set ℕ, F.Finite → covers P (D \ F) h) ∧
        (∀ lo, 1 ≤ lo → lo ≤ h → ¬∃ D ⊆ B, covers P D lo ∧ ∀ E ⊂ D, ¬covers P E lo)) := by
  intro A k c r covers B finite condition
  obtain ⟨M,hM⟩ := condition
  have outsider : ∀ D ⊆ B, (D \ A).Finite :=
    fun D sub => finite.subset fun _ hx => ⟨sub hx.1,hx.2⟩
  constructor
  · intro C hC
    obtain ⟨N,hN⟩ := packing_after_deletions h hh C hC
    refine ⟨max M N,fun n hn => ?_⟩
    obtain ⟨W,gone,small⟩ := hM n ((le_max_left _ _).trans hn)
    obtain ⟨G,hg,nd,lower,_,rate,_⟩ :=
      hN n ((le_max_right _ _).trans hn) B W gone small
    have hr : r n ≤ (G.card : ℝ) + W.card := lower
    refine ⟨G, by linarith, rate, ?_, ?_⟩
    · intro u hu
      obtain ⟨he,hs,hm⟩ := hg.1 u hu
      exact ⟨he,hs,nd u hu,hm⟩
    · intro u hu v hv x hx hy
      by_contra ne
      have hd : Disjoint u.toFinset v.toFinset := hg.2 hu hv ne
      exact disjoint_left.mp hd (Multiset.mem_toFinset.mpr hx) (Multiset.mem_toFinset.mpr hy)
  · intro P acc
    obtain ⟨_,keep,proper⟩ := DisjointBasis.Strict.every_rule h hh P acc
    refine ⟨?_,fun D sub => keep D (outsider D sub),?_⟩
    · obtain ⟨N,hN⟩ := packing_after_deletions h hh 1 (by norm_num)
      refine ⟨max M N,fun n hn => ?_⟩
      obtain ⟨W,gone,small⟩ := hM n ((le_max_left _ _).trans hn)
      obtain ⟨G,hg,nd,_,hp,_⟩ := hN n ((le_max_right _ _).trans hn) B W gone small
      obtain ⟨u,hu⟩ := card_pos.mp hp
      obtain ⟨he,hs,hm⟩ := hg.1 u hu
      exact ⟨u,he.ge,he.le,hs,acc _ he (nd u hu),hm⟩
    · rintro lo hl hu ⟨D,sub,hb,hmin⟩
      obtain ⟨E,he,hE⟩ := proper lo hl hu D (outsider D sub) hb
      exact hmin E he hE

#print axioms retain
#print axioms hit_bound
#print axioms largest
#print axioms packing_after_deletions
#print axioms sparse_deletion

/-- A computable infinite deletion set. Mark only the first occupied value
in each dyadic interval. This operation uses only a bounded prefix search. -/
def marked (h x : ℕ) : Bool :=
  DisjointBasis.Strict.member h x &&
  !(List.range x).any (fun y => DisjointBasis.Strict.member h y && (y.log2 == x.log2))

theorem marked_iff (h x : ℕ) :
    marked h x = true ↔
      DisjointBasis.Strict.member h x = true ∧
      ∀ y, y < x → DisjointBasis.Strict.member h y = true → y.log2 ≠ x.log2 := by
  have neg (b : Bool) : (!b) = true ↔ ¬ (b = true) := by cases b <;> decide
  simp only [marked, Bool.and_eq_true, neg, List.any_eq_true,
    List.mem_range, beq_iff_eq]
  simp only [not_exists, not_and, ne_eq]

theorem marked_infinite (h : ℕ) (hh : 3 ≤ h) :
    let A := {x : ℕ | DisjointBasis.Strict.member h x = true}
    let S := {x : ℕ | marked h x = true}
    S ⊆ A ∧ S.Infinite ∧ Set.InjOn Nat.log2 S := by
  intro A S
  obtain ⟨hinf,h0,_⟩ := DisjointBasis.Strict.quantitative h hh
  refine ⟨fun x hx => ((marked_iff _ _).mp hx).1,?_,?_⟩
  · apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨x,hx,big⟩ := hinf.exists_gt (2^(a.log2+1))
    let good := fun y : ℕ => DisjointBasis.Strict.member h y = true ∧ y.log2 = x.log2
    have ex : ∃ y, good y := ⟨x,hx,rfl⟩
    classical
    let z := Nat.find ex
    obtain ⟨hz,he⟩ := Nat.find_spec ex
    refine ⟨z,(marked_iff _ _).mpr ⟨hz,?_⟩,?_⟩
    · intro y hlt hy hlog
      exact (not_le_of_gt hlt) (Nat.find_min' ex ⟨hy,hlog.trans he⟩)
    · have nz : z ≠ 0 := fun e => h0 (e ▸ (show z ∈ A from hz))
      have nx : x ≠ 0 := Nat.ne_of_gt ((Nat.zero_le _).trans_lt big)
      have lg : a.log2+1 ≤ z.log2 := he.symm ▸ ((Nat.le_log2 nx).mpr big.le)
      exact Nat.lt_log2_self.trans_le ((Nat.le_log2 nz).mp lg)
  · intro x hx y hy he
    obtain ⟨hxm,hx'⟩ := (marked_iff _ _).mp hx
    obtain ⟨hym,hy'⟩ := (marked_iff _ _).mp hy
    rcases lt_trichotomy x y with hlt|eq|hgt
    · exact (hy' x hlt hxm he).elim
    · exact eq
    · exact (hx' y hgt hym he.symm).elim

/-- The threshold does not depend on which single entry of each dyadic
interval is removed. In particular one may remove all marked entries,
or any subset of them. -/
theorem dyadic_cost (h : ℕ) (hh : 3 ≤ h) :
    let A := {x : ℕ | DisjointBasis.Strict.member h x = true}
    let k := h-1
    let c : ℝ := ((14400 * (1 + (k:ℝ) * (5 + k)))^k)⁻¹
    ∃ M : ℕ, ∀ n ≥ M, ∀ B : Set ℕ, Set.InjOn Nat.log2 (A \ B) →
      ∃ W : Finset ℕ, (∀ x ∈ A, x ≤ n → x ∉ B → x ∈ W) ∧
        2 * (W.card : ℝ) ≤ c * (Real.log n / Real.log (Real.log n))^k := by
  classical
  intro A k c
  have hc : 0 < c := (DisjointBasis.Strict.quantitative h hh).2.2.1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp (DisjointBasis.rate_dominates_log hh
    (show 0 < 4 / (c * Real.log 2) by positivity))
  refine ⟨max M 2,fun n hn B inj => ?_⟩
  let W := (range (n+1)).filter (fun x => x ∈ A ∧ x ∉ B)
  refine ⟨W,fun x hx hle hb => mem_filter.mpr ⟨mem_range.mpr (by omega),hx,hb⟩,?_⟩
  have card : W.card ≤ n.log2+1 := by
    rw [←card_range (n.log2+1)]
    apply card_le_card_of_injOn Nat.log2
    · intro x hx
      have hle : x ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1)
      rw [mem_coe, mem_range, Nat.lt_succ_iff, Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right hle
    · exact inj.mono fun x hx => (mem_filter.mp hx).2
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have lp : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have lq : (n.log2 : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.log2_self_le (show n ≠ 0 by omega)
  have cr : (W.card : ℝ) ≤ n.log2 + (1:ℝ) := by exact_mod_cast card
  have ha : 2 * (W.card : ℝ) * Real.log 2 ≤ 4 * Real.log n := by
    linarith [mul_le_mul_of_nonneg_right cr h2.le]
  have hb := hM n ((le_max_left _ _).trans hn)
  change 4 / (c * Real.log 2) * Real.log n ≤ DisjointBasis.rate h n at hb
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hc h2)] at hb
  change 2 * (W.card : ℝ) ≤ c * DisjointBasis.rate h n
  apply le_of_mul_le_mul_right _ h2
  exact (ha.trans hb).trans_eq (by ring)

#print axioms marked_infinite
#print axioms dyadic_cost

/-- One computable infinite subcollection can be deleted in any pattern,
independently of the choices of rule or cutoff. Finite additions are allowed. -/
theorem arbitrary_subsets (h : ℕ) (hh : 3 ≤ h) :
    let A := {x : ℕ | DisjointBasis.Strict.member h x = true}
    let k := h-1
    let c : ℝ := ((14400 * (1 + (k:ℝ) * (5 + k)))^k)⁻¹
    let r := fun n : ℕ => c * (Real.log n / Real.log (Real.log n))^k
    let covers := fun (P : Multiset ℕ → Prop) (D : Set ℕ) (lo : ℕ) =>
      ∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ, lo ≤ u.card ∧ u.card ≤ h ∧
        u.sum = n ∧ P u ∧ ∀ x ∈ u, x ∈ D
    let S := {x : ℕ | marked h x = true}
    S ⊆ A ∧ S.Infinite ∧
      ∀ Z ⊆ S, ∀ E : Set ℕ, E.Finite →
      let B := (A \ Z) ∪ E
      (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∃ G : Finset (Multiset ℕ),
        r n / 2 ≤ (G.card : ℝ) ∧ C * Real.log n ≤ (G.card : ℝ) ∧
        (∀ u ∈ G, u.card = h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ B) ∧
        ∀ u ∈ G, ∀ v ∈ G, ∀ x ∈ u, x ∈ v → u = v) ∧
      (∀ P : Multiset ℕ → Prop, (∀ u, u.card = h → u.Nodup → P u) →
        covers P B h ∧
        (∀ D ⊆ B, covers P D 1 → ∀ F : Set ℕ, F.Finite → covers P (D \ F) h) ∧
        (∀ lo, 1 ≤ lo → lo ≤ h → ¬∃ D ⊆ B, covers P D lo ∧ ∀ E ⊂ D, ¬covers P E lo)) := by
  intro A k c r covers S
  obtain ⟨sub,inf,inj⟩ := marked_infinite h hh
  refine ⟨sub,inf,?_⟩
  intro Z hZ E hE B
  have added : (B \ A).Finite := hE.subset fun _ hx => hx.1.resolve_left (fun h => hx.2 h.1)
  have only : A \ B ⊆ S := by
    intro x hx
    apply hZ
    by_contra hn
    exact hx.2 (Or.inl ⟨hx.1,hn⟩)
  obtain ⟨M,hM⟩ := dyadic_cost h hh
  exact sparse_deletion h hh B added ⟨M,fun n hn => hM n hn B (inj.mono only)⟩

#print axioms arbitrary_subsets
end DeletionTest

/-! ## OrderCheck.lean -/

/-!
Check the "least order" convention directly, for both specified sets.
The abstract stage conditions themselves imply unboundedly many genuine
holes for every shorter length, even after arbitrary finite additions.
-/
namespace OrderCheck
open DisjointBasis Finset

def wide (A : Set ℕ) (b : ℕ) : Set ℕ :=
  {x | x ∈ A ∨ x < b ∨ b^55 < x}

variable {h : ℕ} {mass : ℕ → ℕ}

theorem room (s : Run h mass) (hh : 0 < h) (i : ℕ) :
    Compatible (jump (s.a i)) (s.F i) (s.B i) (wide s.union (jump (s.a i))) := by
  have hc := s.compat hh i
  refine ⟨fun S hS x hx => Or.inl (hc.includes S hS x hx),fun x hx => Or.inl (hc.subset hx),?_⟩
  intro x hx lo hi
  rcases hx with hx|hx|hx
  · exact hc.protect x hx lo hi
  · exact False.elim ((not_lt_of_ge lo) hx)
  · exact False.elim ((not_lt_of_ge hi) hx)

theorem even_list (l : List ℕ) (he : ∀ x ∈ l, x % 2 = 0) : l.sum % 2 = 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons]
    have first := he x (by simp)
    have tail := ih fun y hy => he y (List.mem_cons_of_mem _ hy)
    omega

theorem sum_round (S : Finset ℕ) (l : List ℕ) :
    let g := fun x => if x ∈ S then x-1 else x
    (l.map g).sum ≤ l.sum ∧ l.sum ≤ (l.map g).sum + l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    intro g
    have hp : g x ≤ x ∧ x ≤ g x + 1 := by unfold g; split <;> omega
    obtain ⟨le,ge⟩ := ih
    change (l.map g).sum ≤ l.sum at le
    change l.sum ≤ (l.map g).sum + l.length at ge
    rw [List.map_cons,List.sum_cons,List.sum_cons,List.length_cons]
    omega

/-- An unrestricted lower interval allows every occurrence in an all-odd
control set to be moved down by one. All lost units fit in one extra term. -/
theorem odd_protection {A : Set ℕ} {S : Finset ℕ} {b : ℕ}
    (hh : 0 < h) (hb : h ≤ b) (area : ∀ x ∈ S, h ≤ x ∧ x < b)
    (odd : ∀ x ∈ S, x % 2 ≠ 0) (pro : Protected (wide A b) h b S) :
    ∃ y, b ≤ y ∧ y ≤ b^55 ∧
      ∀ l : List ℕ, l.length < h → l.sum = y → ¬∀ x ∈ l, x ∈ wide A b := by
  obtain ⟨y,hy,cover⟩ := pro
  refine ⟨y,hy,?_,?_⟩
  · by_contra! tooBig
    obtain ⟨x,hx,hs⟩ := cover [y] (by simp; omega) (by simp)
      (by intro x hx; rw [List.mem_singleton.mp hx]; exact Or.inr (Or.inr tooBig))
    have := (area x hs).2
    have := List.mem_singleton.mp hx
    omega
  · intro l len sum inc
    let g := fun x => if x ∈ S then x-1 else x
    let r := l.sum - (l.map g).sum
    obtain ⟨lo,hi⟩ := sum_round S l
    change (l.map g).sum ≤ l.sum at lo
    change l.sum ≤ (l.map g).sum + l.length at hi
    have hr : r < h := by unfold r; omega
    have pos : ∀ x ∈ l, g x ∈ wide A b ∧ g x ∉ S := by
      intro x hx
      by_cases hs : x ∈ S
      · rw [show g x = x-1 by simp [g,hs]]
        have up := (area x hs).2
        refine ⟨Or.inr (Or.inl (by omega)),?_⟩
        intro hs'
        have := odd x hs
        have := odd (x-1) hs'
        omega
      · simpa [g,hs] using inc x hx
    have rep : (r::l.map g).sum = y := by
      rw [List.sum_cons]
      unfold r
      omega
    obtain ⟨x,hx,hs⟩ := cover (r::l.map g) (by simp; omega) rep (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Or.inr (Or.inl (by omega))
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      exact (pos z hz).1)
    rcases List.mem_cons.mp hx with hxr|hx
    · have := (area x hs).1
      omega
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact (pos z hz).2 hs

/-- At an odd target, meeting every outgoing set with even terms is
impossible. Either we already have a protected gap or the following
stage protects an all-odd set. -/
theorem stage_gap (s : Run h mass) (hh : 0 < h) (i : ℕ)
    (large : h * (100*h) ≤ s.a i) :
    ∃ b ≥ jump (s.a i), ∃ y, b ≤ y ∧ y ≤ b^55 ∧
      ∀ l : List ℕ, l.length < h → l.sum = y → ¬∀ x ∈ l, x ∈ wide s.union b := by
  let a := s.a i
  let b := jump a
  have hb : h ≤ floorAt h b :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 100*h)).mpr (large.trans (le_jump a))
  have safe : 1 ≤ safeAt h a :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 300*h)).mpr (by simpa using s.big i)
  have big : 300*h ≤ b := (s.big i).trans (le_jump a)
  have hp : 0 < b := by omega
  have nxt : jump (s.a (i+1)) = jump b := by rw [s.next]
  have bx : 2*b+1 ≤ b^55 := by
    have h4 : 4 ≤ b := by omega
    have sq : 2*b+1 ≤ b^2 := by nlinarith
    exact sq.trans (Nat.pow_le_pow_right hp (by decide : 2 ≤ 55))
  have upper : 2*b+1 < jump b := bx.trans_lt
    (Nat.pow_lt_pow_right (show 1 < b by omega) (by decide : 55 < 60))
  have handle := ((s.stage i).handle (2*b+1) (by change b ≤ 2*b+1; omega)
    upper _ (room s hh i)).2
  rcases handle with regular|exceptional
  · let evens := {x : ℕ | x % 2 = 0}
    have miss : ¬∀ S ∈ s.F (i+1), Meets evens S := by
      intro hit
      obtain ⟨l,_,hs,hm⟩ := regular evens hit
      have he := even_list l fun x hx => (hm x hx).1
      omega
    push_neg at miss
    obtain ⟨S,hs,miss⟩ := miss
    have odd : ∀ x ∈ S, x % 2 ≠ 0 := fun x hx he => miss ⟨x,hx,he⟩
    have area : ∀ x ∈ S, h ≤ x ∧ x < jump b := by
      intro x hx
      obtain ⟨low,high⟩ := ((s.stage i).valid.2 S hs).2 x hx
      exact ⟨hb.trans low,high⟩
    have protectedAt := (s.stage (i+1)).incoming _ (room s hh (i+1)) S hs
    rw [nxt] at protectedAt
    exact ⟨jump b,le_jump b,odd_protection hh ((show h ≤ b by omega).trans (le_jump b))
      area odd protectedAt⟩
  · refine ⟨b,le_rfl,2*b+1,by omega,bx,?_⟩
    intro l len sum inc
    have zero : 0 ∈ wide s.union b := Or.inr (Or.inl hp)
    have hsafe : safeAt h a ≤ 0 :=
      exceptional (0::l) (by simp; omega) (by simp [sum])
        (by simpa only [List.forall_mem_cons] using And.intro zero inc)
        0 (List.mem_cons_self ..)
    omega

/-- A hole has to use an outsider x of size at least the 55th root of y.
Both the outsider and y can be taken above any prescribed lower bound. -/
theorem big_gaps (s : Run h mass) (hh : 0 < h) (L : ℕ) :
    ∃ y ≥ L, ∀ l : List ℕ, l.length < h → l.sum = y →
      ∃ x ∈ l, x ∉ s.union ∧ L ≤ x ∧ y ≤ x^55 := by
  let i := max L (h * (100*h))
  have li := (s.growing hh).id_le i
  obtain ⟨b,hb,y,hy,top,miss⟩ :=
    stage_gap s hh i ((le_max_right _ _).trans li)
  have lb : L ≤ b := (le_max_left _ _).trans (li.trans ((le_jump _).trans hb))
  refine ⟨y,lb.trans hy,?_⟩
  intro l len sum
  have outsider := miss l len sum
  push_neg at outsider
  obtain ⟨x,hx,ho⟩ := outsider
  have ha : b ≤ x := le_of_not_gt fun he => ho (Or.inr (Or.inl he))
  exact ⟨x,hx,fun he => ho (Or.inl he),lb.trans ha,top.trans (Nat.pow_le_pow_left ha _)⟩

/-- This is stronger than failing to be a basis of each separate lower
order. Even the union of all shorter sumsets misses infinitely many targets.
The bound applies uniformly to finite additions and arbitrary deletions. -/
theorem true_order (h : ℕ) (hh : 3 ≤ h) :
    ∀ A : Set ℕ, (A = {n | Effective.member h n = true} ∨
                  A = {n | Strict.member h n = true}) →
      (∃ N : ℕ, ∀ n ≥ N, ∃ u : Multiset ℕ,
        u.card = h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ A) ∧
      (∀ L : ℕ, ∃ y ≥ L, ∀ u : Multiset ℕ, u.card < h → u.sum = y →
        ∃ x ∈ u, x ∉ A ∧ L ≤ x ∧ y ≤ x^55) ∧
      (∀ D : Set ℕ, (D \ A).Finite → ∀ N : ℕ, ∃ n ≥ N,
        ¬∃ u : Multiset ℕ, u.card < h ∧ u.sum = n ∧ ∀ x ∈ u, x ∈ D) := by
  intro A casesA
  have pos : 0 < h := by omega
  have gaps (L : ℕ) : ∃ y ≥ L, ∀ u : Multiset ℕ, u.card < h → u.sum = y →
        ∃ x ∈ u, x ∉ A ∧ L ≤ x ∧ y ≤ x^55 := by
    obtain ⟨s,he⟩ : ∃ s : Run h (IntegerChoice.mass h), A = s.union := by
      rcases casesA with rfl|rfl
      · exact ⟨Effective.run hh, Set.ext (Effective.membership hh)⟩
      · exact ⟨Strict.run hh, Set.ext (Strict.membership hh)⟩
    obtain ⟨y,hy,short⟩ := big_gaps s pos L
    refine ⟨y,hy,?_⟩
    intro u lt sum
    obtain ⟨x,hx,m⟩ := short u.toList (by simpa)
      (by rw [← Multiset.sum_coe,Multiset.coe_toList,sum])
    rw [he]
    exact ⟨x,Multiset.mem_toList.mp hx,m⟩
  refine ⟨?_,gaps,?_⟩
  · obtain ⟨N,hN⟩ : ∃ N : ℕ, ∀ n ≥ N, ∃ F : Finset (Multiset ℕ),
        1 * Real.log n ≤ (F.card : ℝ) ∧
        (∀ u ∈ F, u.card = h ∧ u.sum = n ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ A) := by
      rcases casesA with rfl|rfl
      · obtain ⟨M,hM⟩ := (Effective.manuscript h hh).2.2.2.2.1 1 (by norm_num)
        refine ⟨M,fun n hn => ?_⟩
        obtain ⟨F,_,c,v,_⟩ := hM n hn
        exact ⟨F,c,v⟩
      · obtain ⟨M,hM⟩ := (Strict.quantitative h hh).2.2.2 1 (by norm_num)
        refine ⟨M,fun n hn => ?_⟩
        obtain ⟨F,_,c,v,_⟩ := hM n hn
        exact ⟨F,c,v⟩
    refine ⟨max 2 N,fun n hn => ?_⟩
    obtain ⟨F,hc,v⟩ := hN n ((le_max_right _ _).trans hn)
    have hlog := Real.log_pos (show (1:ℝ) < n by
      exact_mod_cast (show 1 < n from (le_max_left 2 N).trans hn))
    rw [one_mul] at hc
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < F.card by exact_mod_cast hlog.trans_le hc)
    exact ⟨u,v _ hu⟩
  · intro D hd N
    obtain ⟨K,hK⟩ := hd.bddAbove
    obtain ⟨y,hy,miss⟩ := gaps (max N (K+1))
    refine ⟨y,(le_max_left _ _).trans hy,?_⟩
    rintro ⟨u,lt,sum,inside⟩
    obtain ⟨x,hx,out,lb,_⟩ := miss u lt sum
    have : x ≤ K := hK (show x ∈ D \ A from ⟨inside x hx,out⟩)
    omega

#print axioms odd_protection
#print axioms stage_gap
#print axioms big_gaps
#print axioms true_order
end OrderCheck
