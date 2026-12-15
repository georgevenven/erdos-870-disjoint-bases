import Disjoint.Forcing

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
