import Effective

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
