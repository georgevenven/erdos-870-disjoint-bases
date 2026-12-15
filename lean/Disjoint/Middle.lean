import Disjoint.MainRange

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
