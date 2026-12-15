import Disjoint.Digits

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
