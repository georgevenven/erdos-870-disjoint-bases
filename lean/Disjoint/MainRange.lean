import Disjoint.Low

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
