import Disjoint.Stage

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
