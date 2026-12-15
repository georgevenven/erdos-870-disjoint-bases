import Disjoint.Local
import Disjoint.Conclusion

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
