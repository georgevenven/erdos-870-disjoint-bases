import Disjoint.Intervals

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
