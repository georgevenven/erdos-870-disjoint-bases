import StatementAudit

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
