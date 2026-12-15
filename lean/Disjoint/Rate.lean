import Disjoint.Global
import Mathlib.Analysis.SpecialFunctions.Log.Basic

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
