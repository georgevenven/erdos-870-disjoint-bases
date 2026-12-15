import Disjoint.Rate

/-!
The main logical reduction. Only a deterministic finite-layer existence
statement remains as input. There is no compactness hypothesis, and there is
no consistency hypothesis connecting choices at distinct scales.
-/

namespace DisjointBasis
open Filter Real
noncomputable section

def LocalSupply (h : ℕ) : Prop :=
  ∀ᶠ a : ℕ in atTop, ∀ F : Family, Valid h a (volume h a) F →
    ∃ B, Layer h a (volume h a) (width h (volume h (jump a))) F B

theorem LocalSupply.extendible {h : ℕ} (localH : LocalSupply h) (hh : 2 ≤ h) :
    Extendible h (volume h) := by
  apply eventually_atTop.mp
  filter_upwards [localH, jump_top.eventually (row_size_bounds (h-1)),
    volume_mono h, jump_top.eventually (list_budget (h-1))] with a hs ht hv hb
  intro F hF
  obtain ⟨B,hl⟩ := hs F hF
  exact ⟨B,hl.toStage hh le_rfl ht.1 rfl hv (hb.trans (le_jump _))⟩

def factor (h : ℕ) : ℝ := (7200 * cost (h-1))^(h-1) * 2^(h-1)

theorem factor_pos (h : ℕ) : 0 < factor h := by
  have := cost_pos (h-1)
  unfold factor
  positivity

theorem compare_scales (h : ℕ) :
    ∀ᶠ a : ℕ in atTop, ∀ n : ℕ, jump a ≤ n → n < jump (jump a) →
      ∀ m : ℕ, volume h a ≤ 2^(h-1)*m → rate h n ≤ factor h * m := by
  filter_upwards [row_size_bounds (h-1),nat_loglog_top.eventually_ge_atTop 1,
    nat_log_top.eventually_ge_atTop 1, eventually_gt_atTop 0] with a ht hll hl ha
  intro n hn hn' m hm
  let k := h-1
  have hlpos : 0 < log a := zero_lt_one.trans_le hl
  have ha' : 0 < (a:ℝ) := by positivity
  have han := (le_jump a).trans hn
  have hln := log_le_log ha' (by exact_mod_cast han : (a:ℝ) ≤ n)
  have hdn := log_le_log hlpos hln
  have hdpos : 0 < log (log n) := (zero_lt_one.trans_le hll).trans_le hdn
  have haN : 0 < (n:ℝ) := ha'.trans_le (by exact_mod_cast han)
  have hupper := log_le_log haN (by exact_mod_cast hn'.le : (n:ℝ) ≤ jump (jump a))
  rw [cast_log_jump,cast_log_jump] at hupper
  have hcomp : log n / log (log n) ≤ 7200 * cost k * rowSize k a := by
    apply (div_le_iff₀ hdpos).mpr
    have hc := cost_pos k
    calc
      _ ≤ 3600 * log a := by linarith
      _ ≤ 3600 * (2 * (rowSize k a : ℝ) * (cost k * log (log a))) :=
        mul_le_mul_of_nonneg_left ht.2.2.2 (by norm_num)
      _ = 7200 * cost k * rowSize k a * log (log a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdn (by positivity)
  have hm' : (rowSize k a : ℝ)^k ≤ 2^k * (m:ℝ) := by
    change (rowSize k a)^k ≤ 2^k*m at hm
    exact_mod_cast hm
  calc
    rate h n ≤ (7200 * cost k * (rowSize k a:ℝ))^k :=
      pow_le_pow_left₀ (div_nonneg (log_natCast_nonneg _) hdpos.le) hcomp _
    _ = (7200 * cost k)^k * (rowSize k a : ℝ)^k := mul_pow _ _ _
    _ ≤ (7200 * cost k)^k * (2^k * m) :=
      mul_le_mul_of_nonneg_left hm' (by have := cost_pos k; positivity)
    _ = factor h * m := (mul_assoc _ _ _).symm

theorem rate_dominates_log {h : ℕ} (hh : 3 ≤ h) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * log n ≤ rate h n := by
  filter_upwards [nat_loglog_top.eventually_ge_atTop 1,
    nat_log_top.eventually_ge_atTop 1,
    nat_log_top.eventually (log_power_bound 2 hc)] with n hll hl hb
  have hpp : 0 < log (log n) := zero_lt_one.trans_le hll
  have hlp : 0 < log n := zero_lt_one.trans_le hl
  have he : 1 ≤ log n / log (log n) := (one_le_div hpp).mpr (by
    linarith [log_le_sub_one_of_pos hlp])
  calc
    _ ≤ (log n / log (log n))^2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      calc
        _ = C * log (log n)^2 * log n := by ring
        _ ≤ log n * log n := mul_le_mul_of_nonneg_right hb hlp.le
        _ = _ := (pow_two _).symm
    _ ≤ rate h n := pow_le_pow_right₀ he (by omega : 2 ≤ h-1)

def Quantitative (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N, ∀ n ≥ N, ∃ m : ℕ, c * rate h n ≤ m ∧ Packing A h n m

def EveryConstant (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → ∃ m : ℕ, C * log n ≤ m ∧ Packing A h n m

theorem Quantitative.every {A : Set ℕ} {h : ℕ} (q : Quantitative A h) (hh : 3 ≤ h) :
    EveryConstant A h := by
  obtain ⟨c,hc,N,hN⟩ := q
  intro C hC
  apply eventually_atTop.mp
  filter_upwards [rate_dominates_log hh (show 0 < C/c by positivity),
    eventually_ge_atTop N] with n he hn
  obtain ⟨m,hm,hp⟩ := hN n hn
  refine ⟨m,le_trans ?_ hm,hp⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hc] at he
  exact he.trans_eq (mul_comm _ _)

theorem EveryConstant.basis {A : Set ℕ} {h : ℕ} (q : EveryConstant A h)
    {lo : ℕ} (hl : lo ≤ h) : Basis A lo h := by
  obtain ⟨N,hN⟩ := q 1 zero_lt_one
  apply eventually_atTop.mp
  filter_upwards [nat_log_top.eventually_ge_atTop 1,eventually_ge_atTop N] with n hu hn
  obtain ⟨m,hm,hp⟩ := hN n hn
  have hm' : 0 < (m:ℝ) := by linarith
  obtain ⟨l,he,hs,hmem⟩ := hp.witness (by exact_mod_cast hm')
  exact ⟨l,by omega,he.le,hs,hmem⟩

theorem Run.quantitative {h : ℕ} (s : Run h (volume h)) (hh : 0 < h) :
    Quantitative s.union h := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (compare_scales h)
  refine ⟨(factor h)⁻¹,inv_pos.mpr (factor_pos h),max (jump (s.a 0)) (jump (jump L)),?_⟩
  intro n hn
  obtain ⟨a,hl,hu,m,hm,hp⟩ := s.supply hh ((le_max_left _ _).trans hn)
  have ha : L ≤ a := le_of_not_gt (by
    intro hh'
    exact (not_lt_of_ge ((jump_mono (jump_mono hh'.le)).trans
      ((le_max_right _ _).trans hn))) hu)
  exact ⟨m,(inv_mul_le_iff₀ (factor_pos h)).mpr (hL a ha n hl hu m hm),hp⟩

structure Counterexample (A : Set ℕ) (h : ℕ) : Prop where
  positive : ∀ x ∈ A, 0 < x
  count : Quantitative A h
  all_constants : EveryConstant A h
  exact_basis : Basis A h h
  short_basis : Basis A 1 h
  exact_deletion : Stable A h h
  short_deletion : Stable A 1 h
  no_minimal_exact : ∀ D ⊆ A, ¬ Minimal D h h
  no_minimal_short : ∀ D ⊆ A, ¬ Minimal D 1 h

theorem assemble {h : ℕ} (hh : 3 ≤ h) (localH : LocalSupply h) :
    ∃ A : Set ℕ, Counterexample A h := by
  obtain ⟨s⟩ := make_run (localH.extendible (by omega))
  have hp : 0 < h := by omega
  have hq := s.quantitative hp
  have he := hq.every hh
  have hd := s.stable hp le_rfl
  have hs := s.stable hp (by omega : 1 ≤ h)
  exact ⟨s.union,fun _ => s.positive hp,hq,he,he.basis le_rfl,he.basis (by omega),
    hd,hs,hd.no_minimal hp,hs.no_minimal (by decide)⟩

#print axioms compare_scales
#print axioms rate_dominates_log
#print axioms assemble
end
end DisjointBasis
