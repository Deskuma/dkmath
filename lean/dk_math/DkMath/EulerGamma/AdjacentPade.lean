/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.LogThreeHalvesPade

/-! # 隣接比の Padé 型積分に対する一様な解析評価 -/

noncomputable section
namespace DkMath.EulerGamma
open Real Set Filter Topology intervalIntegral

def adjacentPadeRate (a : ℝ) : ℝ := 2 * a + 1 - 2 * sqrt (a * (a + 1))

theorem adjacentPade_cosmic_gap (a : ℝ) : (2 * a + 1) ^ 2 - 4 * a * (a + 1) = 1 := by
  ring

theorem adjacentPadeRate_eq_inv {a : ℝ} (ha : 0 ≤ a) :
    adjacentPadeRate a = 1 / (2 * a + 1 + 2 * sqrt (a * (a + 1))) := by
  have hsq := sq_sqrt (show 0 ≤ a * (a + 1) by positivity)
  have hp : 0 < 2 * a + 1 + 2 * sqrt (a * (a + 1)) := by positivity
  rw [eq_div_iff hp.ne', adjacentPadeRate]
  nlinarith [adjacentPade_cosmic_gap a]

theorem adjacentPadeRate_le_one {a : ℝ} (ha : 1 ≤ a) :
    adjacentPadeRate a ≤ adjacentPadeRate 1 := by
  rw [adjacentPadeRate_eq_inv (by linarith), adjacentPadeRate_eq_inv (by norm_num)]
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

def adjacentLogPade (a : ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (x * (1 - x) / (a + x)) ^ n / (a + x)

theorem adjacentLogPade_two (n : ℕ) : adjacentLogPade 2 n = logThreeHalvesPadeIntegral n := by
  rw [logThreeHalvesPadeIntegral_eq]
  apply integral_congr
  intro x _
  simp only [div_pow, mul_pow, div_div, ← pow_succ]

private theorem adjacent_cont {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ContinuousOn (fun x : ℝ => (x * (1 - x) / (a + x)) ^ n / (a + x)) (Icc 0 1) := by
  have hz : ∀ x ∈ Icc (0 : ℝ) 1, a + x ≠ 0 := fun x hx => (add_pos_of_pos_of_nonneg ha hx.1).ne'
  exact ((ContinuousOn.div (by fun_prop) (by fun_prop) hz).pow n).div (by fun_prop) hz

theorem adjacentLogPade_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < adjacentLogPade a n := by
  apply integral_pos zero_lt_one (adjacent_cont ha n)
  · intro x hx
    exact div_nonneg (pow_nonneg (div_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2))
      (by linarith [hx.1])) _) (by linarith [hx.1])
  · refine ⟨1 / 2, by constructor <;> norm_num, ?_⟩
    norm_num
    positivity

theorem adjacentLogPade_bound {a : ℝ} (ha : 0 < a) (n : ℕ) :
    adjacentLogPade a n ≤ log ((a + 1) / a) * adjacentPadeRate a ^ n := by
  have hc : ContinuousOn (fun x : ℝ => 1 / (a + x)) (Icc 0 1) := by
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun x hx => (add_pos_of_pos_of_nonneg ha hx.1).ne')
  have he : (∫ x in (0 : ℝ)..1, 1 / (a + x)) = log ((a + 1) / a) := by
    rw [integral_comp_add_left (fun t : ℝ => 1 / t), add_zero,
      integral_one_div_of_pos ha (by positivity)]
  rw [← he, mul_comm, ← integral_const_mul]
  apply integral_mono_on zero_le_one ((adjacent_cont ha n).intervalIntegrable_of_Icc zero_le_one)
    (hc.intervalIntegrable_of_Icc zero_le_one |>.const_mul _)
  intro x hx
  rw [mul_one_div]
  apply div_le_div_of_nonneg_right _ (by linarith [hx.1])
  have hx0 := add_pos_of_pos_of_nonneg ha hx.1
  apply pow_le_pow_left₀ (div_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) hx0.le) _ _
  rw [div_le_iff₀ hx0, adjacentPadeRate]
  nlinarith [sq_nonneg (a + x - sqrt (a * (a + 1))),
    sq_sqrt (show 0 ≤ a * (a + 1) by positivity)]

theorem adjacentLogPade_scaled_tendsto {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (fun n : ℕ => (Nat.lcmUpto n : ℝ) * adjacentLogPade a n) atTop (𝓝 0) := by
  have h0 : 0 ≤ adjacentPadeRate 1 := by
    rw [adjacentPadeRate_eq_inv zero_le_one]; positivity
  have h1 : 5 * adjacentPadeRate 1 < 1 := by
    unfold adjacentPadeRate
    norm_num
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg (2 : ℝ)]
  have hp : 0 < a := by linarith
  have hl : 0 ≤ log ((a + 1) / a) := log_nonneg (by rw [le_div_iff₀ hp]; linarith)
  have hr : 0 ≤ adjacentPadeRate a := by
    rw [adjacentPadeRate_eq_inv hp.le]; positivity
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (by norm_num) h0) h1).const_mul
    (log ((a + 1) / a))
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (by positivity) (adjacentLogPade_pos hp n).le) _ ht
  filter_upwards [eventually_lcmUpto_le_pow (show (4 : ℝ) < 5 by norm_num)] with n hn
  rw [mul_pow, ← mul_left_comm]
  apply mul_le_mul hn _ (adjacentLogPade_pos hp n).le (by positivity)
  exact (adjacentLogPade_bound hp n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (adjacentPadeRate_le_one ha) _) hl)

end DkMath.EulerGamma
