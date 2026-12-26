/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.OddComponent

#print "file: DkMath.EulerGamma.MomentSign"

noncomputable section
namespace DkMath.EulerGamma
open Real

/-- 不足分の先頭項と、分母を先頭で固定した幾何級数による上下評価。 -/
theorem component_defect_bounds (j m : ℕ) :
    let a := oddBase j
    let d := 2 / a ^ 3 / (2 * m + 3)
    let e := oddLead j - (a ^ 2) ^ m * oddComponent j m
    d ≤ e ∧ e ≤ (1 - 1 / a ^ 2)⁻¹ * d := by
  have ha := oddBase_gt j
  have h := component_defect j m
  constructor
  · rw [← h.tsum_eq]
    simpa using h.summable.le_tsum 0 (fun _ _ => by positivity)
  · have hg := hasSum_geometric_of_lt_one (r := 1 / oddBase j ^ 2) (by positivity)
      (by rw [div_lt_one (by positivity)]; nlinarith)
    apply hasSum_le _ h (hg.mul_right _)
    intro i
    gcongr
    exact le_add_of_nonneg_left (by positivity)

/-- 基底 7 以上は 1/(a-2) - 1/a の望遠和で一括評価する。 -/
theorem seven_rest_bound (m : ℕ) : oddRest 2 m ≤ (1 / 49) ^ m * (1 / 5) := by
  let f := fun i : ℕ => (1 / 49 : ℝ) ^ m * (1 / (2 * i + 5))
  apply Real.tsum_le_of_sum_range_le (fun _ => (component_pos _ _).le)
  intro N
  calc
    _ ≤ ∑ i ∈ Finset.range N, (f i - f (i+1)) := by
      apply Finset.sum_le_sum
      intro i _
      let a := oddBase (i+2)
      have ha : a = 2 * i + 7 := by unfold a oddBase; push_cast; ring
      have hb : 7 ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) i]
      have hc : 0 < a - 2 := by linarith
      have hd : 0 < a - 1 := by linarith
      have h := component_lt (i+2) m
      change (a ^ 2) ^ m * _ < 2 / (a * (a - 1)) at h
      calc
        _ ≤ (1 / a ^ 2) ^ m * (2 / (a * (a - 1))) := by
          rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
          exact h.le
        _ ≤ (1 / 49) ^ m * (2 / (a * (a - 2))) := by
          have : 49 ≤ a ^ 2 := by nlinarith
          gcongr
          linarith
        _ = f i - f (i+1) := by
          unfold f
          rw [← mul_sub, show 2 * (i : ℝ) + 5 = a - 2 by linarith,
            show 2 * ((i+1 : ℕ) : ℝ) + 5 = a by push_cast; linarith]
          field_simp
          ring
    _ = f 0 - f N := Finset.sum_range_sub' f N
    _ ≤ _ := by simpa [f] using sub_le_self (f 0) (show 0 ≤ f N by unfold f; positivity)

theorem momentTail_above {m : ℕ} (hm : m ≤ 2) :
    1 / 3 < 9 ^ m * momentTail m := by
  have h := (component_defect_bounds 0 m).2
  have g := (component_defect_bounds 1 m).2
  rw [← rest_zero, oddRest_step 0, oddRest_step 1]
  have hp := rest_pos 2 m
  interval_cases m <;> norm_num [oddBase, oddLead] at h g ⊢ <;> linarith

private theorem later_decay {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1 / 2)
    {m : ℕ} (hm : 3 ≤ m) : (2 * (m : ℝ) + 3) * r ^ m ≤ 9 * r ^ 3 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Nat.cast_succ, pow_succ]
    apply le_trans _ ih
    rw [mul_comm (r ^ m), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem momentTail_below {m : ℕ} (hm : 3 ≤ m) :
    9 ^ m * momentTail m < 1 / 3 := by
  have h := (component_defect_bounds 0 m).1
  have g := component_lt 1 m
  norm_num [oddBase, oddLead] at h g
  have h5 : 9 ^ m * oddComponent 1 m ≤ (9 / 25) ^ m * (1 / 10) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left g (by positivity : (0 : ℝ) < 9 ^ m)]
  have h7 : 9 ^ m * oddRest 2 m ≤ (9 / 49) ^ m * (1 / 5) := by
    rw [show (9 / 49 : ℝ) = 9 * (1 / 49) by norm_num, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (seven_rest_bound m) (by positivity)
  have hs : (9 / 25 : ℝ) ^ m * (1 / 10) + (9 / 49) ^ m * (1 / 5) <
      2 / 27 / (2 * m + 3) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [later_decay (r := 9 / 25) (by norm_num) (by norm_num) hm,
      later_decay (r := 9 / 49) (by norm_num) (by norm_num) hm]
  rw [← rest_zero, oddRest_step 0, oddRest_step 1]
  linarith only [hs, h, h5, h7]

end DkMath.EulerGamma
