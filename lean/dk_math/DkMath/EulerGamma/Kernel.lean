/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.DynamicHarmonic.Relative
import DkMath.Lib.Cosmic.GNSuccessor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

#print "file: DkMath.EulerGamma.Kernel"

/-! # 調和近似の局所誤差を二次の宇宙式で読む -/
noncomputable section
namespace DkMath.EulerGamma
open Real DynamicHarmonic CosmicFormula NumberTheory.GapFocusing Set intervalIntegral
open scoped Interval

def localGap (n : ℝ) : ℝ := 1 / n - logGap n (n + 1)
def kernel (n t : ℝ) := t / (n * (n + t))

theorem kernel_gtail (n t : ℝ) :
    kernel n t = t / (n * GTail 2 1 n (t / 2)) := by
  rw [kernel, GN_succ_left 1, GTail_self_eq_one, pow_one]
  ring

theorem kernel_square (n t : ℝ) :
    (n + t / 2) ^ 2 - (t / 2) ^ 2 = n * (n + t) := by ring

variable {n : ℝ}

theorem continuous_kernel (hn : 0 < n) : ContinuousOn (kernel n) (Icc 0 1) := by
  unfold kernel
  have hden : ContinuousOn (fun t : ℝ => n * (n + t)) (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_const.add continuousOn_id)
  exact continuousOn_id.div hden fun t ht =>
    (mul_pos hn (add_pos_of_pos_of_nonneg hn ht.1)).ne'

theorem localGap_integral (hn : 0 < n) :
    localGap n = ∫ t in (0 : ℝ)..1, kernel n t := by
  have hc : ContinuousOn (fun t : ℝ => 1 / (n + t)) (Icc 0 1) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) fun t ht =>
      (add_pos_of_pos_of_nonneg hn ht.1).ne'
  calc
    _ = ∫ t in (0 : ℝ)..1, (1 / n - 1 / (n + t)) := by
      rw [integral_sub intervalIntegrable_const (hc.intervalIntegrable_of_Icc zero_le_one),
        integral_const, integral_comp_add_left (fun x : ℝ => 1 / x), add_zero,
        integral_one_div_of_pos hn (by positivity)]
      simp [localGap, logGap, ratio]
    _ = _ := by
      apply integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have h := add_pos_of_pos_of_nonneg hn ht.1
      dsimp [kernel]
      field_simp
      ring

theorem localGap_hasSum :
    HasSum (fun i : ℕ => localGap (i + 1)) eulerMascheroniConstant := by
  simpa only [localGap, adjacent, Nat.cast_succ] using harmonic_error_hasSum

/-- 両側の厳密性は区間内の一点での真の不等式から得る。 -/
theorem localGap_bounds (hn : 0 < n) :
    1 / (2 * n * (n + 1)) < localGap n ∧ localGap n < 1 / (2 * n ^ 2) := by
  have h (c : ℝ) : (∫ t in (0 : ℝ)..1, t / c) = 1 / (2 * c) := by
    rw [integral_div, integral_id]
    ring
  rw [localGap_integral hn, mul_assoc 2, ← h, ← h]
  constructor
  · apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (by fun_prop) (continuous_kernel hn)
    · intro t ht
      exact div_le_div_of_nonneg_left ht.1.le
        (mul_pos hn (add_pos hn ht.1)) (by gcongr; exact ht.2)
    · refine ⟨1 / 2, by constructor <;> norm_num, ?_⟩
      exact div_lt_div_of_pos_left (by norm_num)
        (mul_pos hn (by positivity)) (by gcongr; norm_num)
  · apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (continuous_kernel hn) (by fun_prop)
    · intro t ht
      exact div_le_div_of_nonneg_left ht.1.le (by positivity) (by nlinarith [ht.1])
    · refine ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
      exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by nlinarith)

end DkMath.EulerGamma
