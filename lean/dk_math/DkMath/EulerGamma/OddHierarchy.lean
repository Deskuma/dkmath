/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.OddComponent
import Mathlib.Data.Nat.Choose.Cast

#print "file: DkMath.EulerGamma.OddHierarchy"

noncomputable section
namespace DkMath.EulerGamma
open Filter Topology Real

def oddIndex (j : ℕ) := 2 * j + 3

theorem cast_oddIndex (j : ℕ) : (oddIndex j : ℝ) = oddBase j := by
  unfold oddIndex oddBase
  push_cast
  ring

theorem oddLead_pascal (j : ℕ) :
    oddLead j = 1 / ((oddIndex j).choose 2 : ℝ) := by
  rw [Nat.cast_choose_two, cast_oddIndex, oddLead, div_div_eq_mul_div]
  ring

/-- 第二係数の分母を隣接三整数の積で読む。 -/
theorem oddSecond_pascal (j : ℕ) :
    1 / (oddBase j * (oddBase j ^ 2 - 1)) =
      (1 / ((oddIndex j).choose 2 : ℝ)) / (2 * (oddBase j + 1)) := by
  rw [← oddLead_pascal, oddLead]
  rw [show oddBase j ^ 2 - 1 = (oddBase j - 1) * (oddBase j + 1) by ring]
  have ha := oddBase_gt j
  have hb : 0 < oddBase j - 1 := by linarith
  field_simp

/-- 第二係数の分母は Pascal の第三列の六倍。 -/
theorem oddSecond_choose_three (j : ℕ) :
    1 / (oddBase j * (oddBase j ^ 2 - 1)) =
      1 / (6 * (((oddIndex j + 1).choose 3 : ℕ) : ℝ)) := by
  have h := Nat.choose_succ_right_eq (oddIndex j + 1) 2
  rw [show oddIndex j + 1 - 2 = oddIndex j - 1 by omega] at h
  have hc : (↑((oddIndex j + 1).choose 3) : ℝ) * 3 =
      (↑((oddIndex j + 1).choose 2) : ℝ) * (↑(oddIndex j - 1) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one, Nat.cast_sub
    (show 1 ≤ oddIndex j by unfold oddIndex; omega), Nat.cast_one, cast_oddIndex] at hc
  congr 1
  linear_combination -2 * hc

/-- 先頭 j 個の奇数成分を全て部分和に移した値。 -/
def peeledMoment (j m : ℕ) :=
  (∑ k ∈ Finset.range m, ((k : ℝ) + 1) * layerDrop k) +
    ∑ i ∈ Finset.range j, oddComponent i m

theorem peeled_remainder (j m : ℕ) :
    eulerMascheroniConstant - peeledMoment j m = oddRest j m := by
  unfold peeledMoment
  rw [← sub_sub, ← momentTail, ← rest_zero]
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, ← sub_sub, ih, oddRest_step j, add_sub_cancel_left]

/-- 主項を Pascal の三角数で整数化した後の正規化誤差。 -/
def pascalError (j m : ℕ) : ℝ :=
  1 - ((oddIndex j).choose 2 : ℝ) *
    ((oddBase j ^ 2) ^ m * (eulerMascheroniConstant - peeledMoment j m))

theorem pascalError_limit (j : ℕ) :
    Tendsto (fun m : ℕ => (m : ℝ) * pascalError j m) atTop
      (𝓝 (1 / (2 * (oddBase j + 1)))) := by
  have hp : (0 : ℝ) < (oddIndex j).choose 2 := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ oddIndex j by unfold oddIndex; omega)
  have ht := (oddRest_defect_limit j).const_mul ((oddIndex j).choose 2 : ℝ)
  rw [oddSecond_pascal, ← mul_div_assoc, mul_one_div_cancel hp.ne'] at ht
  apply ht.congr'
  filter_upwards with m
  rw [pascalError, peeled_remainder, oddLead_pascal]
  field_simp

theorem five_in_ternary :
    Tendsto (fun m : ℕ => 3 * 9 ^ m * (momentTail m - oddComponent 0 m)) atTop (𝓝 0) := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9 : ℝ) / 25)
    (by norm_num) (by norm_num)).mul momentTail_after_three).const_mul 3
  rw [zero_mul, mul_zero] at ht
  apply ht.congr'
  filter_upwards with m
  rw [div_pow]
  field_simp

end DkMath.EulerGamma
