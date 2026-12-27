/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.OddHierarchy
import DkMath.EulerGamma.Kernel

/-! # 奇数基底の対数表示と調和残差 -/

noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology

def oddLogPartialQ (j m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (m + 1), 2 / (((2 * k + 1 : ℕ) : ℚ) * (oddIndex j : ℚ) ^ (2 * k + 1))

theorem oddComponent_log_identity (j m : ℕ) :
    oddComponent j m = oddLead j / (oddBase j ^ 2) ^ m -
      log (((j : ℝ) + 2) / ((j : ℝ) + 1)) + oddLogPartialQ j m := by
  let a : ℝ := (j : ℝ) + 1
  let q : ℝ := oddBase j
  have hq : 0 < q := (zero_lt_one.trans (oddBase_gt j))
  have hg := hasSum_log_one_add_inv (a := a) (by dsimp [a]; positivity)
  change HasSum (fun k : ℕ => 2 * (1 / (2 * (k : ℝ) + 1)) * (1 / q) ^ (2 * k + 1))
    (log (1 + a⁻¹)) at hg
  have ht := (hasSum_nat_add_iff' (m + 1)).mpr hg
  have hv := ((component_defect j m).mul_left (1 / (q ^ 2) ^ m))
  have he := hv.unique (ht.congr_fun (g := fun i : ℕ =>
      (1 / (q ^ 2) ^ m) * ((1 / q ^ 2) ^ i * (2 / q ^ 3 / (2 * ((i : ℝ) + m) + 3)))) (by
    intro i
    rw [show 2 * (i + (m + 1)) + 1 = 2 * i + 2 * m + 3 by omega]
    simp only [Nat.cast_add, Nat.cast_one, div_pow, one_pow, pow_add, pow_mul]
    field_simp
    ring))
  have hp : (∑ k ∈ Finset.range (m + 1), (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) *
      (1 / q) ^ (2 * k + 1)) = (oddLogPartialQ j m : ℝ) := by
    unfold oddLogPartialQ
    rw [Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    change 2 * (1 / (2 * (k : ℝ) + 1)) * (1 / q) ^ (2 * k + 1) =
      2 / ((2 * (k : ℝ) + 1) * (oddIndex j : ℝ) ^ (2 * k + 1))
    rw [cast_oddIndex]
    change 2 * (1 / (2 * (k : ℝ) + 1)) * (1 / q) ^ (2 * k + 1) =
      2 / ((2 * (k : ℝ) + 1) * q ^ (2 * k + 1))
    rw [div_pow, one_pow]
    field_simp
  have ha : 1 + a⁻¹ = ((j : ℝ) + 2) / ((j : ℝ) + 1) := by
    dsimp [a]
    field_simp
    ring
  rw [hp, ha] at he
  change (1 / (q ^ 2) ^ m) * (oddLead j - (q ^ 2) ^ m * oddComponent j m) = _ at he
  rw [mul_sub, ← mul_assoc, div_mul_cancel₀ _ (by positivity), one_mul, one_div, mul_comm
    ((q ^ 2) ^ m)⁻¹, ← div_eq_mul_inv] at he
  linarith

theorem oddComponent_zero_harmonicGap (j : ℕ) :
    oddComponent j 0 = localGap ((j : ℝ) + 1) := by
  rw [oddComponent_log_identity]
  norm_num [oddLogPartialQ]
  change oddLead j - log (((j : ℝ) + 2) / ((j : ℝ) + 1)) + 2 / (oddIndex j : ℝ) =
    localGap ((j : ℝ) + 1)
  rw [cast_oddIndex]
  unfold oddLead oddBase localGap DynamicHarmonic.logGap DynamicHarmonic.ratio
  have h0 : (0 : ℝ) ≤ j := by positivity
  have h : (j : ℝ) + 1 + 1 = j + 2 := by ring
  rw [h]
  field_simp
  ring

theorem oddComponent_partialSum (n : ℕ) :
    ∑ j ∈ Finset.range n, oddComponent j 0 = (harmonic n : ℝ) - log (n + 1) := by
  simp only [oddComponent_zero_harmonicGap, localGap]
  simpa only [DynamicHarmonic.adjacent, Nat.cast_succ, eulerMascheroniSeq] using
    DynamicHarmonic.harmonic_error n

theorem oddComponent_zero_hasSum : HasSum (fun j : ℕ => oddComponent j 0) eulerMascheroniConstant := by
  simpa only [oddComponent_zero_harmonicGap, Nat.cast_succ] using localGap_hasSum

end DkMath.EulerGamma
