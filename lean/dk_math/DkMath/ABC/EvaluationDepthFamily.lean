/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.EvaluationDepthDefect
import DkMath.ABC.PolynomialGN

/-! A fixed squarefree polynomial has evaluation values with unbounded depth. -/

open Polynomial DkMath.CosmicFormula DkMath.ABC.PolynomialBridge
open DkMath.ABC.PolynomialGN

namespace DkMath.ABC.EvaluationDepthFamily

/-- Evaluation point whose unit GN value is a power of three. -/
def point (r : ℕ) : ℕ := 3 ^ r - 2

/-- These points are positive for every positive exponent. -/
theorem point_pos {r : ℕ} (hr : 1 ≤ r) : 0 < point r := by
  have h : 3 ≤ 3 ^ r := Nat.le_self_pow (by omega : r ≠ 0) 3
  dsimp [point]
  omega

/-- The quadratic normalized GN is n+2 over the naturals. -/
theorem GTail_two_nat (n : ℕ) : GTail 2 1 n 1 = n + 2 := by
  norm_num [GTail, Finset.sum_range_succ]
  omega

/-- The evaluated GN takes the prescribed prime power value. -/
theorem GTail_point (r : ℕ) (hr : 1 ≤ r) : GTail 2 1 (point r) 1 = 3 ^ r := by
  rw [GTail_two_nat]
  have h : 2 ≤ 3 ^ r := by have := point_pos hr; dsimp [point] at this; omega
  exact Nat.sub_add_cancel h

/-- The prime three is its own radical. -/
theorem rad_three : rad 3 = 3 :=
  rad_eq_self_of_squarefree (by decide) (show Nat.Prime 3 by decide).squarefree

/-- The radical remains 3 throughout the family. -/
theorem rad_three_pow (r : ℕ) (hr : 1 ≤ r) : rad (3 ^ r) = 3 := by
  rw [rad_pow_eq_rad (by omega : 0 < r), rad_three]

/-- The square-tail grows by one power at every lift. -/
theorem sqTail_three_pow (r : ℕ) (hr : 1 ≤ r) : sqTail (3 ^ r) = 3 ^ (r - 1) := by
  have h := nat_eq_sqTail_mul_rad (3 ^ r) (pow_ne_zero _ (by decide : 3 ≠ 0))
  rw [rad_three_pow r hr] at h
  have hp : 3 ^ r = 3 ^ (r - 1) * 3 := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) (h.symm.trans hp)

/-- The exact valuation excess of each evaluated value. -/
theorem valuationExcess_three_pow (r : ℕ) (hr : 1 ≤ r) :
    valuationExcess (3 ^ r) = ((r - 1 : ℕ) : ℝ) * Real.log 3 := by
  rw [valuationExcess_eq_log_sqTail (pow_ne_zero _ (by decide : 3 ≠ 0)),
    sqTail_three_pow r hr]
  push_cast
  rw [Real.log_pow]

/-- The excess grows beyond every real bound, while polynomial degree is fixed. -/
theorem valuationExcess_unbounded (B : ℝ) :
    ∃ r : ℕ, 1 ≤ r ∧ B < valuationExcess (3 ^ r) := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (B / Real.log 3)
  refine ⟨n + 1, by omega, ?_⟩
  rw [valuationExcess_three_pow (n + 1) (by omega)]
  simp only [Nat.add_sub_cancel]
  exact (div_lt_iff₀ hlog).mp hn

/-- The two positive numbers in the family are coprime, despite growing depth. -/
theorem point_coprime_value {r : ℕ} (hr : 1 ≤ r) :
    Nat.Coprime (point r) (3 ^ r) := by
  have hpow : 3 ≤ 3 ^ r := Nat.le_self_pow (by omega : r ≠ 0) 3
  have hthree : ¬ 3 ∣ point r := by
    intro hd
    have hdPow : 3 ∣ 3 ^ r := dvd_pow_self 3 (by omega)
    have hsum : point r + 2 = 3 ^ r := Nat.sub_add_cancel (by omega)
    have ht : 3 ∣ 2 := by
      have h := Nat.dvd_sub hdPow hd
      simp [point, Nat.sub_sub_self (by omega : 2 ≤ 3 ^ r)] at h
    norm_num at ht
  exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).2 hthree).symm.pow_right r

end DkMath.ABC.EvaluationDepthFamily
