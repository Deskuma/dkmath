/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticBound

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

theorem S_log {n : ℕ} (hn : 0 < n) :
    (S n : ℝ) * (2 * Real.log 2) ≤ Real.log n := by
  have he : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ)^n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [S_sum hn]
  conv_rhs => rw [he,Real.log_prod (by
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity)]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h0 : (0 : ℝ) < p := by linarith
  rw [Real.log_pow,div_mul_eq_mul_div,div_le_iff₀ h0,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm (Real.log _)]
  exact mul_le_mul h2 (Real.log_le_log (by norm_num) h2) (Real.log_nonneg (by norm_num)) h0.le

theorem c_log_bound (ha : 0 < T.a) (hb : 0 < T.b) (h : defect T ξ = 0) (hw : W T ξ ≠ 0) :
    (T.c : ℝ) ≤ rad (T.a*T.b*T.c) * (height T ξ : ℝ) * (Real.log T.c / Real.log 2) := by
  have hs : sigma T ≤ S (T.a*T.b) := by rw [sigma_eq ha hb]; exact min_le_left _ _
  have hc := T.hsum
  have hl : Real.log ((T.a*T.b : ℕ) : ℝ) ≤ 2 * Real.log T.c := by
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),two_mul]
    apply add_le_add <;> apply Real.log_le_log (by positivity) <;> exact_mod_cast (by omega)
  refine le_trans (b := (rad (T.a*T.b*T.c) : ℝ) * height T ξ * sigma T)
    (by exact_mod_cast c_bound ha hb h hw) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply le_trans (b := (S (T.a*T.b) : ℝ)) (by exact_mod_cast hs)
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  linarith [(S_log (Nat.mul_pos ha hb)).trans hl]

end DkMath.ABC.Arithmetic
