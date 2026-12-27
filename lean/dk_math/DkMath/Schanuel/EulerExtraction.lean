/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib

#print "file: DkMath.Schanuel.EulerExtraction"

/-!
# 宇宙式から最高次の項を取り出す

演算子 E = X ∂/∂X は次数 k の単項式上で k 倍として働く。
係数ごとの計算なので標数ゼロを必要としない。正標数では階乗が消えることもある。
-/

noncomputable section
namespace DkMath.Schanuel
open Polynomial Finset
variable {R : Type*} [CommRing R]

/-- j = 1,…,n の順で j Id − E を作用させる。 -/
def eulerExtract : ℕ → R[X] → R[X]
  | 0, p => p
  | n + 1, p =>
    let q := eulerExtract n p
    C (n + 1 : R) * q - X * derivative q

theorem coeff_eulerExtract (p : R[X]) (n k : ℕ) :
    (eulerExtract n p).coeff k = (∏ j ∈ range n, ((j : R) + 1 - k)) * p.coeff k := by
  have h (q : R[X]) : (X * derivative q).coeff k = q.coeff k * k := by
    cases k with
    | zero => simp
    | succ m => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
  induction n with
  | zero => simp [eulerExtract]
  | succ n ih =>
    rw [eulerExtract, coeff_sub, coeff_C_mul, h, ih, prod_range_succ]
    ring

theorem coeff_eulerExtract_zero (p : R[X]) {n k : ℕ} (hk : 0 < k) (hle : k ≤ n) :
    (eulerExtract n p).coeff k = 0 := by
  rw [coeff_eulerExtract, prod_eq_zero (mem_range.mpr (show k - 1 < n by omega)), zero_mul]
  rw [Nat.cast_sub hk, Nat.cast_one]
  ring

theorem coeff_eulerExtract_top (p : R[X]) (n : ℕ) :
    (eulerExtract n p).coeff (n + 1) = (-1 : R) ^ n * n.factorial * p.coeff (n + 1) := by
  rw [coeff_eulerExtract, ← prod_range_reflect]
  congr 1
  calc
    _ = ∏ j ∈ range n, (-1 : R) * ((j + 1 : ℕ) : R) := by
      refine prod_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [Nat.cast_sub (show j ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega)]
      push_cast
      ring
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range, ← Nat.cast_prod,
      prod_range_add_one_eq_factorial]

/-- 任意の可換環で、単位 u に依存する項を全て消去する。次数は n + 1。 -/
theorem eulerExtract_cosmic (u : R) (n : ℕ) :
    eulerExtract n ((X + C u) ^ (n + 1) - C (u ^ (n + 1))) =
      C ((-1 : R) ^ n * n.factorial) * X ^ (n + 1) := by
  ext k
  rw [coeff_C_mul, coeff_X_pow]
  rcases lt_trichotomy k (n + 1) with h | rfl | h
  · rw [ite_eq_right (by omega), mul_zero]
    by_cases hk : k = 0
    · subst k
      rw [coeff_eulerExtract, coeff_sub, coeff_X_add_C_pow, coeff_C]
      simp
    · exact coeff_eulerExtract_zero _ (by omega) (by omega)
  · rw [coeff_eulerExtract_top, coeff_sub, coeff_X_add_C_pow, coeff_C]
    simp
  · rw [ite_eq_right (by omega), mul_zero, coeff_eulerExtract, coeff_sub, coeff_X_add_C_pow,
      Nat.choose_eq_zero_of_lt h, coeff_C, ite_eq_right (by omega)]
    simp

end DkMath.Schanuel
