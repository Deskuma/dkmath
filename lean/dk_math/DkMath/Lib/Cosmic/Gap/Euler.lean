/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.Gap.Basic

#print "file: DkMath.Lib.Cosmic.Gap.Euler"

/-! # Euler 作用素が観測する次数とモーメント -/
noncomputable section
namespace DkMath.Lib.Cosmic.Gap
open Polynomial
variable {R : Type*} [CommRing R]

def euler (p : R[X]) := X * derivative p

theorem coeff_euler (p : R[X]) (i : ℕ) :
    (euler p).coeff i = (i : R) * p.coeff i := by
  cases i with
  | zero => simp [euler]
  | succ i => simp [euler, coeff_X_mul, coeff_derivative, mul_comm]

theorem euler_gap (d : ℕ) : euler (gap d) = C (d : R) * gap d := by
  ext i
  rw [coeff_euler, coeff_C_mul, gap, coeff_X_pow]
  split <;> simp_all

theorem euler_iterate_coeff (p : R[X]) (k i : ℕ) :
    (euler^[k] p).coeff i = (i : R) ^ k * p.coeff i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', coeff_euler, ih, pow_succ', mul_assoc]

theorem euler_iterate_gap (d k : ℕ) :
    euler^[k] (gap d) = C ((d : R) ^ k) * gap d := by
  ext i
  rw [euler_iterate_coeff, coeff_C_mul, gap, coeff_X_pow]
  split <;> simp_all

theorem euler_iterate_eval_one (d k : ℕ) :
    (euler^[k] (gap d)).eval (1 : R) = (d : R) ^ k := by
  simp [euler_iterate_gap]

theorem gap_observation [Nontrivial R] (d : ℕ) :
    (gap d).eval (1 : R) = 1 ∧ (derivative (gap d)).eval (1 : R) = d ∧
    rootMultiplicity (0 : R) (gap d) = d ∧ euler (gap d) = C (d : R) * gap d :=
  ⟨gap_eval_one d, gap_derivative_eval_one d, gap_order d, euler_gap d⟩

end DkMath.Lib.Cosmic.Gap
