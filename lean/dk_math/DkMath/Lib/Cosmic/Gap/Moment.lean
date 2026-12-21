/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.Gap.Euler
import Mathlib.Data.Nat.Digits.Defs

#print "file: DkMath.Lib.Cosmic.Gap.Moment"

/-! # 有限係数列のモーメントと桁多項式 -/
noncomputable section
namespace DkMath.Lib.Cosmic.Gap
open Polynomial
variable {R : Type*} [CommRing R]

theorem euler_moment (p : R[X]) (k : ℕ) :
    (euler^[k] p).eval 1 =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (i : R) ^ k := by
  have h : (euler^[k] p).natDegree ≤ p.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [euler_iterate_coeff, coeff_eq_zero_of_natDegree_lt hi, mul_zero]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h)]
  simp [euler_iterate_coeff, mul_comm]

/-- `Nat.digits` の最下位桁を定数項とする。 -/
def digitPoly (b n : ℕ) : R[X] := Nat.ofDigits X (b.digits n)

theorem eval_ofDigits (l : List ℕ) (b : ℕ) :
    (Nat.ofDigits X l : R[X]).eval (b : R) = (Nat.ofDigits b l : ℕ) := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons a l ih => simp [Nat.ofDigits, ih]

theorem digitPoly_base (b n : ℕ) : (digitPoly b n).eval (b : R) = n := by
  rw [digitPoly, eval_ofDigits, Nat.ofDigits_digits]

theorem digitPoly_one (b n : ℕ) : (digitPoly b n).eval (1 : R) = (b.digits n).sum := by
  simpa [digitPoly, Nat.ofDigits_one] using eval_ofDigits (R := R) (b.digits n) 1

theorem digitPoly_coeff (b n i : ℕ) :
    (digitPoly b n : R[X]).coeff i = ((b.digits n)[i]?.getD 0 : ℕ) := by
  unfold digitPoly
  generalize b.digits n = l
  induction l generalizing i with
  | nil => simp [Nat.ofDigits]
  | cons a l ih =>
    cases i with
    | zero => simp [Nat.ofDigits]
    | succ i => simp [Nat.ofDigits, coeff_X_mul, ih]

theorem digit_moment (b n k : ℕ) :
    (euler^[k] (digitPoly b n)).eval (1 : R) =
      ∑ i ∈ Finset.range ((digitPoly b n : R[X]).natDegree + 1),
        (((b.digits n)[i]?.getD 0 : ℕ) : R) * (i : R) ^ k := by
  rw [euler_moment]
  simp only [digitPoly_coeff]

end DkMath.Lib.Cosmic.Gap
