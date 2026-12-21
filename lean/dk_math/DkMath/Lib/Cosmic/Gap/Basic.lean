/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.GTail
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision

#print "file: DkMath.Lib.Cosmic.Gap.Basic"

/-!
# 単位評価と次数の復元
係数環での値と、自然数値の重複度を区別する。
-/
noncomputable section
namespace DkMath.Lib.Cosmic.Gap
open Polynomial
variable {R : Type*} [CommRing R]

def gap (d : ℕ) : R[X] := X ^ d

@[simp] theorem eval_gap (d : ℕ) (u : R) : (gap d).eval u = u ^ d := by simp [gap]

theorem gap_eval_one (d : ℕ) : (gap d).eval (1 : R) = 1 := by simp

theorem gap_eval_zero {d : ℕ} (hd : d ≠ 0) : (gap d).eval (0 : R) = 0 := by simp [hd]

theorem gap_add (m n : ℕ) : gap (m + n) = (gap m : R[X]) * gap n := pow_add X m n

theorem gap_mul (m n : ℕ) : gap (m * n) = (gap m : R[X]).comp (gap n) := by
  simp [gap, pow_comp, ← pow_mul, Nat.mul_comm]

theorem gap_iterate (d k : ℕ) :
    (fun p : R[X] => (gap d).comp p)^[k] X = gap (d ^ k) := by
  induction k with
  | zero => simp [gap]
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', gap_mul]

theorem gap_scale (d : ℕ) (a u : R) :
    (gap d).eval (a * u) = a ^ d * (gap d).eval u := by simp [mul_pow]

theorem gap_body (d : ℕ) (x u : R) :
    (x + u) ^ d - x * CosmicFormula.GTail d 1 x u = (gap d).eval u := by
  rw [CosmicFormula.add_pow_eq_mul_GTail_one_add_gap, add_sub_cancel_left, eval_gap]

theorem gap_derivative_eval_one (d : ℕ) :
    (derivative (gap d)).eval (1 : R) = d := by simp [gap, derivative_X_pow]

theorem derivative_observation_iff [CharZero R] (m n : ℕ) :
    (derivative (gap m)).eval (1 : R) = (derivative (gap n)).eval 1 ↔ m = n := by
  rw [gap_derivative_eval_one, gap_derivative_eval_one, Nat.cast_inj]

theorem gap_order [Nontrivial R] (d : ℕ) : rootMultiplicity (0 : R) (gap d) = d := by
  simpa [gap] using rootMultiplicity_X_sub_C_pow (0 : R) d

theorem gap_injective [Nontrivial R] : Function.Injective (gap (R := R)) := by
  intro m n h
  simpa only [gap_order] using congrArg (rootMultiplicity (0 : R)) h

/-- 消失次数は係数環が正標数でも自然数として復元できる。 -/
theorem order_of_factor {a : R} {g : R[X]} (hg : g.eval a ≠ 0) (d : ℕ) :
    rootMultiplicity a ((X - C a) ^ d * g) = d := by
  have h : g ≠ 0 := fun h => hg (by simp [h])
  rw [mul_comm, rootMultiplicity_mul_X_sub_C_pow h, rootMultiplicity_eq_zero hg, zero_add]

theorem normal_form {f : R[X]} (hf : f ≠ 0) (a : R) :
    ∃! d : ℕ, ∃ g : R[X], f = (X - C a) ^ d * g ∧ g.eval a ≠ 0 := by
  obtain ⟨g, he, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf a
  refine ⟨rootMultiplicity a f, ⟨g, he, fun h => hnd (dvd_iff_isRoot.mpr h)⟩, ?_⟩
  rintro d ⟨q, rfl, hq⟩
  exact (order_of_factor hq d).symm

theorem gap_normal_form {f : R[X]} (hf : f ≠ 0) :
    ∃! d : ℕ, ∃ g : R[X], f = gap d * g ∧ g.eval 0 ≠ 0 := by
  simpa only [gap, map_zero, sub_zero] using normal_form hf 0

theorem order_mul [IsDomain R] {f g : R[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    rootMultiplicity 0 (f * g) = rootMultiplicity 0 f + rootMultiplicity 0 g :=
  rootMultiplicity_mul (mul_ne_zero hf hg)

end DkMath.Lib.Cosmic.Gap
