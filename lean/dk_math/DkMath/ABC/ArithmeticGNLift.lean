/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticBound
import DkMath.ABC.GNPowerLift

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

/-- Only the lifted equation is assumed balanced. Its determinant sees the
original b,c evaluations, whether or not the original equation balances. -/
theorem lift_W {n : ℕ} (h : defect (T.gnPowerLift (n + 1)) ξ = 0) :
    W (T.gnPowerLift (n + 1)) ξ = ((T.b*T.c : ℕ) : ℤ)^n *
      ((n+1 : ℕ) * ((T.c : ℤ)*deriv ξ T.b - T.b*deriv ξ T.c)) := by
  rw [(W_forms h).2,Triple.gnPowerLift_b,Triple.gnPowerLift_c,deriv_pow,deriv_pow]
  simp only [Nat.succ_sub_one,Nat.cast_pow,Nat.cast_mul,mul_pow,pow_succ]
  ring

/-- Cancellation of the entire (bc)^n factor by primitivity. -/
theorem lift_tail {n : ℕ} (h : defect (T.gnPowerLift (n + 1)) ξ = 0) :
    sqTail (T.gnPowerLift (n + 1)).a ∣ (n + 1) *
      ((T.c : ℤ)*deriv ξ T.b - T.b*deriv ξ T.c).natAbs := by
  let P := T.gnPowerLift (n + 1)
  have hd : (sqTail P.a : ℤ) ∣ W P ξ :=
    (Int.natCast_dvd_natCast.mpr (show sqTail P.a ∣ L P from
      dvd_mul_of_dvd_left (dvd_mul_right ..) _)).trans (L_dvd_W h)
  have he := Int.natCast_dvd.mp hd
  rw [lift_W h, Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,
    Int.natAbs_natCast,Int.natAbs_natCast] at he
  have hbc : (T.b*T.c)^n ∣ P.b*P.c := by
    rw [mul_pow]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ (Nat.le_succ n)) (pow_dvd_pow _ (Nat.le_succ n))
  exact (Nat.Coprime.of_dvd (tail_dvd _) hbc
    (P.hcop.mul_right P.coprime_a_c)).dvd_of_dvd_mul_left he

/-- A simultaneous nondegenerate solution must pay for the tail of the completion. -/
theorem joint_height {n : ℕ} (h : defect T ξ = 0) (hw : W T ξ ≠ 0)
    (hl : defect (T.gnPowerLift (n + 1)) ξ = 0) :
    sqTail (T.gnPowerLift (n + 1)).a ≤ (n + 1) * U T ξ := by
  have hd := lift_tail hl
  rw [← (W_forms h).2] at hd
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos _) (Int.natAbs_pos.mpr hw)) hd).trans
    (Nat.mul_le_mul_left _ (W_le_U h))

end DkMath.ABC.Arithmetic
