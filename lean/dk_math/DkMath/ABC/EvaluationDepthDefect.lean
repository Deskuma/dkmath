/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.IntegerPolynomialTransport
import DkMath.ABC.ABCEpsilonIdentity
import DkMath.ABC.TailRadicalBasic

/-! Integer support collisions and the resulting exact depth defect. -/

open Polynomial

namespace DkMath.ABC

/-- Multiplicative form of the radical product identity, with no truncated division. -/
theorem rad_mul_gcd_identity {x y : ℕ} (hx : x ≠ 0) :
    rad (x * y) * rad (Nat.gcd x y) = rad x * rad y := by
  have hd : rad (Nat.gcd x y) ∣ rad x := rad_dvd_of_dvd hx (Nat.gcd_dvd_left x y)
  have hd' : rad (Nat.gcd x y) ∣ rad x * rad y := dvd_mul_of_dvd_left hd _
  rw [rad_mul_general, Nat.div_mul_cancel hd']

/-- Shared prime support contributes exactly one additional radical of the gcd. -/
theorem sqTail_mul_gcd_identity {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    sqTail (x * y) = sqTail x * sqTail y * rad (Nat.gcd x y) := by
  have hr := rad_mul_gcd_identity (y := y) hx
  have hx' := nat_eq_sqTail_mul_rad x hx
  have hy' := nat_eq_sqTail_mul_rad y hy
  have hxy := nat_eq_sqTail_mul_rad (x * y) (mul_ne_zero hx hy)
  have hn : rad (x * y) ≠ 0 := rad_ne_zero _
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn)
  calc
    sqTail (x * y) * rad (x * y) = x * y := hxy.symm
    _ = (sqTail x * rad x) * (sqTail y * rad y) := by rw [← hx', ← hy']
    _ = (sqTail x * sqTail y) * (rad x * rad y) := by ring
    _ = (sqTail x * sqTail y * rad (Nat.gcd x y)) * rad (x * y) := by rw [← hr]; ring

/-- Valuation excess splits into individual depth and a shared-support collision. -/
theorem valuationExcess_mul_gcd_identity {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuationExcess (x * y) = valuationExcess x + valuationExcess y +
      Real.log (rad (Nat.gcd x y) : ℝ) := by
  rw [valuationExcess_eq_log_sqTail (mul_ne_zero hx hy),
    valuationExcess_eq_log_sqTail hx, valuationExcess_eq_log_sqTail hy,
    sqTail_mul_gcd_identity hx hy]
  have htail (n : ℕ) (hn : n ≠ 0) : (sqTail n : ℝ) ≠ 0 := by
    have h := nat_eq_sqTail_mul_rad n hn
    have hsn : sqTail n ≠ 0 := by intro hz; simp only [hz, zero_mul] at h; exact hn h
    exact_mod_cast hsn
  have hr : (rad (Nat.gcd x y) : ℝ) ≠ 0 := by exact_mod_cast rad_ne_zero (Nat.gcd x y)
  simp only [Nat.cast_mul]
  rw [Real.log_mul (mul_ne_zero (htail x hx) (htail y hy)) hr,
    Real.log_mul (htail x hx) (htail y hy)]

/-- A fixed nonzero certificate bounds only the extra common-support term. -/
theorem valuationExcess_le_of_certificate {F G A B : ℤ[X]} {N : ℤ}
    (hcert : A * F + B * G = Polynomial.C N) (hN : N ≠ 0) (n : ℤ)
    (hx : (F.eval n).natAbs ≠ 0) (hy : (G.eval n).natAbs ≠ 0) :
    valuationExcess ((F.eval n).natAbs * (G.eval n).natAbs) ≤
      valuationExcess (F.eval n).natAbs + valuationExcess (G.eval n).natAbs +
        Real.log (rad N.natAbs : ℝ) := by
  rw [valuationExcess_mul_gcd_identity hx hy]
  gcongr
  · exact_mod_cast Nat.pos_of_ne_zero (rad_ne_zero _)
  · exact_mod_cast rad_le_of_dvd (Int.natAbs_ne_zero.mpr hN)
      (IntegerPolynomialTransport.eval_gcd_dvd_certificate hcert n)

end DkMath.ABC
