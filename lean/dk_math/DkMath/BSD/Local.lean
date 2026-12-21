/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.BSD.Continuation
import DkMath.Lib.Cosmic.Gap.Euler

#print "file: DkMath.BSD.Local"

/-! # 良い還元の局所因子と対数微分の素数冪係数 -/
noncomputable section
namespace DkMath.BSD
open Lib.Cosmic.Gap

def goodFactor (q a : ℤ) : Polynomial ℤ :=
  1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2

/-- q と点数の差は負にもなり得るので整数で取る。 -/
theorem good_localPolynomial (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (E : WeierstrassCurve K)
    (h : (E.minimal R).HasGoodReduction R) :
    E.localPolynomial R = goodFactor (Nat.card (IsLocalRing.ResidueField R))
      ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
        Nat.card ((E.minimal R).reduction R).toAffine.Point) := by
  simp [WeierstrassCurve.localPolynomial, h, goodFactor]

/-- 二つの根の冪和に対応する Newton の漸化式。 -/
def tracePower (q a : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | n + 2 => a * tracePower q a (n + 1) - q * tracePower q a n

open PowerSeries

theorem trace_generating (q a : ℤ) :
    (mk (tracePower q a)) * (goodFactor q a : ℤ⟦X⟧) = C 2 - C a * X := by
  simp only [goodFactor, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  rw [mul_add, mul_sub, mul_one, ← mul_assoc, ← mul_assoc, sq, ← mul_assoc]
  ext i
  rcases i with _ | _ | n
  all_goals
    simp only [map_sub, map_add, coeff_succ_mul_X, coeff_zero_mul_X, coeff_mul_C,
      coeff_mk, coeff_C, tracePower, Nat.succ_ne_zero, ↓reduceIte]
    ring

theorem trace_logDeriv (q a : ℤ) :
    mk (tracePower q a) - C 2 =
      -(euler (goodFactor q a) : ℤ⟦X⟧) * invOfUnit (goodFactor q a) 1 := by
  have h : constantCoeff (goodFactor q a : ℤ⟦X⟧) = ↑(1 : ℤˣ) := by
    simp [goodFactor, Polynomial.coe_sub]
  have he : (mk (tracePower q a) - C 2) * (goodFactor q a : ℤ⟦X⟧) =
      -(euler (goodFactor q a) : ℤ⟦X⟧) := by
    rw [sub_mul, trace_generating]
    rw [← Polynomial.coe_C, ← Polynomial.coe_C, ← Polynomial.coe_X,
      ← Polynomial.coe_mul, ← Polynomial.coe_sub, ← Polynomial.coe_mul,
      ← Polynomial.coe_sub, ← Polynomial.coe_neg, Polynomial.coe_inj]
    simp [euler, goodFactor, Polynomial.derivative_mul]
    ring
  rw [← he, mul_assoc, mul_invOfUnit _ _ h, mul_one]

/-- Mathlib の局所逆級数を掛けた負の Euler 微分は、正次数で冪和を返す。 -/
theorem local_logDeriv_coeff (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (E : WeierstrassCurve K)
    (h : (E.minimal R).HasGoodReduction R) (n : ℕ) :
    coeff (n + 1) (-(euler (E.localPolynomial R) : ℤ⟦X⟧) * E.localPowerSeries R) =
      tracePower (Nat.card (IsLocalRing.ResidueField R))
        ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
          Nat.card ((E.minimal R).reduction R).toAffine.Point) (n + 1) := by
  rw [WeierstrassCurve.localPowerSeries, good_localPolynomial R E h, ← trace_logDeriv,
    map_sub, coeff_mk, coeff_C, ite_eq_right (Nat.succ_ne_zero n), sub_zero]

end DkMath.BSD
