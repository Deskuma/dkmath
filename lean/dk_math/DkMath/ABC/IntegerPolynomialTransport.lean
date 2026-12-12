/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Lib.Cosmic.GNProductDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.FractionRing

/-! Evaluation preserves GTail and transports explicit integral Bézout certificates.
The certificate controls common prime divisors, not the set of evaluation points. -/

open Polynomial DkMath.CosmicFormula

namespace DkMath.ABC.IntegerPolynomialTransport

/-- GTail commutes with evaluation for all commutative semirings. -/
theorem eval_GTail {R : Type*} [CommSemiring R] (d : ℕ) (P U : R[X]) (x : R) :
    (GTail d 1 P U).eval x = GTail d 1 (P.eval x) (U.eval x) :=
  map_GN (Polynomial.evalRingHom x) d P U

/-- Coefficient extension from integers to rationals commutes with evaluation. -/
theorem eval_int_map_rat (P : ℤ[X]) (n : ℤ) :
    (P.map (Int.castRingHom ℚ)).eval (n : ℚ) = ((P.eval n : ℤ) : ℚ) := by
  exact Polynomial.eval_map_apply (Int.castRingHom ℚ) n

/-- A common divisor of the two values divides the fixed certificate integer. -/
theorem common_dvd_certificate {F G A B : ℤ[X]} {N : ℤ}
    (hcert : A * F + B * G = Polynomial.C N) (n : ℤ) {z : ℤ}
    (hf : z ∣ F.eval n) (hg : z ∣ G.eval n) : z ∣ N := by
  have h := congrArg (Polynomial.eval n) hcert
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at h
  rw [← h]
  exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)

/-- The gcd of absolute values divides the absolute certificate, even at zero values. -/
theorem eval_gcd_dvd_certificate {F G A B : ℤ[X]} {N : ℤ}
    (hcert : A * F + B * G = Polynomial.C N) (n : ℤ) :
    Nat.gcd (F.eval n).natAbs (G.eval n).natAbs ∣ N.natAbs := by
  have hf : ((Nat.gcd (F.eval n).natAbs (G.eval n).natAbs : ℕ) : ℤ) ∣ F.eval n := by
    exact Int.gcd_dvd_left _ _
  have hg : ((Nat.gcd (F.eval n).natAbs (G.eval n).natAbs : ℕ) : ℤ) ∣ G.eval n := by
    exact Int.gcd_dvd_right _ _
  have hd := common_dvd_certificate hcert n hf hg
  exact (Int.natCast_dvd_natCast).mp (by simpa using (Int.dvd_natAbs.mpr hd))

/-- A prime outside the finite support of N cannot divide both evaluated values. -/
theorem prime_not_common_of_certificate {F G A B : ℤ[X]} {N : ℤ}
    (hcert : A * F + B * G = Polynomial.C N) (n : ℤ) {p : ℕ}
    (hpN : ¬ p ∣ N.natAbs) :
    ¬ (p ∣ (F.eval n).natAbs ∧ p ∣ (G.eval n).natAbs) := by
  intro h
  exact hpN ((Nat.dvd_gcd h.1 h.2).trans (eval_gcd_dvd_certificate hcert n))

/-- A unit certificate gives coprimality at every integer evaluation point. -/
theorem eval_coprime_of_unit_certificate {F G A B : ℤ[X]} {N : ℤ}
    (hcert : A * F + B * G = Polynomial.C N) (hN : N.natAbs = 1) (n : ℤ) :
    Nat.Coprime (F.eval n).natAbs (G.eval n).natAbs := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  have h := eval_gcd_dvd_certificate hcert n
  rw [hN] at h
  exact Nat.dvd_one.mp h

/-- Rational Bézout witnesses admit a single nonzero integral certificate.
The integer multiplier is shared by every later evaluation point. -/
theorem exists_integer_certificate_of_rat_coprime (F G : ℤ[X])
    (h : IsCoprime (F.map (Int.castRingHom ℚ)) (G.map (Int.castRingHom ℚ))) :
    ∃ A B : ℤ[X], ∃ N : ℤ, N ≠ 0 ∧ A * F + B * G = Polynomial.C N := by
  obtain ⟨a, b, hab⟩ := h
  let aZ : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) a
  let bZ : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) b
  obtain ⟨u, hu, ha⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) a
  obtain ⟨v, hv, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) b
  have hu0 : u ≠ 0 := nonZeroDivisors.ne_zero hu
  have hv0 : v ≠ 0 := nonZeroDivisors.ne_zero hv
  refine ⟨Polynomial.C v * aZ, Polynomial.C u * bZ, u * v, mul_ne_zero hu0 hv0, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _) 
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  change (Polynomial.C (v : ℚ) * (aZ.map (algebraMap ℤ ℚ))) * F.map (Int.castRingHom ℚ) +
    (Polynomial.C (u : ℚ) * (bZ.map (algebraMap ℤ ℚ))) * G.map (Int.castRingHom ℚ) =
      Polynomial.C ((u * v : ℤ) : ℚ)
  rw [ha, hb]
  have hCu : Polynomial.C (u : ℚ) = (u : ℚ[X]) := by simp
  have hCv : Polynomial.C (v : ℚ) = (v : ℚ[X]) := by simp
  simp only [zsmul_eq_mul, Int.cast_mul, ← hCu, ← hCv]
  rw [Polynomial.C_mul]
  linear_combination (Polynomial.C (u : ℚ) * Polynomial.C (v : ℚ)) * hab

/-- The common denominator may be chosen positive, after changing both signs. -/
theorem exists_positive_integer_certificate_of_rat_coprime (F G : ℤ[X])
    (h : IsCoprime (F.map (Int.castRingHom ℚ)) (G.map (Int.castRingHom ℚ))) :
    ∃ A B : ℤ[X], ∃ N : ℕ, 0 < N ∧ A * F + B * G = Polynomial.C (N : ℤ) := by
  obtain ⟨A, B, N, hN, hcert⟩ := exists_integer_certificate_of_rat_coprime F G h
  have hp : 0 < N.natAbs := Int.natAbs_pos.mpr hN
  rcases Int.natAbs_eq N with hpos | hneg
  · exact ⟨A, B, N.natAbs, hp, hcert.trans (congrArg Polynomial.C hpos)⟩
  · refine ⟨-A, -B, N.natAbs, hp, ?_⟩
    rw [hneg, map_neg] at hcert
    linear_combination -hcert

end DkMath.ABC.IntegerPolynomialTransport
