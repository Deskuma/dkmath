/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.PolynomialGNReducedBudget

open Polynomial EuclideanDomain UniqueFactorizationMonoid
open DkMath.CosmicFormula DkMath.ABC.PolynomialBridge DkMath.ABC.PolynomialGN

namespace DkMath.ABC.PolynomialGN

variable {k : Type*} [Field k] [DecidableEq k]

/-- Radical quotient of a positive power, retaining the actual polynomial. -/
theorem divRadical_pow (F : k[X]) {d : ℕ} (hd : 1 ≤ d) :
    divRadical (F ^ d) = F ^ (d - 1) * divRadical F := by
  have h := radical_mul_divRadical (a := F ^ d)
  rw [radical_pow F (by omega : d ≠ 0)] at h
  apply mul_left_cancel₀ (radical_ne_zero (a := F))
  calc
    radical F * divRadical (F ^ d) = F ^ d := h
    _ = F ^ (d - 1) * F := by
      conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ]
    _ = F ^ (d - 1) * (radical F * divRadical F) := by rw [radical_mul_divRadical]
    _ = radical F * (F ^ (d - 1) * divRadical F) := by ring

/-- Cancel the known nonzero power factor in the common Wronskian divisibility. -/
theorem completion_reduced_divisibility {U P : k[X]} {d : ℕ} (hd : 1 ≤ d)
    (hcop : IsCoprime P U) (hU : U ≠ 0) (hV : P + U ≠ 0)
    (hcast : (d : k) ≠ 0) :
    divRadical U * divRadical (P * GTail d 1 P U) * divRadical (P + U) ∣
      wronskian U (P + U) := by
  have hs : U ^ d + P * GTail d 1 P U = (P + U) ^ d := (pow_add_GTail d P U).symm
  have hc := coprime_gap_body d hcop
  have hcv := (coprime_sum_left hc hs).mul_left (coprime_sum_right hc hs)
  have h := completion_divRadical_dvd_wronskian d hcop
  rw [divRadical_mul hcv, divRadical_mul hc, divRadical_pow _ hd,
    divRadical_pow _ hd, wronskian_pow d hd, mul_pow] at h
  have h1 : (U * (P + U)) ^ (d - 1) *
      (divRadical U * divRadical (P * GTail d 1 P U) * divRadical (P + U)) ∣
      (U * (P + U)) ^ (d - 1) * ((d : k[X]) * wronskian U (P + U)) := by
    rw [mul_pow]
    convert h using 1 <;> ring
  have hnonzero : (U * (P + U)) ^ (d - 1) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hU hV)
  have h2 := (mul_dvd_mul_iff_left hnonzero).1 h1
  have hu : IsUnit (d : k[X]) := by
    change IsUnit (Polynomial.C (d : k))
    exact (isUnit_iff_ne_zero.mpr hcast).map Polynomial.C
  exact hu.dvd_mul_left.mp h2

/-- When the gap and GN are coprime, their radical quotients split as factors. -/
theorem GTail_reduced_divisibility {U P : k[X]} {d : ℕ} (hd : 1 ≤ d)
    (hcop : IsCoprime P U) (hU : U ≠ 0) (hV : P + U ≠ 0)
    (hcast : (d : k) ≠ 0) :
    divRadical U * (divRadical P * divRadical (GTail d 1 P U)) * divRadical (P + U) ∣
      wronskian U (P + U) := by
  have h := completion_reduced_divisibility hd hcop hU hV hcast
  rw [divRadical_mul (coprime_gap_GTail d hd hcop hcast)] at h
  exact h

end DkMath.ABC.PolynomialGN
