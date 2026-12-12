/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.PolynomialGN

open Polynomial DkMath.CosmicFormula DkMath.ABC.PolynomialBridge
open DkMath.ABC.PolynomialGN

namespace DkMath.ABC.PolynomialGN

variable {k : Type*} [Field k] [DecidableEq k]

/-- The depth of a positive power consists of the original depth plus
its known repeated copies. No characteristic assumption is needed. -/
theorem depthDegree_pow {F : k[X]} (hF : F ≠ 0) {d : ℕ} (hd : 1 ≤ d) :
    depthDegree (F ^ d) = depthDegree F + (d - 1) * F.natDegree := by
  have hs := supportDegree_pow F (show d ≠ 0 by omega)
  have hFsplit := natDegree_eq_support_add_depth hF
  have hpow := natDegree_eq_support_add_depth (pow_ne_zero d hF)
  rw [hs, natDegree_pow] at hpow
  have hd' : d = (d - 1) + 1 := by omega
  have heq : d * F.natDegree = (d - 1) * F.natDegree + F.natDegree := by
    nth_rw 1 [hd']
    simp [Nat.add_mul]
  omega

omit [DecidableEq k] in
/-- Exact Wronskian degree of powers when no factor vanishes. -/
theorem natDegree_wronskian_pow {U V : k[X]} {d : ℕ} (hd : 1 ≤ d)
    (hU : U ≠ 0) (hV : V ≠ 0) (hcast : (d : k) ≠ 0)
    (hw : wronskian U V ≠ 0) :
    (wronskian (U ^ d) (V ^ d)).natDegree =
      (d - 1) * (U.natDegree + V.natDegree) + (wronskian U V).natDegree := by
  have hc : (d : k[X]) ≠ 0 := by
    change Polynomial.C (d : k) ≠ 0
    exact Polynomial.C_ne_zero.mpr hcast
  have huv : U * V ≠ 0 := mul_ne_zero hU hV
  have hp : (U * V) ^ (d - 1) ≠ 0 := pow_ne_zero _ huv
  rw [wronskian_pow d hd, natDegree_mul (mul_ne_zero hc hp) hw,
    natDegree_mul hc hp, natDegree_pow, natDegree_mul hU hV]
  have hconst : (d : k[X]).natDegree = 0 := by
    change (Polynomial.C (d : k)).natDegree = 0
    simp
  rw [hconst, zero_add]

/-- Remove the forced multiplicities in U^d and V^d from the common
Wronskian degree budget. -/
theorem completion_reduced_depth_budget {U P : k[X]} {d : ℕ} (hd : 1 ≤ d)
    (hcop : IsCoprime P U) (hU : U ≠ 0) (hV : P + U ≠ 0)
    (hH : P * GTail d 1 P U ≠ 0) (hcast : (d : k) ≠ 0)
    (hw : wronskian U (P + U) ≠ 0) :
    depthDegree U + depthDegree (P + U) + depthDegree (P * GTail d 1 P U) ≤
      (wronskian U (P + U)).natDegree := by
  have hs : U ^ d + P * GTail d 1 P U = (P + U) ^ d := (pow_add_GTail d P U).symm
  have hW : wronskian (U ^ d) ((P + U) ^ d) ≠ 0 :=
    (wronskian_pow_ne_zero_iff d hd hU hV hcast).2 hw
  have hW' : wronskian (U ^ d) (P * GTail d 1 P U) ≠ 0 := by
    rwa [← wronskian_sum_right hs]
  have hb := depth_sum_le_wronskian (pow_ne_zero d hU) hH (pow_ne_zero d hV)
    (coprime_gap_body d hcop) hs hW'
  rw [← wronskian_sum_right hs, natDegree_wronskian_pow hd hU hV hcast hw,
    depthDegree_pow hU hd, depthDegree_pow hV hd] at hb
  nlinarith

/-- Splitting the body into its two coprime factors isolates GN depth. -/
theorem GTail_reduced_depth_budget {U P : k[X]} {d : ℕ} (hd : 1 ≤ d)
    (hcop : IsCoprime P U) (hU : U ≠ 0) (hV : P + U ≠ 0)
    (hH : P * GTail d 1 P U ≠ 0) (hcast : (d : k) ≠ 0)
    (hw : wronskian U P ≠ 0) :
    depthDegree U + depthDegree (P + U) + depthDegree P +
      depthDegree (GTail d 1 P U) ≤ (wronskian U P).natDegree := by
  have hw' : wronskian U (P + U) ≠ 0 := by
    simpa only [wronskian_add_right, wronskian_self_eq_zero, add_zero] using hw
  have h := completion_reduced_depth_budget hd hcop hU hV hH hcast hw'
  rw [depthDegree_mul (left_ne_zero_of_mul hH) (right_ne_zero_of_mul hH)
    (coprime_gap_GTail d hd hcop hcast)] at h
  simpa only [wronskian_add_right, wronskian_self_eq_zero, add_zero, add_assoc] using h

end DkMath.ABC.PolynomialGN
