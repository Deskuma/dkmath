/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.PolynomialGN
import Mathlib.Algebra.Field.ZMod
import Lean.Util.CollectAxioms

open Polynomial DkMath.CosmicFormula DkMath.ABC.PolynomialGN DkMath.ABC.PolynomialBridge

namespace PolynomialGNRegression
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

example : GTail 1 1 (X : ℚ[X]) 1 = 1 := GTail_one _ _
example : GTail 2 1 (X : ℚ[X]) 1 = X + 2 := by
  norm_num [GTail, Finset.sum_range_succ]
  ring
example : GTail 3 1 (X : ℚ[X]) 1 = X ^ 2 + 3 * X + 3 := by
  norm_num [GTail, Finset.sum_range_succ]
  ring
example : supportDegree (GTail 3 1 (X : ℚ[X]) 1) = 2 ∧
    depthDegree (GTail 3 1 (X : ℚ[X]) 1) = 0 := by
  simpa using unit_GTail_support_depth (k := ℚ) 3 (by decide) (by norm_num)

example : GTail 2 1 (X ^ 2 - 2 : ℚ[X]) 1 = X ^ 2 := by
  norm_num [GTail, Finset.sum_range_succ]

example : wronskian (1 : ℚ[X]) ((X + 1) ^ 3) = 3 * (X + 1) ^ 2 := by
  have hc : Polynomial.C (3 : ℚ) = (3 : ℚ[X]) := map_ofNat _ _
  simp [wronskian, derivative_pow, hc]

example : GTail 2 1 (X : (ZMod 2)[X]) 1 = X := by
  have h := GTail_frobenius (p := 2) (k := ZMod 2) 1 1 (P := X) (U := 1) X_ne_zero
  simpa [GTail_one] using h
private theorem three_zmod_poly : (3 : (ZMod 2)[X]) = 1 := by
  change Polynomial.C (3 : ZMod 2) = Polynomial.C 1
  congr 1

private theorem g3_mod2 : GTail 3 1 (X : (ZMod 2)[X]) 1 = X ^ 2 + X + 1 := by
  norm_num [GTail, Finset.sum_range_succ]
  rw [three_zmod_poly]
  ring

example : GTail 3 1 (X : (ZMod 2)[X]) 1 = X ^ 2 + X + 1 := g3_mod2
example : GTail 4 1 (X : (ZMod 2)[X]) 1 = X ^ 3 := by
  have h := GTail_frobenius (p := 2) (k := ZMod 2) 2 1 (P := X) (U := 1) X_ne_zero
  simpa [GTail_one] using h
example : GTail 6 1 (X : (ZMod 2)[X]) 1 = X * (X ^ 2 + X + 1) ^ 2 := by
  have h := GTail_frobenius (p := 2) (k := ZMod 2) 1 3 (P := X) (U := 1) X_ne_zero
  norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, pow_one, one_mul, g3_mod2] at h
  exact h
example : GTail 8 1 (X : (ZMod 2)[X]) 1 = X ^ 7 := by
  have h := GTail_frobenius (p := 2) (k := ZMod 2) 3 1 (P := X) (U := 1) X_ne_zero
  simpa [GTail_one] using h

example : supportDegree (GTail 2 1 (X : (ZMod 2)[X]) 1) = 1 ∧
    depthDegree (GTail 2 1 (X : (ZMod 2)[X]) 1) = 0 := by
  have h := unit_GTail_frobenius_support_depth (p := 2) (k := ZMod 2) 1 1 (by decide) (by decide) (by decide)
  norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at h
  omega
example : supportDegree (GTail 3 1 (X : (ZMod 2)[X]) 1) = 2 ∧
    depthDegree (GTail 3 1 (X : (ZMod 2)[X]) 1) = 0 := by
  have h := unit_GTail_support_depth (k := ZMod 2) 3 (by decide) (by decide)
  norm_num only [Nat.reduceSub] at h
  exact h
example : supportDegree (GTail 4 1 (X : (ZMod 2)[X]) 1) = 1 ∧
    depthDegree (GTail 4 1 (X : (ZMod 2)[X]) 1) = 2 := by
  have h := unit_GTail_frobenius_support_depth (p := 2) (k := ZMod 2) 2 1 (by decide) (by decide) (by decide)
  norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at h
  omega
example : supportDegree (GTail 6 1 (X : (ZMod 2)[X]) 1) = 3 ∧
    depthDegree (GTail 6 1 (X : (ZMod 2)[X]) 1) = 2 := by
  have h := unit_GTail_frobenius_support_depth (p := 2) (k := ZMod 2) 1 3 (by decide) (by decide) (by decide)
  norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at h
  omega
example : supportDegree (GTail 8 1 (X : (ZMod 2)[X]) 1) = 1 ∧
    depthDegree (GTail 8 1 (X : (ZMod 2)[X]) 1) = 6 := by
  have h := unit_GTail_frobenius_support_depth (p := 2) (k := ZMod 2) 3 1 (by decide) (by decide) (by decide)
  norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at h
  omega

example : wronskian (1 : (ZMod 2)[X]) ((X + 1) ^ 2) = 0 ∧
    wronskian (1 : (ZMod 2)[X]) (X + 1) = 1 := by
  constructor
  · have h := wronskian_pow_eq_zero_of_cast_eq_zero 2 (by decide) (1 : (ZMod 2)[X]) (X + 1) (by decide)
    simpa only [one_pow] using h
  · simp [wronskian]

-- Substitution can create repeated factors even with coprime inputs.
example : IsCoprime (X ^ 2 - 2 : ℚ[X]) 1 ∧
    supportDegree (GTail 2 1 (X ^ 2 - 2 : ℚ[X]) 1) = 1 ∧
    depthDegree (GTail 2 1 (X ^ 2 - 2 : ℚ[X]) 1) = 1 := by
  have hg : GTail 2 1 (X ^ 2 - 2 : ℚ[X]) 1 = X ^ 2 := by
    norm_num [GTail, Finset.sum_range_succ]
  have hsX : supportDegree (X : ℚ[X]) = 1 := by
    have h := squarefree_support_depth (X_ne_zero : (X : ℚ[X]) ≠ 0)
      (irreducible_X : Irreducible (X : ℚ[X])).squarefree
    simpa only [natDegree_X] using h.1
  have hs : supportDegree (X ^ 2 : ℚ[X]) = 1 := by
    rw [supportDegree_pow _ (by decide), hsX]
  have he := natDegree_eq_support_add_depth (pow_ne_zero 2 (X_ne_zero : (X : ℚ[X]) ≠ 0))
  rw [hg]
  simp only [natDegree_pow, natDegree_X, mul_one] at he
  exact ⟨isCoprime_one_right, hs, by omega⟩

-- In characteristic 2 the gap and g₂ share X.
example : ¬ IsCoprime (X : (ZMod 2)[X]) (GTail 2 1 X 1) := by
  have hg : GTail 2 1 (X : (ZMod 2)[X]) 1 = X := by
    have h := GTail_frobenius (p := 2) (k := ZMod 2) 1 1 (P := X) (U := 1) X_ne_zero
    simpa [GTail_one] using h
  rw [hg, isCoprime_self]
  exact not_isUnit_X

-- Boundary specializations include zero exponent and zero gap.
example (P U : ℚ[X]) : GTail 0 1 P U = 0 ∧ GTail 1 1 P U = 1 ∧
    GTail 3 1 0 U = 3 * U ^ 2 := by
  refine ⟨GTail_zero P U, GTail_one P U, ?_⟩
  simpa only [show 3 - 1 = 2 by decide, Nat.cast_ofNat] using GTail_gap_zero 3 U

end PolynomialGNRegression

open Lean Elab Command
run_cmd do
  let roots := #[
    ``DkMath.ABC.PolynomialGN.pow_add_GTail,
    ``DkMath.ABC.PolynomialGN.mul_GTail_eq_pow_sub,
    ``DkMath.ABC.PolynomialGN.eval_GTail,
    ``DkMath.ABC.PolynomialGN.GTail_mul_degree,
    ``DkMath.ABC.PolynomialGN.GTail_zero,
    ``DkMath.ABC.PolynomialGN.GTail_one,
    ``DkMath.ABC.PolynomialGN.GTail_gap_zero,
    ``DkMath.ABC.PolynomialGN.GTail_base_zero,
    ``DkMath.ABC.PolynomialGN.coprime_power_sum,
    ``DkMath.ABC.PolynomialGN.coprime_gap_body,
    ``DkMath.ABC.PolynomialGN.coprime_base_GTail,
    ``DkMath.ABC.PolynomialGN.coprime_sum_body,
    ``DkMath.ABC.PolynomialGN.coprime_sum_GTail,
    ``DkMath.ABC.PolynomialGN.GTail_sub_head_dvd,
    ``DkMath.ABC.PolynomialGN.dvd_GTail_of_cast_eq_zero,
    ``DkMath.ABC.PolynomialGN.GTail_X_one_coeff_zero,
    ``DkMath.ABC.PolynomialGN.GTail_X_one_monic,
    ``DkMath.ABC.PolynomialGN.GTail_X_one_natDegree,
    ``DkMath.ABC.PolynomialGN.coprime_gap_GTail,
    ``DkMath.ABC.PolynomialGN.unit_body_coprime_succ,
    ``DkMath.ABC.PolynomialGN.unit_body_separable,
    ``DkMath.ABC.PolynomialGN.unit_body_squarefree,
    ``DkMath.ABC.PolynomialGN.unit_GTail_separable,
    ``DkMath.ABC.PolynomialGN.unit_GTail_squarefree,
    ``DkMath.ABC.PolynomialGN.squarefree_support_depth,
    ``DkMath.ABC.PolynomialGN.unit_GTail_support_depth,
    ``DkMath.ABC.PolynomialGN.GTail_natDegree_of_lt,
    ``DkMath.ABC.PolynomialGN.body_frobenius,
    ``DkMath.ABC.PolynomialGN.GTail_frobenius,
    ``DkMath.ABC.PolynomialGN.supportDegree_pow,
    ``DkMath.ABC.PolynomialGN.unit_GTail_frobenius_support_depth,
    ``DkMath.ABC.PolynomialGN.unit_GTail_frobenius_zero_support_depth,
    ``DkMath.ABC.PolynomialGN.wronskian_pow,
    ``DkMath.ABC.PolynomialGN.wronskian_pow_sum,
    ``DkMath.ABC.PolynomialGN.wronskian_pow_ne_zero_iff,
    ``DkMath.ABC.PolynomialGN.wronskian_pow_eq_zero_of_cast_eq_zero,
    ``DkMath.ABC.PolynomialGN.completion_divRadical_dvd_wronskian,
    ``DkMath.ABC.PolynomialGN.completion_body_depth_budget]
  for root in roots do
    let axioms ← liftCoreM <| Lean.collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {root}: {ax}"
  logInfo m!"PASS: {roots.size} PolynomialGN declarations use only allowed axioms."
