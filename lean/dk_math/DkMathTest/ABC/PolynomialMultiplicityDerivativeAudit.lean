/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.PolynomialMultiplicityDerivative
import Mathlib.Algebra.Field.ZMod
import Lean.Util.CollectAxioms

open Polynomial DkMath.CosmicFormula DkMath.ABC.PolynomialBridge
open DkMath.ABC.PolynomialGN DkMath.ABC.PolynomialMultiplicityDerivative

namespace PolynomialMultiplicityRegression
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem x_not_dvd_xadd1 : ¬ (X : ℚ[X]) ∣ (X + 1) ^ 2 := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  norm_num

private theorem xadd1_irred : Irreducible (X + 1 : ℚ[X]) := by
  simpa using (Polynomial.irreducible_X_sub_C (-1 : ℚ))

private theorem xadd1_not_dvd_x3 : ¬ (X + 1 : ℚ[X]) ∣ X ^ 3 := by
  intro hd
  have he := Polynomial.eval_dvd (x := (-1 : ℚ)) hd
  norm_num at he

-- Exact multiplicity before and after differentiation for the two distinct factors.
example : emultiplicity (X : ℚ[X]) (X ^ 3 * (X + 1) ^ 2) = 3 ∧
    emultiplicity (X : ℚ[X]) (derivative (X ^ 3 * (X + 1) ^ 2)) = 2 := by
  constructor
  · exact emultiplicity_eq_of_dvd_of_not_dvd (dvd_mul_right _ _)
      (by simpa using next_pow_not_dvd_factor (X : ℚ[X]) ((X + 1) ^ 2) 3 irreducible_X x_not_dvd_xadd1)
  · have h := emultiplicity_derivative_exact_of_factor (X : ℚ[X]) ((X + 1) ^ 2) 3
      (by decide) irreducible_X x_not_dvd_xadd1 (by norm_num) (by simp)
    norm_num at h ⊢
    exact h

example : emultiplicity (X + 1 : ℚ[X]) (X ^ 3 * (X + 1) ^ 2) = 2 ∧
    emultiplicity (X + 1 : ℚ[X]) (derivative (X ^ 3 * (X + 1) ^ 2)) = 1 := by
  have hF : (X ^ 3 * (X + 1) ^ 2 : ℚ[X]) = (X + 1) ^ 2 * X ^ 3 := by ring
  rw [hF]
  constructor
  · exact emultiplicity_eq_of_dvd_of_not_dvd (dvd_mul_right _ _)
      (by simpa using next_pow_not_dvd_factor (X + 1 : ℚ[X]) (X ^ 3) 2 xadd1_irred xadd1_not_dvd_x3)
  · have h := emultiplicity_derivative_exact_of_factor (X + 1 : ℚ[X]) (X ^ 3) 2
      (by decide) xadd1_irred xadd1_not_dvd_x3 (by norm_num) (by simp)
    norm_num at h ⊢
    exact h

example : emultiplicity (X : ℚ[X]) (derivative (X * (X + 1))) = 0 := by
  have hQ : ¬ (X : ℚ[X]) ∣ X + 1 := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    norm_num
  have h := emultiplicity_derivative_exact_of_factor (X : ℚ[X]) (X + 1) 1
    (by decide) irreducible_X hQ (by norm_num) (by simp)
  simpa using h

example : derivative (1 : ℚ[X]) = 0 ∧ emultiplicity (X : ℚ[X]) (derivative 1) = ⊤ := by
  simp [emultiplicity_zero_right]

-- In characteristic two, the exponent and the factor derivative are independent mechanisms.
example : emultiplicity (X : (ZMod 2)[X]) (X ^ 2 * (X + 1)) = 2 ∧
    derivative (X ^ 2 * (X + 1) : (ZMod 2)[X]) = X ^ 2 ∧
    emultiplicity (X : (ZMod 2)[X]) (derivative (X ^ 2 * (X + 1))) = 2 := by
  have hQ : ¬ (X : (ZMod 2)[X]) ∣ X + 1 := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    norm_num
  have hval := emultiplicity_eq_of_dvd_of_not_dvd (a := (X : (ZMod 2)[X]))
    (b := X ^ 2 * (X + 1)) (dvd_mul_right _ _)
    (by simpa using next_pow_not_dvd_factor (X : (ZMod 2)[X]) (X + 1) 2 irreducible_X hQ)
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hdx : derivative (X ^ 2 : (ZMod 2)[X]) = 0 := by
    rw [derivative_X_pow]
    change Polynomial.C (2 : ZMod 2) * (X : (ZMod 2)[X]) ^ (2 - 1) = 0
    rw [htwo, map_zero, zero_mul]
  have hd : derivative (X ^ 2 * (X + 1) : (ZMod 2)[X]) = X ^ 2 := by
    rw [derivative_mul, hdx]
    simp
  have hval2 : emultiplicity (X : (ZMod 2)[X]) (X ^ 2) = 2 := by
    apply emultiplicity_eq_of_dvd_of_not_dvd (dvd_refl _)
    simpa using next_pow_not_dvd_factor (X : (ZMod 2)[X]) 1 2 irreducible_X (by simp [X_dvd_iff])
  refine ⟨hval, hd, ?_⟩
  rw [hd]
  exact hval2

example : emultiplicity (X : (ZMod 2)[X]) (X ^ 2) = 2 ∧
    derivative (X ^ 2 : (ZMod 2)[X]) = 0 ∧
    emultiplicity (X : (ZMod 2)[X]) (derivative (X ^ 2)) = ⊤ := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hd : derivative (X ^ 2 : (ZMod 2)[X]) = 0 := by
    rw [derivative_X_pow]
    change Polynomial.C (2 : ZMod 2) * (X : (ZMod 2)[X]) ^ (2 - 1) = 0
    rw [htwo, map_zero, zero_mul]
  have hval : emultiplicity (X : (ZMod 2)[X]) (X ^ 2) = 2 := by
    apply emultiplicity_eq_of_dvd_of_not_dvd (dvd_refl _)
    simpa using next_pow_not_dvd_factor (X : (ZMod 2)[X]) 1 2 irreducible_X (by simp [X_dvd_iff])
  exact ⟨hval, hd, by rw [hd, emultiplicity_zero_right]⟩

example : emultiplicity (X : (ZMod 2)[X]) (X ^ 3) = 3 ∧
    emultiplicity (X : (ZMod 2)[X]) (derivative (X ^ 3)) = 2 := by
  have hQ : ¬ (X : (ZMod 2)[X]) ∣ (1 : (ZMod 2)[X]) := by simp [X_dvd_iff]
  constructor
  · have h := emultiplicity_eq_of_dvd_of_not_dvd (a := (X : (ZMod 2)[X]))
      (b := X ^ 3 * 1) (dvd_mul_right _ _)
      (by simpa using next_pow_not_dvd_factor (X : (ZMod 2)[X]) 1 3 irreducible_X hQ)
    simpa using h
  · have h := emultiplicity_derivative_exact_of_factor (X : (ZMod 2)[X]) 1 3
      (by decide) irreducible_X hQ (by decide) (by simp)
    simpa using h

/-- The reduced budget rederives zero depth for every positive exponent. -/
example (d : ℕ) (hd : 1 ≤ d) : depthDegree (GTail d 1 (X : ℚ[X]) 1) = 0 := by
  have hG : GTail d 1 (X : ℚ[X]) 1 ≠ 0 := (GTail_X_one_monic d hd).ne_zero
  have hH : (X : ℚ[X]) * GTail d 1 X 1 ≠ 0 := mul_ne_zero X_ne_zero hG
  have hV : (X + 1 : ℚ[X]) ≠ 0 := by
    simpa using (Polynomial.X_add_C_ne_zero (1 : ℚ))
  have hW : wronskian (1 : ℚ[X]) X ≠ 0 := by simp [wronskian]
  have hb := GTail_reduced_depth_budget (P := (X : ℚ[X])) (U := 1) hd
    isCoprime_one_right one_ne_zero hV hH (Nat.cast_ne_zero.mpr (by omega)) hW
  have hwdeg : (wronskian (1 : ℚ[X]) X).natDegree = 0 := by simp [wronskian]
  rw [hwdeg] at hb
  omega

-- Substitution produces one unit of depth and saturates the reduced budget.
example : depthDegree (1 : ℚ[X]) = 0 ∧
    depthDegree ((X ^ 2 - 2 : ℚ[X]) + 1) = 0 ∧
    depthDegree (X ^ 2 - 2 : ℚ[X]) = 0 ∧
    depthDegree (GTail 2 1 (X ^ 2 - 2 : ℚ[X]) 1) = 1 ∧
    (wronskian (1 : ℚ[X]) (X ^ 2 - 2)).natDegree = 1 := by
  have hC2 : Polynomial.C (2 : ℚ) = (2 : ℚ[X]) := map_ofNat _ _
  have hpsep : (X ^ 2 - 2 : ℚ[X]).Separable := by
    rw [← hC2]
    exact separable_X_pow_sub_C (2 : ℚ) (n := 2) (by norm_num) (by norm_num)
  have hvsep : ((X ^ 2 - 2 : ℚ[X]) + 1).Separable := by
    have he : ((X ^ 2 - 2 : ℚ[X]) + 1) = X ^ 2 - 1 := by ring
    rw [he]
    simpa using (separable_X_pow_sub_C (1 : ℚ) (n := 2) (by norm_num) (by norm_num))
  have hp := (squarefree_support_depth hpsep.ne_zero hpsep.squarefree).2
  have hv := (squarefree_support_depth hvsep.ne_zero hvsep.squarefree).2
  have hu := (squarefree_support_depth (one_ne_zero : (1 : ℚ[X]) ≠ 0) isUnit_one.squarefree).2
  have hg : GTail 2 1 (X ^ 2 - 2 : ℚ[X]) 1 = X ^ 2 := by
    norm_num [GTail, Finset.sum_range_succ]
  have hsX : supportDegree (X : ℚ[X]) = 1 := by
    have h := squarefree_support_depth (X_ne_zero : (X : ℚ[X]) ≠ 0)
      (irreducible_X : Irreducible (X : ℚ[X])).squarefree
    simpa only [natDegree_X] using h.1
  have hs : supportDegree (X ^ 2 : ℚ[X]) = 1 := by
    rw [supportDegree_pow _ (by decide), hsX]
  have he := natDegree_eq_support_add_depth (pow_ne_zero 2 (X_ne_zero : (X : ℚ[X]) ≠ 0))
  simp only [natDegree_pow, natDegree_X, mul_one] at he
  have hW : wronskian (1 : ℚ[X]) (X ^ 2 - 2) = Polynomial.C (2 : ℚ) * X := by
    rw [hC2]
    simp [wronskian, derivative_sub]
    ring
  refine ⟨hu, hv, hp, ?_, ?_⟩
  · rw [hg]
    omega
  · rw [hW]
    exact natDegree_C_mul_X 2 (by norm_num)

-- When the characteristic coefficient vanishes, the reduced budget is false.
example : depthDegree (GTail 4 1 (X : (ZMod 2)[X]) 1) = 2 ∧
    (wronskian (1 : (ZMod 2)[X]) X).natDegree = 0 := by
  have h := unit_GTail_frobenius_support_depth (p := 2) (k := ZMod 2)
    2 1 (by decide) (by decide) (by decide)
  norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at h
  constructor
  · omega
  · simp [wronskian]

end PolynomialMultiplicityRegression

open Lean Elab Command
run_cmd do
  let roots := #[
    ``DkMath.ABC.PolynomialGN.depthDegree_pow,
    ``DkMath.ABC.PolynomialGN.natDegree_wronskian_pow,
    ``DkMath.ABC.PolynomialGN.completion_reduced_depth_budget,
    ``DkMath.ABC.PolynomialGN.GTail_reduced_depth_budget,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.derivative_pow_mul,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.pow_pred_dvd_derivative,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.pow_dvd_derivative_iff,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.emultiplicity_derivative_lower_of_factor,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.emultiplicity_derivative_exact_of_factor,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.emultiplicity_derivative_ge_of_factor,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.exists_factor_at_multiplicity,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.emultiplicity_eq_multiplicity_of_irreducible,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.emultiplicity_derivative_lower,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.emultiplicity_derivative_exact,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.emultiplicity_derivative_ge,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.irreducible_derivative_ne_zero,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.emultiplicity_derivative_charZero,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.exponent_cast_eq_zero_iff,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.divRadical_dvd_gcd_derivative,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.next_pow_not_dvd_factor,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.emultiplicity_gcd_exact_of_factor,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.emultiplicity_gcd_vanish_of_factor,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.emultiplicity_radical_one,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.emultiplicity_divRadical_of_dvd,
    ``DkMath.ABC.PolynomialMultiplicityDerivative.gcd_derivative_associated_divRadical]
  for root in roots do
    let axioms ← liftCoreM <| Lean.collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {root}: {ax}"
  logInfo m!"PASS: {roots.size} NOTE-006 declarations use only allowed axioms."
