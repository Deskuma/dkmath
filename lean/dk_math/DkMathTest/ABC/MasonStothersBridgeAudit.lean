/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.MasonStothersBridge
import Mathlib.Algebra.Field.ZMod
import Lean.Util.CollectAxioms

open Polynomial UniqueFactorizationMonoid UniqueFactorizationDomain EuclideanDomain
open DkMath.ABC.PolynomialBridge

namespace MasonStothersRegression

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem radical_X_degree {k : Type*} [Field k] [DecidableEq k] :
    (radical (X : k[X])).natDegree = 1 := by
  rw [radical_of_prime (Polynomial.prime_X : Prime (X : k[X])), Polynomial.natDegree_normalize]
  exact natDegree_X

private theorem radical_X_add_one_degree {k : Type*} [Field k] [DecidableEq k] :
    (radical (X + 1 : k[X])).natDegree = 1 := by
  have hp : Prime (X + 1 : k[X]) := by
    simpa using (Polynomial.prime_X_sub_C (-1 : k))
  rw [radical_of_prime hp, Polynomial.natDegree_normalize]
  simp

private theorem coprime_X_Xadd1 {k : Type*} [Field k] :
    IsCoprime (X : k[X]) (X + 1) := by
  refine ⟨-1, 1, ?_⟩
  ring

private theorem radical_X_mul_Xadd1_degree {k : Type*} [Field k] [DecidableEq k] :
    (radical ((X : k[X]) * (X + 1))).natDegree = 2 := by
  have h := supportDegree_mul (coprime_X_Xadd1 (k := k))
  simpa [supportDegree, radical_X_degree, radical_X_add_one_degree] using h

-- (1,X,X+1): exact maximum, radical degree, Wronskian, and the attained bound.
example : max (max (1 : ℚ[X]).natDegree (X : ℚ[X]).natDegree)
    (X + 1 : ℚ[X]).natDegree = 1 ∧
    (radical ((1 : ℚ[X]) * X * (X + 1))).natDegree = 2 ∧
    wronskian (1 : ℚ[X]) X = 1 := by
  simp [radical_X_mul_Xadd1_degree, wronskian]

-- The output may be constant; it is the maximum degree that matters.
example : (X ^ 2 : ℚ[X]) + (1 - X ^ 2) = 1 ∧
    max (max (X ^ 2 : ℚ[X]).natDegree (1 - X ^ 2 : ℚ[X]).natDegree)
      (1 : ℚ[X]).natDegree = 2 := by
  constructor
  · ring
  · have hn : (1 - X ^ 2 : ℚ[X]).natDegree = 2 := by
      have h : (1 - X ^ 2 : ℚ[X]) = -(X ^ 2 - 1) := by ring
      rw [h, natDegree_neg]
      change ((X : ℚ[X]) ^ 2 - Polynomial.C (1 : ℚ)).natDegree = 2
      rw [natDegree_sub_C, natDegree_pow, natDegree_X]
    simp [hn, natDegree_pow]

-- The nonconstant-coordinate theorem applies even though C = 1.
example : max (max (X ^ 2 : ℚ[X]).natDegree (1 - X ^ 2 : ℚ[X]).natDegree)
    (1 : ℚ[X]).natDegree + 1 ≤
    (radical ((X ^ 2 : ℚ[X]) * (1 - X ^ 2) * 1)).natDegree := by
  apply mason_add_max_of_nonconstant
  · exact pow_ne_zero _ Polynomial.X_ne_zero
  · intro hz
    have hdeg : (1 - X ^ 2 : ℚ[X]).natDegree = 2 := by
      have hp : (1 - X ^ 2 : ℚ[X]) = -(X ^ 2 - 1) := by ring
      rw [hp, natDegree_neg]
      change ((X : ℚ[X]) ^ 2 - Polynomial.C (1 : ℚ)).natDegree = 2
      rw [natDegree_sub_C, natDegree_pow, natDegree_X]
    rw [hz] at hdeg
    simp at hdeg
  · exact one_ne_zero
  · refine ⟨1, 1, ?_⟩
    ring
  · ring
  · simp [natDegree_pow]

-- All-constant triples show the necessity of nondegeneracy.
example : wronskian (1 : ℚ[X]) 1 = 0 ∧
    (radical ((1 : ℚ[X]) * 1 * 2)).natDegree = 0 ∧
    max (max (1 : ℚ[X]).natDegree (1 : ℚ[X]).natDegree) (2 : ℚ[X]).natDegree = 0 := by
  have hunit : IsUnit (2 : ℚ[X]) := by
    change IsUnit (Polynomial.C (2 : ℚ))
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map Polynomial.C
  simp [wronskian, radical_of_isUnit hunit]

-- In characteristic two, Frobenius makes a nonconstant triple derivative-zero.
example : derivative (X ^ 2 : (ZMod 2)[X]) = 0 ∧
    derivative (1 : (ZMod 2)[X]) = 0 ∧
    derivative (X ^ 2 + 1 : (ZMod 2)[X]) = 0 ∧
    IsCoprime (X ^ 2 : (ZMod 2)[X]) 1 ∧
    (X ^ 2 : (ZMod 2)[X]) + 1 = X ^ 2 + 1 ∧
    max (max (X ^ 2 : (ZMod 2)[X]).natDegree (1 : (ZMod 2)[X]).natDegree)
      (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 ∧
    (radical ((X ^ 2 : (ZMod 2)[X]) * 1 * (X ^ 2 + 1))).natDegree = 2 := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  have htwoP : (2 : (ZMod 2)[X]) = 0 := by
    change Polynomial.C (2 : ZMod 2) = 0
    rw [htwo, map_zero]
  have hsquare : (X ^ 2 + 1 : (ZMod 2)[X]) = (X + 1) ^ 2 := by
    calc
      _ = X ^ 2 + 2 * X + 1 := by rw [htwoP]; ring
      _ = _ := by ring
  have hrad : radical ((X ^ 2 : (ZMod 2)[X]) * 1 * (X ^ 2 + 1)) =
      radical (X * (X + 1) : (ZMod 2)[X]) := by
    rw [mul_one, hsquare, ← mul_pow, radical_pow _ (by decide)]
  have hd : derivative (X ^ 2 : (ZMod 2)[X]) = 0 := by
    rw [derivative_X_pow]
    simp [htwo]
  have hdeg : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := by
    rw [hsquare, natDegree_pow]
    simp
  refine ⟨hd, by simp, by simp [hd], ?_, rfl, ?_, ?_⟩
  · exact isCoprime_one_right
  · simp [natDegree_pow, hdeg]
  · rw [hrad]
    exact radical_X_mul_Xadd1_degree

-- Coprime in Q[X], but the corresponding integer values at 3 are not coprime.
example : IsCoprime (X + 1 : ℚ[X]) (X - 1) := by
  refine ⟨Polynomial.C (1 / 2 : ℚ), Polynomial.C (-1 / 2 : ℚ), ?_⟩
  ring_nf
  norm_num [← map_add]

example : Polynomial.eval 3 (X + 1 : ℤ[X]) = 4 ∧
    Polynomial.eval 3 (X - 1 : ℤ[X]) = 2 ∧ ¬ IsCoprime (4 : ℤ) 2 := by
  norm_num [Int.isCoprime_iff_gcd_eq_one, Int.gcd]

-- Pairwise coprimality in the positive-characteristic example follows from A+B=C.
example : IsCoprime (X ^ 2 : (ZMod 2)[X]) (X ^ 2 + 1) ∧
    IsCoprime (1 : (ZMod 2)[X]) (X ^ 2 + 1) := by
  have h : IsCoprime (X ^ 2 : (ZMod 2)[X]) 1 := isCoprime_one_right
  exact ⟨coprime_sum_left h rfl, coprime_sum_right h rfl⟩

end MasonStothersRegression

open Lean Elab Command
run_cmd do
  let roots := #[``DkMath.ABC.PolynomialBridge.coprime_sum_left,
    ``DkMath.ABC.PolynomialBridge.coprime_sum_right,
    ``DkMath.ABC.PolynomialBridge.mason_add,
    ``DkMath.ABC.PolynomialBridge.mason_add_max_of_derivative,
    ``DkMath.ABC.PolynomialBridge.mason_add_max_of_nonconstant,
    ``DkMath.ABC.PolynomialBridge.supportDegree,
    ``DkMath.ABC.PolynomialBridge.depthDegree,
    ``DkMath.ABC.PolynomialBridge.degreeGap,
    ``DkMath.ABC.PolynomialBridge.maxDegreeGap,
    ``DkMath.ABC.PolynomialBridge.natDegree_eq_support_add_depth,
    ``DkMath.ABC.PolynomialBridge.supportDegree_mul,
    ``DkMath.ABC.PolynomialBridge.depthDegree_mul,
    ``DkMath.ABC.PolynomialBridge.supportDegree_triple,
    ``DkMath.ABC.PolynomialBridge.degreeGap_output,
    ``DkMath.ABC.PolynomialBridge.maxDegreeGap_le_neg_one,
    ``DkMath.ABC.PolynomialBridge.degreeGap_le_neg_one,
    ``DkMath.ABC.PolynomialBridge.output_depth_budget,
    ``DkMath.ABC.PolynomialBridge.first_depth_budget,
    ``DkMath.ABC.PolynomialBridge.second_depth_budget,
    ``DkMath.ABC.PolynomialBridge.wronskian_sum_right,
    ``DkMath.ABC.PolynomialBridge.wronskian_sum_left,
    ``DkMath.ABC.PolynomialBridge.divRadical_triple_dvd_wronskian,
    ``DkMath.ABC.PolynomialBridge.depth_sum_le_wronskian,
    ``DkMath.ABC.PolynomialBridge.wronskian_degree_lt,
    ``DkMath.ABC.PolynomialBridge.output_depth_budget_of_wronskian]
  for root in roots do
    let axioms ← liftCoreM <| Lean.collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {root}: {ax}"
  logInfo m!"PASS: {roots.size} polynomial declarations use only allowed axioms."

