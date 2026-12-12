/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.IntegerPolynomialTaylor
import DkMath.ABC.PolynomialGNReducedDivisibility
import Lean.Util.CollectAxioms

open Polynomial DkMath.CosmicFormula DkMath.ABC DkMath.ABC.PolynomialBridge
open DkMath.ABC.PolynomialGN DkMath.ABC.EvaluationDepthFamily
open DkMath.ABC.IntegerPolynomialTransport

namespace IntegerTransportRegression

private theorem cert :
    (1 : ℤ[X]) * (X + 1) + (-1 : ℤ[X]) * (X - 1) = Polynomial.C 2 := by
  have hC : Polynomial.C (2 : ℤ) = (2 : ℤ[X]) := map_ofNat _ _
  rw [hC]
  ring

example (n : ℤ) : Nat.gcd ((X + 1 : ℤ[X]).eval n).natAbs
    ((X - 1 : ℤ[X]).eval n).natAbs ∣ 2 := by
  have h := eval_gcd_dvd_certificate cert n
  simpa using h

example : Nat.gcd ((X + 1 : ℤ[X]).eval 3).natAbs
    ((X - 1 : ℤ[X]).eval 3).natAbs = 2 := by norm_num

example (n : ℤ) {p : ℕ} (hp : p.Prime) (hpodd : p ≠ 2) :
    ¬ (p ∣ ((X + 1 : ℤ[X]).eval n).natAbs ∧
       p ∣ ((X - 1 : ℤ[X]).eval n).natAbs) := by
  apply prime_not_common_of_certificate cert n
  change ¬ p ∣ 2
  intro hp2
  exact hpodd ((Nat.dvd_prime (by decide : Nat.Prime 2)).1 hp2 |>.resolve_left hp.ne_one)

private theorem rad2 : rad 2 = 2 :=
  rad_eq_self_of_squarefree (by decide) (show Nat.Prime 2 by decide).squarefree
private theorem rad3 : rad 3 = 3 := rad_three
private theorem rad4 : rad 4 = 2 := by
  simpa [rad2] using (rad_pow_eq_rad (n := 2) (k := 2) (by decide))
private theorem rad9 : rad 9 = 3 := by
  simpa [rad3] using (rad_pow_eq_rad (n := 3) (k := 2) (by decide))
private theorem rad8 : rad 8 = 2 := by
  simpa [rad2] using (rad_pow_eq_rad (n := 2) (k := 3) (by decide))
private theorem rad27 : rad 27 = 3 := by
  simpa [rad3] using (rad_pow_eq_rad (n := 3) (k := 3) (by decide))
private theorem rad12 : rad 12 = 6 := by
  have h := rad_mul_coprime (a := 4) (b := 3) (by decide)
  norm_num [rad4, rad3] at h ⊢
  exact h
private theorem rad18 : rad 18 = 6 := by
  have h := rad_mul_coprime (a := 2) (b := 9) (by decide)
  norm_num [rad2, rad9] at h ⊢
  exact h
private theorem rad216 : rad 216 = 6 := by
  have h := rad_mul_coprime (a := 8) (b := 27) (by decide)
  norm_num [rad8, rad27] at h ⊢
  exact h
private theorem rad6 : rad 6 = 6 := by
  have h := rad_mul_coprime (a := 2) (b := 3) (by decide)
  norm_num [rad2, rad3] at h ⊢
  exact h

example : sqTail 12 = 2 ∧ sqTail 18 = 3 ∧ rad (Nat.gcd 12 18) = 6 ∧
    sqTail (12 * 18) = 36 := by
  norm_num [sqTail, rad12, rad18, rad216, rad6]

example : rad (Nat.gcd 8 9) = 1 ∧ sqTail (8 * 9) = sqTail 8 * sqTail 9 := by
  have h := sqTail_mul_gcd_identity (x := 8) (y := 9) (by decide) (by decide)
  norm_num at h ⊢
  exact h

-- The fixed polynomial is X+2, with derivative 1 and radical degree one.
example : GTail 2 1 (X : ℚ[X]) 1 = X + 2 ∧
    (GTail 2 1 (X : ℚ[X]) 1).derivative = 1 ∧ ¬ 3 ∣ 2 := by
  have hg : GTail 2 1 (X : ℚ[X]) 1 = X + 2 := by
    norm_num [GTail, Finset.sum_range_succ]
    ring
  refine ⟨hg, ?_, by decide⟩
  rw [hg]
  simp

-- The polynomial has zero depth while its fixed evaluation family has unbounded integer depth.
example : (GTail 2 1 (X : ℚ[X]) 1).Monic ∧
    Squarefree (GTail 2 1 (X : ℚ[X]) 1) ∧
    supportDegree (GTail 2 1 (X : ℚ[X]) 1) = 1 ∧
    depthDegree (GTail 2 1 (X : ℚ[X]) 1) = 0 ∧
    wronskian (1 : ℚ[X]) X = 1 := by
  have hs := unit_GTail_support_depth (k := ℚ) 2 (by decide) (by norm_num)
  exact ⟨GTail_X_one_monic 2 (by decide), unit_GTail_squarefree 2 (by decide) (by norm_num),
    by simpa using hs.1, hs.2, by simp [wronskian]⟩

example (r : ℕ) (hr : 1 ≤ r) : 0 < point r ∧
    GTail 2 1 (point r) 1 = 3 ^ r ∧ rad (3 ^ r) = 3 ∧
    sqTail (3 ^ r) = 3 ^ (r - 1) ∧ Nat.Coprime (point r) (3 ^ r) :=
  ⟨point_pos hr, GTail_point r hr, rad_three_pow r hr, sqTail_three_pow r hr,
    point_coprime_value hr⟩

example (r : ℕ) : Nat.Coprime (point r) 1 := Nat.coprime_one_right _

example : ∀ B : ℝ, ∃ r : ℕ, 1 ≤ r ∧ B < valuationExcess (GTail 2 1 (point r) 1) := by
  intro B
  obtain ⟨r, hr, h⟩ := valuationExcess_unbounded B
  exact ⟨r, hr, by rwa [GTail_point r hr]⟩

-- A good prime can still lift to arbitrarily deep integer evaluation values.
example : (X + 2 : ℤ[X]).eval 1 = 3 ∧ (X + 2 : ℤ[X]).eval 7 = 9 ∧
    (X + 2 : ℤ[X]).eval 25 = 27 ∧ (X + 2 : ℤ[X]).derivative.eval 1 = 1 := by
  norm_num

-- The generic lifting theorem finds a unique digit in each of the first two lifts.
example : ∃! t : ℕ, t < 3 ∧ (3 : ℤ) ^ (1 + 1) ∣
    (X + 2 : ℤ[X]).eval (1 + (t : ℤ) * (3 : ℤ) ^ 1) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply existsUnique_lift_digit (p := 3) (j := 1) (by decide) (X + 2 : ℤ[X]) 1
  · norm_num
  · norm_num

example : ∃! t : ℕ, t < 3 ∧ (3 : ℤ) ^ (2 + 1) ∣
    (X + 2 : ℤ[X]).eval (7 + (t : ℤ) * (3 : ℤ) ^ 2) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply existsUnique_lift_digit (p := 3) (j := 2) (by decide) (X + 2 : ℤ[X]) 7
  · norm_num
  · norm_num

end IntegerTransportRegression

open Lean Elab Command
run_cmd do
  let roots := #[
    ``DkMath.ABC.IntegerPolynomialTransport.eval_GTail,
    ``DkMath.ABC.IntegerPolynomialTransport.eval_int_map_rat,
    ``DkMath.ABC.IntegerPolynomialTransport.common_dvd_certificate,
    ``DkMath.ABC.IntegerPolynomialTransport.eval_gcd_dvd_certificate,
    ``DkMath.ABC.IntegerPolynomialTransport.prime_not_common_of_certificate,
    ``DkMath.ABC.IntegerPolynomialTransport.eval_coprime_of_unit_certificate,
    ``DkMath.ABC.IntegerPolynomialTransport.exists_integer_certificate_of_rat_coprime,
    ``DkMath.ABC.IntegerPolynomialTransport.exists_positive_integer_certificate_of_rat_coprime,
    ``DkMath.ABC.rad_mul_gcd_identity,
    ``DkMath.ABC.sqTail_mul_gcd_identity,
    ``DkMath.ABC.valuationExcess_mul_gcd_identity,
    ``DkMath.ABC.valuationExcess_le_of_certificate,
    ``DkMath.ABC.EvaluationDepthFamily.point,
    ``DkMath.ABC.EvaluationDepthFamily.point_pos,
    ``DkMath.ABC.EvaluationDepthFamily.GTail_two_nat,
    ``DkMath.ABC.EvaluationDepthFamily.GTail_point,
    ``DkMath.ABC.EvaluationDepthFamily.rad_three,
    ``DkMath.ABC.EvaluationDepthFamily.rad_three_pow,
    ``DkMath.ABC.EvaluationDepthFamily.sqTail_three_pow,
    ``DkMath.ABC.EvaluationDepthFamily.valuationExcess_three_pow,
    ``DkMath.ABC.EvaluationDepthFamily.valuationExcess_unbounded,
    ``DkMath.ABC.EvaluationDepthFamily.point_coprime_value,
    ``DkMath.ABC.IntegerPolynomialTransport.eval_add_sub_linear_dvd_sq,
    ``DkMath.ABC.IntegerPolynomialTransport.eval_add_prime_power_linear,
    ``DkMath.ABC.IntegerPolynomialTransport.unique_lift_digit_mod,
    ``DkMath.ABC.IntegerPolynomialTransport.lift_digit_iff,
    ``DkMath.ABC.IntegerPolynomialTransport.existsUnique_lift_digit,
    ``DkMath.ABC.PolynomialGN.divRadical_pow,
    ``DkMath.ABC.PolynomialGN.completion_reduced_divisibility,
    ``DkMath.ABC.PolynomialGN.GTail_reduced_divisibility]
  for root in roots do
    let axioms ← liftCoreM <| Lean.collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {root}: {ax}"
  logInfo m!"PASS: {roots.size} NOTE-007 declarations use only allowed axioms."
