/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.GNGeneralHenselLift
import DkMath.ABC.EvaluationDepthFamily
import DkMath.NumberTheory.GNThreeHenselDepth
import Lean.Util.CollectAxioms

open DkMath.ABC DkMath.CosmicFormulaBinom

/-- The cubic root 1 modulo 7 lifts uniquely to 29 modulo 49. -/
example : ∃! t : ℕ, t < 7 ∧ 7 ^ 2 ∣ GN 3 (1 + t * 7) 1 := by
  let T : Triple := ⟨1, 1, 2, by decide, by decide⟩
  have h := T.existsUnique_GN_lift_digit (d := 3) (q := 7) (j := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [T] using h

example : GN 3 29 1 = 931 ∧ 931 = 49 * 19 := by decide
example : GN 3 3 1 = 21 ∧ GN 3 4 1 = 31 := by decide
example : 4 < 7 ∧ 7 ^ 2 ∣ GN 3 (1 + 4 * 7) 1 := by decide
example : ∃! t : Fin 7, 7 ^ 2 ∣ GN 3 (1 + 7 * (t : ℕ)) 1 := by
  simpa using
    (DkMath.NumberTheory.existsUnique_GN_three_powLift_digit_of_primitive_nonramified
      (q := 7) (k := 1) (u := 1) (x := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide))
example : ¬ 3 ∣ GN 3 4 1 := by decide
example (r : ℕ) (hr : 1 ≤ r) :
    GN 2 (EvaluationDepthFamily.point r) 1 = 3 ^ r := by
  exact EvaluationDepthFamily.GTail_point r hr

private theorem valuation_one_of_dvd_not_sq {q n : ℕ}
    (hp : q.Prime) (hn : n ≠ 0) (h1 : q ∣ n) (h2 : ¬ q ^ 2 ∣ n) :
    padicValNat q n = 1 := by
  have ha : 1 ≤ padicValNat q n :=
    (DkMath.ABC.padicValNat_le_iff_dvd hp hn 1).mpr (by simpa using h1)
  have hb : ¬ 2 ≤ padicValNat q n := fun h =>
    h2 ((DkMath.ABC.padicValNat_le_iff_dvd hp hn 2).mp h)
  omega

example : padicValNat 3 (GN 3 3 1) = 1 ∧ padicValNat 7 (GN 3 3 1) = 1 := by
  rw [show GN 3 3 1 = 21 by decide]
  exact ⟨valuation_one_of_dvd_not_sq (by decide) (by decide) (by decide) (by decide),
    valuation_one_of_dvd_not_sq (by decide) (by decide) (by decide) (by decide)⟩

open Lean Elab Command
run_cmd do
  let roots := #[``DkMath.ABC.gnPolynomial,
    ``DkMath.ABC.GN_one_nat,
    ``DkMath.ABC.Triple.oddPrime_exponent_channel,
    ``DkMath.ABC.Triple.padic_GN_eq_exponent_of_odd_boundary_pos,
    ``DkMath.ABC.gnPolynomial_eval,
    ``DkMath.ABC.gnPolynomial_derivative_identity,
    ``DkMath.ABC.Triple.gnPolynomial_derivative_not_dvd,
    ``DkMath.ABC.Triple.existsUnique_GN_lift_digit,
    ``DkMath.ABC.Triple.padic_GN_eq_exponent_of_odd_boundary,
    ``DkMath.ABC.sum_eq_primePower_mul_quotients,
    ``DkMath.ABC.padic_sum_eq_common_add_quotients,
    ``DkMath.ABC.padic_binomial_GN_term,
    ``DkMath.ABC.GN_choose_padic_carry_count,
    ``DkMath.ABC.padic_binomial_GN_term_carries,
    ``DkMath.ABC.Triple.prime_fresh_of_dvd_GN,
    ``DkMath.ABC.Triple.prime_fresh_of_dvd_GN_pos,
    ``DkMath.ABC.GN_choose_carry_count, ``DkMath.ABC.cubic_sum_cancellation_seven]
  for root in roots do
    let axioms ← liftCoreM <| Lean.collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {root}: {ax}"
  logInfo "PASS: NOTE-008 partial API uses only allowed axioms."
