/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.GNGeneralHenselLift
import DkMath.ABC.EvaluationDepthFamily
import DkMath.NumberTheory.GNThreeHenselDepth
import DkMath.ABC.GNBalanceDepthLayers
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

private theorem valuation_eq_of_powers {q n k : ℕ} (hp : q.Prime) (hn : n ≠ 0)
    (hlo : q ^ k ∣ n) (hhi : ¬ q ^ (k + 1) ∣ n) : padicValNat q n = k := by
  have h₁ := (DkMath.ABC.padicValNat_le_iff_dvd hp hn k).mpr hlo
  have h₂ := mt (DkMath.ABC.padicValNat_le_iff_dvd hp hn (k + 1)).mp hhi
  omega

example : GN 3 1 1 = 7 ∧ padicValNat 7 (GN 3 1 1) = 1 := by
  rw [show GN 3 1 1 = 7 by decide]
  exact ⟨rfl, valuation_one_of_dvd_not_sq (by decide) (by decide) (by decide) (by decide)⟩

example : padicValNat 7 (gnBinomialTerm 3 1 1 0) = 0 ∧
    padicValNat 7 (gnBinomialTerm 3 1 1 1) = 0 ∧
    padicValNat 7 (gnBinomialTerm 3 1 1 2) = 0 :=
  ⟨by simpa only [Nat.padicValNat_def] using multiplicity_eq_zero_of_not_dvd (by decide),
    by simpa only [Nat.padicValNat_def] using multiplicity_eq_zero_of_not_dvd (by decide),
    by simpa only [Nat.padicValNat_def] using multiplicity_eq_zero_of_not_dvd (by decide)⟩

example : padicValNat 7 (Nat.choose 3 1) = 0 ∧
    ((Finset.Ico 1 1).filter (fun j => 7 ^ j ≤ 1 % 7 ^ j + 2 % 7 ^ j)).card = 0 :=
  ⟨(GN_choose_padic_carry_count (q := 7) (d := 3) (i := 1) (bound := 1)
    (by decide) (by decide) (by decide)).trans (by decide), by decide⟩

example : (gnPolynomial 3 1).derivative.eval 1 % 7 = 5 := by
  have h := congrArg (Polynomial.eval (1 : ℤ)) (gnPolynomial_derivative_identity 3 1)
  have hv : (gnPolynomial 3 1).eval 1 = 7 :=
    (gnPolynomial_eval 3 1 1).trans (by decide)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, one_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_C, hv] at h
  have hder : (gnPolynomial 3 1).derivative.eval 1 = 5 := by omega
  rw [hder]
  decide

example : padicValNat 7 (GN 3 29 1) = 2 :=
  valuation_eq_of_powers (by decide) (by decide) (by decide) (by decide)

example (r : ℕ) (hr : 1 ≤ r) :
    let a := EvaluationDepthFamily.point r
    a ≠ 0 ∧ ¬ 3 ∣ a ∧
    padicValNat 3 (gnBinomialTerm 2 a 1 0) = 0 ∧
    padicValNat 3 (gnBinomialTerm 2 a 1 1) = 0 ∧
    padicValNat 3 (Nat.choose 2 1) = 0 ∧ padicValNat 3 (Nat.choose 2 2) = 0 ∧
    ((Finset.Ico 1 1).filter (fun j => 3 ^ j ≤ 1 % 3 ^ j + 1 % 3 ^ j)).card = 0 ∧
    ((Finset.Ico 1 1).filter (fun j => 3 ^ j ≤ 2 % 3 ^ j + 0 % 3 ^ j)).card = 0 ∧
    padicValNat 3 (GN 2 a 1) = r := by
  let a := EvaluationDepthFamily.point r
  have ha := (EvaluationDepthFamily.point_pos hr).ne'
  have hna : ¬ 3 ∣ a := by
    intro h
    have hc := (EvaluationDepthFamily.point_coprime_value hr).coprime_dvd_left h
    exact (Nat.prime_three.coprime_iff_not_dvd.mp hc) (dvd_pow_self 3 (by omega))
  refine ⟨ha, hna, ?_, ?_, ?_, ?_, by decide, by decide, ?_⟩
  · simpa only [Nat.padicValNat_def] using
      multiplicity_eq_zero_of_not_dvd (by simp [gnBinomialTerm, Nat.choose])
  · have hnot : ¬ 3 ∣ gnBinomialTerm 2 a 1 1 := by
      simpa [gnBinomialTerm, Nat.choose] using hna
    simpa only [Nat.padicValNat_def] using
      multiplicity_eq_zero_of_not_dvd hnot
  · simpa only [Nat.padicValNat_def] using multiplicity_eq_zero_of_not_dvd (by decide)
  · simpa only [Nat.padicValNat_def] using multiplicity_eq_zero_of_not_dvd (by decide)
  · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Nat.padicValNat_def,
      show GN 2 a 1 = 3 ^ r from EvaluationDepthFamily.GTail_point r hr,
      Nat.multiplicity_pow, Nat.Prime.multiplicity_self]
    simp

private def uniqueMinTerms (i : Fin 3) : ℕ := ![9, 3, 18] i

example : padicValNat 3 30 = 1 := by
  rw [← show (∑ i : Fin 3, uniqueMinTerms i) = 30 by decide]
  have h : padicValNat 3 (uniqueMinTerms 1) = 1 :=
    valuation_one_of_dvd_not_sq (by decide) (by decide) (by decide) (by decide)
  rw [← h]
  apply padic_sum_eq_of_unique_min Finset.univ uniqueMinTerms Nat.prime_three (by simp)
  · intro i _
    fin_cases i <;> decide
  · intro i _ hi
    rw [h]
    fin_cases i
    · apply (DkMath.ABC.padicValNat_le_iff_dvd Nat.prime_three _ 2).mpr <;> decide
    · exact (hi rfl).elim
    · apply (DkMath.ABC.padicValNat_le_iff_dvd Nat.prime_three _ 2).mpr <;> decide

example : padicValNat 3 1 = 0 ∧ padicValNat 3 2 = 0 :=
  ⟨by simpa only [Nat.padicValNat_def] using multiplicity_eq_zero_of_not_dvd (by decide),
    by simpa only [Nat.padicValNat_def] using multiplicity_eq_zero_of_not_dvd (by decide)⟩

example : padicValNat 3 (∑ _ : Fin 2, (1 : ℕ)) = 0 := by
  rw [show (∑ _ : Fin 2, (1 : ℕ)) = 2 by decide]
  simpa only [Nat.padicValNat_def] using multiplicity_eq_zero_of_not_dvd (by decide)

example : padicValNat 3 (∑ i : Fin 2, (![1, 2] : Fin 2 → ℕ) i) = 1 := by
  rw [show (∑ i : Fin 2, (![1, 2] : Fin 2 → ℕ) i) = 3 by decide]
  exact valuation_one_of_dvd_not_sq (by decide) (by decide) (by decide) (by decide)

example (a b q : ℕ) : GN 1 a b = 1 ∧ padicValNat q (GN 1 a b) = 0 := by
  simp [GN, Nat.padicValNat_def]

example : GNExceptionalValuationExcess 3 3 1 = 0 := by
  let T : Triple := ⟨3, 1, 4, by decide, by decide⟩
  exact T.GNExceptionalValuationExcess_eq_zero_of_oddPrime Nat.prime_three (by decide)

open Lean Elab Command
run_cmd do
  let roots := #[``DkMath.ABC.padic_sum_eq_of_lower_bound,
    ``DkMath.ABC.exists_min_padic_term,
    ``DkMath.ABC.padic_sum_eq_of_unique_min,
    ``DkMath.ABC.gnBinomialTerm,
    ``DkMath.ABC.padic_gnBinomialTerm_carries,
    ``DkMath.ABC.padic_GN_eq_of_term_lower_bound,
    ``DkMath.ABC.padic_GN_eq_of_unique_min_term,
    ``DkMath.ABC.Triple.exists_gnRatioUnit_orderOf_eq_prime,
    ``DkMath.ABC.Triple.prime_dvd_sub_one_of_mem_GNNonExceptionalSupport,
    ``DkMath.ABC.Triple.mod_eq_one_of_mem_GNNonExceptionalSupport,
    ``DkMath.ABC.factorization_pred_mul_log_eq_sum_depths,
    ``DkMath.ABC.GNNonExceptionalValuationExcess_eq_sum_prime_depths,
    ``DkMath.ABC.GNChannelMass_eq_firstLayer_add_repeatedLayers,
    ``DkMath.ABC.GNChannelMass_eq_sum_nonExceptionalLocalMass,
    ``DkMath.ABC.Triple.GNExceptionalValuationExcess_eq_zero_of_oddPrime,
    ``DkMath.ABC.GNCalibrationResidual,
    ``DkMath.ABC.ABCGNOddPrimeJointContract,
    ``DkMath.ABC.abc_positive_of_GNOddPrimeJointContract,
    ``DkMath.ABC.abcBoundAt_of_GNOddPrimeJointContract,
    ``DkMath.ABC.gnPolynomial,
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
  logInfo m!"PASS: {roots.size} NOTE-008 declarations and reused endpoints use only allowed axioms."
