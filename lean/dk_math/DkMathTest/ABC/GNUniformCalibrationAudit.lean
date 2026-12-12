/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.GNCalibrationDepthFrontier
import DkMath.ABC.GNBalanceCubicShell
import Lean.Util.CollectAxioms

namespace DkMath.ABC
open DkMath.CosmicFormulaBinom

private def unitTriple (a : ℕ) : Triple := ⟨a, 1, a + 1, rfl, Nat.coprime_one_right a⟩

example : GN 3 1 1 = 7 ∧ GN 3 3 1 = 21 ∧ GNExceptionalSupportProduct 3 1 1 = 1 ∧
    GNExceptionalSupportProduct 3 3 1 = 3 := by
  rw [GNExceptionalSupportProduct_three_one_eq_if, GNExceptionalSupportProduct_three_one_eq_if]
  decide

private theorem cubic_return (a : ℕ) :
    GNReturnSlack (unitTriple a) 3 =
      Real.log (((GN 3 a 1 : ℕ) : ℝ) / ((a : ℝ) + 1) ^ 2) := by
  have h : (((a : ℝ) + 1) ^ 2) ≠ 0 := by positivity
  have hg : ((GN 3 a 1 : ℕ) : ℝ) ≠ 0 := by
    rw [DkMath.NumberTheory.GN_three_dual_explicit]
    positivity
  rw [Real.log_div hg h, Real.log_pow]
  norm_num [GNReturnSlack, unitTriple]

example : GNReturnSlack (unitTriple 1) 3 = Real.log (7 / 4) ∧
    GNReturnSlack (unitTriple 3) 3 = Real.log (21 / 16) := by
  constructor
  · rw [cubic_return, show GN 3 1 1 = 7 by decide]
    norm_num
  · rw [cubic_return, show GN 3 3 1 = 21 by decide]
    norm_num

example : GNChannelMass (unitTriple 1) 3 = Real.log 7 ∧
    GNChannelMass (unitTriple 3) 3 = Real.log 7 := by
  have hx : GNExceptionalSupportProduct 3 1 1 = 1 := by
    rw [GNExceptionalSupportProduct_three_one_eq_if]
    decide
  have hy : GNExceptionalSupportProduct 3 3 1 = 3 := by
    rw [GNExceptionalSupportProduct_three_one_eq_if]
    decide
  constructor
  · rw [(unitTriple 1).GNChannelMass_eq_height Nat.prime_three (by decide) (by decide) (by decide)]
    unfold GNReturnSlack
    change _ + (Real.log ((GN 3 1 1 : ℕ) : ℝ) - _) -
      Real.log (GNExceptionalSupportProduct 3 1 1 : ℝ) = _
    rw [hx, show GN 3 1 1 = 7 by decide]
    norm_num
  · rw [(unitTriple 3).GNChannelMass_eq_height Nat.prime_three (by decide) (by decide) (by decide)]
    unfold GNReturnSlack
    change _ + (Real.log ((GN 3 3 1 : ℕ) : ℝ) - _) -
      Real.log (GNExceptionalSupportProduct 3 3 1 : ℝ) = _
    rw [hy, show GN 3 3 1 = 21 by decide]
    norm_num only [Nat.cast_ofNat]
    rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring

example : ∃! t : ℕ, t < 7 ∧ 7 ^ 3 ∣ GN 3 (29 + t * 7 ^ 2) 1 :=
  (unitTriple 29).existsUnique_GN_lift_digit (d := 3) (q := 7) (j := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

example (T : Triple) (ha : 0 < T.a) (hb : 0 < T.b) : GNReturnSlack T 1 ≤ 0 := by
  simpa using (T.GNReturnSlack_bounds (n := 1) le_rfl ha hb).2

example (ε : ℝ) :
    ABCBoundAt ε ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Triple, 0 < T.a → 0 < T.b →
      GNCalibrationResidual T 3 (2 * (1 + ε)) ≤ C := by
  simpa [GNCalibrationBoundAt] using
    (abcBoundAt_iff_GNCalibrationBoundAt Nat.prime_three (by decide) ε)

example (ε : ℝ) (he : 0 ≤ ε) :
    GNCalibrationResidual (unitTriple 1) 3 (((3 - 1 : ℕ) : ℝ) * (1 + ε)) ≤ Real.log 3 :=
  (unitTriple 1).GNCalibrationResidual_le_of_squarefree Nat.prime_three (by decide)
    (by decide) (by decide) he Nat.prime_two.squarefree

example (K : ℕ) : ∃ a : ℕ, 0 < a ∧ 7 ^ (K + 1) ∣ GN 3 a 1 :=
  exists_pos_cubic_GN_seven_pow_dvd K

end DkMath.ABC

open Lean Elab Command
run_cmd do
  let roots := #[
    ``DkMath.ABC.Triple.GN_return_bounds, ``DkMath.ABC.Triple.GNReturnSlack_bounds,
    ``DkMath.ABC.Triple.GNExceptional_log_bounds, ``DkMath.ABC.Triple.GNChannelMass_eq_height,
    ``DkMath.ABC.Triple.GNChannelMass_error,
    ``DkMath.ABC.Triple.GNCalibrationResidual_le_of_bounded_output,
    ``DkMath.ABC.Triple.GNCalibrationResidual_eq_gap, ``DkMath.ABC.Triple.GNCalibrationResidual_error,
    ``DkMath.ABC.GNCalibrationBoundAt, ``DkMath.ABC.abcBoundAt_iff_GNCalibrationBoundAt,
    ``DkMath.ABC.abcConjecture_iff_cubicCalibration, ``DkMath.ABC.exists_pos_cubic_GN_seven_pow_dvd,
    ``DkMath.ABC.exists_cubic_seven_depth, ``DkMath.ABC.Triple.GNCalibrationResidual_le_of_output_debt,
    ``DkMath.ABC.Triple.GNCalibrationResidual_le_of_squarefree, ``DkMath.ABC.GNCalibrationDepthTail,
    ``DkMath.ABC.GNChannelMass_le_cutoff_add_tail, ``DkMath.ABC.abcBoundAt_of_GN_depth_tail_budget,
    ``DkMath.ABC.Triple.oddPrimeJointPressure_iff_calibrationResidual_le,
    ``DkMath.ABC.Triple.abcEpsilon_eq_GNEpsilon_add_exactCalibrationCorrection,
    ``DkMath.ABC.GNPointwiseCalibrationCorrection_eq_exact_add_normalized_slack,
    ``DkMath.ABC.Triple.log_GN_eq_log_exceptional_add_log_nonExceptional_add_excess,
    ``DkMath.ABC.GNReturnSlack, ``DkMath.ABC.GNExceptionalSupportProduct_three_one_eq_if]
  for root in roots do
    let axioms ← liftCoreM <| Lean.collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {root}: {ax}"
  logInfo m!"PASS: {roots.size} NOTE-009 declarations and reused endpoints."
