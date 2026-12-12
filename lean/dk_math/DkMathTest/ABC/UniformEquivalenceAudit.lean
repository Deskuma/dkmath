/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ABCFiniteException
import DkMath.ABC.ABCHeightDensity
import DkMath.ABC.GNUniformCalibration
import Lean.Util.CollectAxioms

namespace DkMath.ABC

private def t189 : Triple := ⟨1, 8, 9, by decide, by decide⟩
private def t123 : Triple := ⟨1, 2, 3, by decide, by decide⟩
private def t112 : Triple := ⟨1, 1, 2, by decide, by decide⟩

private theorem rad2 : rad 2 = 2 :=
  rad_eq_self_of_squarefree (by decide) (show Nat.Prime 2 by decide).squarefree
private theorem rad3 : rad 3 = 3 :=
  rad_eq_self_of_squarefree (by decide) (show Nat.Prime 3 by decide).squarefree
private theorem rad6 : rad 6 = 6 := by
  have h := rad_mul_coprime (a := 2) (b := 3) (by decide)
  norm_num [rad2, rad3] at h ⊢
  exact h
private theorem rad8 : rad 8 = 2 := by
  simpa [rad2] using (rad_pow_eq_rad (n := 2) (k := 3) (by decide))
private theorem rad9 : rad 9 = 3 := by
  simpa [rad3] using (rad_pow_eq_rad (n := 3) (k := 2) (by decide))
private theorem rad72 : rad 72 = 6 := by
  have h := rad_mul_coprime (a := 8) (b := 9) (by decide)
  norm_num [rad8, rad9] at h ⊢
  exact h

example : rad (t189.a * t189.b * t189.c) = 6 ∧
    rad (t189.a * t189.b) = 2 ∧ sqTail t189.c = 3 := by
  norm_num [t189, sqTail, rad72, rad8, rad9]
example : rad (t123.a * t123.b * t123.c) = 6 ∧
    rad (t123.a * t123.b) = 2 ∧ sqTail t123.c = 1 := by
  norm_num [t123, sqTail, rad6, rad2, rad3]
example : rad (t112.a * t112.b * t112.c) = 2 ∧
    rad (t112.a * t112.b) = 1 ∧ sqTail t112.c = 1 := by
  norm_num [t112, sqTail, rad2]

example : (t189.c : ℝ) / (rad (t189.a * t189.b * t189.c) : ℝ) = 3 / 2 ∧
    (sqTail t189.c : ℝ) / (rad (t189.a * t189.b) : ℝ) = 3 / 2 := by
  norm_num [t189, sqTail, rad72, rad8, rad9]

example : (t123.c : ℝ) / (rad (t123.a * t123.b * t123.c) : ℝ) = 1 / 2 ∧
    (sqTail t123.c : ℝ) / (rad (t123.a * t123.b) : ℝ) = 1 / 2 := by
  norm_num [t123, sqTail, rad6, rad2, rad3]

example : 0 < t189.abcGap := by
  have h : Real.log (6 : ℝ) < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
  change 0 < Real.log 9 - Real.log (rad 72 : ℝ)
  rw [rad72]
  norm_num at *
  linarith

example : t123.abcGap < 0 := by
  have h : Real.log (3 : ℝ) < Real.log 6 := Real.log_lt_log (by norm_num) (by norm_num)
  change Real.log 3 - Real.log (rad 6 : ℝ) < 0
  rw [rad6]
  norm_num at *
  linarith

example : t112.abcEpsilon = 0 ∧ quality t112 = 1 := by
  have hg : t112.abcGap = 0 := by norm_num [Triple.abcGap, t112, rad2]
  constructor
  · simp [Triple.abcEpsilon, hg]
  · rw [t112.quality_eq_one_add_abcEpsilon (by decide) (by decide)]
    simp [Triple.abcEpsilon, hg]

-- NOTE-010. η = 1/8 では正の gap の例だけが下側の高さ条件を破る。
private theorem height_signs :
    t189.radLog < (1 - 1 / 8) * Real.log t189.c ∧
    (1 - 1 / 8) * Real.log t123.c ≤ t123.radLog ∧
    (1 - 1 / 8) * Real.log t112.c ≤ t112.radLog := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 6 ^ 8)
    (by norm_num : (6 : ℝ) ^ 8 < 9 ^ 7)
  have h₁ := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 6)
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h₃ := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num [Triple.radLog, t189, t123, t112, rad72, rad6, rad2] at h ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

example : 9 ∈ abcHeightExceptionalOutputs (1/8) 9 := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩,
    t189, by decide, by decide, rfl, height_signs.1⟩

private theorem cubic_residual_at_zero (T : Triple) (ha : 0 < T.a) (hb : 0 < T.b) :
    GNCalibrationResidual T 3 2 -
      GNReturnSlack T 3 + Real.log (GNExceptionalSupportProduct 3 T.a T.b : ℝ) =
      2 * T.abcGap := by
  rw [T.GNCalibrationResidual_eq_gap Nat.prime_three (by decide) ha hb]
  norm_num
  ring

example : 0 < GNCalibrationResidual t189 3 2 - GNReturnSlack t189 3 +
    Real.log (GNExceptionalSupportProduct 3 t189.a t189.b : ℝ) := by
  rw [cubic_residual_at_zero t189 (by decide) (by decide)]
  have h : 0 < t189.abcGap := by
    change 0 < Real.log 9 - Real.log (rad 72 : ℝ)
    rw [rad72]
    norm_num
    exact Real.log_lt_log (show 0 < (6 : ℝ) by norm_num) (show (6 : ℝ) < 9 by norm_num)
  linarith

example : GNCalibrationResidual t123 3 2 - GNReturnSlack t123 3 +
    Real.log (GNExceptionalSupportProduct 3 t123.a t123.b : ℝ) < 0 := by
  rw [cubic_residual_at_zero t123 (by decide) (by decide)]
  have h : t123.abcGap < 0 := by
    change Real.log 3 - Real.log (rad 6 : ℝ) < 0
    rw [rad6]
    norm_num
    exact Real.log_lt_log (show 0 < (3 : ℝ) by norm_num) (show (3 : ℝ) < 6 by norm_num)
  linarith

example : GNCalibrationResidual t112 3 2 - GNReturnSlack t112 3 +
    Real.log (GNExceptionalSupportProduct 3 t112.a t112.b : ℝ) = 0 := by
  rw [cubic_residual_at_zero t112 (by decide) (by decide)]
  norm_num [Triple.abcGap, t112, rad2]

end DkMath.ABC

open Lean Elab Command
run_cmd do
  let roots := #[``DkMath.ABC.Triple.abc_bound_iff_abcGap_le_affine,
    ``DkMath.ABC.Triple.abc_bound_iff_squareTail_bound,
    ``DkMath.ABC.Triple.abcGap_le_affine_iff_abcEpsilon_le,
    ``DkMath.ABC.Triple.abc_bound_iff_valuationExcess_le,
    ``DkMath.ABC.Triple.abc_bound_iff_abcEpsilon_le,
    ``DkMath.ABC.Triple.abc_bound_iff_quality_le,
    ``DkMath.ABC.ABCSquareTailBoundAt, ``DkMath.ABC.ABCGapBoundAt,
    ``DkMath.ABC.ABCEpsilonBoundAt, ``DkMath.ABC.ABCQualityBoundAt,
    ``DkMath.ABC.abcBoundAt_iff_squareTail, ``DkMath.ABC.abcBoundAt_iff_gap,
    ``DkMath.ABC.abcGapBoundAt_iff_epsilon, ``DkMath.ABC.abcEpsilonBoundAt_iff_quality,
    ``DkMath.ABC.abcBoundAt_iff_epsilon, ``DkMath.ABC.abcBoundAt_iff_quality,
    ``DkMath.ABC.abcConjecture_iff_squareTail, ``DkMath.ABC.abcConjecture_iff_gap,
    ``DkMath.ABC.abcConjecture_iff_epsilon, ``DkMath.ABC.abcConjecture_iff_quality,
    ``DkMath.ABC.abcEpsilonExceptions, ``DkMath.ABC.abcBoundAt_of_finite_epsilonExceptions,
    ``DkMath.ABC.radLog_lt_of_exception_of_abcBoundAt,
    ``DkMath.ABC.exists_c_bound_of_abcBoundAt_of_lt,
    ``DkMath.ABC.finite_triples_of_c_bound,
    ``DkMath.ABC.finite_epsilonExceptions_of_abcBoundAt,
    ``DkMath.ABC.abcConjecture_iff_finite_epsilonExceptions]
  for root in roots do
    let axioms ← liftCoreM <| Lean.collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {root}: {ax}"
  logInfo m!"PASS: {roots.size} NOTE-003 declarations use only allowed axioms."
