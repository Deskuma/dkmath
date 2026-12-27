/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Lib.Gap.CosmicBridge
import DkMath.ABC.GNCubicSpacingGap
import Lean.Util.CollectAxioms

open DkMath.Lib.Gap DkMath.ABC

example : (GapStructure.ofNatLE (by decide : 7 ≤ 10)).gap = 3 := rfl
example : (GapStructure.refl (7 : ℕ)).gap = 0 := rfl
example : ¬ Nonempty (GapStructure (10 : ℕ) 7) :=
  fun ⟨g⟩ => (by decide : ¬ (10 : ℕ) ≤ 7) g.toLE
example : ((GapStructure.ofNatLE (by decide : 7 ≤ 10)).comp
    (GapStructure.ofNatLE (by decide : 10 ≤ 12))).gap = 5 := rfl

example (x : ℝ) : signedDefect (-(x ^ 2)) 0 + x ^ 2 = 0 ∧
    (signedDefect (-(x ^ 2)) 0 = 0 ↔ x = 0) := by
  simp [signedDefect, neg_eq_zero]

example : cubicGeometryGap 2 5 = 63 ∧ cubicGeometryGap 5 2 = 63 := by decide
example : cubicArithmeticGap 2 5 7 = 252 := by decide

example : (powerGap 2 5 3 (by decide)).gap = 16 := by decide

example : 8 * 1 = (3 - 1 : ℕ) ^ 3 := by decide
example : 8 * 1 ≤ (3 - 1 : ℕ) ^ 3 :=
  cubic_three_spacing_eight (x := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
example : 8 * 7 ≤ (8 - 1 : ℕ) ^ 3 :=
  cubic_three_spacing_eight (x := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
example : 8 * 91 ≤ (73 - 8 : ℕ) ^ 3 :=
  cubic_three_spacing_eight (x := 15) (by decide) (by decide) (by decide) (by decide) (by decide)
example : 8 * 3 ≤ (9 - 3 : ℕ) ^ 3 :=
  cubic_three_spacing_eight (x := 6) (by decide) (by decide) (by decide) (by decide) (by decide)

example (T : Triple) (p : ℕ) : (calibrationCutoffGap T p 1 le_rfl).gap = 0 :=
  (GNCalibration_cutoff_one T p).2.2

open Lean Elab Command
run_cmd do
  let roots := #[
    ``GapStructure, ``GapStructure.mk, ``GapStructure.gap, ``GapStructure.balance,
    ``GapStructure.gap_nonneg, ``GapStructure.instSubsingleton,
    ``GapStructure.improve, ``GapStructure.toLE, ``GapStructure.gap_eq_zero,
    ``GapStructure.gap_pos, ``GapStructure.refl, ``GapStructure.comp,
    ``GapStructure.refl_comp, ``GapStructure.comp_refl, ``GapStructure.comp_assoc,
    ``GapStructure.ofNatLE, ``GapStructure.ofRealLE, ``GapStructure.nat_gap,
    ``GapStructure.real_gap, ``GapStructure.nat_le_iff, ``GapStructure.real_le_iff,
    ``signedDefect, ``signedDefect_add_gap, ``signedDefect_neg, ``signedDefect_zero,
    ``signedDefect_pos, ``GapDecomposition, ``GapDecomposition.mk, ``GapDecomposition.component,
    ``GapDecomposition.component_nonneg, ``GapDecomposition.balance, ``GapDecomposition.total,
    ``GapDecomposition.total_unique, ``GapDecomposition.total_zero, ``GapDecomposition.strict,
    ``GapDecomposition.improve, ``powerGap, ``completionGap, ``cubic_three_distance_dvd,
    ``cubicGeometryGap, ``cubicArithmeticGap, ``cubicGeometryGap_zero, ``cubicArithmeticGap_zero,
    ``cubicThreeGap, ``cubic_three_spacing_eight, ``calibrationCutoffGap]
  for root in roots do
    let axs ← liftCoreM <| Lean.collectAxioms root
    logInfo m!"{root}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {root}: {ax}"
  logInfo m!"PASS: {roots.size} GAP-001 roots"
