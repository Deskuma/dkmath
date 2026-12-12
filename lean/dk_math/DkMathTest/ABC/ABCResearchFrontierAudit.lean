/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.GNCalibrationExactCutoff
import DkMath.ABC.ABCHeightDensity
import DkMath.ABC.GNCubicShellMoment
import DkMath.ABC.GNCubicDeterminant
import DkMath.ABC.GNBalanceCubicShell
import Lean.Util.CollectAxioms

namespace DkMath.ABC
open DkMath.CosmicFormulaBinom

private def point (a : ℕ) : Triple := ⟨a, 1, a + 1, rfl, Nat.coprime_one_right a⟩

example (T : Triple) (p : ℕ) :
    GNCalibrationShallowMass T p 1 = GNChannelSupportMass T p ∧
    GNCalibrationDepthTail T p 1 = GNChannelDepthMass T p ∧
    GNCalibrationShallowSlack T p 1 = 0 := GNCalibration_cutoff_one T p

example (p : ℕ) (hp : p ≤ 1) :
    GNCalibrationShallowMass (point 1) p 2 = 0 ∧ GNCalibrationDepthTail (point 1) p 2 = 0 := by
  rw [GNCalibrationDepthTail_eq_sum_truncated _ _ _ (by decide), GNCalibrationShallowMass]
  have hs : GNNonExceptionalSupport p (point 1).a (point 1).b = ∅ := by
    unfold GNNonExceptionalSupport
    interval_cases p
    · change (GN 0 1 1).factorization.support.filter _ = ∅
      rw [show GN 0 1 1 = 0 by decide]
      simp
    · change (GN 1 1 1).factorization.support.filter _ = ∅
      rw [show GN 1 1 1 = 1 by decide]
      simp
  simp only [hs, Finset.sum_empty, and_self]

example :
    GNCalibrationShallowMass (point 1) 3 1 = Real.log 7 ∧
    GNCalibrationShallowMass (point 1) 3 2 = Real.log 7 ∧
    GNCalibrationDepthTail (point 1) 3 1 = 0 ∧ GNCalibrationDepthTail (point 1) 3 2 = 0 ∧
    GNCalibrationShallowSlack (point 1) 3 2 = Real.log 7 := by
  have hf : (GN 3 1 1 : ℕ).factorization = Finsupp.single 7 1 := by
    rw [show GN 3 1 1 = 7 by decide, (by decide : Nat.Prime 7).factorization]
  have hs : GNNonExceptionalSupport 3 1 1 = {7} := by
    rw [GNNonExceptionalSupport, hf]
    norm_num [Finset.filter_singleton]
  rw [GNCalibrationDepthTail_eq_sum_truncated _ _ _ (by decide),
    GNCalibrationDepthTail_eq_sum_truncated _ _ _ (by decide), GNCalibrationShallowSlack_eq_sum]
  simp only [GNCalibrationShallowMass, point, hs, hf]
  norm_num [Finsupp.single_apply]

example :
    GN 3 29 1 = 931 ∧ GNChannelSupportMass (point 29) 3 = Real.log 7 + Real.log 19 ∧
    GNChannelDepthMass (point 29) 3 = Real.log 7 ∧
    GNCalibrationDepthTail (point 29) 3 1 = Real.log 7 ∧
    GNCalibrationDepthTail (point 29) 3 2 = 0 ∧
    GNCalibrationShallowMass (point 29) 3 2 = 2 * Real.log 7 + Real.log 19 ∧
    GNCalibrationShallowSlack (point 29) 3 2 = Real.log 19 := by
  have hg : GN 3 29 1 = 931 := by decide
  have hf : (GN 3 29 1 : ℕ).factorization = Finsupp.single 7 2 + Finsupp.single 19 1 := by
    rw [hg, show 931 = 7 ^ 2 * 19 by decide, Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_pow, (by decide : Nat.Prime 7).factorization,
      (by decide : Nat.Prime 19).factorization]
    simp
  have hs : GNNonExceptionalSupport 3 29 1 = {7, 19} := by
    rw [GNNonExceptionalSupport, hf]
    ext q
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finsupp.add_apply,
      Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases h : 7 = q
    · subst q; norm_num
    by_cases h' : 19 = q
    · subst q; norm_num
    simp [h, h', Ne.symm h, Ne.symm h']
  refine ⟨hg, ?_⟩
  rw [GNChannelSupportMass_eq_nonExceptionalSupportLogMass, GNNonExceptionalSupportLogMass,
    ← (GNCalibration_cutoff_one (point 29) 3).2.1,
    GNCalibrationDepthTail_eq_sum_truncated _ _ _ (by decide),
    GNCalibrationDepthTail_eq_sum_truncated _ _ _ (by decide), GNCalibrationShallowSlack_eq_sum]
  simp only [GNCalibrationShallowMass, point, hs, hf]
  norm_num [Finset.sum_insert, Finsupp.single_apply]

example : ABCConjecture ↔ ∀ η : ℝ, 0 < η → η < 1 → ∃ N : ℕ, ∀ T : Triple,
    0 < T.a → 0 < T.b → N ≤ T.c → (1 - η) * Real.log T.c ≤ T.radLog :=
  abcConjecture_iff_heightFrontier

example (ε : ℝ) (_hε : 0 < ε) (K : ℕ) (hK : 1 ≤ K) :
    ABCBoundAt ε ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Triple, 0 < T.a → 0 < T.b →
      GNCalibrationShallowMass T 3 K + GNCalibrationDepthTail T 3 K ≤
        2 * (1 + ε) * T.radLog + C := by
  rw [abcBoundAt_iff_GNCalibrationBoundAt Nat.prime_three (by decide),
    GNCalibrationBoundAt_iff_exact_cutoff 3 K hK]
  norm_num

example (ε : ℝ) (h : ¬ ABCBoundAt ε) (B : ℝ) (N : ℕ) :
    ∃ T : Triple, 0 < T.a ∧ 0 < T.b ∧ N ≤ T.c ∧
      B < GNCalibrationResidual T 3 (2 * (1 + ε)) :=
  (not_abcBoundAt_iff_high_cubic_residual ε).mp h B N

example (X : ℕ) : GNExcessCubicRealizedLargeModulusShellCount X 0 = 0 :=
  Nat.eq_zero_of_le_zero ((cubicShellCount_le_min X 0).trans (min_le_right _ _))

example : GNExcessCubicRealizedLargeModulusShellCount 0 4 = 0 :=
  Nat.eq_zero_of_le_zero ((cubicShellCount_le_min 0 4).trans (min_le_left _ _))

example : GNExcessCubicRealizedLargeModulusShell 4 3 = ∅ ∧
    GNExcessCubicRealizedLargeModulusShell 1 13 = ∅ :=
  ⟨GNExcessCubicRealizedLargeModulusShell_eq_empty_of_below_large (by decide),
    GNExcessCubicRealizedLargeModulusShell_eq_empty_of_height_lt (by decide)⟩

example : 169 ∈ GNExcessCubicRealizedLargeModulusShell 21 128 := by
  have h : GNNonExceptionalRepeatedPart 3 21 1 = 169 := GNCubicComplementPell_repeatedPart 1
  exact mem_GNExcessCubicRealizedLargeModulusShell_iff.mpr
    ⟨mem_GNExcessCubicRealizedLargeModulusSpace_of_fullRepeatedPart
      (Finset.mem_Icc.mpr ⟨by decide, by decide⟩) h (by decide), by decide, by decide⟩

-- 7 と 13 が別の枝へ入る。合成数 91 はどちらの因子も割らない。
example : 91 ∣ GN 3 8 1 ∧ 91 ∣ GN 3 15 1 ∧
    ¬ 91 ∣ (cubicDet (point 8) (point 15)).natAbs ∧
    ¬ 91 ∣ cubicConjugate (point 8) (point 15) := by decide

example : 7 ∣ GN 3 1 1 ∧ 7 ∣ GN 3 3 1 ∧ ¬ 7 ∣ (cubicDet (point 1) (point 3)).natAbs ∧
    7 ∣ cubicConjugate (point 1) (point 3) := by decide

example : 7 ^ 2 * tripleOverlap (point 29) (point 78) ≤
    (cubicDet (point 29) (point 78)).natAbs := by
  apply cubic_same_branch_bound <;> try decide
  intro he
  exact (by decide : (29 : ℕ) ≠ 78) (congrArg Triple.a he)

example : 4 * 7 ≤ (8 - 1 : ℕ) ^ 3 :=
  cubic_three_spacing (x := 3) (by decide) (by decide) (by decide) (by decide) (by decide)

-- b も動かし、入力の共通因子 2 と出力の 7² が行列式を使い切る例。
example :
    let T : Triple := ⟨2, 3, 5, rfl, by decide⟩
    let U : Triple := ⟨36, 5, 41, rfl, by decide⟩
    49 ∣ GN 3 T.a T.b ∧ 49 ∣ GN 3 U.a U.b ∧ tripleOverlap T U = 2 ∧
      49 * tripleOverlap T U = (cubicDet T U).natAbs := by decide

example :
    91 * (tripleOverlap (point 8) (point 15) * tripleOverlap (point 15) (point 73) *
      tripleOverlap (point 73) (point 8)) ∣
    (cubicDet (point 8) (point 15)).natAbs * (cubicDet (point 15) (point 73)).natAbs *
      (cubicDet (point 73) (point 8)).natAbs := by
  apply cubic_three_overlap_dvd <;> decide

example : ABCConjecture ↔ ∀ η : ℝ, 0 < η → η < 1 → ∃ B : ℕ, ∀ X : ℕ,
    (abcHeightExceptionalOutputs η X).card ≤ B := abcConjecture_iff_bounded_height_count

example : Filter.Tendsto (fun X : ℕ => ((abcHeightExceptionalOutputs (1/8) X).card : ℝ) / X)
    Filter.atTop (nhds 0) :=
  abcHeightExceptionalOutputs_density_zero (by norm_num) (by norm_num)

end DkMath.ABC

open Lean Elab Command
run_cmd do
  let fresh := #[
    ``DkMath.ABC.GNCalibrationShallowMass,
    ``DkMath.ABC.GNCalibrationShallowSlack,
    ``DkMath.ABC.GNCalibrationDepthTail_eq_sum_truncated,
    ``DkMath.ABC.GNChannelMass_eq_shallow_add_tail,
    ``DkMath.ABC.GNCalibrationShallowSlack_eq_sum,
    ``DkMath.ABC.GNCalibrationShallowMass_bounds,
    ``DkMath.ABC.GNChannelMass_eq_cutoff_sub_slack,
    ``DkMath.ABC.GNCalibration_cutoff_one,
    ``DkMath.ABC.GNCalibrationDepthTail_nonneg,
    ``DkMath.ABC.GNCalibrationDepthTail_antitone,
    ``DkMath.ABC.GNCalibrationDepthTail_step,
    ``DkMath.ABC.GNCalibrationBoundAt_iff_exact_cutoff,
    ``DkMath.ABC.exists_cubic_tail_gt,
    ``DkMath.ABC.ABCHeightFrontier,
    ``DkMath.ABC.Triple.height_lt_iff_epsilon_exception,
    ``DkMath.ABC.abcConjecture_iff_heightFrontier,
    ``DkMath.ABC.not_abcBoundAt_iff_high_gap,
    ``DkMath.ABC.not_abcBoundAt_iff_unbounded_gap,
    ``DkMath.ABC.not_abcBoundAt_iff_high_cubic_residual,
    ``DkMath.ABC.cubicShellCount_le_min,
    ``DkMath.ABC.cubicShellLowerMoment,
    ``DkMath.ABC.cubicShellMoment_comparison,
    ``DkMath.ABC.cubic_interval_mass_eq_valuationExcess,
    ``DkMath.ABC.exists_large_cubic_pell_shell,
    ``DkMath.ABC.cubicShellFiber,
    ``DkMath.ABC.cubicShellFiber_bounds,
    ``DkMath.ABC.cubicShellCount_le_two_thirds,
    ``DkMath.ABC.cubicShellMomentConstant,
    ``DkMath.ABC.cubic_modulus_moment_le,
    ``DkMath.ABC.GNExcessFiniteEulerDensity_le_half_of_le,
    ``DkMath.ABC.cubic_profile_charge_sixth,
    ``DkMath.ABC.cubic_boundary_sixth_le,
    ``DkMath.ABC.cubic_excess_sixth_linear,
    ``DkMath.ABC.cubic_excess_three_eighths_le,
    ``DkMath.ABC.cubic_excess_card_le_of_moment,
    ``DkMath.ABC.cubic_excess_card_sixth,
    ``DkMath.ABC.cubicDet,
    ``DkMath.ABC.cubicConjugate,
    ``DkMath.ABC.tripleOverlap,
    ``DkMath.ABC.cubicDet_ne_zero,
    ``DkMath.ABC.tripleOverlap_dvd_det,
    ``DkMath.ABC.coprime_tripleOverlap_of_cubic,
    ``DkMath.ABC.cubic_pair_dvd,
    ``DkMath.ABC.cubic_prime_power_branches,
    ``DkMath.ABC.cubic_same_branch_bound,
    ``DkMath.ABC.cubic_three_dvd,
    ``DkMath.ABC.cubic_three_overlap_dvd,
    ``DkMath.ABC.cubic_three_overlap_bound,
    ``DkMath.ABC.cubic_three_spacing,
    ``DkMath.ABC.abcHeightExceptionalOutputs,
    ``DkMath.ABC.card_le_of_oddPart_le,
    ``DkMath.ABC.abcHeightExceptionalOutputs_card_le,
    ``DkMath.ABC.abcHeightExceptionalOutputs_density_zero,
    ``DkMath.ABC.abcConjecture_iff_bounded_height_count]
  let reused := #[
    ``DkMath.ABC.Triple.coprime_ab_c,
    ``DkMath.ABC.GNChannelSupportMass_eq_nonExceptionalSupportLogMass,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusSpace_exists_witness,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusSpace_dvd_quadratic,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusSpace_interval_lt,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusSpace_height_le,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusSpace_prime_sq_dvd,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusSpace_prime_mod_three_eq_one,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusShell_card_mul_lowerWeight_le_moment,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusShell_moment_le_card_mul_upperWeight,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusMoment_eq_sum_dyadicShellMoments,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulus_dyadicShell_biUnion_eq,
    ``DkMath.ABC.GNExcessCubicRealizedLargeDyadicIndexSpace_endpoint_bounds,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulus_dyadic_bounds,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusShell_eq_empty_of_below_large,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusShell_eq_empty_of_height_lt,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusShellCount_le_witnessCount,
    ``DkMath.ABC.exp_GNExcessMassAt_sum_cubic_three_eighths_le_of_dyadicShellCardBounds,
    ``DkMath.ABC.GNCubicComplementPell_invariant,
    ``DkMath.ABC.GNCubicComplementPell_repeatedPart,
    ``DkMath.ABC.GNCubicComplementPell_complement_eq_three,
    ``DkMath.ABC.GNCubicComplementPell_strictMono,
    ``DkMath.ABC.exists_large_cubic_point_complement_eq_three,
    ``DkMath.ABC.cubicSquarefullBlock_card_mul_weight_le_realizedModulusMoment,
    ``DkMath.ABC.mem_GNExcessCubicRealizedLargeModulusSpace_of_fullRepeatedPart,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusShellWitness_pair_injective,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusShellIncidencePair_DS_le,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusSpace_squareCube_packet,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusShell_oddPart_cube_lt,
    ``DkMath.ABC.GNExcessActiveProfileMass_target_eq_log_sqTail,
    ``DkMath.ABC.GNExcessMassAt_eq_activeProfileMass,
    ``DkMath.ABC.GNNonExceptionalValuationExcess_eq_log_sqTail,
    ``DkMath.ABC.GNValuationExcess_eq_exceptional_add_nonExceptional,
    ``DkMath.ABC.GNExcessJointDepthModulus_injective,
    ``DkMath.ABC.GNExcessJointDepthModulus_pos,
    ``DkMath.ABC.log_GNExcessJointDepthModulus_eq_support_add_excess,
    ``DkMath.ABC.GNExcessFiniteEulerDensity_half_le,
    ``DkMath.ABC.exp_GNExcessMassAt_sum_le_finiteEuler_add_realizedLarge_cubic,
    ``DkMath.ABC.GNChannelBalance_cubic_eq_log_complement_sub_log_twoTail,
    ``DkMath.ABC.GNCubicPairedSevenSectorWitnessSpace_card_eq_threeState_cards,
    ``DkMath.ABC.GNCubicPairedForwardSevenDeepWitnessSpace_packet,
    ``DkMath.ABC.GNCubicPairedSwapSevenDeepWitnessSpace_packet,
    ``DkMath.ABC.GNCubicPairedShallowSevenWitnessSpace_packet,
    ``DkMath.ABC.card_GNExcessMassBadSet_le_exp,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusSpace_exists_complement_packet,
    ``DkMath.ABC.cubicQuadratic_commonDivisor_le_spacingProduct,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusShellPellCubeCoreFiber_card_le_one,
    ``DkMath.ABC.gcd_GN_three_one_swap_dvd_seven,
    ``DkMath.ABC.GNCubicPairedRepeatedParts_coprime,
    ``DkMath.ABC.GNCubicPaired_sevenDepth_cases,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusMoment_eq_sum_modulusSpace,
    ``DkMath.ABC.decomp_oddPart_evenPart,
    ``DkMath.ABC.oddPart_le_rad,
    ``DkMath.ABC.rad_dvd_of_dvd,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusShellWitnessSpace_image_eq_shell,
    ``DkMath.ABC.GNExcessCubicRealizedLargeModulusShellIncidencePair_packet,
    ``DkMath.NumberTheory.GN_three_dual_explicit]
  for root in fresh ++ reused do
    let axioms ← liftCoreM <| Lean.collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {root}: {ax}"
  logInfo m!"PASS: NOTE-010 {fresh.size} new declarations and {reused.size} reused endpoints."
