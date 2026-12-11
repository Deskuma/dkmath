/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ABCMainTheorem
import DkMath.ABC.ABCEpsilonIdentity
import DkMath.ABC.GNQualityExcessBridge
import DkMath.ABC.ABCEpsilonSlopeBridge
import DkMath.ABC.GNBalanceCalibration
import DkMath.ABC.RatioBound
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let roots := #[``DkMath.ABC.abcBoundAt_iff_triple,
    ``DkMath.ABC.abcBoundAt_iff_natural,
    ``DkMath.ABC.abc_main_of_conjecture,
    ``DkMath.ABC.abc_main_natural_of_conjecture,
    ``DkMath.ABC.Triple.c_mul_rad_ab_eq_sqTail_mul_rad_abc,
    ``DkMath.ABC.Triple.abcGap_eq_valuationExcess_sub_log_rad_ab,
    ``DkMath.ABC.Triple.quality_eq_one_add_abcEpsilon,
    ``DkMath.ABC.Triple.GNValuationExcess_gt_of_quality_gt]
  for root in roots do
    let axioms ← liftCoreM <| Lean.collectAxioms root
    logInfo m!"{root}: {axioms}"
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {root}: {ax}"
  let legacy ← liftCoreM <| Lean.collectAxioms ``DkMath.ABC.Keystone_density_zero_fraction
  logInfo m!"Legacy density theorem axioms: {legacy}"
  unless legacy.contains ``DkMath.ABC.MiddleBand_exception_bound do
    throwError "Expected legacy dependency was not found"
  logInfo "PASS: selected ABC core and conditional API use only allowed axioms."
