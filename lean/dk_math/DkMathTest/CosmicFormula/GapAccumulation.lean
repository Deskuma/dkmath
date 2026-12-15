/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.GapAccumulation
import DkMath.CosmicFormula.ExponentialDifferential
import Lean.Util.CollectAxioms

#print "file: DkMathTest.CosmicFormula.GapAccumulation"

/-! # GN の極限、冪交換、普遍微分の接続検査 -/

open DkMath.CosmicFormula DkMath.PowerSwap Filter Topology

example : Real.exp 1 = ⨆ n : ℕ, (normalizedGNQ (n + 1) : ℝ) :=
  exp_one_eq_iSup_normalizedGNQ

example : expDifferentialGap (Complex.I * Real.pi) =
    Complex.I • KaehlerDifferential.D ℚ ℂ (Real.pi : ℂ) := by
  rw [mul_comm, ← Rotation.CF2D.intrinsicPi_eq_real_pi, expDifferentialGap_halfTurn_eq_I_smul]

example (u : ℝ) (hu : 0 < u) :
    Tendsto (fun d : ℕ => GN d (d * u) u / (d * u) ^ (d - 1))
      atTop (𝓝 (Real.exp 1)) :=
  tendsto_normalizedGN_exp_one hu.ne'

example : powerSwapBranchPair 2 = (cosmicExp 1, cosmicExpUpper 1) := by
  have h := powerSwap_cosmicExp_pair (d := 1) (by decide)
  norm_num at h
  exact h

example : Tendsto (fun d : ℕ => normalizedGN d (d : ℝ)) atTop (𝓝 intrinsicE) := by
  apply tendsto_normalizedGN_intrinsicE_of_eventually_ne_zero
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact_mod_cast hd.ne'

example (q : ℚ) (x y : ℂ) :
    expDifferentialGap (q • x - y) = q • expDifferentialGap x - expDifferentialGap y := by
  rw [map_sub, map_smul]

example (p : Nat.Primes) :
    expDifferentialGap (Real.log p.val) = KaehlerDifferential.D ℚ ℂ (Real.log p.val) :=
  expDifferentialGap_primeLog p

open Lean Elab Command in
run_cmd do
  let modules := #[`DkMath.Lib.Cosmic.IntrinsicEBridge,
    `DkMath.Lib.NumberTheory.PrimeLogIndependence, `DkMath.CosmicFormula.GapAccumulation,
    `DkMath.CosmicFormula.ExponentialDifferential]
  let env ← getEnv
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for decl in env.header.moduleData[(idx : Nat)]!.constants do
      if decl.isTheorem || decl.isAxiom then
        for ax in (← liftCoreM <| Lean.collectAxioms decl.name) do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{decl.name} uses {ax}"
