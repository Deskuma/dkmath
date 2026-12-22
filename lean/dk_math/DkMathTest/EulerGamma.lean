/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.EulerGamma
import Lean.Util.CollectAxioms

#print "file: DkMathTest.EulerGamma"

open DkMath.Lib.NumberTheory

example : 1 / (3 : ℝ) ≤ |(2 : ℝ) * (1 / 3) - 1| := by
  simpa using rational_gap_lower (1 / 3) 1 2 (by norm_num)

open DkMath.EulerGamma in
example : 1 / 4 < localGap 1 ∧ localGap 1 < 1 / 2 := by
  convert localGap_bounds (n := 1) (by norm_num) using 2 <;> norm_num

open DkMath.EulerGamma Real in
example : 0 < remainder 2 ∧ remainder 2 ≤ eulerMascheroniConstant / 81 := by
  convert remainder_bounds 2 using 2
  ring

open DkMath.EulerGamma in
example : fraction 1 1 = 1 / 9 := by norm_num [fraction]

open DkMath.EulerGamma in
example : squareApprox 2 = 1 / 6 := by norm_num [squareApprox, harmonic, Finset.sum_range_succ]

open DkMath.EulerGamma in
example : padicValNat 2 (squareApprox 10).den = 6 := by
  rw [square_den_two (by decide)]
  decide +kernel

open DkMath.EulerGamma Real in
example : 1 < (squareApprox 4).den * eulerMascheroniConstant - (squareApprox 4).num := by
  simpa using square_cleared_lower (n := 4) (by decide)

open Lean Elab Command in
run_cmd do
  let modules := #[`DkMath.EulerGamma.HarmonicTail,
    `DkMath.EulerGamma.Denominator,
    `DkMath.EulerGamma.Expansion,
    `DkMath.EulerGamma.Kernel,
    `DkMath.Lib.NumberTheory.IntegerGap, `DkMath.EulerGamma]
  let env ← getEnv
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for decl in env.header.moduleData[(idx : Nat)]!.constants do
      if decl.isTheorem || decl.isAxiom then
        for ax in (← liftCoreM <| Lean.collectAxioms decl.name) do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{decl.name} uses {ax}"
