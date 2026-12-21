/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.Gap.Basic
import DkMath.Lib.Cosmic.Gap.Euler
import Mathlib.Data.ZMod.Basic
import DkMath.BSD.Observation
import DkMath.Lib.Cosmic.Gap.Hasse
import DkMath.Lib.Cosmic.Gap.Moment
import Lean.Util.CollectAxioms

#print "file: DkMathTest.BSD"

open DkMath.Lib.Cosmic.Gap Polynomial

example : (gap 0).eval (0 : ℤ) = 1 := by simp
example : rootMultiplicity (0 : ℤ) (gap 13) = 13 := gap_order _
example : (euler^[3] (gap 5)).eval (1 : ℤ) = 125 := by
  rw [euler_iterate_eval_one]
  decide

example : derivative (gap 5 : (ZMod 5)[X]) = 0 := derivative_gap_char 5
example : hasseDeriv 5 (gap 5 : (ZMod 5)[X]) = 1 := hasse_gap_top 5
example : (digitPoly 10 123).eval (1 : ℤ) = 6 := by
  rw [digitPoly_one]
  decide
example : (DkMath.BSD.observe 0 2).coeff = (DkMath.BSD.observe 0 3).coeff := rfl
example : DkMath.KUS.toUS (DkMath.BSD.observe 0 2) ≠
    DkMath.KUS.toUS (DkMath.BSD.observe 0 3) :=
  fun h => absurd (DkMath.BSD.observe_support_injective 0 h) (by decide)

open Lean Elab Command in
run_cmd do
  let modules := #[`DkMath.BSD.Observation,
    `DkMath.Lib.Cosmic.Gap.Hasse,
    `DkMath.Lib.Cosmic.Gap.Moment,
    `DkMath.Lib.Cosmic.Gap.Basic,
    `DkMath.Lib.Cosmic.Gap.Euler,
    `DkMath.Lib.Cosmic.GTail]
  let env ← getEnv
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for decl in env.header.moduleData[(idx : Nat)]!.constants do
      if decl.isTheorem || decl.isAxiom then
        for ax in (← liftCoreM <| Lean.collectAxioms decl.name) do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{decl.name} uses {ax}"
