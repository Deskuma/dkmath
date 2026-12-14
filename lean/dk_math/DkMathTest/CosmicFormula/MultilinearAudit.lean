/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Multilinear
import DkMath.CosmicFormula.QuadraticEnvelope
import DkMath.NumberTheory.Legendre.ShellDefect
import DkMath.RH.LeibnizBoundary
import Lean.Util.CollectAxioms

/-! # 置換・平方間・解析接続の境界例と依存公理検査 -/

open DkMath.CosmicFormula DkMath.NumberTheory.Legendre

example : ((Selection.choices (Fin 3))ᶜ).card = 21 := by
  rw [Selection.card_repeats, Fintype.card_fin]
  decide

example : Selection.body !![(1:ℤ),2;3,4] = -2 := by
  rw [Selection.body_eq_det, Matrix.det_fin_two]
  norm_num

example : Selection.body !![(3:ℤ),-2;1,4] = 14 := by
  rw [Selection.nested_two]
  norm_num

example : PowerCell.cell 3 1 2 = 5005 := by decide +kernel
example : PowerCell.count 2 256 - PowerCell.count 2 81 = 2 := by decide +kernel
example : (PowerCell.shell 1).card = 2 := by decide +kernel
example : (PowerCell.shell 2).card = 2 := by decide +kernel
example : ¬ QuadraticEnvelope.Cross 0 0 := by
  rw [QuadraticEnvelope.cross_iff]
  norm_num

open Lean Elab Command in
run_cmd do
  let modules := #[
    `DkMath.Lib.Cosmic.Tensor,
    `DkMath.CosmicFormula.Multilinear.Selection,
    `DkMath.CosmicFormula.Multilinear.Gram,
    `DkMath.CosmicFormula.Multilinear.Tensor,
    `DkMath.CosmicFormula.Rotation.CF2D.Bridge.Matrix,
    `DkMath.CosmicFormula.Multilinear,
    `DkMath.CosmicFormula.QuadraticEnvelope,
    `DkMath.NumberTheory.Legendre.PowerCell,
    `DkMath.NumberTheory.Legendre.ShellDefect,
    `DkMath.RH.EulerDeterminant,
    `DkMath.RH.LeibnizBoundary]
  let env ← getEnv
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "Missing import {mod}"
    for decl in env.header.moduleData[(idx : Nat)]!.constants do
      if decl.isTheorem || decl.isAxiom then
        for ax in (← liftCoreM <| Lean.collectAxioms decl.name) do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {decl.name}"
