/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseAlgebra
import DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseBounds
import DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseCompletion
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelFamily
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelPeriod
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelSurjective
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicArgument
import DkMath.CosmicFormula.Rotation.CF2D.RealSquareMass
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPolar
import Lean.Util.CollectAxioms

#print "file: DkMathTest.CosmicFormula.Rotation.CF2D.DyadicPhaseReview"

open DkMath.CosmicFormula.Rotation.CF2D
open QuadrantUnitKernel SignedDyadic

-- 周回と負の分子、異なる深さの同じ位相。
example (k : ℤ) (a : SignedDyadic) :
    dyadicKernel (a + sample 0 (4 * k)) = dyadicKernel a := by
  rw [dyadicKernel_add, dyadicKernel_int, mul_one]

example : dyadicKernel (sample 3 (-2)) = dyadicKernel (sample 2 (-1)) := by
  rw [dyadicKernel_sample, dyadicKernel_sample]
  apply dyadicKernel_wellDefined
  norm_num [phaseAt, phaseCount]

example : (dyadicKernel (sample 0 3)).val = ⟨0, -1⟩ := by
  rw [show (3 : ℤ) = 2 + 1 by decide, sample_add, dyadicKernel_add]
  change Vec.star (dyadicKernel (sample 0 2)).val (dyadicKernel (sample 0 1)).val = _
  rw [dyadicKernel_half, dyadicKernel_quarter]
  norm_num [Vec.star]

example : dyadicKernelFamily.kernel 0 = 1 := dyadicKernel_zero

-- 一周の継ぎ目を左右から挟む位相差 1/16。
example : (dyadicKernel (sample 3 31)).val.d₂ (dyadicKernel (sample 3 33)).val ≤ 1 / 2 := by
  refine (dyadicKernel_bound _ _).trans ?_
  norm_num [phaseAt, phaseCount]

example (n : ℕ) : stepChord n ≤ 8 / phaseCount n := by
  rw [le_div_iff₀ (phaseCount_pos n), mul_comm]
  exact phaseCount_mul_stepChord_le n

example (t : DyadicPhase) : (intrinsicPoint t.val).beam = t.cfsin := by
  rw [intrinsicPoint_vertex]; rfl

example (n : ℕ) :
    (intrinsicPoint (-1 / 3)).d₂ (dyadicKernel (floorPhase n (-1 / 3))).val ≤ 8 / phaseCount n :=
  intrinsicPoint_floor_error _ _

-- 拡張後の座標、周回、負の位相と既存の核族 API。
example : intrinsicKernelFamily.kernel 0 = 1 := intrinsicKernel_zero

example : intrinsicKernelFamily.cfsin (1 / 4) = 1 :=
  congrArg Vec.beam intrinsicKernel_quarter

example : intrinsicKernelFamily.cfcos (1 / 2) = -1 :=
  congrArg Vec.core intrinsicKernel_half

example : intrinsicKernelFamily.cfsin (3 / 4) = -1 := by
  change (intrinsicPoint (3 / 4)).beam = _
  rw [show (3 / 4 : ℝ) = 1 / 4 + 1 / 2 by norm_num, intrinsicPoint_add_half]
  exact congrArg (fun x : Vec ℝ => -x.beam) intrinsicKernel_quarter

example : intrinsicKernelFamily.kernel 1 = 1 := by
  simpa only [Int.cast_one] using! intrinsicKernel_int 1

example : intrinsicKernelFamily.cfsin (-(1 / 4)) = -1 := by
  rw [KernelFamily.cfsin_neg]
  exact congrArg (fun x : Vec ℝ => -x.beam) intrinsicKernel_quarter

example (t : ℝ) (k : ℤ) : intrinsicKernel (t + k) = intrinsicKernel t := by
  rw [intrinsicKernel_add, intrinsicKernel_int, mul_one]

example (t : ℝ) (x : Vec ℝ) : Vec.q2 (UnitKernel.act (intrinsicKernelFamily.kernel t) x) =
    Vec.q2 x := UnitKernel.q2_act _ _

example : intrinsicKernel (1 / 47) ≠ 1 :=
  intrinsicKernel_ne_one_of_pos_of_lt (by norm_num) (by norm_num)

example : intrinsicKernel (-3 / 4) = intrinsicKernel (1 / 4) :=
  (intrinsicKernel_eq_iff _ _).mpr ⟨-1, by norm_num⟩

example {C : ℝ} (h : ∀ s t : ℝ, (intrinsicPoint s).d₂ (intrinsicPoint t) ≤ C * |s - t|) :
    2 * intrinsicPi ≤ C := intrinsicPoint_optimal_lipschitz.2 h

-- 下半分の非軸上の単位状態にも半周以内で到達できる。
example : ∃ t : ℝ, |t| ≤ 1 / 2 ∧ intrinsicPoint t = ⟨3 / 5, -4 / 5⟩ := by
  obtain ⟨t, ht, he⟩ := intrinsicKernel_exists_half
    ⟨⟨3 / 5, -4 / 5⟩, by norm_num [Vec.q2]⟩
  exact ⟨t, ht, congrArg UnitKernel.val he⟩

example (z : UnitKernel ℝ) :
    intrinsicPhaseKernel (intrinsicArgument z) = z := intrinsicPhaseKernel_argument z

example (t : ℝ) : intrinsicArgument (intrinsicKernel (t + 1)) = (t : IntrinsicPhase) := by
  rw [intrinsicKernel_periodic t, intrinsicArgument_kernel]

example (z w : UnitKernel ℝ) :
    intrinsicArgument (z⁻¹ * w) = intrinsicArgument w - intrinsicArgument z := by
  rw [intrinsicArgument_mul, intrinsicArgument_inv, sub_eq_add_neg, add_comm]

example (z : NonzeroState) :
    NonzeroState.ofPolar z.radius z.argument = z := NonzeroState.ofPolar_radius_argument z

example (r : Set.Ioi (0 : ℝ)) (t : ℝ) :
    (NonzeroState.ofPolar r t).argument = (t : IntrinsicPhase) :=
  NonzeroState.argument_ofPolar _ _

example : ¬∃ z : NonzeroState, z.val.q2 = 0 := by
  rintro ⟨z, hz⟩
  exact z.property ((Vec.q2_eq_zero_iff _).mp hz)

-- Audit
open Lean Elab Command in
run_cmd do
  let modules := #[`DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseAlgebra,
    `DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseBounds,
    `DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseCompletion,
    `DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelFamily,
    `DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelPeriod,
    `DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelSurjective,
    `DkMath.CosmicFormula.Rotation.CF2D.RealSquareMass,
    `DkMath.CosmicFormula.Rotation.CF2D.IntrinsicArgument,
    `DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPolar]
  let env ← getEnv
  -- 比較層が証明に使われず import だけされた場合も検出する。
  let base := #[`Basic, `Trig, `KernelPower, `Topology, `CFSinCos, `HalfKernel, `HalfKernelOrder,
    `HalfKernelRefinement, `HalfKernelRefinementGeometry, `DyadicPhase,
    `IntrinsicPolygon, `IntrinsicPi, `IntrinsicBounds]
  let allowed := modules ++ base.map (fun m => `DkMath.CosmicFormula.Rotation.CF2D ++ m)
  for mod in env.header.moduleNames do
    if (`DkMath).isPrefixOf mod && !allowed.contains mod then
      throwError "unexpected DkMath import {mod}"
  let mut todo : Array Name := #[]
  let mut seen : NameSet := {}
  let mut parent : NameMap Name := {}
  let mut axioms : NameSet := {}
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for decl in env.header.moduleData[(idx : Nat)]!.constants do
      todo := todo.push decl.name
      if decl.isTheorem || decl.isAxiom then
        for ax in (← liftCoreM <| Lean.collectAxioms decl.name) do
          axioms := axioms.insert ax
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{decl.name} uses {ax}"
  -- 定義の本体と定理の証明をともにたどる。Mathlib の一括 import とは区別する。
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    if #[``Real.pi, ``Real.cos, ``Real.sin, ``Complex.cos, ``Complex.sin].contains name then
      let mut p := name
      let mut chain := [p]
      while parent.contains p do
        p := (parent.find? p).get!
        chain := p :: chain
      throwError "forbidden dependency {chain}"
    let some info := env.find? name | throwError "unresolved dependency {name}"
    if info.isAxiom && !axioms.contains name then
      throwError "unexpected axiom {name}"
    for dep in info.getUsedConstantsAsSet do
      unless seen.contains dep do
        unless parent.contains dep do parent := parent.insert dep name
        todo := todo.push dep
  for ax in #[``propext, ``Classical.choice, ``Quot.sound] do
    unless axioms.contains ax do throwError "audit did not see {ax}"
  logInfo m!"RPO2 audit {modules.size} modules, {seen.size} constants, axioms {axioms.toList}"
