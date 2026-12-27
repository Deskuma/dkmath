/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.IntrinsicE
import Lean.Util.CollectAxioms

#print "file: DkMathTest.Lib.Cosmic.IntrinsicEAudit"

/-! # 相対成長の有限値と内在的構成の依存検査 -/

open DkMath.CosmicFormula

example : cosmicExpQ 1 = 2 := by norm_num [cosmicExpQ]
example : cosmicExpQ 2 = 9 / 4 := by norm_num [cosmicExpQ]
example : cosmicExpQ 3 = 64 / 27 := by norm_num [cosmicExpQ]

-- 次数 0 の上側の値は 1 で、下限に含めると e を挟めない。
example : normalizedGNQ 0 = 0 ∧ cosmicExpUpperQ 0 = 1 := by decide +kernel
example : cosmicExpUpper 0 < intrinsicE := by
  norm_num [cosmicExpUpper]
  exact lt_trans (by norm_num) intrinsicE_bounds.1

-- 正次数の始点と、整数冪から計算した既約分数。
example : normalizedGNQ 1 = 1 ∧ cosmicExpUpperQ 1 = 4 := by decide +kernel
example : normalizedGNQ 2 = 2 ∧ cosmicExpUpperQ 2 = 27 / 8 := by decide +kernel
example : normalizedGNQ 3 = 7 / 3 ∧ cosmicExpUpperQ 3 = 256 / 81 := by decide +kernel
example : normalizedGNQ 10 = 129687123 / 50000000 := by decide +kernel

example : (7 : ℝ) / 3 < intrinsicE ∧ intrinsicE < 256 / 81 := by
  have h := intrinsicE_rational_bounds (d := 3) (by decide)
  norm_num [normalizedGNQ, cosmicExpUpperQ, cosmicExpQ] at h
  exact h

-- U₃ − E₃ と U₃ − G₃ の差は単位項 1/27。
example : cosmicExpUpperQ 3 - cosmicExpQ 3 = 64 / 81 ∧
    cosmicExpUpperQ 3 - normalizedGNQ 3 = 67 / 81 := by decide +kernel

example (n : ℕ) :
    cosmicExpUpperQ (n + 1) - normalizedGNQ (n + 1) =
      cosmicExpQ (n + 1) / (n + 1 : ℚ) + 1 / (n + 1 : ℚ) ^ (n + 1) := by
  rw [cosmicExpUpperQ_sub_normalizedGNQ, Nat.cast_succ]

example : (⨆ n : ℕ, (normalizedGNQ (n + 1) : ℝ)) =
    ⨅ n : ℕ, cosmicExpUpper (n + 1) :=
  intrinsicE_eq_iSup_normalizedGNQ.symm.trans intrinsicE_eq_iInf_cosmicExpUpper

example (n : ℕ) : (normalizedGNQ (n + 1) : ℝ) = normalizedGN (n + 1) (-3) :=
  normalizedGNQ_cast (Nat.succ_pos n) (by norm_num)

example : normalizedGN 2 (-3) = 2 := by
  norm_num [normalizedGN, GTail, Finset.sum_range_succ]

-- 単位 0 を許すと正規化 GN は消え、極限の主張を保てない。
example (d : ℕ) (hd : 1 < d) : normalizedGN d 0 = 0 := by
  simp [normalizedGN, zero_pow (show d - 1 ≠ 0 by omega)]

example : (64 : ℝ) / 27 < intrinsicE ∧ intrinsicE < 3 := by
  refine ⟨?_, intrinsicE_bounds.2⟩
  have h := cosmicExp_lt_intrinsicE 3
  norm_num [cosmicExp] at h
  exact h

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[`DkMath.Lib.Cosmic.ExpAccumulation, `DkMath.Lib.Cosmic.IntrinsicE]
  for mod in env.header.moduleNames do
    if (`DkMath).isPrefixOf mod && !modules.contains mod && mod != `DkMath.Lib.Cosmic.GTail then
      throwError "unexpected import {mod}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut todo : Array Name := #[]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing {mod}"
    for decl in env.header.moduleData[(idx : Nat)]!.constants do
      todo := todo.push decl.name
      if decl.isTheorem || decl.isAxiom then
        for ax in (← liftCoreM <| Lean.collectAxioms decl.name) do
          unless allowed.contains ax do throwError "{decl.name} uses {ax}"
  -- 型、定義本体、証明項の全てから指数関数などへの経路を検査する。
  let forbidden := #[`Real.exp, `Complex.exp, `Real.log, `Complex.log, `Real.rpow,
    `Real.pi, `Real.sin, `Real.cos, `Complex.sin, `Complex.cos]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    if forbidden.contains name then throwError "forbidden dependency {name}"
    let some info := env.find? name | throwError "missing dependency {name}"
    if info.isAxiom && !allowed.contains name then throwError "unexpected axiom {name}"
    for dep in info.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  for ax in allowed do
    unless seen.contains ax do throwError "audit did not see {ax}"
