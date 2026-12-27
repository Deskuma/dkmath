/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.IntrinsicE
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

#print "file: DkMath.Lib.Cosmic.IntrinsicEBridge"

/-!
# 内在的な相対成長定数と標準指数関数の比較

この層で初めて標準の指数関数を使う。共通する有限近似の極限の一意性で
二つの定数が一致することを示し、単位累積と GN の両方に適用する。
-/

namespace DkMath.CosmicFormula
open Filter Topology

theorem intrinsicE_eq_exp_one : intrinsicE = Real.exp 1 :=
  tendsto_nhds_unique tendsto_cosmicExp_intrinsicE (Real.tendsto_one_add_div_pow_exp 1)

/-- e は正次数 d の有理数 ((d+1)^d − 1)/d^d を実数に埋めた列の上限。 -/
theorem exp_one_eq_iSup_normalizedGNQ :
    Real.exp 1 = ⨆ n : ℕ, (normalizedGNQ (n + 1) : ℝ) :=
  intrinsicE_eq_exp_one.symm.trans intrinsicE_eq_iSup_normalizedGNQ

theorem tendsto_relative_power_exp_one {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun d : ℕ => (((d : ℝ) + 1) * u) ^ d / ((d : ℝ) * u) ^ d)
      atTop (𝓝 (Real.exp 1)) := by
  rw [← intrinsicE_eq_exp_one]
  exact tendsto_relative_power_intrinsicE (u := fun _ => u) (Eventually.of_forall fun _ => hu)

theorem tendsto_normalizedGN_exp_one {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun d => normalizedGN d u) atTop (𝓝 (Real.exp 1)) := by
  rw [← intrinsicE_eq_exp_one]
  exact tendsto_normalizedGN_intrinsicE hu

end DkMath.CosmicFormula
