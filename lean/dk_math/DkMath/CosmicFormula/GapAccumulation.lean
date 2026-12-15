/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.IntrinsicEBridge
import DkMath.CosmicFormula.Defs
import DkMath.PowerSwap.Branch
import DkMath.Pascal.WallisLimitBridge
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPiBridge
import DkMath.SilverRatio.SilverRatioUnit

#print "file: DkMath.CosmicFormula.GapAccumulation"

/-!
# 直進成長と対称積の比較

t = 1+1/d での冪交換の両座標が内在的な上下近似を与える。
直進成長と対称積を対にした極限には、既存の Wallis 積の比較定理を使う。
-/

noncomputable section
namespace DkMath.CosmicFormula
open Filter Topology PowerSwap
open Rotation.CF2D
open DkMath.Pascal.WallisCosmicPetalBridge DkMath.Pascal.WallisLimitBridge

/-- 任意の正の基点 x と単位 u の相対増分を冪交換の第一座標へ移す。 -/
theorem powerSwap_relative {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    powerSwapBranchX ((x + u) / x) = (x + u) ^ (x / u) / x ^ (x / u) := by
  rw [powerSwapBranchX, show 1 / ((x + u) / x - 1) = x / u by
    rw [div_sub_one hx.ne', add_sub_cancel_left, one_div, inv_div]]
  exact Real.div_rpow (by positivity) hx.le _

/-- 自然数次数での冪交換の両端は、下側近似と上側近似そのものである。 -/
theorem powerSwap_cosmicExp_pair {d : ℕ} (hd : 0 < d) :
    powerSwapBranchPair (1 + 1 / (d : ℝ)) = (cosmicExp d, cosmicExpUpper d) := by
  have h : 0 < (d : ℝ) := by positivity
  have ht : 1 < 1 + 1 / (d : ℝ) := lt_add_of_pos_right _ (by positivity)
  have hx : powerSwapBranchX (1 + 1 / (d : ℝ)) = cosmicExp d := by
    rw [powerSwapBranchX, add_sub_cancel_left, one_div, one_div, inv_inv]
    rw [cosmicExp, one_div]
    exact Real.rpow_natCast _ _
  rw [powerSwapBranchPair, powerSwap_branch_y_eq_t_mul_x _ ⟨by positivity, ht.ne'⟩, hx,
    cosmicExpUpper, pow_succ', cosmicExp]

theorem cosmicExp_powerSwap {d : ℕ} (hd : 0 < d) :
    (cosmicExp d) ^ (cosmicExpUpper d) = (cosmicExpUpper d) ^ (cosmicExp d) := by
  have h : 1 < 1 + 1 / (d : ℝ) := lt_add_of_pos_right _ (by positivity)
  have he := powerSwap_cosmicExp_pair hd
  have hx : powerSwapBranchX (1 + 1 / (d : ℝ)) = cosmicExp d := congrArg Prod.fst he
  have hy : powerSwapBranchY (1 + 1 / (d : ℝ)) = cosmicExpUpper d := congrArg Prod.snd he
  rw [← hx, ← hy]
  exact powerSwap_branch_correct _ ⟨by positivity, h.ne'⟩

/-- 離散的な冪交換列の収束は、二つの内在的な近似の収束から従う。 -/
theorem tendsto_powerSwap_samples_intrinsicE :
    Tendsto (fun d : ℕ => powerSwapBranchPair (1 + 1 / (d : ℝ))) atTop
      (𝓝 (intrinsicE, intrinsicE)) := by
  apply (tendsto_cosmicExp_intrinsicE.prodMk_nhds tendsto_cosmicExpUpper_intrinsicE).congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact (powerSwap_cosmicExp_pair hd).symm

/-- 穴あき近傍における連続パラメータ版との一致。 -/
theorem powerSwap_limit_eq_intrinsicE :
    Tendsto powerSwapBranchPair (𝓝[≠] (1 : ℝ)) (𝓝 (intrinsicE, intrinsicE)) := by
  rw [intrinsicE_eq_exp_one, nhds_prod_eq]
  exact powerSwap_branch_limit_to_e

/-- 既存の GN の表記による正規化極限。 -/
theorem tendsto_GN_div_pow_intrinsicE {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun d : ℕ => GN d ((d : ℝ) * u) u / ((d : ℝ) * u) ^ (d - 1))
      atTop (𝓝 intrinsicE) :=
  tendsto_normalizedGN_intrinsicE hu

theorem silver_inv_alpha_eq_intrinsicE_mul_delta :
    SilverRatio.Unit.alpha⁻¹ = intrinsicE * SilverRatio.Unit.deltaAg := by
  rw [intrinsicE_eq_exp_one, SilverRatio.Unit.inv_alpha_eq_e_mul_delta]

/-- 同じ次数で直進成長と対称積を観測する。第二座標は Wallis 比較を経由する。 -/
theorem tendsto_gap_accumulation_pair :
    Tendsto (fun d => ((cosmicExpQ d : ℝ), 2 * (cosmicPartialQ d : ℝ)))
      atTop (𝓝 (intrinsicE, intrinsicPi)) := by
  have h : Tendsto (fun d => 2 * (cosmicPartialQ d : ℝ)) atTop (𝓝 intrinsicPi) := by
    rw [intrinsicPi_eq_real_pi]
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      tendsto_cosmicPartialQ_pi_div_two.const_mul 2
  exact tendsto_cosmicExpQ_intrinsicE.prodMk_nhds h

end DkMath.CosmicFormula
