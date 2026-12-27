/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.EulerGamma.ZetaLayers
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPiBridge

#print "file: DkMath.EulerGamma.ZetaMoments"

/-! # 隣接層差の質量・一次モーメントによる定数の再構成 -/
noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology CosmicFormula.Rotation.CF2D

theorem coefficient_le_remainder (k : ℕ) : coefficient k ≤ remainder k := by
  rw [show coefficient k = remainder k - remainder (k + 1) from (layer_hasSum k).tsum_eq]
  exact sub_le_self _ (remainder_bounds (k + 1)).1.le

theorem coefficient_geometric (k : ℕ) :
    coefficient k ≤ (1 / 9 : ℝ) ^ k * eulerMascheroniConstant :=
  (coefficient_le_remainder k).trans (remainder_bounds k).2

theorem coefficient_tendsto : Tendsto coefficient atTop (𝓝 0) :=
  squeeze_zero coefficient_nonneg coefficient_le_remainder remainder_tendsto

theorem index_mul_coefficient_tendsto :
    Tendsto (fun k : ℕ => (k : ℝ) * coefficient k) atTop (𝓝 0) := by
  have h := (tendsto_self_mul_const_pow_of_lt_one (r := 1 / 9) (by norm_num)
    (by norm_num)).mul_const eulerMascheroniConstant
  rw [zero_mul] at h
  apply squeeze_zero (fun k => mul_nonneg (Nat.cast_nonneg _) (coefficient_nonneg k)) _ h
  intro k
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (coefficient_geometric k) (Nat.cast_nonneg _)

theorem oddZeta_pos (s : ℕ) (hs : 1 < s) : 0 < oddZeta s :=
  (oddZeta_summable s hs).tsum_pos (fun _ => by positivity) 0 (by positivity)

theorem layerDrop_pos (k : ℕ) : 0 < layerDrop k := by
  rw [layerDrop_oddZeta]
  have h₁ := oddZeta_pos (2 * k + 2) (by omega)
  have h₂ := oddZeta_pos (2 * k + 3) (by omega)
  positivity

/-- 有限段で残余 C_m を保持する。 -/
theorem layerDrop_conservation (m : ℕ) :
    (∑ k ∈ Finset.range m, layerDrop k) + coefficient m = coefficient 0 := by
  simp only [layerDrop, Finset.sum_range_sub', sub_add_cancel]

theorem weightedDrop_conservation (m : ℕ) :
    (∑ k ∈ Finset.range m, ((k : ℝ) + 1) * layerDrop k) +
      m * coefficient m = approximation m := by
  induction m with
  | zero => simp [approximation]
  | succ m ih =>
    rw [Finset.sum_range_succ, approximation, Finset.sum_range_succ, ← approximation, ← ih,
      layerDrop, Nat.cast_succ]
    ring

theorem hasSum_layerDrop : HasSum layerDrop (coefficient 0) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => (layerDrop_pos k).le) _).mpr
  have h := (tendsto_const_nhds (x := coefficient 0)).sub coefficient_tendsto
  rw [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun m => (eq_sub_of_add_eq (layerDrop_conservation m)).symm

theorem hasSum_weightedDrop :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * layerDrop k) eulerMascheroniConstant := by
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun k => mul_nonneg (by positivity) (layerDrop_pos k).le) _).mpr
  have h := approximation_tendsto.sub index_mul_coefficient_tendsto
  rw [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun m => (eq_sub_of_add_eq (weightedDrop_conservation m)).symm

theorem hasSum_layerDrop_zeta :
    HasSum (fun k => 4 * (oddZeta (2 * k + 2) / (2 * k + 2) +
      oddZeta (2 * k + 3) / (2 * k + 3))) (4 - 2 * log π - 2 * eulerMascheroniConstant) := by
  rw [← coefficient_zero]
  exact hasSum_layerDrop.congr_fun fun k => (layerDrop_oddZeta k).symm

theorem hasSum_weightedDrop_zeta :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * (4 * (oddZeta (2 * k + 2) / (2 * k + 2) +
      oddZeta (2 * k + 3) / (2 * k + 3)))) eulerMascheroniConstant := by
  exact hasSum_weightedDrop.congr_fun fun k => by rw [← layerDrop_oddZeta]

/-- 同じ正の層間差から γ と log π を復元する。 -/
theorem hasSum_logPi_weight :
    HasSum (fun k : ℕ => ((k : ℝ) + 3 / 2) * layerDrop k) (2 - log π) := by
  have h := hasSum_weightedDrop.add (hasSum_layerDrop.mul_left (1 / 2 : ℝ))
  rw [coefficient_zero] at h
  convert h using 1
  · ext k
    ring
  · ring

theorem coefficient_one_intrinsicPi :
    coefficient 1 = 22 / 3 - 2 * log intrinsicPi - 2 * eulerMascheroniConstant -
      intrinsicPi ^ 2 / 4 - (7 / 6) * (riemannZeta 3).re := by
  rw [intrinsicPi_eq_real_pi, coefficient_one]

theorem hasSum_intrinsicPi_weight :
    HasSum (fun k : ℕ => ((k : ℝ) + 3 / 2) * layerDrop k) (2 - log intrinsicPi) := by
  rw [intrinsicPi_eq_real_pi]
  exact hasSum_logPi_weight

end DkMath.EulerGamma
