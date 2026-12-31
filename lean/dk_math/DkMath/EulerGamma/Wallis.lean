/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.EulerGamma.Expansion
import DkMath.Pascal.WallisLimitBridge

#print "file: DkMath.EulerGamma.Wallis"

/-! # 第 0 層と Wallis の宇宙式積

積分を有限個足した段階で奇数の逆数和と Wallis 積を分離する。
-/
noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology intervalIntegral Pascal.WallisLimitBridge Pascal.WallisCosmicPetalBridge

set_option maxHeartbeats 1000000 in
-- no-comment#Provisional
theorem layer_zero_integral {n : ℝ} (hn : 0 < n) :
    (∫ t in (0 : ℝ)..1, layer n 0 t) =
      4 * (log (2 * n + 1) - log (2 * n) - 1 / (2 * n + 1)) := by
  let F (t : ℝ) := 4 * (log (2 * n + t) - t / (2 * n + t))
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (layer n 0 t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hp := ht.1
    have h := (hasDerivAt_id' t).const_add (2 * n)
    have hh : 2 * n + t ≠ 0 := by positivity
    unfold F
    convert ((h.log hh).sub ((hasDerivAt_id' t).div h hh)).const_mul 4 using 1
    simp only [layer, mul_zero, zero_add, pow_zero, mul_one, one_mul]
    field_simp
    ring
  have hc : ContinuousOn (layer n 0) (Set.Icc 0 1) := by
    unfold layer
    simp only [Nat.mul_zero, Nat.zero_add, pow_zero, mul_one]
    apply ContinuousOn.div
    · exact continuousOn_id
    · exact ((continuousOn_const : ContinuousOn (fun _ : ℝ => n) (Set.Icc 0 1)).add
        (continuousOn_id.div_const 2)).pow 2
    intro t ht
    change (n + t / 2) ^ 2 ≠ 0
    have ht0 : 0 ≤ t := ht.1
    exact pow_ne_zero 2 (ne_of_gt (by positivity))
  rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc zero_le_one)]
  simp only [F, add_zero, zero_div]
  ring

def firstSum (N : ℕ) := ∑ i ∈ Finset.range N, ∫ t in (0 : ℝ)..1, layer (i + 1) 0 t

theorem firstSum_wallis (N : ℕ) :
    firstSum N = 4 + 2 * log (2 * N + 1) - 2 * log (Wallis.W N) -
      4 * harmonic (2 * N + 1) + 2 * harmonic N := by
  induction N with
  | zero => norm_num [firstSum, Wallis.W, harmonic_succ]
  | succ N ih =>
    have hlog :
        log (((2 : ℝ) * N + 2) / (2 * N + 1) *
          ((2 * N + 2) / (2 * N + 3))) =
        (log (2 * N + 2) - log (2 * N + 1)) +
        (log (2 * N + 2) - log (2 * N + 3)) := by
      rw [Real.log_mul
        (by positivity) (by positivity)]
      rw [Real.log_div
        (by positivity) (by positivity)]
      rw [Real.log_div
        (by positivity) (by positivity)]
    rw [firstSum, Finset.sum_range_succ, ← firstSum, ih, layer_zero_integral (by positivity),
      Wallis.W_succ, log_mul (Wallis.W_pos N).ne' (by positivity),
      show 2 * (N + 1) + 1 = (2 * N + 1 + 1) + 1 by omega,
      harmonic_succ (2 * N + 1 + 1), harmonic_succ (2 * N + 1), harmonic_succ N]
    push_cast
    rw [show 2 * ((N : ℝ) + 1) = 2 * N + 2 by ring,
      show 2 * (N : ℝ) + 2 + 1 = 2 * N + 3 by ring,
      show 2 * (N : ℝ) + 1 + 1 = 2 * N + 2 by ring]
    rw[hlog]
    have h :
        (2 * (N : ℝ) + 2)⁻¹ =
          ((N : ℝ) + 1)⁻¹ / 2 := by
      field_simp
    rw [h]
    ring

theorem firstSum_tendsto :
    Tendsto firstSum atTop (𝓝 (4 - 2 * log π - 2 * eulerMascheroniConstant)) := by
  have hinv : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hratio : Tendsto (fun N : ℕ => (2 * (N : ℝ) + 1) / (N + 1)) atTop (𝓝 2) := by
    have h := tendsto_const_nhds (x := (2 : ℝ)) |>.sub hinv
    rw [sub_zero] at h
    apply h.congr'
    exact Eventually.of_forall fun N => by dsimp; field_simp; ring
  have hidx : Tendsto (fun N : ℕ => 2 * N + 1) atTop atTop := by
    apply tendsto_atTop_mono (fun N => show N ≤ 2 * N + 1 by omega) tendsto_id
  have hH := tendsto_harmonic_sub_log.comp hidx
  have hW := Wallis.tendsto_W_nhds_pi_div_two.log (by positivity)
  have h := (((tendsto_const_nhds (x := (4 : ℝ))).sub (hW.const_mul 2)).sub
    (hH.const_mul 4)).add (tendsto_eulerMascheroniSeq.const_mul 2) |>.sub
    ((hratio.log (by norm_num)).const_mul 2)
  have he : 4 - 2 * log (π / 2) - 4 * eulerMascheroniConstant +
        2 * eulerMascheroniConstant - 2 * log 2 =
      4 - 2 * log π - 2 * eulerMascheroniConstant := by
    rw [log_div pi_pos.ne' (by norm_num)]
    ring
  rw [he] at h
  apply h.congr'
  exact Eventually.of_forall fun N => by
    dsimp [Function.comp_def, eulerMascheroniSeq]
    rw [firstSum_wallis, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      log_div (by positivity) (by positivity)]
    ring

/-- 第 0 層は γ と π の対数を結ぶ。 -/
theorem coefficient_zero :
    coefficient 0 = 4 - 2 * log π - 2 * eulerMascheroniConstant := by
  have h := (layer_hasSum 0).summable.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique h firstSum_tendsto

/-- 第 1 残余の評価から γ の対数による挟み撃ちを得る。 -/
theorem gamma_log_pi_bounds :
    (4 - 2 * log π) / 3 < eulerMascheroniConstant ∧
      eulerMascheroniConstant ≤ (9 / 26) * (4 - 2 * log π) := by
  have he := gamma_decomposition 1
  simp only [approximation, Finset.sum_range_one, coefficient_zero] at he
  obtain ⟨hp, hu⟩ := remainder_bounds 1
  simp only [pow_one] at hu
  constructor <;> linarith

end DkMath.EulerGamma
