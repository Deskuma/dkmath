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
    field_simp; ring
  have hc : ContinuousOn (layer n 0) (Set.Icc 0 1) := by
    unfold layer
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    have := ht.1
    positivity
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

end DkMath.EulerGamma
