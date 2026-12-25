/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.LayerGenerating
import DkMath.Lib.NumberTheory.IntegerWindow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.Order.Floor

#print "file: DkMath.EulerGamma.MomentAsymptotic"

/-! # 重み付き層の主要項と整数への接近速度 -/
noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology Lib.NumberTheory
local notation "γ" => eulerMascheroniConstant

/-- 9^k 倍した奇数ゼータ列では最小の奇数 3 の項だけが残る。 -/
theorem oddZeta_scaled_limit {s : ℕ} (hs : 1 < s) :
    Tendsto (fun k : ℕ => 9 ^ k * oddZeta (2 * k + s)) atTop (𝓝 (1 / 3 ^ s)) := by
  let a := fun i : ℕ => 2 * ((i : ℝ) + 1) + 1
  let f := fun k i : ℕ => (9 / a i ^ 2) ^ k * (1 / a i ^ s)
  let g := fun i : ℕ => if i = 0 then (1 : ℝ) / 3 ^ s else 0
  have he (k : ℕ) : 9 ^ k * oddZeta (2 * k + s) = ∑' i, f k i := by
    rw [oddZeta, ← tsum_mul_left]
    apply tsum_congr
    intro i
    change 9 ^ k * (1 / a i ^ (2 * k + s)) = f k i
    unfold f
    rw [pow_add, pow_mul, div_pow]
    ring
  have hg : (∑' i, g i) = 1 / 3 ^ s := by simp [g]
  simp_rw [he, ← hg]
  apply tendsto_tsum_of_dominated_convergence (oddZeta_summable s hs)
  · intro i
    by_cases hi : i = 0
    · subst i
      norm_num [f, a, g]
    have ha : 3 < a i := by
      have h : (0 : ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero hi
      unfold a
      linarith
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 9 / a i ^ 2)
      (by positivity) (by rw [div_lt_one (by positivity)]; nlinarith)).mul_const (1 / a i ^ s)
    simpa only [zero_mul, g, ite_eq_right hi] using ht
  · filter_upwards with k i
    have ha : 3 ≤ a i := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) i]
    have hp : 0 < a i := by linarith
    change ‖(9 / a i ^ 2) ^ k * (1 / a i ^ s)‖ ≤ 1 / a i ^ s
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity)
      (by rw [div_le_iff₀ (by positivity)]; nlinarith))

theorem weightedDrop_limit :
    Tendsto (fun k : ℕ => 9 ^ k * ((k : ℝ) + 1) * layerDrop k) atTop (𝓝 (8 / 27)) := by
  have h (s : ℕ) (hs : 1 < s) :=
    (tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) s 1 (d := 2) (by norm_num)).mul
      (oddZeta_scaled_limit hs)
  have ht := ((h 2 (by decide)).add (h 3 (by decide))).const_mul 4
  norm_num at ht
  apply ht.congr'
  filter_upwards with k
  rw [layerDrop_oddZeta, add_comm (2 : ℝ) (2 * k), add_comm (3 : ℝ) (2 * k)]
  ring

/-- 処理した層数 m に対し、重み付き残余は 1/(3·9^m) に漸近する。 -/
theorem momentTail_limit :
    Tendsto (fun m : ℕ => 9 ^ m * momentTail m) atTop (𝓝 (1 / 3)) := by
  let f := fun m i : ℕ => (9 : ℝ) ^ m * (((↑(i + m) : ℝ) + 1) * layerDrop (i + m))
  have he (m : ℕ) : 9 ^ m * momentTail m = ∑' i, f m i :=
    (((hasSum_nat_add_iff' m).mpr hasSum_weightedDrop).mul_left ((9 : ℝ) ^ m)).tsum_eq.symm
  have hg := hasSum_geometric_of_lt_one (r := (1 : ℝ) / 9) (by norm_num) (by norm_num)
  have hl : (∑' i : ℕ, 8 / 27 * ((1 : ℝ) / 9) ^ i) = 1 / 3 := by
    rw [(hg.mul_left (8 / 27)).tsum_eq]
    norm_num
  have hf (m i : ℕ) : f m i =
      (9 ^ (i + m) * ((↑(i + m) : ℝ) + 1) * layerDrop (i + m)) * (1 / 9) ^ i := by
    unfold f
    rw [pow_add, div_pow, one_pow]
    field_simp
  simp_rw [he, ← hl]
  apply tendsto_tsum_of_dominated_convergence
    (hg.summable.mul_left (2 * (oddZeta 2 + oddZeta 3)))
  · intro i
    have hi : Tendsto (fun m => i + m) atTop atTop := by
      simpa only [Nat.add_comm i] using tendsto_add_atTop_nat i
    simp_rw [hf]
    exact (weightedDrop_limit.comp hi).mul_const _
  · filter_upwards with m i
    have := layerDrop_pos (i + m)
    rw [Real.norm_eq_abs, hf, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (weightedDrop_upper _) (by positivity)

/-- 重み付き部分和の次の整数までの距離を層の自然な倍率で測る。
部分和そのものが整数なら距離は 1 とする。 -/
def momentPhase (b m : ℕ) : ℝ :=
  9 ^ m * (1 - Int.fract ((b : ℝ) *
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) * layerDrop k))

theorem momentTail_tendsto : Tendsto momentTail atTop (𝓝 0) := by
  simpa only [sub_self] using!
    (tendsto_const_nhds (x := γ)).sub hasSum_weightedDrop.tendsto_sum_nat

theorem momentPhase_limit {b : ℕ} (hb : 0 < b) (h : IntegerMultiple b γ) :
    Tendsto (momentPhase b) atTop (𝓝 ((b : ℝ) / 3)) := by
  obtain ⟨z, hz⟩ := h
  have ht := momentTail_tendsto.const_mul (b : ℝ)
  rw [mul_zero] at ht
  have hl := momentTail_limit.const_mul (b : ℝ)
  rw [← mul_div_assoc, mul_one] at hl
  apply hl.congr'
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with m hm
  have hp : 0 < (b : ℝ) * momentTail m := by
    apply mul_pos (by positivity)
    rw [momentTail_eq]
    exact add_pos_of_pos_of_nonneg (remainder_bounds m).1
      (mul_nonneg (Nat.cast_nonneg _) (coefficient_nonneg _))
  have he : Int.fract ((b : ℝ) * (γ - momentTail m)) = 1 - b * momentTail m := by
    apply Int.fract_eq_iff.mpr
    exact ⟨by linarith, by linarith, z - 1, by push_cast; rw [mul_sub, hz]; ring⟩
  have hid : γ - momentTail m =
      ∑ k ∈ Finset.range m, ((k : ℝ) + 1) * layerDrop k := by simp [momentTail]
  rw [hid] at he
  rw [momentPhase, he]
  ring

theorem momentPhase_atTop {b : ℕ} (h : ¬ IntegerMultiple b γ) :
    Tendsto (momentPhase b) atTop atTop := by
  have hc : ContinuousAt Int.fract ((b : ℝ) * γ) :=
    continuousAt_fract (fun he => h ⟨_, he⟩)
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (hc.tendsto.comp (hasSum_weightedDrop.tendsto_sum_nat.const_mul (b : ℝ)))
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 9)).atTop_mul_pos
    (sub_pos.mpr (Int.fract_lt_one _)) ht

/-- 固定した分母ごとに、定数倍を超える観測が共終かどうかだけで判定できる。 -/
theorem gamma_irrational_iff_momentPhase :
    Irrational γ ↔ ∀ b : ℕ, 0 < b → ∃ᶠ m in atTop, (b : ℝ) / 2 < momentPhase b m := by
  rw [irrational_iff_no_integer_multiple]
  constructor
  · intro hi b hb
    exact ((momentPhase_atTop (hi b hb)).eventually (eventually_gt_atTop _)).frequently
  · intro hf b hb he
    have ht := (momentPhase_limit hb he).eventually
      (gt_mem_nhds (show (b : ℝ) / 3 < b / 2 by
        have : (0 : ℝ) < b := by exact_mod_cast hb
        linarith))
    obtain ⟨m, hm, hm'⟩ := ((hf b hb).and_eventually ht).exists
    exact hm.not_gt hm'

end DkMath.EulerGamma
