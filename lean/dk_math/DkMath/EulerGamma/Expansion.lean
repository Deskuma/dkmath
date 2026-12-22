/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.EulerGamma.Kernel
import DkMath.Lib.NumberTheory.IntegerGap

#print "file: DkMath.EulerGamma.Expansion"

/-! # 有限幾何展開と Euler 定数の正の残余

一段の差を先に積分し、可算和の比較は元の正項級数との間だけで行う。
-/
noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology Set intervalIntegral

def fraction (n t : ℝ) := (t / (2 * n + t)) ^ 2
def rest (n : ℝ) (m : ℕ) (t : ℝ) := kernel n t * fraction n t ^ m
def layer (n : ℝ) (k : ℕ) (t : ℝ) :=
  t * (t / 2) ^ (2 * k) / (n + t / 2) ^ (2 * k + 2)

variable {n t : ℝ}

theorem fraction_le (hn : 1 ≤ n) (ht : t ∈ Icc (0 : ℝ) 1) :
    fraction n t ≤ 1 / 9 := by
  have hd : 0 < 2 * n + t := by linarith [ht.1]
  have h : t / (2 * n + t) ≤ (1 / 3 : ℝ) := (div_le_iff₀ hd).mpr (by linarith [ht.2])
  exact (pow_le_pow_left₀ (div_nonneg ht.1 hd.le) h 2).trans (by norm_num)

theorem rest_step (hn : 0 < n) (ht : 0 ≤ t) (k : ℕ) :
    rest n k t - rest n (k + 1) t = layer n k t := by
  have h : 1 - fraction n t = n * (n + t) / (n + t / 2) ^ 2 := by
    rw [← kernel_square, fraction, div_pow]
    field_simp
  rw [rest, rest, pow_succ, ← mul_assoc, ← mul_one_sub, h, kernel, fraction, layer,
    pow_add, pow_mul, pow_mul]
  rw [show t / (2 * n + t) = t / 2 / (n + t / 2) by field_simp, div_pow, div_pow]
  field_simp

theorem finite_expansion (hn : 0 < n) (ht : 0 ≤ t) (m : ℕ) :
    (∑ k ∈ Finset.range m, layer n k t) + rest n m t = kernel n t := by
  simp_rw [← rest_step hn ht]
  rw [Finset.sum_range_sub', sub_add_cancel]
  simp [rest]

theorem continuous_rest (hn : 0 < n) (m : ℕ) : ContinuousOn (rest n m) (Icc 0 1) := by
  have h : ContinuousOn (fraction n) (Icc 0 1) :=
    (continuousOn_id.div (show ContinuousOn (fun t => 2 * n + t) (Icc 0 1) by fun_prop)
      (fun t ht => by dsimp; linarith [ht.1])).pow 2
  exact (continuous_kernel hn).mul (h.pow m)

def localRest (n : ℝ) (m : ℕ) := ∫ t in (0 : ℝ)..1, rest n m t

theorem localRest_zero (hn : 0 < n) : localRest n 0 = localGap n := by
  simp [localRest, rest, localGap_integral hn]

theorem localRest_sub (hn : 0 < n) (m : ℕ) :
    localRest n m - localRest n (m + 1) = ∫ t in (0 : ℝ)..1, layer n m t := by
  rw [localRest, localRest, ← integral_sub
    ((continuous_rest hn m).intervalIntegrable_of_Icc zero_le_one)
    ((continuous_rest hn _).intervalIntegrable_of_Icc zero_le_one)]
  apply integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact rest_step hn ht.1 m

theorem localRest_bounds (hn : 1 ≤ n) (m : ℕ) :
    0 < localRest n m ∧ localRest n m ≤ (1 / 9 : ℝ) ^ m * localGap n := by
  have hp := zero_lt_one.trans_le hn
  have h := continuous_rest hp m
  rw [localRest, localGap_integral hp, ← integral_const_mul]
  constructor
  · conv_lhs => rw [← intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)]
    apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one continuousOn_const h
    · intro t ht
      have := ht.1
      unfold rest kernel fraction
      positivity
    · refine ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
      unfold rest kernel fraction
      positivity
  · apply integral_mono_on zero_le_one (h.intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_const.mul (continuous_kernel hp)).intervalIntegrable_of_Icc zero_le_one)
    intro t ht
    rw [rest, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (fraction_le hn ht) m)
      (div_nonneg ht.1 (mul_nonneg hp.le (add_nonneg hp.le ht.1)))


/-- k 層目の全局所積分の和。添字 i は n = i + 1 に対応する。 -/
def coefficient (k : ℕ) := ∑' i : ℕ, ∫ t in (0 : ℝ)..1, layer (i + 1) k t

def remainder (m : ℕ) := ∑' i : ℕ, localRest (i + 1) m

def approximation (m : ℕ) := ∑ k ∈ Finset.range m, coefficient k

theorem summable_rest (m : ℕ) : Summable (fun i : ℕ => localRest (i + 1) m) :=
  Summable.of_nonneg_of_le (fun i => (localRest_bounds (by simp) m).1.le)
    (fun i => (localRest_bounds (by simp) m).2)
    (localGap_hasSum.mul_left ((1 / 9 : ℝ) ^ m)).summable

theorem layer_hasSum (k : ℕ) :
    HasSum (fun i : ℕ => ∫ t in (0 : ℝ)..1, layer (i + 1) k t)
      (remainder k - remainder (k + 1)) := by
  have h := (summable_rest k).hasSum.sub (summable_rest (k + 1)).hasSum
  exact h.congr_fun fun i => (localRest_sub (n := i + 1) (by positivity) k).symm

theorem remainder_bounds (m : ℕ) :
    0 < remainder m ∧ remainder m ≤ (1 / 9 : ℝ) ^ m * eulerMascheroniConstant := by
  have hp (i : ℕ) := (localRest_bounds (n := i + 1) (by simp) m).1
  refine ⟨(summable_rest m).tsum_pos (fun i => (hp i).le) 0 (hp 0), ?_⟩
  exact hasSum_le (fun i => (localRest_bounds (by simp) m).2)
    (summable_rest m).hasSum (localGap_hasSum.mul_left _)

/-- 有限段で恒等式が閉じる。次数 0 では全てが残余である。 -/
theorem gamma_decomposition (m : ℕ) :
    approximation m + remainder m = eulerMascheroniConstant := by
  have hc (k : ℕ) : coefficient k = remainder k - remainder (k + 1) := (layer_hasSum k).tsum_eq
  simp only [approximation, hc, Finset.sum_range_sub', sub_add_cancel]
  unfold remainder
  exact (tsum_congr fun i => localRest_zero (by positivity)).trans localGap_hasSum.tsum_eq

theorem remainder_tendsto : Tendsto remainder atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 9 by norm_num)
    (by norm_num)).mul_const eulerMascheroniConstant
  rw [zero_mul] at ht
  exact squeeze_zero (fun m => (remainder_bounds m).1.le) (fun m => (remainder_bounds m).2) ht

theorem approximation_tendsto : Tendsto approximation atTop (𝓝 eulerMascheroniConstant) := by
  simpa only [sub_zero] using
    ((tendsto_const_nhds (x := eulerMascheroniConstant)).sub remainder_tendsto).congr'
      (Eventually.of_forall fun m => (eq_sub_of_add_eq (gamma_decomposition m)).symm)

/-- 整数化の存在と増大率が算術側に残る仮定。 -/
theorem irrational_of_clearing (P Q : ℕ → ℤ) (hQ : ∀ m, Q m ≠ 0)
    (hint : ∀ m, (Q m : ℝ) * approximation m = P m)
    {L D : ℝ} (hL : L ∈ Ico (0 : ℝ) 9) (hg : ∀ m, |(Q m : ℝ)| ≤ D * L ^ m) :
    Irrational eulerMascheroniConstant := by
  have he (m : ℕ) : eulerMascheroniConstant - approximation m = remainder m :=
    sub_eq_of_eq_add' (gamma_decomposition m).symm
  apply Lib.NumberTheory.irrational_of_geometric_gap (C := eulerMascheroniConstant)
    (ρ := 1 / 9) approximation P Q hQ hint _ _ hg
  · exact ⟨by linarith [hL.1], by linarith [hL.2]⟩
  · intro m
    exact ne_of_lt (sub_pos.mp (by rw [he]; exact (remainder_bounds m).1))
  · intro m
    rw [he, abs_of_pos (remainder_bounds m).1, mul_comm]
    exact (remainder_bounds m).2


theorem coefficient_nonneg (k : ℕ) : 0 ≤ coefficient k := by
  apply tsum_nonneg
  intro i
  apply integral_nonneg zero_le_one
  intro t ht
  have := ht.1
  unfold layer
  positivity

theorem hasSum_coefficient : HasSum coefficient eulerMascheroniConstant :=
  (hasSum_iff_tendsto_nat_of_nonneg coefficient_nonneg _).mpr approximation_tendsto


/-- 分母の展開自体は 0 で割らない限り、大小関係を必要としない。 -/
theorem reciprocal_expansion {B G : ℝ} (hb : B ≠ 0) (hd : B - G ≠ 0) (m : ℕ) :
    (∑ k ∈ Finset.range m, G ^ k / B ^ (k + 1)) + (G / B) ^ m / (B - G) =
      1 / (B - G) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc, ← ih]
    congr 1
    rw [pow_succ, pow_succ, div_pow]
    field_simp
    ring

end DkMath.EulerGamma
