/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.EulerGamma.Kernel

#print "file: DkMath.EulerGamma.HarmonicTail"

/-! # 調和数による打ち切りと厳密な尾部評価 -/
noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology DynamicHarmonic

def tail (N : ℕ) := eulerMascheroniConstant - eulerMascheroniSeq N

theorem tail_pos (N : ℕ) : 0 < tail N :=
  sub_pos.mpr (eulerMascheroniSeq_lt_eulerMascheroniConstant N)

theorem tail_anti : StrictAnti tail :=
  fun _ _ h => sub_lt_sub_left (strictMono_eulerMascheroniSeq h) _

theorem tail_tendsto : Tendsto tail atTop (𝓝 0) := by
  unfold tail
  simpa only [sub_self] using (tendsto_const_nhds (x := eulerMascheroniConstant)).sub
    tendsto_eulerMascheroniSeq

theorem tail_step (N : ℕ) : tail N - tail (N + 1) = localGap (N + 1) := by
  rw [tail, tail, sub_sub_sub_cancel_left, ← harmonic_error, ← harmonic_error,
    Finset.sum_range_succ, add_sub_cancel_left, localGap, adjacent, Nat.cast_succ]

private theorem correction_tendsto :
    Tendsto (fun n : ℕ => 1 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_atTop_add_const_right _ _
    tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))

/-- 足し上げる前に 1/(2n) - 1/(2(n+1)) との差を取る。 -/
theorem tail_lower (N : ℕ) : 1 / (2 * ((N : ℝ) + 1)) < tail N := by
  let f (n : ℕ) := tail n - 1 / (2 * ((n : ℝ) + 1))
  have ht : Tendsto f atTop (𝓝 0) := by
    simpa only [sub_zero] using tail_tendsto.sub correction_tendsto
  have h : StrictAnti f := by
    apply strictAnti_nat_of_succ_lt
    intro n
    have hb := (localGap_bounds (n := (n : ℝ) + 1) (by positivity)).1
    rw [← tail_step, show 1 / (2 * ((n : ℝ) + 1) * (n + 1 + 1)) =
      1 / (2 * (n + 1)) - 1 / (2 * (n + 1 + 1)) by field_simp; ring] at hb
    unfold f
    rw [Nat.cast_succ]
    linarith
  exact sub_pos.mp (lt_of_le_of_lt (h.antitone.le_of_tendsto ht (N + 1))
    (h (Nat.lt_succ_self N)) : 0 < f N)

theorem tail_upper (N : ℕ) : tail (N + 1) < 1 / (2 * ((N : ℝ) + 1)) := by
  let f (n : ℕ) := tail (n + 1) - 1 / (2 * ((n : ℝ) + 1))
  have ht : Tendsto f atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_zero] using
      (tail_tendsto.comp (tendsto_add_atTop_nat 1)).sub correction_tendsto
  have h : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hb := (localGap_bounds (n := ((n + 1 : ℕ) : ℝ) + 1) (by positivity)).2
    rw [← tail_step, Nat.cast_succ] at hb
    have hh : 1 / (2 * ((n : ℝ) + 1 + 1) ^ 2) <
        1 / (2 * (n + 1)) - 1 / (2 * (n + 1 + 1)) := by
      field_simp
      linarith
    unfold f
    rw [Nat.cast_succ]
    linarith
  exact sub_neg.mp (lt_of_lt_of_le (h (Nat.lt_succ_self N))
    (h.monotone.ge_of_tendsto ht (N + 1)) : f N < 0)

theorem tail_asymptotic :
    Tendsto (fun N : ℕ => (N : ℝ) * tail N) atTop (𝓝 (1 / 2)) := by
  have ht := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub correction_tendsto
  rw [sub_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · exact Eventually.of_forall fun N =>
      le_trans (by apply le_of_eq; field_simp; ring)
        (mul_le_mul_of_nonneg_left (tail_lower N).le (Nat.cast_nonneg N))
  · filter_upwards [eventually_gt_atTop 0] with N hN
    obtain _ | N := N
    · omega
    rw [Nat.cast_succ]
    apply (mul_le_mul_of_nonneg_left (tail_upper N).le (by positivity)).trans
    apply le_of_eq
    field_simp


/-- 対数を消去する二つの打ち切り。 -/
def squareApprox (n : ℕ) : ℚ := 2 * harmonic (n - 1) - harmonic (n ^ 2 - 1)

theorem square_error {n : ℕ} (hn : 0 < n) :
    eulerMascheroniConstant - squareApprox n = 2 * tail (n - 1) - tail (n ^ 2 - 1) := by
  rw [squareApprox, tail, tail, eulerMascheroniSeq, eulerMascheroniSeq]
  push_cast [Nat.cast_sub hn, Nat.cast_sub (show 1 ≤ n ^ 2 by exact Nat.one_le_pow _ _ hn)]
  rw [sub_add_cancel, sub_add_cancel, log_pow]
  push_cast
  ring

theorem square_error_lower {n : ℕ} (hn : 0 < n) :
    1 / (2 * (n : ℝ)) < eulerMascheroniConstant - squareApprox n := by
  have h := tail_lower (n - 1)
  rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel] at h
  have hl := tail_anti.antitone (Nat.sub_le_sub_right (Nat.le_self_pow (by decide : 2 ≠ 0) n) 1)
  rw [square_error hn]
  linarith

theorem squareApprox_tendsto :
    Tendsto (fun n => (squareApprox n : ℝ)) atTop (𝓝 eulerMascheroniConstant) := by
  have ht := tail_tendsto.comp (tendsto_sub_atTop_nat 1)
  have hs := ht.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have h := (tendsto_const_nhds (x := eulerMascheroniConstant)).sub ((ht.const_mul 2).sub hs)
  rw [mul_zero, sub_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_apply]
  rw [← square_error hn, sub_sub_cancel]

end DkMath.EulerGamma
