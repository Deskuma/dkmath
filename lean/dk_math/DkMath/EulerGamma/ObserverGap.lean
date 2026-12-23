/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.HarmonicTail

#print "file: DkMath.EulerGamma.ObserverGap"

/-! # 前方・後方対数観測の残差 -/
noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology DynamicHarmonic

def backwardGap (n : ℝ) := logGap (n - 1) n - 1 / n

theorem backwardGap_pos {n : ℝ} (hn : 1 < n) : 0 < backwardGap n := by
  have hp : 0 < n := zero_lt_one.trans hn
  have hm := sub_pos.mpr hn
  have h := log_lt_sub_one_of_pos (div_pos hm hp)
    (by intro he; have := (div_eq_iff hp.ne').mp he; linarith)
  rw [log_div hm.ne' hp.ne'] at h
  unfold backwardGap
  rw [logGap_eq hm hp]
  have he : (n - 1) / n - 1 = -1 / n := by field_simp; ring
  rw [he, neg_div, one_div] at h
  rw [one_div]
  linarith

theorem backwardGap_log {n : ℝ} (hn : 1 < n) :
    backwardGap n = -log (1 - 1 / n) - 1 / n := by
  have hp : 0 < n := zero_lt_one.trans hn
  have hm := sub_pos.mpr hn
  rw [backwardGap, logGap_eq hm hp, show 1 - 1 / n = (n - 1) / n by field_simp,
    log_div hm.ne' hp.ne']
  ring

theorem backwardGap_partial (N : ℕ) :
    ∑ i ∈ Finset.range N, backwardGap ((i : ℝ) + 2) =
      1 - eulerMascheroniSeq' (N + 1) := by
  induction N with
  | zero => simp [eulerMascheroniSeq'_one]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [eulerMascheroniSeq', Nat.succ_ne_zero, ite_false]
    rw [harmonic_succ (N + 1), backwardGap,
      logGap_eq (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)]
    push_cast
    rw [show (N : ℝ) + 2 - 1 = N + 1 by ring, show (N : ℝ) + 1 + 1 = N + 2 by ring]
    ring

theorem backwardGap_hasSum :
    HasSum (fun i : ℕ => backwardGap ((i : ℝ) + 2)) (1 - eulerMascheroniConstant) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => (backwardGap_pos
    (show 1 < (i : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) i])).le) _).mpr
  exact (tendsto_const_nhds.sub (tendsto_eulerMascheroniSeq'.comp (tendsto_add_atTop_nat 1))).congr'
    (Eventually.of_forall fun N => (backwardGap_partial N).symm)

theorem paired_gap_square {n : ℝ} (hn : 1 < n) :
    localGap n + backwardGap n = log (n ^ 2 / (n ^ 2 - 1)) := by
  have hp : 0 < n := zero_lt_one.trans hn
  have hm := sub_pos.mpr hn
  have hq : 0 < n + 1 := by positivity
  rw [localGap, backwardGap, logGap_eq hp hq, logGap_eq hm hp,
    show n ^ 2 - 1 = (n - 1) * (n + 1) by ring,
    log_div (pow_ne_zero _ hp.ne') (mul_ne_zero hm.ne' hq.ne'), log_mul hm.ne' hq.ne',
    log_pow]
  push_cast
  ring

theorem paired_gap_partial (N : ℕ) :
    (∑ i ∈ Finset.range N, (localGap ((i : ℝ) + 2) + backwardGap ((i : ℝ) + 2))) =
      log (2 * ((N : ℝ) + 1) / (N + 2)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    have hp : (1 : ℝ) < (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hd : 0 < ((N : ℝ) + 2)^2 - 1 := by nlinarith
    rw [Finset.sum_range_succ, ih, paired_gap_square hp,
      ← log_mul (by positivity) (div_ne_zero (by positivity) hd.ne')]
    congr 1
    push_cast
    field_simp [hd.ne']
    ring

theorem paired_gap_hasSum :
    HasSum (fun i : ℕ => localGap ((i : ℝ) + 2) + backwardGap ((i : ℝ) + 2)) (log 2) := by
  have h := (hasSum_nat_add_iff' 1).mpr localGap_hasSum
  have h' : HasSum (fun i : ℕ => localGap ((i : ℝ) + 2)) (eulerMascheroniConstant - localGap 1) := by
    -- remove exactly the first local contribution
    norm_num [Nat.cast_succ, add_assoc] at h ⊢
    exact h
  have he : eulerMascheroniConstant - localGap 1 + (1 - eulerMascheroniConstant) = log 2 := by
    norm_num [localGap, logGap, ratio]
  rw [← he]
  exact h'.add backwardGap_hasSum

end DkMath.EulerGamma
