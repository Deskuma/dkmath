/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

#print "file: DkMath.DynamicHarmonic.Relative"

/-! # 相対観測の合成と調和数 -/
noncomputable section
namespace DkMath.DynamicHarmonic
open Real Filter Topology

/-- 観測点から対象への移動。非可換群でも順序を固定すれば合成できる。 -/
def relativeGap {G : Type*} [Group G] (a b : G) := a⁻¹ * b

theorem relativeGap_comp {G : Type*} [Group G] (a b c : G) :
    relativeGap a b * relativeGap b c = relativeGap a c := by
  simp [relativeGap, mul_assoc]

theorem difference_comp (a b c : ℝ) : (b - a) + (c - b) = c - a := by ring

def ratio (a b : ℝ) := b / a
def logGap (a b : ℝ) := log (ratio a b)

variable {a b c p : ℝ}

theorem observer_self (ha : 0 < a) : ratio a a = 1 ∧ logGap a a = 0 := by
  simp [logGap, ratio, ha.ne']

theorem ratio_comp (a : ℝ) (hb : 0 < b) (c : ℝ) : ratio a b * ratio b c = ratio a c := by
  rw [ratio, ratio, ratio, div_mul_div_comm, mul_comm a, mul_div_mul_left _ _ hb.ne']

theorem logGap_eq (ha : 0 < a) (hb : 0 < b) : logGap a b = log b - log a :=
  log_div hb.ne' ha.ne'

theorem logGap_comp (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    logGap a b + logGap b c = logGap a c := by
  rw [logGap_eq ha hb, logGap_eq hb hc, logGap_eq ha hc, difference_comp]

theorem observer_invariant (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) :
    logGap p b - logGap p a = logGap a b := by
  rw [← logGap_comp hp ha hb, add_sub_cancel_left]

def adjacent (n : ℕ) : ℝ := logGap n (n + 1)

theorem logGap_telescope {m N : ℕ} (hm : 0 < m) (h : m ≤ N) :
    ∑ i ∈ Finset.Ico m N, adjacent i = logGap m N := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  induction N, h using Nat.le_induction with
  | base => simp [(observer_self hp).2]
  | succ N h ih =>
    rw [Finset.sum_Ico_succ_top h, ih, adjacent, Nat.cast_succ,
      logGap_comp hp (by exact_mod_cast hm.trans_le h) (by positivity)]

theorem unit_width_bounds (hp : 0 < a) :
    1 / (a + 1) ≤ logGap a (a + 1) ∧ logGap a (a + 1) ≤ 1 / a := by
  have hq : 0 < a + 1 := by positivity
  have h₁ := log_le_sub_one_of_pos (div_pos hq hp)
  have h₂ := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hq.ne' hp.ne'] at h₁
  rw [log_div hp.ne' hq.ne'] at h₂
  rw [logGap_eq hp hq]
  constructor
  · linarith [show a / (a + 1) + 1 / (a + 1) = 1 by field_simp]
  · linarith [show (a + 1) / a = 1 + 1 / a by field_simp]

theorem adjacent_bounds {n : ℕ} (hn : 0 < n) :
    1 / ((n : ℝ) + 1) ≤ adjacent n ∧ adjacent n ≤ 1 / (n : ℝ) := by
  exact unit_width_bounds (by exact_mod_cast hn)

theorem adjacent_asymptotic : Tendsto (fun n : ℕ => (n : ℝ) * adjacent n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    exact le_trans (by apply le_of_eq; field_simp; ring)
      (mul_le_mul_of_nonneg_left (adjacent_bounds hn).1 hp.le)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    exact (mul_le_mul_of_nonneg_left (adjacent_bounds hn).2 hp.le).trans (by field_simp; exact le_rfl)


/-- 調和数で近似したときの累積誤差。 -/
theorem harmonic_error (N : ℕ) :
    ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1) - adjacent (i + 1)) =
      eulerMascheroniSeq N := by
  induction N with
  | zero => simp [eulerMascheroniSeq]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, eulerMascheroniSeq, eulerMascheroniSeq, harmonic_succ,
      adjacent, logGap_eq (by positivity) (by positivity)]
    simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Rat.cast_one, Nat.cast_succ, one_div]
    ring

theorem harmonic_error_hasSum :
    HasSum (fun i : ℕ => 1 / ((i : ℝ) + 1) - adjacent (i + 1)) eulerMascheroniConstant := by
  apply (hasSum_iff_tendsto_nat_of_nonneg _ _).mpr
  · simpa only [harmonic_error] using tendsto_eulerMascheroniSeq
  · intro i
    exact sub_nonneg.mpr (by simpa using (adjacent_bounds (Nat.succ_pos i)).2)


/-- 観測者と尺度を同時に変更しても、差に尺度を掛けると同じ幅を得る。 -/
theorem scaled_observer_invariant (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    {s : ℝ} (hs : s ≠ 0) :
    (logGap p b / s - logGap p a / s) * s = logGap a b := by
  rw [← sub_div, div_mul_cancel₀ _ hs, observer_invariant hp ha hb]

end DkMath.DynamicHarmonic
