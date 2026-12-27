/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.DynamicHarmonic.Relative
import DkMath.Lib.Cosmic.Gap.Structure
import Mathlib.Analysis.SpecialFunctions.Pow.Real

#print "file: DkMath.DynamicHarmonic.Projection"

/-! # 容量 a^d から 1 を引く操作の底・指数座標 -/
noncomputable section
namespace DkMath.DynamicHarmonic
open Real Filter Topology CosmicFormula Lib.Cosmic.Gap

def baseGap (a : ℝ) (d : ℕ) := a - (a ^ d - 1) ^ (d : ℝ)⁻¹
def exponentGap (a : ℝ) (d : ℕ) := (d : ℝ) - log (a ^ d - 1) / log a

variable {a b : ℝ} {d e : ℕ}

theorem baseGap_pow (ha : 1 < a) (hd : 0 < d) :
    (a - baseGap a d) ^ d = a ^ d - 1 := by
  rw [baseGap, sub_sub_cancel, rpow_inv_natCast_pow (sub_nonneg.mpr
    (one_lt_pow₀ ha hd.ne').le) hd.ne']

theorem baseGap_pos (ha : 1 < a) (hd : 0 < d) : 0 < baseGap a d := by
  by_contra! h
  have hle := pow_le_pow_left₀ (zero_le_one.trans ha.le) (show a ≤ a - baseGap a d by linarith) d
  rw [baseGap_pow ha hd] at hle
  linarith

theorem baseGap_gn (ha : 1 < a) (hd : 0 < d) :
    baseGap a d * GTail d 1 (baseGap a d) (a - baseGap a d) = 1 := by
  have h := gapState_cosmic (baseGap a d) (a - baseGap a d) d
  rw [gapState_gn, gapState_gap, add_sub_cancel, baseGap_pow ha hd] at h
  linarith

theorem exponentGap_pow (ha : 1 < a) (hd : 0 < d) :
    a ^ ((d : ℝ) - exponentGap a d) = a ^ d - 1 := by
  rw [exponentGap, sub_sub_cancel, rpow_def_of_pos (zero_lt_one.trans ha),
    mul_div_cancel₀ _ (log_pos ha).ne', exp_log (sub_pos.mpr (one_lt_pow₀ ha hd.ne'))]

theorem exponentGap_width (ha : 1 < a) (hd : 0 < d) :
    exponentGap a d * log a = logGap (a ^ d - 1) (a ^ d) := by
  have h := one_lt_pow₀ ha hd.ne'
  rw [exponentGap, sub_mul, div_mul_cancel₀ _ (log_pos ha).ne',
    logGap_eq (sub_pos.mpr h) (zero_lt_one.trans h), log_pow]

theorem exponentGap_invariant (ha : 1 < a) (hd : 0 < d) (hb : 1 < b) (he : 0 < e)
    (h : a ^ d = b ^ e) :
    exponentGap a d * log a = exponentGap b e * log b := by
  rw [exponentGap_width ha hd, exponentGap_width hb he, h]

theorem exponentGap_eq_log (ha : 1 < a) (hd : 0 < d) :
    exponentGap a d = -log (1 - (a ^ d)⁻¹) / log a := by
  have h := one_lt_pow₀ ha hd.ne'
  have hn := (zero_lt_one.trans h).ne'
  apply (eq_div_iff (log_pos ha).ne').mpr
  rw [exponentGap_width ha hd, logGap_eq (sub_pos.mpr h) (zero_lt_one.trans h),
    show 1 - (a ^ d)⁻¹ = (a ^ d - 1) / a ^ d by rw [sub_div, div_self hn, one_div],
    log_div (sub_pos.mpr h).ne' hn, neg_sub]

theorem exponentGap_pos (ha : 1 < a) (hd : 0 < d) : 0 < exponentGap a d := by
  apply pos_of_mul_pos_left _ (log_pos ha).le
  rw [exponentGap_width ha hd]
  have h := one_lt_pow₀ ha hd.ne'
  rw [logGap_eq (sub_pos.mpr h) (zero_lt_one.trans h)]
  exact sub_pos.mpr (log_lt_log (sub_pos.mpr h) (by linarith))

theorem exponentGap_strictAnti (ha : 1 < a) (hd : 0 < d) (h : d < e) :
    exponentGap a e < exponentGap a d := by
  rw [exponentGap_eq_log ha (hd.trans h), exponentGap_eq_log ha hd]
  apply div_lt_div_of_pos_right _ (log_pos ha)
  apply neg_lt_neg
  exact log_lt_log (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha hd.ne')))
    (sub_lt_sub_left (inv_strictAnti₀ (zero_lt_one.trans (one_lt_pow₀ ha hd.ne'))
      (pow_lt_pow_right₀ ha h)) _)

theorem exponentGap_tendsto (ha : 1 < a) :
    Tendsto (exponentGap a) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt ha).inv_tendsto_atTop
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have hl := (ht.log (by norm_num)).neg.div_const (log a)
  simp only [sub_zero, log_one, neg_zero, zero_div] at hl
  exact hl.congr' ((eventually_gt_atTop 0).mono fun _ hd => (exponentGap_eq_log ha hd).symm)


theorem exponentGap_bounds (ha : 1 < a) (hd : 0 < d) :
    1 / a ^ d ≤ exponentGap a d * log a ∧ exponentGap a d * log a ≤ 1 / (a ^ d - 1) := by
  rw [exponentGap_width ha hd]
  simpa only [sub_add_cancel] using unit_width_bounds (sub_pos.mpr (one_lt_pow₀ ha hd.ne'))

/-- 解析的な幅を表現空間の最後の一歩として読む。 -/
theorem exponentGap_radix {m : ℕ} (hm : 1 < m) (hd : 0 < d) :
    exponentGap m d * log m = adjacent (Fintype.card (radixSpace m d) - 1) := by
  rw [exponentGap_width (by exact_mod_cast hm) hd, adjacent, card_radixSpace,
    Nat.cast_sub (one_lt_pow₀ hm hd.ne').le, Nat.cast_pow, Nat.cast_one, sub_add_cancel]

theorem exponentGap_asymptotic (ha : 1 < a) :
    Tendsto (fun d : ℕ => a ^ d * (exponentGap a d * log a)) atTop (𝓝 1) := by
  have ht : Tendsto (fun d : ℕ => a ^ d - 1) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop_atTop_of_one_lt ha)
  have hu := (tendsto_const_nhds (x := (1 : ℝ))).add ht.inv_tendsto_atTop
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have hp := zero_lt_one.trans (one_lt_pow₀ ha hd.ne')
    exact le_trans (by rw [mul_div_cancel₀ _ hp.ne'])
      (mul_le_mul_of_nonneg_left (exponentGap_bounds ha hd).1 hp.le)
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have hp := one_lt_pow₀ ha hd.ne'
    apply (mul_le_mul_of_nonneg_left (exponentGap_bounds ha hd).2 (zero_le_one.trans hp.le)).trans
    have hn := sub_pos.mpr hp
    simp only [Pi.inv_apply]
    apply le_of_eq
    field_simp
    ring


/-- Big の非零性のみで正規化できる。 -/
def bodyRatio (x u : ℝ) (d : ℕ) := x * GTail d 1 x u / (x + u) ^ d

theorem bodyRatio_eq {x u : ℝ} (h : x + u ≠ 0) (d : ℕ) :
    bodyRatio x u d = 1 - (u / (x + u)) ^ d := by
  apply eq_sub_of_add_eq
  rw [bodyRatio, div_pow, ← add_div, ← add_pow_eq_mul_GTail_one_add_gap,
    div_self (pow_ne_zero d h)]

theorem scale_invariant {x u s : ℝ} (h : x + u ≠ 0) (hs : s ≠ 0) (d : ℕ) :
    bodyRatio (s * x) (s * u) d = bodyRatio x u d ∧
      (s * u / (s * x + s * u)) ^ d = (u / (x + u)) ^ d := by
  have hn : s * x + s * u ≠ 0 := by rw [← mul_add]; exact mul_ne_zero hs h
  rw [bodyRatio_eq hn, bodyRatio_eq h, ← mul_add, mul_div_mul_left _ _ hs]
  exact ⟨rfl, rfl⟩

/-- 一般の正規化された残余を指数座標へ投影する。 -/
def projectedGap (a r : ℝ) (d : ℕ) := -log (1 - r ^ d) / log a

theorem projectedGap_width (ha : 1 < a) {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hd : 0 < d) :
    projectedGap a (u / (x + u)) d * log a = logGap (bodyRatio x u d) 1 := by
  have h := add_pos_of_pos_of_nonneg hx hu
  have hr : u / (x + u) < 1 := (div_lt_one h).mpr (by linarith)
  have hb : 0 < 1 - (u / (x + u)) ^ d :=
    sub_pos.mpr (pow_lt_one₀ (div_nonneg hu h.le) hr hd.ne')
  rw [bodyRatio_eq h.ne', logGap_eq hb zero_lt_one, log_one, zero_sub, projectedGap,
    div_mul_cancel₀ _ (log_pos ha).ne']

/-- 分母による一律の除算としての級数恒等式。指数座標としては 1 < a で使う。 -/
theorem projectedGap_hasSum (a : ℝ) {r : ℝ} (hr : |r| < 1) (hd : 0 < d) :
    HasSum (fun n : ℕ => ((r ^ d) ^ (n + 1) / (n + 1)) / log a) (projectedGap a r d) := by
  apply HasSum.div_const
  exact hasSum_pow_div_log_of_abs_lt_one (by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hr hd.ne')

theorem exponentGap_projected (ha : 1 < a) (hd : 0 < d) :
    exponentGap a d = projectedGap a a⁻¹ d := by
  rw [exponentGap_eq_log ha hd, projectedGap, inv_pow]

theorem exponentGap_hasSum (ha : 1 < a) (hd : 0 < d) :
    HasSum (fun n : ℕ => ((a ^ d)⁻¹ ^ (n + 1) / (n + 1)) / log a) (exponentGap a d) := by
  rw [exponentGap_projected ha hd]
  have h : |a⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans ha))]
    exact inv_lt_one_of_one_lt₀ ha
  simpa only [inv_pow a d] using projectedGap_hasSum a h hd

end DkMath.DynamicHarmonic
