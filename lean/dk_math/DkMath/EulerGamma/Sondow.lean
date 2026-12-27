/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.EulerGamma.Pascal
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

#print "file: DkMath.EulerGamma.Sondow"

/-! # Sondow 型積分と最小公倍数

開単位正方形で評価し、分母が退化する境界点を使わない。
積分の収束評価は整数線形形式への書き換えから独立である。
-/
noncomputable section
namespace DkMath.EulerGamma
open Real MeasureTheory Set Filter Topology

def weight (x y : ℝ) := x * (1 - x) * (y * (1 - y))

theorem weight_center (x y : ℝ) :
    weight x y = (1 - (2 * x - 1) ^ 2) * (1 - (2 * y - 1) ^ 2) / 16 := by
  unfold weight
  ring

variable {x y : ℝ}

theorem weight_bounds (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < weight x y ∧ weight x y ≤ 1 / 16 := by
  have hx' := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hy' := mul_pos hy.1 (sub_pos.mpr hy.2)
  refine ⟨mul_pos hx' hy', ?_⟩
  rw [show (1 / 16 : ℝ) = 1 / 4 * (1 / 4) by norm_num]
  exact mul_le_mul (by nlinarith [sq_nonneg (2 * x - 1)]) (by nlinarith [sq_nonneg (2 * y - 1)])
    hy'.le (by norm_num)

def integrand (n : ℕ) (z : ℝ × ℝ) :=
  weight z.1 z.2 ^ n / ((1 - z.1 * z.2) * (-log (z.1 * z.2)))

def square : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

def sondow (n : ℕ) := ∫ z in square, integrand n z

theorem measurable_square : MeasurableSet square := measurableSet_Ioo.prod measurableSet_Ioo

theorem volume_square : volume square = 1 := by
  rw [square, Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Ioo]

private theorem product_mem {z : ℝ × ℝ} (h : z ∈ square) : z.1 * z.2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨mul_pos h.1.1 h.2.1, (mul_lt_of_lt_one_right h.1.1 h.2.2).trans h.1.2⟩

/-- 第一冪で分母の特異性を打ち消し、残りに 16 の評価を適用する。 -/
theorem integrand_bounds {z : ℝ × ℝ} (h : z ∈ square) (m : ℕ) :
    0 < integrand (m + 1) z ∧ integrand (m + 1) z ≤ (1 / 16 : ℝ) ^ m := by
  obtain ⟨hp, hl⟩ := product_mem h
  have hd := sub_pos.mpr hl
  have ht : 1 - z.1 * z.2 ≤ -log (z.1 * z.2) := by linarith [log_le_sub_one_of_pos hp]
  obtain ⟨hw, hb⟩ := weight_bounds h.1 h.2
  have hx : z.1 * (1 - z.1) ≤ 1 - z.1 * z.2 := by
    nlinarith [h.1.1, h.2.2, sq_nonneg (1 - z.1)]
  have hy : z.2 * (1 - z.2) ≤ 1 - z.1 * z.2 := by
    nlinarith [h.2.1, h.1.2, sq_nonneg (1 - z.2)]
  have he := mul_pos hd (hd.trans_le ht)
  refine ⟨div_pos (pow_pos hw _) he, (div_le_iff₀ he).mpr ?_⟩
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ hw.le hb m)
    (mul_le_mul hx (hy.trans ht) (mul_pos h.2.1 (sub_pos.mpr h.2.2)).le hd.le) hw.le
    (by positivity)

theorem integrable_sondow (m : ℕ) : IntegrableOn (integrand (m + 1)) square := by
  have hc : ContinuousOn (integrand (m + 1)) square := by
    have hp : ContinuousOn (fun z : ℝ × ℝ => z.1 * z.2) square := by fun_prop
    have hl := hp.log fun z hz => (product_mem hz).1.ne'
    apply ContinuousOn.div (by unfold weight; fun_prop) ((continuousOn_const.sub hp).mul hl.neg)
    intro z hz
    obtain ⟨ha, hb⟩ := product_mem hz
    exact (mul_pos (sub_pos.mpr hb) (neg_pos.mpr (log_neg ha hb))).ne'
  apply IntegrableOn.of_bound (by rw [volume_square]; simp)
    (hc.aestronglyMeasurable measurable_square) ((1 / 16 : ℝ) ^ m)
  filter_upwards [ae_restrict_mem measurable_square] with z hz
  rw [Real.norm_eq_abs, abs_of_pos (integrand_bounds hz m).1]
  exact (integrand_bounds hz m).2

theorem sondow_iterated (m : ℕ) :
    sondow (m + 1) = ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1, integrand (m + 1) (x, y) := by
  have h := integrable_sondow m
  rw [Measure.volume_eq_prod] at h
  rw [sondow, Measure.volume_eq_prod]
  exact setIntegral_prod _ h

theorem sondow_bounds (m : ℕ) : 0 < sondow (m + 1) ∧ sondow (m + 1) ≤ (1 / 16 : ℝ) ^ m := by
  have hi := integrable_sondow m
  have h : ∀ᵐ z ∂volume.restrict square, 0 ≤ integrand (m + 1) z := by
    filter_upwards [ae_restrict_mem measurable_square] with z hz
    exact (integrand_bounds hz m).1.le
  constructor
  · apply (setIntegral_pos_iff_support_of_nonneg_ae h hi).mpr
    have hs : square ⊆ Function.support (integrand (m + 1)) :=
      fun _ hz => (integrand_bounds hz m).1.ne'
    rw [inter_eq_self_of_subset_right hs, volume_square]
    exact zero_lt_one
  · have hc : volume square ≠ ⊤ := by rw [volume_square]; simp
    have hm := setIntegral_mono_on hi (integrableOn_const hc) measurable_square
      (fun z hz => (integrand_bounds hz m).2)
    simpa only [sondow, setIntegral_const, Measure.real, volume_square, ENNReal.toReal_one, one_smul]
      using hm


def scaled (n : ℕ) := (Nat.lcmUpto (2 * n) : ℝ) * sondow n

theorem scaled_bounds {n : ℕ} (hn : 0 < n) :
    0 < scaled n ∧ scaled n ≤ 16 / √((n : ℝ) + 1) := by
  obtain _ | m := n
  · omega
  have hd : 0 < (Nat.lcmUpto (2 * (m + 1)) : ℝ) := by exact_mod_cast Nat.lcmUpto_pos _
  have hs : √(((m + 1 : ℕ) : ℝ) + 1) * Nat.lcmUpto (2 * (m + 1)) ≤ (16 : ℝ) ^ (m + 1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity)]
    exact_mod_cast lcm_even_sq_bound (m + 1)
  refine ⟨mul_pos hd (sondow_bounds m).1, ?_⟩
  apply (mul_le_mul_of_nonneg_left (sondow_bounds m).2 hd.le).trans
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_comm, ← pow_succ']
  exact hs

theorem scaled_tendsto : Tendsto scaled atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 16 / √((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    ((eventually_gt_atTop 0).mono fun _ hn => (scaled_bounds hn).1.le)
    ((eventually_gt_atTop 0).mono fun _ hn => (scaled_bounds hn).2)

end DkMath.EulerGamma
