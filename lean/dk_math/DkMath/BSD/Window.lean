/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Tannery

#print "file: DkMath.BSD.Window"

/-! # 三角形の重みと中心周波数 -/
noncomputable section
namespace DkMath.BSD
open MeasureTheory Set Filter Topology

def triangle (L u : ℝ) := max (L - |u|) 0

theorem overlap (L u : ℝ) :
    (∫ x : ℝ, (Icc 0 L).indicator (fun _ => (1 : ℝ)) x *
      (Icc 0 L).indicator (fun _ => (1 : ℝ)) (x + u)) = triangle L u := by
  have he (x : ℝ) :
      (Icc 0 L).indicator (fun _ => (1 : ℝ)) x * (Icc 0 L).indicator (fun _ => (1 : ℝ)) (x + u) =
      (Icc 0 L ∩ Icc (-u) (L - u)).indicator (fun _ => (1 : ℝ)) x := by
    have h : x + u ∈ Icc 0 L ↔ x ∈ Icc (-u) (L - u) := by
      simp only [mem_Icc]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
    simp only [indicator, mem_inter_iff, h]
    split_ifs <;> simp <;> tauto
  simp_rw [he]
  rw [Icc_inter_Icc, integral_indicator measurableSet_Icc, setIntegral_const,
    smul_eq_mul, mul_one, Real.volume_real_Icc]
  unfold triangle
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, min_eq_right (by linarith), max_eq_left (by linarith : -u ≤ 0), sub_zero]
  · rw [abs_of_nonpos hu, min_eq_left (by linarith), max_eq_right (by linarith : 0 ≤ -u)]

theorem prime_weight {p : ℕ} (hp : p.Prime) (j : ℕ) (L : ℝ) :
    triangle L (j * Real.log p) = max (L - j * Real.log p) 0 := by
  have h := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_le)
  rw [triangle, abs_of_nonneg (by positivity)]

def frequency (L w : ℝ) := Real.sinc (w * L / 2) ^ 2

@[simp] theorem frequency_zero (L : ℝ) : frequency L 0 = 1 := by simp [frequency]

theorem frequency_limit (w : ℝ) :
    Tendsto (fun L => frequency L w) atTop (𝓝 (if w = 0 then 1 else 0)) := by
  by_cases hw : w = 0
  · simp [hw]
  rw [ite_eq_right hw]
  have ht : Tendsto (fun L : ℝ => (2 / |w|) / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hz : Tendsto (fun L : ℝ => Real.sinc (w * L / 2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ ht
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [Real.sinc_of_ne_zero (by positivity), abs_div, abs_div, abs_mul,
      abs_of_pos hL, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 1 / (|w| * L / 2) := by gcongr; exact Real.abs_sin_le_one _
      _ = _ := by field_simp
  simpa [frequency] using hz.pow 2

/-- 対称区間の両側を合わせた余弦積分。 -/
theorem cosine_integral (L w : ℝ) :
    (∫ x in (0 : ℝ)..L, 2 * (L - x) * Real.cos (w * x)) = L ^ 2 * frequency L w := by
  have hc : Continuous (fun x => 2 * (L - x) * Real.cos (w * x)) := by fun_prop
  by_cases hw : w = 0
  · subst w
    have hd (x : ℝ) : HasDerivAt (fun y => 2 * L * y - y ^ 2)
        (2 * (L - x) * Real.cos (0 * x)) x := by
      convert ((hasDerivAt_id' x).const_mul (2 * L)).sub ((hasDerivAt_id' x).pow 2) using 1
      simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable _ _), frequency_zero]
    ring
  let F := fun x => 2 * ((L - x) * Real.sin (w * x) / w - Real.cos (w * x) / w ^ 2)
  have hd (x : ℝ) : HasDerivAt F (2 * (L - x) * Real.cos (w * x)) x := by
    have hx := hasDerivAt_id' x
    have hy := hx.const_mul w
    convert ((((hx.const_sub L).mul hy.sin).div_const w).sub
      (hy.cos.div_const (w ^ 2))).const_mul 2 using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  by_cases hL : L = 0
  · simp [hL]
  have hcos : Real.cos (w * L) = 1 - 2 * Real.sin (w * L / 2) ^ 2 := by
    simpa only [show 2 * (w * L / 2) = w * L by ring] using Real.cos_two_mul_eq_one_sub (w * L / 2)
  simp [F, hcos, frequency, Real.sinc_of_ne_zero (show w * L / 2 ≠ 0 by positivity)]
  field_simp
  ring

/-- 角周波数の規約での Fourier 変換。w = 0 でも値は L² となる。 -/
theorem triangle_fourier {L : ℝ} (hL : 0 ≤ L) (w : ℝ) :
    (∫ x : ℝ, (triangle L x : ℂ) * Complex.exp (-(w * x : ℝ) * Complex.I)) =
      ((L ^ 2 * frequency L w : ℝ) : ℂ) := by
  let f := fun x : ℝ => (triangle L x : ℂ) * Complex.exp (-(w * x : ℝ) * Complex.I)
  have hc : Continuous f := by unfold f triangle; fun_prop
  have hs : ∀ x, x ∉ Ioc (-L) L → f x = 0 := by
    intro x hx
    have h : L ≤ |x| := le_of_not_gt fun h => hx ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
    simp [f, triangle, max_eq_right (sub_nonpos.mpr h)]
  change (∫ x, f x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    ← intervalIntegral.integral_of_le (neg_le_self hL),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-L) 0)
      (hc.intervalIntegrable 0 L)]
  have hh : (∫ x in -L..0, f x) = ∫ x in (0 : ℝ)..L, f (-x) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  have hcn : Continuous (fun x => f (-x)) := hc.comp continuous_neg
  rw [hh, ← intervalIntegral.integral_add (hcn.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), ← cosine_integral, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hL] at hx
  simp [f, triangle, abs_of_nonneg hx.1, max_eq_left (sub_nonneg.mpr hx.2),
    -neg_mul, Complex.exp_mul_I]
  ring

/-- 実周波数族について中心の重複度を取り出すための十分条件。
無限和と極限の交換には逆二乗の可和性を使う。 -/
theorem frequency_sum_limit {ι : Type*} (w : ι → ℝ) (centers : Finset ι)
    (hc : ∀ i, i ∈ centers ↔ w i = 0)
    (hs : Summable (fun i => 4 / (w i) ^ 2)) :
    Tendsto (fun L => ∑' i, frequency L (w i)) atTop (𝓝 (centers.card : ℝ)) := by
  classical
  let b := fun i => if w i = 0 then (1 : ℝ) else 0
  have hb : Summable b := summable_of_ne_finset_zero (s := centers) fun i hi => by
    simp [b, mt (hc i).mpr hi]
  have ht : (∑' i, b i) = (centers.card : ℝ) := by
    rw [tsum_eq_sum (s := centers) (fun i hi => by simp [b, mt (hc i).mpr hi])]
    simp [b, ← hc]
  rw [← ht]
  refine tendsto_tsum_of_dominated_convergence (hb.add hs) (fun i => frequency_limit (w i)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL i
  have hpos : 0 < L := by linarith
  by_cases hw : w i = 0
  · simp [b, hw]
  simp only [b, ite_eq_right hw, zero_add, Real.norm_eq_abs, frequency,
    Real.sinc_of_ne_zero (by positivity : w i * L / 2 ≠ 0)]
  rw [abs_of_nonneg (sq_nonneg _), div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsin := Real.sin_sq_le_one (w i * L / 2)
  calc
    _ ≤ 1 * (w i) ^ 2 := mul_le_mul_of_nonneg_right hsin (sq_nonneg _)
    _ ≤ L ^ 2 * (w i) ^ 2 := by gcongr; nlinarith
    _ = _ := by ring

end DkMath.BSD
