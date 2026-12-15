/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.PowerSwap.Contours
import DkMath.Lib.Cosmic.IntrinsicEBridge
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPiBridge

#print "file: DkMath.Schanuel.ScaleExchange"

/-!
# 指数座標での PowerSwap の二交点

log x / x を x = exp k で引き戻すと、k = 1 の両側で単調性が逆転する。
-/

noncomputable section
namespace DkMath.Schanuel
open PowerSwap CosmicFormula CosmicFormula.Rotation.CF2D Set

theorem scale_exchange (k t : ℝ) : Real.exp k ^ t = Real.exp t ^ k := by
  rw [← Real.exp_mul, ← Real.exp_mul, mul_comm]

theorem gapQ_scale {c x y : ℝ} (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    gapQ (c * x) (c * y) = c * gapQ x y + c * (y - x) * Real.log c := by
  unfold gapQ gapU gapV
  rw [Real.log_mul hc hx, Real.log_mul hc hy]
  ring

theorem gapQ_scale_eq_zero_iff {c x y : ℝ} (hc : 0 < c) (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : x ≠ y) : gapQ (c * x) (c * y) = 0 ↔ c = Real.exp (gapQ x y / (x - y)) := by
  rw [gapQ_scale hc.ne' hx hy, ← Real.log_injOn_pos.eq_iff (mem_Ioi.mpr hc)
    (mem_Ioi.mpr (Real.exp_pos _)), Real.log_exp, eq_div_iff (sub_ne_zero.mpr hne)]
  constructor
  · intro h
    apply mul_left_cancel₀ hc.ne'
    linarith
  · intro h
    rw [← h]
    ring

def scaleGap (p k : ℝ) : ℝ := gapQ (Real.exp k) p

theorem scaleGap_eq (p k : ℝ) : scaleGap p k = p * k - Real.log p * Real.exp k := by
  simp only [scaleGap, gapQ, gapU, gapV, Real.log_exp, mul_comm (Real.exp k)]

theorem scaleGap_hasDerivAt (p k : ℝ) :
    HasDerivAt (scaleGap p) (p - Real.log p * Real.exp k) k := by
  rw [show scaleGap p = _ from funext (scaleGap_eq p)]
  simpa only [Pi.sub_def, mul_one] using ((hasDerivAt_id' k).const_mul p).sub ((Real.hasDerivAt_exp k).const_mul (Real.log p))

theorem scaleGap_sub_deriv (p k : ℝ) :
    scaleGap p k - deriv (scaleGap p) k = p * (k - 1) := by
  rw [(scaleGap_hasDerivAt p k).deriv, scaleGap_eq]
  ring

theorem scaleGap_second_deriv_neg {p : ℝ} (hp : 1 < p) (k : ℝ) :
    deriv (deriv (scaleGap p)) k < 0 := by
  rw [show deriv (scaleGap p) = _ from funext (fun x => (scaleGap_hasDerivAt p x).deriv),
    (((Real.hasDerivAt_exp k).const_mul (Real.log p)).const_sub p).deriv]
  exact neg_neg_of_pos (mul_pos (Real.log_pos hp) (Real.exp_pos _))

def eulerGap (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - x * deriv f x

theorem eulerGap_exp {f : ℝ → ℝ} (k : ℝ) (h : DifferentiableAt ℝ f (Real.exp k)) :
    eulerGap f (Real.exp k) = (f ∘ Real.exp) k - deriv (f ∘ Real.exp) k := by
  rw [eulerGap, (h.hasDerivAt.comp k (Real.hasDerivAt_exp k)).deriv, Function.comp_apply, mul_comm]

theorem eulerGap_quadratic (u x : ℝ) :
    eulerGap (fun y => y ^ 2 + 2 * u * y) x = -(x ^ 2) := by
  erw [eulerGap, ((hasDerivAt_pow 2 x).add ((hasDerivAt_id' x).const_mul (2 * u))).deriv]
  ring

theorem eulerGap_log (r : ℝ) {x : ℝ} (hx : x ≠ 0) :
    eulerGap (fun y => Real.log y - r * y) x = Real.log x - 1 := by
  erw [eulerGap, ((Real.hasDerivAt_log hx).sub ((hasDerivAt_id' x).const_mul r)).deriv]
  field_simp
  ring

def logHarmonic (k : ℝ) : ℝ := harmonicCoord (Real.exp k)

theorem logHarmonic_eq (k : ℝ) : logHarmonic k = k / Real.exp k := by
  rw [logHarmonic, harmonicCoord, Real.log_exp]

theorem logHarmonic_deriv (k : ℝ) :
    deriv logHarmonic k = (1 - k) / Real.exp k := by
  rw [show logHarmonic = _ from funext logHarmonic_eq,
    ((hasDerivAt_id' k).fun_div (Real.hasDerivAt_exp k) (Real.exp_pos k).ne').deriv]
  have := Real.exp_pos k
  field_simp

theorem continuous_logHarmonic : Continuous logHarmonic := by
  rw [show logHarmonic = _ from funext logHarmonic_eq]
  exact continuous_id.div Real.continuous_exp fun k => (Real.exp_pos k).ne'

theorem logHarmonic_mono : StrictMonoOn logHarmonic (Iic 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) continuous_logHarmonic.continuousOn
  rw [interior_Iic]
  intro k hk
  rw [logHarmonic_deriv]
  exact div_pos (sub_pos.mpr hk) (Real.exp_pos _)

theorem logHarmonic_anti : StrictAntiOn logHarmonic (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) continuous_logHarmonic.continuousOn
  rw [interior_Ici]
  intro k hk
  rw [logHarmonic_deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hk) (Real.exp_pos _)

theorem scale_pow_eq_iff {p : ℝ} (hp : 0 < p) (k : ℝ) :
    Real.exp k ^ p = p ^ Real.exp k ↔ logHarmonic k = logHarmonic (Real.log p) := by
  rw [← Real.exp_mul, Real.rpow_def_of_pos hp, Real.exp_eq_exp, logHarmonic_eq,
    logHarmonic_eq, Real.exp_log hp, div_eq_div_iff (Real.exp_pos k).ne' hp.ne']

/-- 任意の p > e に対し、対角解 log p 以外の解は (0,1) にただ一つ。 -/
theorem scale_pow_two_roots {p : ℝ} (hp : Real.exp 1 < p) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∀ k : ℝ,
      Real.exp k ^ p = p ^ Real.exp k ↔ k = a ∨ k = Real.log p := by
  have hp' := (Real.exp_pos 1).trans hp
  have hl : 1 < Real.log p := (Real.lt_log_iff_exp_lt hp').mpr hp
  have h₀ : logHarmonic 0 < logHarmonic (Real.log p) := by
    rw [logHarmonic_eq, zero_div, logHarmonic_eq]
    exact div_pos (by linarith) (Real.exp_pos _)
  have h₁ := logHarmonic_anti (self_mem_Ici) (mem_Ici.mpr hl.le) hl
  obtain ⟨a, ha, he⟩ := intermediate_value_Ioo zero_le_one
    continuous_logHarmonic.continuousOn (show logHarmonic (Real.log p) ∈ Ioo _ _ from ⟨h₀, h₁⟩)
  refine ⟨a, ha, fun k => ?_⟩
  rw [scale_pow_eq_iff hp']
  constructor
  · intro h
    rcases le_total k 1 with hk | hk
    · exact Or.inl (logHarmonic_mono.injOn hk ha.2.le (h.trans he.symm))
    · exact Or.inr (logHarmonic_anti.injOn hk hl.le h)
  · rintro (rfl | rfl)
    · exact he
    · rfl

theorem e_pow_gt_of_lt {p : ℝ} (hp : Real.exp 1 < p) :
    p ^ Real.exp 1 < Real.exp 1 ^ p := by
  have hp' := (Real.exp_pos 1).trans hp
  have hl := (Real.lt_log_iff_exp_lt hp').mpr hp
  have h := logHarmonic_anti self_mem_Ici (mem_Ici.mpr hl.le) hl
  rwa [logHarmonic_eq, logHarmonic_eq, Real.exp_log hp',
    div_lt_div_iff₀ hp' (Real.exp_pos _), ← Real.exp_lt_exp,
    Real.exp_mul, Real.exp_mul, Real.exp_log hp'] at h

theorem e_pow_pi_gt_pi_pow_e : intrinsicPi ^ intrinsicE < intrinsicE ^ intrinsicPi := by
  rw [intrinsicE_eq_exp_one]
  apply e_pow_gt_of_lt
  rw [← intrinsicE_eq_exp_one, intrinsicPi_eq_real_pi]
  exact intrinsicE_bounds.2.trans Real.pi_gt_three

open Filter
open scoped Topology

theorem gapQ_increment {x : ℝ} (hx : x ≠ 0) (u : ℝ) (hu : x + u ≠ 0) :
    gapQ x (x + u) = u * Real.log x - x * Real.log (1 + u / x) := by
  rw [show 1 + u / x = (x + u) / x by field_simp, Real.log_div hu hx]
  unfold gapQ gapU gapV
  ring

/-- 一次項を除いた交換差の二次係数。x = e では一次項そのものが消える。 -/
theorem tendsto_gapQ_quadratic {x : ℝ} (hx : 0 < x) :
    Tendsto (fun u => (gapQ x (x + u) - u * (Real.log x - 1)) / u ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / (2 * x))) := by
  have hpos : ∀ᶠ u in 𝓝[≠] (0 : ℝ), 0 < x + u :=
    (continuousAt_const.add continuousAt_id).continuousWithinAt.eventually
      (lt_mem_nhds (by simpa using hx : 0 < x + (0 : ℝ)))
  have hd (u : ℝ) (hu : 0 < x + u) :
      HasDerivAt (fun v => gapQ x (x + v) - v * (Real.log x - 1)) (u / (x + u)) u := by
    have h := (hasDerivAt_id' u).const_add x
    have h' := ((h.mul_const (Real.log x)).sub ((h.log hu.ne').const_mul x)).sub
      ((hasDerivAt_id' u).mul_const (Real.log x - 1))
    simp only [Pi.sub_def, one_mul, gapQ, gapU, gapV] at h' ⊢
    convert h' using 1
    field_simp
    ring
  have hne : ∀ᶠ u in 𝓝[≠] (0 : ℝ), u ≠ 0 := self_mem_nhdsWithin
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun u => u / (x + u)) (g' := fun u => 2 * u)
    (hpos.mono hd) (Eventually.of_forall fun u => ?_)
    (hne.mono fun _ hu => mul_ne_zero two_ne_zero hu) ?_ ?_ ?_
  · simpa using hasDerivAt_pow 2 u
  · simpa [gapQ, gapU, gapV] using
      (hd 0 (by simpa using hx)).continuousAt.continuousWithinAt
        (s := {0}ᶜ) |>.tendsto
  · simpa using ((show Continuous (fun u : ℝ => u ^ 2) by fun_prop).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  · have hc : ContinuousAt (fun u : ℝ => 1 / (2 * (x + u))) 0 := by
      have : 2 * (x + 0) ≠ 0 := by positivity
      fun_prop
    have ht := hc.continuousWithinAt (s := {0}ᶜ) |>.tendsto
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [hne, hpos] with u hu hu'
    field_simp

theorem tendsto_e_gapQ_quadratic :
    Tendsto (fun u => gapQ intrinsicE (intrinsicE + u) / u ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / (2 * intrinsicE))) := by
  rw [intrinsicE_eq_exp_one]
  simpa using tendsto_gapQ_quadratic (Real.exp_pos 1)

end DkMath.Schanuel
