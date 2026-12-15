/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Defs
import DkMath.Lib.Cosmic.IntrinsicEBridge
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPiBridge
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

#print "file: DkMath.Schanuel.ComplexGN"

/-!
# 動く複素尺度での GN の極限
-/

noncomputable section
namespace DkMath.Schanuel
open CosmicFormula CosmicFormula.Rotation.CF2D Filter
open scoped Topology

/-- 背景単位 u と増分 z を独立に変えられる複素 GN 近似。 -/
def complexGN (m : ℕ) (u z : ℂ) : ℂ :=
  GN m (m * u) (z * u) / (m * u) ^ (m - 1)

theorem complexGN_eq {m : ℕ} (hm : 0 < m) {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    complexGN m u z = (1 + z / m) ^ m - (z / m) ^ m := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h := relative_power_eq_gap_add_GN hm (mul_ne_zero hm' hu) (z * u)
  rw [← div_pow, add_div, div_self (mul_ne_zero hm' hu), mul_div_mul_right _ _ hu] at h
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h.symm)

theorem complexGN_unit_invariant {m : ℕ} (hm : 0 < m) {u v : ℂ} (hu : u ≠ 0)
    (hv : v ≠ 0) (z : ℂ) : complexGN m u z = complexGN m v z := by
  rw [complexGN_eq hm hu, complexGN_eq hm hv]

/-- 指数方向が収束すれば、除いた最終項も 0 に収束する。 -/
theorem tendsto_complexGap_zero {z : ℕ → ℂ} {w : ℂ} (hz : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun m : ℕ => (z m / m) ^ m) atTop (𝓝 0) := by
  have hi : Tendsto (fun m : ℕ => (m : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h : Tendsto (fun m : ℕ => ‖z m / m‖) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (hz.mul hi).norm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hm) _

/-- 単位は最終的に非零であればよく、大きさにも収束にも条件を課さない。 -/
theorem tendsto_complexGN {u z : ℕ → ℂ} {w : ℂ}
    (hu : ∀ᶠ m in atTop, u m ≠ 0) (hz : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun m => complexGN m (u m) (z m)) atTop (𝓝 (Complex.exp w)) := by
  have h : Tendsto (fun m : ℕ => (m : ℂ) * (z m / m)) atTop (𝓝 w) := by
    apply hz.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact (mul_div_cancel₀ _ (by exact_mod_cast hm.ne' : (m : ℂ) ≠ 0)).symm
  have ht := (Complex.tendsto_one_add_pow_exp_of_tendsto (g := fun m => z m / m) h).sub
    (tendsto_complexGap_zero hz)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0, hu] with m hm hum
  exact (complexGN_eq hm hum _).symm

theorem tendsto_GN_exp (z : ℂ) :
    Tendsto (fun m : ℕ => GN m (m : ℂ) z / (m : ℂ) ^ (m - 1)) atTop (𝓝 (Complex.exp z)) := by
  simpa only [complexGN, mul_one] using tendsto_complexGN
    (u := fun _ => 1) (Eventually.of_forall fun _ => one_ne_zero) (tendsto_const_nhds (x := z))

/-- 内接面積列を直接 GN に入力して半周点を得る。 -/
theorem tendsto_complexGN_area_halfTurn :
    Tendsto (fun m => complexGN m 1 (areaApprox m * Complex.I)) atTop (𝓝 (-1)) := by
  have h := tendsto_complexGN (u := fun _ => 1) (Eventually.of_forall fun _ => one_ne_zero)
    (((Complex.continuous_ofReal.tendsto _).comp tendsto_areaApprox_intrinsicPi).mul_const Complex.I)
  rw [intrinsicPi_eq_real_pi, Complex.exp_pi_mul_I] at h
  exact h

/-- 指数を取った後でも入力の尺度変更が定義できるのは、整数倍に限る。 -/
theorem exp_scale_descends_iff (a : ℂ) :
    (∃ f : ℂ → ℂ, ∀ z, f (Complex.exp z) = Complex.exp (a * z)) ↔
      ∃ n : ℤ, a = n := by
  constructor
  · rintro ⟨f, hf⟩
    have h := hf (2 * Real.pi * Complex.I)
    have h₀ := hf 0
    rw [mul_zero, Complex.exp_zero] at h₀
    rw [Complex.exp_two_pi_mul_I, h₀] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h.symm
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    exact ⟨n, mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero) hn⟩
  · rintro ⟨n, rfl⟩
    exact ⟨fun z => z ^ n, fun z => (Complex.exp_int_mul z n).symm⟩

theorem quarterTurn_not_descends :
    ¬ ∃ f : ℂ → ℂ, ∀ z, f (Complex.exp z) = Complex.exp (Complex.I * z) := by
  rw [exp_scale_descends_iff]
  rintro ⟨n, hn⟩
  simpa using congrArg Complex.im hn

/-- 半周点に達する最小の正の入力は内在的 π。 -/
theorem intrinsicPi_isLeast_halfTurn :
    IsLeast {t : ℝ | 0 < t ∧ Complex.exp (t * Complex.I) = -1} intrinsicPi := by
  rw [intrinsicPi_eq_real_pi]
  refine ⟨⟨Real.pi_pos, Complex.exp_pi_mul_I⟩, ?_⟩
  rintro t ⟨ht, he⟩
  rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at he
  obtain ⟨n, hn⟩ := he
  have h := congrArg Complex.im hn
  simp at h
  by_cases h₀ : 0 ≤ n
  · have hn' : (0 : ℝ) ≤ n := by exact_mod_cast h₀
    nlinarith [Real.pi_pos]
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [Real.pi_pos]

/-- 背景単位を保持した指数。 -/
def scaledExp (d : ℕ) (u z : ℂ) : ℂ := u ^ d * Complex.exp z

theorem scaledExp_add (d : ℕ) {u : ℂ} (hu : u ≠ 0) (x y : ℂ) :
    scaledExp d u (x + y) = scaledExp d u x * scaledExp d u y / u ^ d := by
  simp only [scaledExp, Complex.exp_add]
  field_simp

theorem scaledExp_turns (d : ℕ) (u : ℂ) :
    scaledExp d u 0 = u ^ d ∧ scaledExp d u (intrinsicPi * Complex.I) = -(u ^ d) ∧
      scaledExp d u (2 * intrinsicPi * Complex.I) = u ^ d := by
  simp only [scaledExp, intrinsicPi_eq_real_pi, Complex.exp_zero, Complex.exp_pi_mul_I,
    Complex.exp_two_pi_mul_I, mul_one, mul_neg, and_self]

end DkMath.Schanuel
