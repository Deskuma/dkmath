/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.RH.EulerDeterminant

#print "file: DkMath.RH.LeibnizBoundary"

/-! # β(1) と有理数体でのゼータ関数

条件収束点では有限和に対する交代級数の誤差を右極限へ移す。
有理数体では整数環の同型から各絶対ノルムのイデアルが一意と分かる。 -/

open Finset Filter Topology
noncomputable section
namespace DkMath.RH.EulerZeta

theorem chi4_ne_one : chi4 ≠ 1 := by
  intro h
  have he := chi4_odd 1
  rw [h, MulChar.one_apply (by decide)] at he
  norm_num at he

private def weight (x : ℝ) (k : ℕ) := ((2*k+1 : ℝ)^x)⁻¹

private theorem beta_error {x : ℝ} (hx : 1 < x) (n : ℕ) :
    ‖DirichletCharacter.LFunction chi4 x -
      ((∑ k ∈ range n, (-1 : ℝ)^k * weight x k : ℝ) : ℂ)‖ ≤ weight x n := by
  have hp : 0 < x := by linarith
  have ha : Antitone (weight x) := by
    intro i j hij
    unfold weight
    gcongr
  have hs : Summable (weight x) := by
    have hi : Function.Injective (fun k : ℕ => 2*k+1) := by
      intro i j h; dsimp at h; omega
    simpa [Function.comp_def, weight] using!
      (Real.summable_nat_rpow_inv.mpr hx).comp_injective hi
  have he : DirichletCharacter.LFunction chi4 x =
      ((∑' k, (-1 : ℝ)^k * weight x k : ℝ) : ℂ) := by
    rw [chi4.LFunction_eq_LSeries (by simpa), beta_series, Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [weight, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_cpow (by positivity)]
    push_cast
    rw [div_eq_mul_inv]
  rw [he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact alternating_series_error_bound _ ha hs n

/-- 解析接続された指標 L 関数の値と、自然順の Leibniz 極限を同定する。 -/
theorem LFunction_chi4_one : DirichletCharacter.LFunction chi4 1 = Real.pi / 4 := by
  have hw (k : ℕ) : Continuous (fun x : ℝ => weight x k) := by
    unfold weight
    exact (Real.continuous_const_rpow (by positivity)).inv₀ (fun x => by positivity)
  have hl : ContinuousAt (fun x : ℝ => DirichletCharacter.LFunction chi4 x) 1 := by
    exact (chi4.differentiable_LFunction chi4_ne_one).continuous.continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  have h (n : ℕ) : ‖DirichletCharacter.LFunction chi4 1 -
      ((∑ k ∈ range n, (-1 : ℝ)^k / (2*k+1) : ℝ) : ℂ)‖ ≤ (2*n+1 : ℝ)⁻¹ := by
    have hc : Continuous (fun x => ∑ k ∈ range n, (-1 : ℝ)^k * weight x k) :=
      continuous_finsetSum _ fun k _ => continuous_const.mul (hw k)
    have ht := (hl.sub (Complex.continuous_ofReal.comp hc).continuousAt).norm
    have hb := le_of_tendsto_of_tendsto (ht.continuousWithinAt (s := Set.Ioi 1))
      (hw n).continuousAt.continuousWithinAt
      (eventually_mem_nhdsWithin.mono (fun x hx => beta_error (show 1 < x from hx) n))
    simpa [weight, div_eq_mul_inv] using hb
  have hv : Tendsto (fun n : ℕ => (2*n+1 : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))).inv_tendsto_atTop
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_sum_pi_div_four
  have hb := le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub ht).norm hv h
  simpa [sub_eq_zero] using hb

open NumberField

theorem rat_ideal_norm_unique (n : ℕ) :
    Nat.card {I : Ideal (𝓞 ℚ) // I.absNorm = n} = 1 := by
  let e := Rat.ringOfIntegersEquiv
  have h (I : Ideal (𝓞 ℚ)) : I.absNorm = (I.map e).absNorm :=
    by
      rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
      exact Nat.card_congr (Ideal.quotientEquiv I _ e rfl).toEquiv
  let J : Ideal (𝓞 ℚ) := Ideal.span {(n : 𝓞 ℚ)}
  have hj : J.absNorm = n := by
    rw [h, show J = Ideal.span {(n : 𝓞 ℚ)} from rfl, Ideal.map_span, Set.image_singleton,
      map_natCast, Ideal.absNorm_span_natCast]
    simp
  let : Unique {I : Ideal (𝓞 ℚ) // I.absNorm = n} := {
    default := ⟨J,hj⟩
    uniq := fun I => by
      apply Subtype.ext
      change I.val = J
      have he : (I.val.map e).absNorm = (J.map e).absNorm := by
        rw [← h, ← h, hj, I.property]
      have hm : I.val.map e = J.map e := by
        simpa only [Int.ideal_span_absNorm_eq_self] using
          congrArg (fun m : ℕ => Ideal.span {(m : ℤ)}) he
      simpa only [Ideal.comap_map_of_bijective _ e.bijective] using congrArg (Ideal.comap e) hm }
  exact Nat.card_unique

theorem dedekindZeta_rat {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta ℚ s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs, NumberField.dedekindZeta]
  congr 1
  funext n
  simp [rat_ideal_norm_unique]

/-- 0 と 1 でも定義される対称な ξ。 -/
def xi (s : ℂ) := (1 + s*(s-1)*completedRiemannZeta₀ s)/2

theorem xi_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s*(s-1)*completedRiemannZeta s/2 := by
  rw [xi, completedRiemannZeta_eq]
  have hn := sub_ne_zero.mpr h1.symm
  field_simp
  ring

theorem xi_reflection (s : ℂ) : xi (1-s) = xi s := by
  rw [xi, xi, completedRiemannZeta₀_one_sub]
  ring

theorem mirror_fixed_real (s : ℂ) : (1-s).re = s.re ↔ s.re = 1/2 := by
  rw [Complex.sub_re, Complex.one_re]
  constructor <;> intro h <;> linarith

end DkMath.RH.EulerZeta
