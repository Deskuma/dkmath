/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Defs
import DkMath.Lib.Cosmic.ExpAccumulation
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelFamily
import Mathlib.Analysis.SpecificLimits.Normed

#print "file: DkMath.Schanuel.DirectGN"

/-!
# 複素 GN から二分位相を直接回収する

単位核を一度だけ一次近似した誤差は弦長の二乗で抑えられる。
この評価を整数冪、実位相の順に延長する。
-/
noncomputable section
namespace DkMath.Schanuel
open CosmicFormula CosmicFormula.Rotation.CF2D QuadrantUnitKernel SignedDyadic Filter
open scoped Topology ComplexConjugate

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

def kernelComplex : UnitKernel ℝ →* ℂ where
  toFun k := ⟨k.val.core, k.val.beam⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem kernelComplex_zpow (k : UnitKernel ℝ) (j : ℤ) :
    kernelComplex (k ^ j) = kernelComplex k ^ j :=
  (congrArg Units.val (map_zpow kernelComplex.toHomUnits k j)).trans
    (Units.val_zpow_eq_zpow_val _ _)

theorem norm_kernelComplex (k : UnitKernel ℝ) : ‖kernelComplex k‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]
  exact (congrArg Real.sqrt k.q2_eq_one).trans Real.sqrt_one

private theorem unit_linear_bound {a : ℂ} (ha : ‖a‖ = 1) (n : ℕ) :
    ‖a ^ n - (1 + n * (a.im * Complex.I))‖ ≤ ((n : ℝ) * ‖a - 1‖) ^ 2 := by
  let v : ℂ := a.im * Complex.I
  have hv : ‖v‖ ≤ ‖a - 1‖ := by
    simpa [v, norm_mul] using Complex.abs_im_le_norm (a - 1)
  have hr : ‖a - 1 - v‖ ≤ ‖a - 1‖ ^ 2 := by
    have he : a - 1 - v = ((a.re - 1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [v]
    have hs := Complex.sq_norm a
    rw [ha, Complex.normSq_apply] at hs
    rw [he, Complex.norm_real, Real.norm_eq_abs, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    rw [abs_of_nonpos (sub_nonpos.mpr ((Complex.re_le_norm a).trans ha.le))]
    nlinarith [Complex.re_le_norm a]
  change ‖a ^ n - (1 + n * v)‖ ≤ _
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ‖(n : ℂ) * v * (a - 1)‖ ≤ n * ‖a - 1‖ * ‖a - 1‖ := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      gcongr
    rw [show a ^ (n + 1) - (1 + ((n + 1 : ℕ) : ℂ) * v) =
      (a ^ n - (1 + n * v)) * a + (a - 1 - v) + n * v * (a - 1) by
        push_cast; ring]
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) h |>.trans ?_)
    rw [norm_mul, ha, mul_one, Nat.cast_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖a - 1‖)]

private theorem unit_zpow_bound {a : ℂ} (ha : ‖a‖ = 1) (j : ℤ) :
    ‖a ^ j - (1 + j * (a.im * Complex.I))‖ ≤ ((j : ℝ) * ‖a - 1‖) ^ 2 := by
  induction j using Int.negInduction with
  | nat n => simpa using unit_linear_bound ha n
  | neg _ n =>
    have hi : a⁻¹ = conj a := by
      rw [Complex.inv_def, ← Complex.sq_norm, ha]
      simp
    have h := unit_linear_bound (a := conj a) (by rw [Complex.norm_conj, ha]) n
    rw [show conj a - 1 = conj (a - 1) by simp, Complex.norm_conj] at h
    simpa [zpow_neg, ← inv_pow, hi, neg_mul] using h

private theorem dyadic_linear_bound (n : ℕ) (j : ℤ) :
    ‖kernelComplex (dyadicKernel (sample n j)) -
      (1 + ((2 * areaApprox n * phaseAt n j : ℝ) : ℂ) * Complex.I)‖ ≤
        (8 * phaseAt n j) ^ 2 := by
  let a := kernelComplex (QuadrantUnitKernel.sequence n).kernel
  have hc : ‖a - 1‖ = stepChord n := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]
    rfl
  have hb : 2 * areaApprox n * phaseAt n j = j * a.im := by
    change 2 * areaApprox n * phaseAt n j = j * (QuadrantUnitKernel.sequence n).beam
    unfold areaApprox phaseAt phaseCount
    rw [pow_succ]
    field_simp
    ring
  rw [dyadicKernel_sample, kernelComplex_zpow, hb, Complex.ofReal_mul, Complex.ofReal_intCast,
    mul_assoc]
  refine (unit_zpow_bound (a := a) (norm_kernelComplex _) j).trans ?_
  rw [hc, show (j : ℝ) = phaseAt n j * phaseCount n from
    (div_mul_cancel₀ _ (phaseCount_pos n).ne').symm, mul_assoc, mul_pow, mul_comm 8, mul_pow (phaseAt n j) 8]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (phaseCount_pos _).le (Real.sqrt_nonneg _))
      (phaseCount_mul_stepChord_le n) _) (sq_nonneg _)

theorem continuous_kernelComplex_intrinsic :
    Continuous (fun t => kernelComplex (intrinsicKernel t)) := by
  obtain ⟨hc, hb⟩ := continuous_vec_iff.mp continuous_intrinsicPoint
  have h := (Complex.continuous_ofReal.comp hc).add ((Complex.continuous_ofReal.comp hb).mul (continuous_const (y := Complex.I)))
  convert h using 1
  funext t
  exact (Complex.re_add_im (kernelComplex (intrinsicKernel t))).symm

/-- 内在核の一次近似。角度の微分公式を使わず二分多角形の面積と弦長から得る。 -/
theorem intrinsic_linear_bound (t : ℝ) :
    ‖kernelComplex (intrinsicKernel t) -
      (1 + ((2 * intrinsicPi * t : ℝ) : ℂ) * Complex.I)‖ ≤ (8 * t) ^ 2 := by
  have ht := tendsto_floorPhase t
  have hk := (continuous_kernelComplex_intrinsic.tendsto t).comp ht
  have ha := (Complex.continuous_ofReal.tendsto _).comp
    ((tendsto_areaApprox_intrinsicPi.const_mul 2).mul ht)
  refine le_of_tendsto_of_tendsto
    (hk.sub (tendsto_const_nhds.add (ha.mul_const Complex.I))).norm
    ((ht.const_mul 8).pow 2) (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, intrinsicKernel_dyadic]
  exact dyadic_linear_bound n ⌊t * phaseCount n⌋

private theorem near_unit_pow_bound {a b : ℂ} (hb : ‖b‖ = 1) (m : ℕ)
    (h : 2 * m * ‖a - b‖ ≤ 1) : ‖a ^ m - b ^ m‖ ≤ 2 * m * ‖a - b‖ := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at h ⊢
    have h₀ : 2 * n * ‖a - b‖ ≤ 1 := by linarith [norm_nonneg (a - b)]
    have ha : ‖a ^ n‖ ≤ 2 := by
      have ht := norm_add_le (a ^ n - b ^ n) (b ^ n)
      rw [sub_add_cancel, norm_pow b, hb, one_pow] at ht
      linarith [ih h₀]
    rw [show a ^ (n + 1) - b ^ (n + 1) =
      (a ^ n - b ^ n) * b + a ^ n * (a - b) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hb, mul_one, norm_mul]
    linarith [ih h₀, mul_le_mul_of_nonneg_right ha (norm_nonneg (a - b))]

private theorem kernel_pow (m : ℕ) (t : ℝ) :
    kernelComplex (intrinsicKernel t) ^ m = kernelComplex (intrinsicKernel (m * t)) := by
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, intrinsicKernel_zero, map_one]
  | succ m ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, intrinsicKernel_add, map_mul]

/-- 位相も動かせる直線近似の反復。 -/
theorem tendsto_linear_pow_intrinsicKernel {u : ℕ → ℝ} {t : ℝ} (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun m : ℕ => (1 + ((2 * intrinsicPi * u m : ℝ) * Complex.I) / m) ^ m)
      atTop (𝓝 (kernelComplex (intrinsicKernel t))) := by
  let a (m : ℕ) : ℂ := 1 + ((2 * intrinsicPi * u m : ℝ) * Complex.I) / m
  let b (m : ℕ) := kernelComplex (intrinsicKernel (u m / m))
  have hsmall : Tendsto (fun m : ℕ => 2 * (m : ℝ) * ‖a m - b m‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_
      ((((hu.const_mul 8).pow 2).const_mul 2).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := by positivity
    have h := intrinsic_linear_bound (u m / m)
    rw [show 1 + ((2 * intrinsicPi * (u m / m) : ℝ) : ℂ) * Complex.I = a m by
      unfold a; push_cast; ring] at h
    rw [norm_sub_rev]
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * (m : ℝ))).trans ?_
    exact le_of_eq (by field_simp)
  have he : Tendsto (fun m => a m ^ m - kernelComplex (intrinsicKernel (u m))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsmall
    filter_upwards [eventually_gt_atTop 0, hsmall.eventually (gt_mem_nhds zero_lt_one)] with m hm h
    have hb : b m ^ m = kernelComplex (intrinsicKernel (u m)) := by
      unfold b
      rw [kernel_pow, mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)]
    rw [← hb]
    exact near_unit_pow_bound (a := a m) (b := b m) (norm_kernelComplex _) m (le_of_lt h)
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using
    he.add ((continuous_kernelComplex_intrinsic.tendsto t).comp hu)

/-- 面積近似から GN を経て内在位相を回収する。 -/
theorem tendsto_complexGN_intrinsicKernel (t : ℝ) :
    Tendsto (fun m => complexGN m 1 ((2 * areaApprox m * t : ℝ) * Complex.I))
      atTop (𝓝 (kernelComplex (intrinsicKernel t))) := by
  have hp := intrinsicPi_pos.ne'
  have hu := (tendsto_areaApprox_intrinsicPi.div_const intrinsicPi).mul_const t
  rw [div_self hp, one_mul] at hu
  have h := tendsto_linear_pow_intrinsicKernel hu
  have hz := ((Complex.continuous_ofReal.tendsto _).comp
    ((tendsto_areaApprox_intrinsicPi.const_mul 2).mul_const t)).mul_const Complex.I
  have hr := h.sub (tendsto_complexGap_zero hz)
  rw [sub_zero] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [complexGN_eq hm one_ne_zero]
  dsimp only [Function.comp_apply]
  rw [show 2 * intrinsicPi * (areaApprox m / intrinsicPi * t) = 2 * areaApprox m * t by field_simp]

end DkMath.Schanuel
