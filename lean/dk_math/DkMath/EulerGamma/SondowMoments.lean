/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.EulerGamma.Sondow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

#print "file: DkMath.EulerGamma.SondowMoments"

/-! # Sondow 積分評価式への解析的な接続

幾何展開に現れる単項式を積分し、対角成分と非対角成分の値を得る。
-/
noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology Set MeasureTheory intervalIntegral

def rationalKernel (a b t : ℝ) := 1 / ((t + a) * (t + b))

def rationalIntegralValue (a b : ℝ) : ℝ :=
  if a = b then 1 / a else log (b / a) / (b - a)

theorem rationalKernel_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (rationalKernel a b) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), rationalKernel a b t) = rationalIntegralValue a b := by
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ rationalKernel a b t := by
    intro t ht
    have := mem_Ioi.mp ht
    unfold rationalKernel
    positivity
  by_cases h : a = b
  · subst b
    let F (t : ℝ) := -(t + a)⁻¹
    have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (rationalKernel a a t) t := by
      intro t ht
      have hn : t + a ≠ 0 := (add_pos_of_nonneg_of_pos ht ha).ne'
      have hh := (((hasDerivAt_id' t).add_const a).inv hn).neg
      convert hh using 1
      change 1 / ((t + a) * (t + a)) = -(-1 / (t + a)^2)
      rw [pow_two]
      ring
    have ht : Tendsto F atTop (𝓝 0) := by
      simpa only [F, neg_zero, Function.comp_def, id_eq] using
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ a tendsto_id)).neg
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos ht, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos ht, rationalIntegralValue]
    simp [F, one_div]
  · let F (t : ℝ) := log ((t + a) / (t + b)) / (b - a)
    have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (rationalKernel a b t) t := by
      intro t ht
      have hta := add_pos_of_nonneg_of_pos ht ha
      have htb := add_pos_of_nonneg_of_pos ht hb
      have hh := ((((hasDerivAt_id' t).add_const a).div
        ((hasDerivAt_id' t).add_const b) htb.ne').log
          (div_ne_zero hta.ne' htb.ne')).div_const (b - a)
      change HasDerivAt (fun t => log ((t + a) / (t + b)) / (b - a)) _ t at hh
      have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      convert hh using 1
      change 1 / ((t + a) * (t + b)) =
        ((1 * (t + b) - (t + a) * 1) / (t + b)^2 / ((t + a) / (t + b))) / (b - a)
      field_simp
      ring
    have hr : Tendsto (fun t : ℝ => (t + a) / (t + b)) atTop (𝓝 1) := by
      have hl := tendsto_const_nhds (x := a - b) |>.div_atTop
        (tendsto_atTop_add_const_right _ b tendsto_id)
      have ht := tendsto_const_nhds (x := (1 : ℝ)) |>.add hl
      rw [add_zero] at ht
      apply ht.congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have htb := (add_pos_of_nonneg_of_pos ht hb).ne'
      dsimp
      field_simp
      ring
    have ht : Tendsto F atTop (𝓝 0) := by
      simpa only [F, log_one, zero_div] using (hr.log (by norm_num)).div_const (b - a)
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos ht, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos ht, rationalIntegralValue]
    simp only [h, ite_false]
    simp only [F, zero_add, zero_sub, ← log_inv, ← neg_div]
    rw [inv_div]

/-- Sondow の式 (10) の基礎となる負対数の逆数。 -/
theorem inv_neg_log_integral {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Ioi (0 : ℝ), w ^ t) = 1 / (-log w) := by
  have hlog := log_neg hw.1 hw.2
  calc
    _ = ∫ t in Ioi (0 : ℝ), exp (log w * t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      rw [rpow_def_of_pos hw.1]
    _ = _ := by rw [integral_exp_mul_Ioi hlog]; simp [div_neg, one_div, neg_div]

theorem integral_rpow_unit {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in Ioo (0 : ℝ) 1, x ^ r) = 1 / (r + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith))]
  rw [one_rpow, zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]

/-- 単項式の負対数核。x,y>0 の開正方形で積分する。 -/
def monomialKernel (a b : ℕ) (z : ℝ × ℝ) :=
  z.1 ^ a * z.2 ^ b / (-log (z.1 * z.2))

private def powerKernel (a b : ℕ) (q : (ℝ × ℝ) × ℝ) :=
  q.1.1 ^ ((a : ℝ) + q.2) * q.1.2 ^ ((b : ℝ) + q.2)

private theorem powerKernel_integ_slice (a b : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun z : ℝ × ℝ => powerKernel a b (z, t)) square := by
  have h₁ : IntegrableOn (fun x : ℝ => x ^ ((a : ℝ) + t)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b])
  have h₂ : IntegrableOn (fun y : ℝ => y ^ ((b : ℝ) + t)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b])
  rw [square, Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict]
  exact h₁.mul_prod h₂

private theorem powerKernel_slice (a b : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ z in square, powerKernel a b (z, t)) = rationalKernel (a + 1) (b + 1) t := by
  rw [square, Measure.volume_eq_prod]
  change (∫ z in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, z.1 ^ ((a : ℝ) + t) * z.2 ^ ((b : ℝ) + t) ∂volume.prod volume) = _
  rw [setIntegral_prod_mul (fun x : ℝ => x ^ ((a : ℝ) + t)) (fun x : ℝ => x ^ ((b : ℝ) + t)), integral_rpow_unit (by positivity), integral_rpow_unit (by positivity)]
  unfold rationalKernel
  rw [one_div_mul_one_div]
  congr 1
  ring

private theorem powerKernel_otherSlice (a b : ℕ) {z : ℝ × ℝ} (hz : z ∈ square) :
    (∫ t in Ioi (0 : ℝ), powerKernel a b (z, t)) = monomialKernel a b z := by
  have h₁ := hz.1.1
  have h₂ := hz.2.1
  have hp : z.1 * z.2 ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨mul_pos h₁ h₂, ?_⟩
    exact (mul_lt_of_lt_one_right h₁ hz.2.2).trans hz.1.2
  calc
    _ = ∫ t in Ioi (0 : ℝ), z.1 ^ a * z.2 ^ b * (z.1 * z.2) ^ t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp [powerKernel]
      rw [rpow_add h₁, rpow_add h₂, rpow_natCast, rpow_natCast, mul_rpow h₁.le h₂.le]
      ring
    _ = _ := by rw [MeasureTheory.integral_const_mul, inv_neg_log_integral hp, monomialKernel]; ring

/-- 単項式の二重積分の評価。対角なら逆数、非対角なら対数差になる。 -/
theorem monomialKernel_integral (a b : ℕ) :
    IntegrableOn (monomialKernel a b) square ∧
      (∫ z in square, monomialKernel a b z) = rationalIntegralValue (a + 1) (b + 1) := by
  let μ : Measure (ℝ × ℝ) := volume.restrict square
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hf : Measurable (powerKernel a b) := by unfold powerKernel; fun_prop
  have hInt : Integrable (powerKernel a b) (μ.prod ν) := by
    apply (integrable_prod_iff' hf.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact powerKernel_integ_slice a b ht
    · have hi := (rationalKernel_integral (a := (a : ℝ) + 1) (b := (b : ℝ) + 1)
        (by positivity) (by positivity)).1
      apply hi.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      symm
      change (∫ z in square, ‖powerKernel a b (z, t)‖) = _
      rw [← powerKernel_slice a b ht]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [ae_restrict_mem measurable_square] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg]
      dsimp [powerKernel]
      have := hz.1.1
      have := hz.2.1
      positivity
  have hmono : Integrable (monomialKernel a b) μ := by
    apply hInt.integral_prod_left.congr
    filter_upwards [ae_restrict_mem measurable_square] with z hz
    exact powerKernel_otherSlice a b hz
  refine ⟨hmono, ?_⟩
  calc
    _ = ∫ z, ∫ t, powerKernel a b (z, t) ∂ν ∂μ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [ae_restrict_mem measurable_square] with z hz
      exact (powerKernel_otherSlice a b hz).symm
    _ = ∫ q, powerKernel a b q ∂μ.prod ν := (integral_prod _ hInt).symm
    _ = ∫ t, ∫ z, powerKernel a b (z, t) ∂μ ∂ν := integral_prod_symm _ hInt
    _ = ∫ t in Ioi (0 : ℝ), rationalKernel (a + 1) (b + 1) t := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact powerKernel_slice a b ht
    _ = _ := (rationalKernel_integral (by positivity) (by positivity)).2

/-- 二項展開に現れる符号付き係数。 -/
def signedChoose (n i : ℕ) : ℝ := (-1) ^ i * n.choose i

theorem signed_binomial (n : ℕ) (x : ℝ) :
    (1 - x) ^ n = ∑ i ∈ Finset.range (n + 1), signedChoose n i * x ^ i := by
  rw [show 1 - x = -x + 1 by ring, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [signedChoose, neg_pow, one_pow]
  ring

def sondowTerm (n k : ℕ) (z : ℝ × ℝ) :=
  weight z.1 z.2 ^ n * (z.1 * z.2) ^ k / (-log (z.1 * z.2))

theorem sondowTerm_expand (n k : ℕ) (z : ℝ × ℝ) :
    sondowTerm n k z =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (signedChoose n i * signedChoose n j) * monomialKernel (n + k + i) (n + k + j) z := by
  have h : weight z.1 z.2 ^ n * (z.1 * z.2) ^ k =
      z.1 ^ (n + k) * z.2 ^ (n + k) * ((1 - z.1) ^ n * (1 - z.2) ^ n) := by
    simp only [weight, mul_pow, pow_add]
    ring
  rw [sondowTerm, h, signed_binomial, signed_binomial, Finset.sum_mul_sum,
    Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [monomialKernel, pow_add]
  ring

theorem sondowTerm_integrable (n k : ℕ) : IntegrableOn (sondowTerm n k) square := by
  change IntegrableOn (fun z => sondowTerm n k z) square
  simp_rw [sondowTerm_expand]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact (monomialKernel_integral _ _).1.const_mul _

/-- 一段分の積分を有限個の対数と逆数に還元する。 -/
theorem sondowTerm_integral (n k : ℕ) :
    (∫ z in square, sondowTerm n k z) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (signedChoose n i * signedChoose n j) *
          rationalIntegralValue ((n + k + i : ℕ) + 1) ((n + k + j : ℕ) + 1) := by
  simp_rw [sondowTerm_expand]
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [MeasureTheory.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [MeasureTheory.integral_const_mul, (monomialKernel_integral _ _).2]
    · intro j _
      exact (monomialKernel_integral _ _).1.const_mul _
  · intro i _
    apply integrable_finsetSum
    intro j _
    exact (monomialKernel_integral _ _).1.const_mul _

theorem sondowTerm_sum (n N : ℕ) {z : ℝ × ℝ} (hz : z ∈ square) :
    (∑ k ∈ Finset.range N, sondowTerm n k z) =
      integrand n z * (1 - (z.1 * z.2) ^ N) := by
  have hp : z.1 * z.2 ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨mul_pos hz.1.1 hz.2.1, ?_⟩
    exact (mul_lt_of_lt_one_right hz.1.1 hz.2.2).trans hz.1.2
  have h₁ : 1 - z.1 * z.2 ≠ 0 := (sub_pos.mpr hp.2).ne'
  have h₂ : -log (z.1 * z.2) ≠ 0 := (neg_pos.mpr (log_neg hp.1 hp.2)).ne'
  have he (k : ℕ) : sondowTerm n k z = (weight z.1 z.2 ^ n / (-log (z.1 * z.2))) *
      (z.1 * z.2) ^ k := by unfold sondowTerm; ring
  simp_rw [he, ← Finset.mul_sum]
  rw [← geom_sum_mul_neg (z.1 * z.2) N]
  unfold integrand
  field_simp

/-- 幾何展開の有限和から元の Sondow 積分へ戻る。 -/
theorem sondowTerm_integrals_tendsto (n : ℕ) (hn : 0 < n) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, ∫ z in square, sondowTerm n k z)
      atTop (𝓝 (sondow n)) := by
  have hi : IntegrableOn (integrand n) square := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact integrable_sondow m
  have hmeas (N : ℕ) : AEStronglyMeasurable
      (fun z : ℝ × ℝ => integrand n z * (1 - (z.1 * z.2) ^ N)) (volume.restrict square) :=
    hi.aestronglyMeasurable.mul (by fun_prop)
  have hbound (N : ℕ) : ∀ᵐ z ∂volume.restrict square,
      ‖integrand n z * (1 - (z.1 * z.2) ^ N)‖ ≤ ‖integrand n z‖ := by
    filter_upwards [ae_restrict_mem measurable_square] with z hz
    have hp : z.1 * z.2 ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨mul_pos hz.1.1 hz.2.1, ?_⟩
      exact (mul_lt_of_lt_one_right hz.1.1 hz.2.2).trans hz.1.2
    have he := pow_le_one₀ hp.1.le hp.2.le (n := N)
    rw [norm_mul, Real.norm_eq_abs (1 - (z.1 * z.2) ^ N), abs_of_nonneg (sub_nonneg.mpr he)]
    exact mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ (pow_nonneg hp.1.le _))
  have hlim : ∀ᵐ z ∂volume.restrict square,
      Tendsto (fun N : ℕ => integrand n z * (1 - (z.1 * z.2) ^ N)) atTop (𝓝 (integrand n z)) := by
    filter_upwards [ae_restrict_mem measurable_square] with z hz
    have hp : z.1 * z.2 ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨mul_pos hz.1.1 hz.2.1, ?_⟩
      exact (mul_lt_of_lt_one_right hz.1.1 hz.2.2).trans hz.1.2
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one hp.1.le hp.2)
    simpa only [sub_zero, mul_one] using h.const_mul (integrand n z)
  have ht := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict square) (fun z => ‖integrand n z‖)
    (Eventually.of_forall hmeas) (Eventually.of_forall hbound) hi.norm hlim
  change Tendsto _ atTop (𝓝 (sondow n)) at ht
  apply ht.congr'
  exact Eventually.of_forall fun N => by
    dsimp only
    rw [← MeasureTheory.integral_finsetSum _ (fun k _ => sondowTerm_integrable n k)]
    apply setIntegral_congr_fun measurable_square
    intro z hz
    exact (sondowTerm_sum n N hz).symm

/-- Sondow の式 (10) に続く有限二項和を、積分の極限として確定する。 -/
theorem sondow_finite_log_sum_tendsto (n : ℕ) (hn : 0 < n) :
    Tendsto (fun N => ∑ k ∈ Finset.range N,
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (signedChoose n i * signedChoose n j) *
          rationalIntegralValue ((n + k + i : ℕ) + 1) ((n + k + j : ℕ) + 1))
      atTop (𝓝 (sondow n)) := by
  simpa only [sondowTerm_integral] using sondowTerm_integrals_tendsto n hn

end DkMath.EulerGamma
