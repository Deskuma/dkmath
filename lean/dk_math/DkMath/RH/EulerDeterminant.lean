/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib
import DkMath.RH.EulerZetaLemmas

#print "file: DkMath.RH.EulerDeterminant"

/-! # Leibniz 級数と対角行列式

s = 1 の条件収束は自然順の部分和で表す。絶対収束域の L 級数と
有限素数集合上の行列式の極限は別の定理で扱う。 -/

open Finset Filter Topology Matrix
open scoped LSeries.notation
noncomputable section

namespace DkMath.RH.EulerZeta

def progression (a : ℝ) (n : ℕ) := ∑ k ∈ range n, 1 / (4*k+a)

theorem progression_diverges {a : ℝ} (ha : 0 < a) (hb : a ≤ 4) :
    Tendsto (progression a) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_)
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.atTop_mul_const (by norm_num : (0:ℝ) < 1/4))
  rw [sum_mul, progression]
  refine sum_le_sum fun k _ => ?_
  rw [div_mul_div_comm, one_mul]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem leibniz_split (n : ℕ) :
    (∑ k ∈ range (2*n), (-1 : ℝ)^k / (2*k+1)) = progression 1 n - progression 3 n := by
  unfold progression
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ,
      pow_succ, pow_mul, neg_one_sq, one_pow]
    push_cast
    ring

theorem leibniz_limit :
    Tendsto (fun n => progression 1 n - progression 3 n) atTop (𝓝 (Real.pi/4)) := by
  simp_rw [← leibniz_split]
  exact Real.tendsto_sum_pi_div_four.comp
    (tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id)

def chi4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

theorem chi4_odd (n : ℕ) : chi4 (2*n+1 : ℕ) = (-1 : ℂ)^n := by
  rw [chi4, MulChar.ringHomComp_apply, ZMod.χ₄_eq_neg_one_pow (by omega : (2*n+1)%2 = 1),
    show (2*n+1)/2 = n by omega, map_pow, map_neg, map_one]

theorem chi4_even (n : ℕ) : chi4 (2*n : ℕ) = 0 := by
  rw [chi4, MulChar.ringHomComp_apply, ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left (by omega), map_zero]

/-- 偶数位置は消えるので、L 級数の項を奇数へ制限できる。 -/
theorem beta_series (s : ℂ) :
    LSeries ↗chi4 s = ∑' k : ℕ, (-1 : ℂ)^k / ((2*k+1 : ℕ) : ℂ)^s := by
  rw [LSeries_def₀ (by simpa using chi4_even 0)]
  have hi : Function.Injective (fun k : ℕ => 2*k+1) := by intro i j h; dsimp at h; omega
  rw [← hi.tsum_eq]
  · simp only [chi4_odd]
  intro n hn
  by_cases h : n % 2 = 1
  · exact ⟨n/2,by dsimp; omega⟩
  have he : n = 2*(n/2) := by omega
  apply False.elim
  apply hn
  change chi4 (n : ZMod 4) / (n : ℂ)^s = 0
  rw [he, chi4_even, zero_div]

theorem beta_one :
    Tendsto (fun n => ∑ k ∈ range n, (-1 : ℂ)^k / ((2*k+1 : ℕ) : ℂ)^(1:ℂ))
      atTop (𝓝 ((Real.pi : ℂ)/4)) := by
  simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
    Real.tendsto_sum_pi_div_four

def eulerDet (S : Finset Nat.Primes) (w : Nat.Primes → ℂ) :=
  (1 - diagonal (fun p : S => w p) : Matrix S S ℂ).det

theorem eulerDet_eq (S : Finset Nat.Primes) (w : Nat.Primes → ℂ) :
    eulerDet S w = ∏ p ∈ S, (1 - w p) := by
  unfold eulerDet
  rw [← diagonal_one, diagonal_sub, det_diagonal]
  exact prod_coe_sort S (fun p => 1 - w p)

theorem inverse_det (S : Finset Nat.Primes) (w : Nat.Primes → ℂ) :
    (eulerDet S w)⁻¹ = ∏ p ∈ S, (1 - w p)⁻¹ := by
  rw [eulerDet_eq, prod_inv_distrib]

def mode (s : ℂ) (p : Nat.Primes) := (p : ℂ)^(-s)

theorem zeta_det_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun S => (eulerDet S (mode s))⁻¹) atTop (𝓝 (riemannZeta s)) := by
  simp_rw [inverse_det]
  exact riemannZeta_eulerProduct_hasProd hs

theorem L_det_limit {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun S => (eulerDet S (fun p => χ p * mode s p))⁻¹) atTop (𝓝 (LSeries ↗χ s)) := by
  simp_rw [inverse_det]
  exact χ.LSeries_eulerProduct_hasProd hs

theorem beta_det_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun S => (eulerDet S (fun p => chi4 p * mode s p))⁻¹) atTop
      (𝓝 (∑' k : ℕ, (-1 : ℂ)^k / ((2*k+1 : ℕ) : ℂ)^s)) := by
  rw [← beta_series]
  exact L_det_limit _ hs

theorem finite_det (S : Finset Nat.Primes) (s : ℂ) :
    eulerZetaFinite S s = (eulerDet S (mode s))⁻¹ := by
  rw [inverse_det]
  change (∏ p ∈ S, eulerZetaFactor p.val s) = _
  refine prod_congr rfl fun p _ => ?_
  have hp : (p : ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (Or.inl (by exact_mod_cast p.prop.ne_zero))
  rw [mode, Complex.cpow_neg]
  change (p : ℂ)^s / ((p : ℂ)^s - 1) = _
  conv_rhs => arg 1; lhs; rw [← div_self hp]
  rw [← one_div ((p : ℂ)^s), ← sub_div, inv_div]

theorem magnitude_det (S : Finset Nat.Primes) (σ t : ℝ) :
    eulerZetaMagFinite S σ t = ‖eulerDet S (mode (vertical σ t))‖⁻¹ := by
  rw [← norm_inv, ← finite_det]
  change (∏ p ∈ S, eulerZetaFactorMag p.val σ t) =
    ‖∏ p ∈ S, eulerZetaFactor p.val (vertical σ t)‖
  rw [norm_prod]
  refine prod_congr rfl fun p _ => ?_
  rw [eulerZetaFactor_onVertical_eq_factorVerticalExp p, eulerZetaFactorVerticalExp,
    norm_div, Complex.norm_exp, vertical_mul_log_p_re]
  rfl

theorem norm_mode_lt_one {s : ℂ} (hs : 0 < s.re) (p : Nat.Primes) : ‖mode s p‖ < 1 := by
  rw [mode, Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)

theorem det_ne_zero {s : ℂ} (hs : 0 < s.re) (S : Finset Nat.Primes) :
    eulerDet S (mode s) ≠ 0 := by
  rw [eulerDet_eq]
  refine prod_ne_zero_iff.mpr fun p _ => sub_ne_zero.mpr fun h => ?_
  have := norm_mode_lt_one hs p
  rw [← h, norm_one] at this
  exact lt_irrefl _ this

/-- 各因子ごとの対数の和。積の主値対数との一致は仮定しない。 -/
def logSum (S : Finset Nat.Primes) (s : ℂ) := ∑ p ∈ S, -Complex.log (1 - mode s p)

theorem exp_logSum {s : ℂ} (hs : 0 < s.re) (S : Finset Nat.Primes) :
    Complex.exp (logSum S s) = eulerZetaFinite S s := by
  rw [logSum, Complex.exp_sum, finite_det, inverse_det]
  refine prod_congr rfl fun p _ => ?_
  rw [Complex.exp_neg, Complex.exp_log]
  exact sub_ne_zero.mpr fun h => (norm_mode_lt_one hs p).ne (by rw [← h, norm_one])

theorem logSum_series {s : ℂ} (hs : 0 < s.re) (S : Finset Nat.Primes) :
    logSum S s = ∑ p ∈ S, ∑' k : ℕ, mode s p^(k+1) / (k+1) := by
  exact sum_congr rfl fun p _ =>
    (Complex.hasSum_taylorSeries_neg_log' (norm_mode_lt_one hs p)).tsum_eq.symm

theorem mode_vertical (σ t : ℝ) (p : Nat.Primes) :
    mode (vertical σ t) p = Complex.exp (-(vertical σ t * (Real.log p : ℂ))) := by
  rw [mode, Complex.cpow_def_of_ne_zero (by exact_mod_cast p.prop.ne_zero), Complex.natCast_log,
    mul_neg, mul_comm]

theorem first_wave (S : Finset Nat.Primes) (t : ℝ) :
    ∑ p ∈ S, mode (vertical (1/2) t) p =
      ∑ p ∈ S, Complex.exp (-(t * Real.log p : ℝ) * Complex.I) / (Real.sqrt p : ℂ) := by
  refine sum_congr rfl fun p _ => ?_
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  rw [mode_vertical, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, Complex.ofReal_exp,
    ← Complex.exp_sub]
  congr 1
  unfold vertical
  push_cast
  ring

theorem wave_im (σ t : ℝ) (p : Nat.Primes) (k : ℕ) :
    (mode (vertical σ t) p ^ k / (k : ℂ)).im =
      -(Real.sin (k*t*Real.log p) / (k * (p : ℝ)^((k:ℝ)*σ))) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  rw [mode_vertical, ← Complex.exp_nat_mul, ← Complex.ofReal_natCast,
    Complex.div_ofReal_im, Complex.exp_im, Real.rpow_def_of_pos hp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, vertical_re, vertical_im, mul_zero, zero_mul, add_zero,
    sub_zero, mul_neg, zero_add, Real.sin_neg, Real.exp_neg]
  rw [show (k : ℝ)*(t*Real.log p) = k*t*Real.log p by ring,
    show (k : ℝ)*(σ*Real.log p) = Real.log p * (k*σ) by ring]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem logSum_im {σ : ℝ} (hσ : 0 < σ) (S : Finset Nat.Primes) (t : ℝ) :
    (logSum S (vertical σ t)).im =
      -∑ p ∈ S, ∑' j : ℕ, Real.sin (((j:ℝ)+1)*t*Real.log p) /
        (((j:ℝ)+1) * (p : ℝ)^(((j:ℝ)+1)*σ)) := by
  have hs : 0 < (vertical σ t).re := by rwa [vertical_re]
  rw [logSum_series hs, Complex.im_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [Complex.im_tsum (Complex.hasSum_taylorSeries_neg_log' (norm_mode_lt_one hs p)).summable,
    ← tsum_neg]
  exact tsum_congr fun j => by simpa using wave_im σ t p (j+1)

end DkMath.RH.EulerZeta
