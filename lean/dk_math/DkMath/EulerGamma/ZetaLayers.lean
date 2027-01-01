/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.EulerGamma.Wallis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

#print "file: DkMath.EulerGamma.ZetaLayers"

/-! # 隣接する GN 積分層の差とゼータ値 -/
noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology Set intervalIntegral

def layerCoordinate (n t : ℝ) := t / (2 * n + t)

theorem layer_coordinate_eq (n t : ℝ) (hn : 0 < n) (ht : 0 ≤ t) (k : ℕ) :
    layer n k t = 4 * layerCoordinate n t ^ (2 * k + 1) / (2 * n + t) := by
  have hd : 0 < n + t / 2 := by positivity
  have hd' : 0 < 2 * n + t := by positivity
  have he : t / 2 / (n + t / 2) = layerCoordinate n t := by
    unfold layerCoordinate
    field_simp
  rw [layer, pow_add _ _ 2, ← div_div, mul_div_assoc, ← div_pow, he,
    pow_succ (layerCoordinate n t) (2 * k)]
  generalize layerCoordinate n t ^ (2 * k) = w
  unfold layerCoordinate
  field_simp
  ring

theorem layerCoordinate_deriv (n t : ℝ) (hn : 0 < n) (ht : 0 ≤ t) :
    HasDerivAt (layerCoordinate n) (2 * n / (2 * n + t) ^ 2) t := by
  have h := (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add (2 * n))
    (show 2 * n + t ≠ 0 by positivity)
  change HasDerivAt (layerCoordinate n) _ t at h
  convert h using 1
  ring

theorem layerCoordinate_bounds (n t : ℝ) (hn : 0 < n) (ht : t ∈ Icc (0 : ℝ) 1) :
    layerCoordinate n t ∈ Icc 0 (1 / (2 * n + 1)) := by
  have hd : 0 < 2 * n + t := by have := ht.1; positivity
  have hd' : 0 < 2 * n + 1 := by positivity
  refine ⟨div_nonneg ht.1 hd.le, ?_⟩
  unfold layerCoordinate
  apply (div_le_div_iff₀ hd hd').mpr
  nlinarith [ht.2]

def transformedLayer (k : ℕ) (z : ℝ) := 4 * z ^ (2 * k + 1) / (1 - z)

theorem transformedLayer_continuous (n : ℝ) (hn : 0 < n) (k : ℕ) :
    ContinuousOn (transformedLayer k) (Icc 0 (1 / (2 * n + 1))) := by
  have htop : 1 / (2 * n + 1) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  unfold transformedLayer
  exact (by fun_prop : ContinuousOn (fun z : ℝ => 4 * z ^ (2 * k + 1)) _).div
    (by fun_prop) (fun z hz => sub_ne_zero.mpr (hz.2.trans_lt htop).ne')

/-- EGI-Z01。座標変換の分母が正の区間で置換積分を行う。 -/
theorem layer_integral_transform (n : ℝ) (hn : 0 < n) (k : ℕ) :
    (∫ t in (0 : ℝ)..1, layer n k t) =
      ∫ z in (0 : ℝ)..(1 / (2 * n + 1)), transformedLayer k z := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (layerCoordinate n) (2 * n / (2 * n + t) ^ 2) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact layerCoordinate_deriv n t hn ht.1
  have hc : ContinuousOn (fun t : ℝ => 2 * n / (2 * n + t) ^ 2) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    apply continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
    intro t ht
    have hden : 0 < 2 * n + t := by nlinarith [hn, ht.1]
    exact pow_ne_zero _ hden.ne'
  have hg : ContinuousOn (transformedLayer k) (layerCoordinate n '' uIcc (0 : ℝ) 1) := by
    apply (transformedLayer_continuous n hn k).mono
    rintro _ ⟨t, ht, rfl⟩
    rw [uIcc_of_le zero_le_one] at ht
    exact layerCoordinate_bounds n t hn ht
  have h := integral_comp_mul_deriv' hd hc hg
  rw [show layerCoordinate n 0 = 0 by simp [layerCoordinate],
    show layerCoordinate n 1 = 1 / (2 * n + 1) from rfl] at h
  rw [← h]
  apply integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  rw [layer_coordinate_eq n t hn ht.1]
  dsimp [Function.comp_def, transformedLayer]
  have hden : 2 * n + t ≠ 0 := by have := ht.1; positivity
  have he : 1 - layerCoordinate n t = 2 * n / (2 * n + t) := by
    unfold layerCoordinate
    field_simp
    ring
  rw [he]
  field_simp

theorem transformedLayer_sub (k : ℕ) {z : ℝ} (hz : z ≠ 1) :
    transformedLayer k z - transformedLayer (k + 1) z =
      4 * (z ^ (2 * k + 1) + z ^ (2 * k + 2)) := by
  unfold transformedLayer
  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
    show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_add, pow_succ]
  field_simp
  ring

def layerDifference (n : ℝ) (k : ℕ) :=
  4 * ((1 / (2 * n + 1)) ^ (2 * k + 2) / (2 * k + 2) +
    (1 / (2 * n + 1)) ^ (2 * k + 3) / (2 * k + 3))

/-- EGI-Z02。隣接層で対数を生む分母 1-z が消える。 -/
theorem layer_integral_sub (n : ℝ) (hn : 0 < n) (k : ℕ) :
    (∫ t in (0 : ℝ)..1, layer n k t) - (∫ t in (0 : ℝ)..1, layer n (k + 1) t) =
      layerDifference n k := by
  let z : ℝ := 1 / (2 * n + 1)
  have hz : 0 ≤ z := by unfold z; positivity
  have htop : z < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rw [layer_integral_transform n hn k, layer_integral_transform n hn (k + 1)]
  change (∫ x in (0 : ℝ)..z, _) - (∫ x in (0 : ℝ)..z, _) = _
  rw [← integral_sub ((transformedLayer_continuous n hn k).intervalIntegrable_of_Icc hz)
    ((transformedLayer_continuous n hn (k + 1)).intervalIntegrable_of_Icc hz)]
  have h :
      (∫ x in (0 : ℝ)..z, transformedLayer k x - transformedLayer (k + 1) x) =
        ∫ x in (0 : ℝ)..z, 4 * (x ^ (2 * k + 1) + x ^ (2 * k + 2)) := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le hz] at hx
    exact transformedLayer_sub k (hx.2.trans_lt htop).ne
  rw [h, integral_const_mul, integral_add ((show Continuous (fun x : ℝ => x ^ (2 * k + 1)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => x ^ (2 * k + 2)) by fun_prop).intervalIntegrable _ _), integral_pow, integral_pow]
  simp only [zero_pow (by omega : 2 * k + 1 + 1 ≠ 0),
    zero_pow (by omega : 2 * k + 2 + 1 ≠ 0), sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat, layerDifference, z]
  norm_num
  ring

/-- 正整数 s > 1 における実数値のゼータ級数。 -/
def zetaNat (s : ℕ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ s

theorem zetaNat_eq_re (s : ℕ) (hs : 1 < s) :
    zetaNat s = (riemannZeta s).re := by
  rw [zeta_nat_eq_tsum_of_gt_one hs, zetaNat]
  have h : (↑(∑' n : ℕ, 1 / (n : ℝ) ^ s) : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ s := by
    rw [Complex.ofReal_tsum]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast]
  exact (congrArg Complex.re h).symm.trans (by simp) |>.symm

/-- 奇数 3,5,7,... の逆数冪。1 の項は含めない。 -/
def oddZeta (s : ℕ) : ℝ :=
  ∑' i : ℕ, 1 / (2 * ((i : ℝ) + 1) + 1) ^ s

theorem oddZeta_summable (s : ℕ) (hs : 1 < s) :
    Summable (fun i : ℕ => 1 / (2 * ((i : ℝ) + 1) + 1) ^ s) := by
  have h := (Real.summable_one_div_nat_pow.mpr hs).comp_injective
    (i := fun i : ℕ => 2 * (i + 1) + 1) (by intro a b hab; dsimp at hab; omega)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h

theorem oddZeta_eq (s : ℕ) (hs : 1 < s) :
    oddZeta s = (1 - (1 / 2 : ℝ) ^ s) * zetaNat s - 1 := by
  let f (n : ℕ) : ℝ := 1 / (n : ℝ) ^ s
  have h : Summable f := Real.summable_one_div_nat_pow.mpr hs
  have he : Summable (fun n : ℕ => f (2 * n)) :=
    h.comp_injective (i := fun n : ℕ => 2 * n) (by intro a b hab; dsimp at hab; omega)
  have ho : Summable (fun n : ℕ => f (2 * n + 1)) :=
    h.comp_injective (i := fun n : ℕ => 2 * n + 1) (by intro a b hab; dsimp at hab; omega)
  have hsplit : (∑' n : ℕ, f (2 * n)) + (∑' n : ℕ, f (2 * n + 1)) = zetaNat s :=
    tsum_even_add_odd (f := f) he ho
  have heq : (∑' n : ℕ, f (2 * n)) = (1 / 2 : ℝ) ^ s * zetaNat s := by
    rw [zetaNat, ← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp only [f]
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, div_pow, one_pow]
    ring
  have hoq : (∑' n : ℕ, f (2 * n + 1)) = 1 + oddZeta s := by
    have ht := ho.tsum_eq_zero_add
    rw [ht]
    dsimp only [f, oddZeta]
    simp only [Nat.mul_zero, zero_add, Nat.cast_one, one_pow, div_one, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
  rw [heq, hoq] at hsplit
  linarith

def layerDrop (k : ℕ) := coefficient k - coefficient (k + 1)

theorem layerDrop_hasSum (k : ℕ) :
    HasSum (fun i : ℕ => layerDifference (i + 1) k) (layerDrop k) := by
  have h := (layer_hasSum k).summable.hasSum.sub (layer_hasSum (k + 1)).summable.hasSum
  change HasSum _ (layerDrop k) at h
  exact h.congr_fun fun i => (layer_integral_sub (i + 1) (by positivity) k).symm

/-- 隣接層の差は偶数・奇数ゼータ値の組になる。 -/
theorem layerDrop_oddZeta (k : ℕ) :
    layerDrop k = 4 * (oddZeta (2 * k + 2) / (2 * k + 2) +
      oddZeta (2 * k + 3) / (2 * k + 3)) := by
  have h₁ := (oddZeta_summable (2 * k + 2) (by omega)).hasSum
  have h₂ := (oddZeta_summable (2 * k + 3) (by omega)).hasSum
  have h := ((h₁.div_const (2 * (k : ℝ) + 2)).add
    (h₂.div_const (2 * (k : ℝ) + 3))).mul_left 4
  change HasSum _ (4 * (oddZeta (2 * k + 2) / (2 * k + 2) +
    oddZeta (2 * k + 3) / (2 * k + 3))) at h
  apply (layerDrop_hasSum k).unique
  exact h.congr_fun fun i => by simp only [layerDifference, div_pow, one_pow]

theorem layerDrop_zeta (k : ℕ) :
    layerDrop k = 4 * (((1 - (1 / 2 : ℝ) ^ (2 * k + 2)) * zetaNat (2 * k + 2) - 1) /
      (2 * k + 2) + ((1 - (1 / 2 : ℝ) ^ (2 * k + 3)) * zetaNat (2 * k + 3) - 1) /
      (2 * k + 3)) := by
  rw [layerDrop_oddZeta, oddZeta_eq _ (by omega), oddZeta_eq _ (by omega)]

theorem layerDrop_zero :
    layerDrop 0 = π ^ 2 / 4 + (7 / 6) * (riemannZeta 3).re - 10 / 3 := by
  rw [layerDrop_zeta]
  norm_num
  rw [show zetaNat 2 = π ^ 2 / 6 from hasSum_zeta_two.tsum_eq, zetaNat_eq_re 3 (by decide)]
  ring

theorem coefficient_one :
    coefficient 1 = 22 / 3 - 2 * log π - 2 * eulerMascheroniConstant -
      π ^ 2 / 4 - (7 / 6) * (riemannZeta 3).re := by
  have h := layerDrop_zero
  rw [layerDrop, coefficient_zero] at h
  linarith

end DkMath.EulerGamma
