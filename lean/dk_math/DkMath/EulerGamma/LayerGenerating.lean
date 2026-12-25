/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.ZetaMoments
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

#print "file: DkMath.EulerGamma.LayerGenerating"

/-! # 隣接層の母関数と正則化した ζ の接続 -/
noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology
local notation "γ" => eulerMascheroniConstant

def layerSeries (t : ℝ) := ∑' k : ℕ, layerDrop k * t ^ k

theorem layerDrop_upper (k : ℕ) : layerDrop k ≤ (1 / 9 : ℝ) ^ k * γ :=
  (sub_le_self _ (coefficient_nonneg (k + 1))).trans (coefficient_geometric k)

/-- 奇数列の先頭 3 だけを残すと収束半径の逆向きの評価が得られる。 -/
theorem layerDrop_lower (k : ℕ) :
    1 / ((k : ℝ) + 1) ≤ (9 / 2) * (layerDrop k * 9 ^ k) := by
  have h := (oddZeta_summable (2 * k + 2) (by omega)).le_tsum 0 (fun _ _ => by positivity)
  change 1 / (2 * ((0 : ℕ) + (1 : ℝ)) + 1) ^ (2 * k + 2) ≤ oddZeta (2 * k + 2) at h
  norm_num [pow_add, pow_mul] at h
  rw [layerDrop_oddZeta]
  have hp := oddZeta_pos (2 * k + 3) (by omega)
  calc
    _ = 9 / 2 * (4 * (1 / ((9 : ℝ) ^ k * 9) / (2 * (k : ℝ) + 2) + 0) * 9 ^ k) := by
      field_simp
      ring
    _ ≤ _ := by
      have h' : 0 ≤ oddZeta (2 * k + 3) / (2 * (k : ℝ) + 3) := by positivity
      gcongr
      convert h using 1
      ring

/-- 実変数の絶対収束域。境界の両端でも絶対収束しない。 -/
theorem summable_layerSeries_iff (t : ℝ) :
    Summable (fun k : ℕ => layerDrop k * t ^ k) ↔ |t| < 9 := by
  constructor
  · intro h
    by_contra! ht
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 1).mp
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (h.abs.mul_left (9 / 2))
    intro k
    rw [Nat.cast_add, Nat.cast_one, abs_mul, abs_of_pos (layerDrop_pos k), abs_pow]
    refine (layerDrop_lower k).trans ?_
    have := layerDrop_pos k
    gcongr
  · intro ht
    have hs := (summable_geometric_of_lt_one (r := 1 / 9 * |t|) (by positivity)
      (by linarith)).mul_left γ
    apply Summable.of_norm_bounded hs
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (layerDrop_pos k), abs_pow, mul_pow]
    calc
      _ ≤ ((1 / 9 : ℝ) ^ k * γ) * |t| ^ k :=
        mul_le_mul_of_nonneg_right (layerDrop_upper k) (by positivity)
      _ = _ := by ring

/-- 任意の内点を含む小区間で導関数列を k (r/9)^k γ で一様に抑える。 -/
theorem hasDerivAt_layerSeries {t : ℝ} (ht : |t| < 9) :
    HasDerivAt layerSeries
      (∑' k : ℕ, layerDrop k * ((k : ℝ) * t ^ (k - 1))) t := by
  let r := (|t| + 9) / 2
  have hr : 1 ≤ r := by unfold r; linarith [abs_nonneg t]
  have hb : r < 9 := by unfold r; linarith
  have hs : Summable (fun k : ℕ => (k : ℝ) * (1 / 9 * r) ^ k * γ) := by
    have hn : ‖1 / 9 * r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_right γ
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun k : ℕ => fun y : ℝ => layerDrop k * y ^ k)
    (g' := fun k : ℕ => fun y : ℝ => layerDrop k * ((k : ℝ) * y ^ (k - 1)))
    hs (isOpen_Ioo (a := -r) (b := r)) isPreconnected_Ioo
    (fun k y _ => (hasDerivAt_pow k y).const_mul _) ?_
    (show (1 : ℝ) ∈ Set.Ioo (-r) r by unfold r; constructor <;> linarith [abs_nonneg t])
    (by simpa using hasSum_layerDrop.summable) (abs_lt.mp (by unfold r; linarith))
  intro k y hy
  have hy' : |y| ≤ r := (abs_lt.mpr hy).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (layerDrop_pos k), abs_mul, Nat.abs_cast,
    abs_pow, mul_pow]
  calc
    _ ≤ ((1 / 9 : ℝ) ^ k * γ) * (k * r ^ k) :=
      mul_le_mul (layerDrop_upper k)
        (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hy' _).trans
          (pow_le_pow_right₀ hr (Nat.sub_le _ _))) (by positivity)) (by positivity)
        ((layerDrop_pos k).le.trans (layerDrop_upper k))
    _ = _ := by ring

theorem layerSeries_one : layerSeries 1 = 4 - 2 * log π - 2 * γ := by
  simpa [layerSeries, coefficient_zero] using hasSum_layerDrop.tsum_eq

theorem layerSeries_deriv_one : HasDerivAt layerSeries (γ - layerSeries 1) 1 := by
  have h := hasSum_weightedDrop.sub hasSum_layerDrop
  have he : layerSeries 1 = coefficient 0 := by simpa [layerSeries] using hasSum_layerDrop.tsum_eq
  rw [he, ← h.tsum_eq]
  convert hasDerivAt_layerSeries (t := 1) (by norm_num) using 1
  apply tsum_congr
  intro k
  simp only [one_pow]
  ring

/-- Euler 作用素 Θ = t d/dt による γ と Wallis 側の定数の復元。 -/
theorem layerSeries_moments :
    layerSeries 1 + deriv layerSeries 1 = γ ∧
    3 / 2 * layerSeries 1 + deriv layerSeries 1 = 2 - log π := by
  rw [layerSeries_deriv_one.deriv, layerSeries_one]
  constructor <;> ring

theorem layerSeries_exp_deriv :
    HasDerivAt (fun u => exp u * layerSeries (exp u)) γ 0 := by
  have h := (hasDerivAt_exp 0).mul
    ((show HasDerivAt layerSeries (γ - layerSeries 1) (exp 0) by
      rw [exp_zero]; exact layerSeries_deriv_one).comp 0 (hasDerivAt_exp 0))
  simpa [Function.comp_def] using! h

/-- 同じスケール微分値が ζ とその対数微分の極を除いた両極限に現れる。 -/
theorem layerSeries_zeta_limits :
    let D := deriv (fun u => exp u * layerSeries (exp u)) 0
    Tendsto (fun s : ℂ => riemannZeta s - 1 / (s - 1)) (𝓝[≠] 1) (𝓝 (D : ℂ)) ∧
    Tendsto (fun s : ℂ => deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹)
      (𝓝[≠] 1) (𝓝 (D : ℂ)) := by
  dsimp only
  rw [layerSeries_exp_deriv.deriv]
  refine ⟨tendsto_riemannZeta_sub_one_div, ?_⟩
  rw [← tendsto_sub_nhds_zero_iff, ← Asymptotics.isLittleO_one_iff ℂ]
  exact log_deriv_riemannZeta_add_inv_sub_sub_isLittleO

theorem harmonic_error_scale_deriv :
    HasSum (fun i : ℕ => 1 / ((i : ℝ) + 1) - DynamicHarmonic.adjacent (i + 1))
      (deriv (fun u => exp u * layerSeries (exp u)) 0) := by
  rw [layerSeries_exp_deriv.deriv]
  exact DynamicHarmonic.harmonic_error_hasSum

private theorem oddZeta_shift_bound (k s : ℕ) (hs : 1 < s) :
    9 ^ k * oddZeta (2 * k + s) ≤ oddZeta s := by
  apply hasSum_le _ ((oddZeta_summable (2 * k + s) (by omega)).hasSum.mul_left (9 ^ k))
    (oddZeta_summable s hs).hasSum
  intro i
  let a : ℝ := 2 * ((i : ℝ) + 1) + 1
  have ha : 3 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hp : 0 < a := by linarith
  change (9 : ℝ) ^ k * (1 / a ^ (2 * k + s)) ≤ 1 / a ^ s
  rw [pow_add, pow_mul]
  field_simp
  exact pow_le_pow_left₀ (by norm_num) (by nlinarith : 9 ≤ a ^ 2) _

/-- 一次モーメントの打切り誤差。 -/
def momentTail (m : ℕ) := γ - ∑ k ∈ Finset.range m, ((k : ℝ) + 1) * layerDrop k

theorem momentTail_eq (m : ℕ) : momentTail m = remainder m + m * coefficient m := by
  unfold momentTail
  linarith [weightedDrop_conservation m, gamma_decomposition m]

/-- 正の下界と上界で指数率 9 を確定する。 -/
theorem momentTail_bounds (m : ℕ) :
    2 / 9 ≤ 9 ^ m * momentTail m ∧
      9 ^ m * momentTail m ≤ 9 / 4 * (oddZeta 2 + oddZeta 3) := by
  constructor
  · rw [momentTail_eq]
    have hl := layerDrop_lower m
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < m + 1)] at hl
    have hc : layerDrop m ≤ coefficient m := sub_le_self _ (coefficient_nonneg _)
    have hm := coefficient_le_remainder m
    nlinarith only [hl, mul_le_mul_of_nonneg_left (hc.trans hm)
      (by positivity : (0 : ℝ) ≤ 9 ^ m),
      mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 9 ^ m * m)]
  · have hb (k : ℕ) : 9 ^ k * ((k : ℝ) + 1) * layerDrop k ≤
        2 * (oddZeta 2 + oddZeta 3) := by
      have hp := oddZeta_pos (2 * k + 3) (by omega)
      rw [layerDrop_oddZeta]
      calc
        _ ≤ 9 ^ k * ((k : ℝ) + 1) * (4 * (oddZeta (2 * k + 2) / (2 * k + 2) +
            oddZeta (2 * k + 3) / (2 * k + 2))) := by gcongr; linarith
        _ = 2 * (9 ^ k * oddZeta (2 * k + 2) + 9 ^ k * oddZeta (2 * k + 3)) := by
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (add_le_add (oddZeta_shift_bound k 2 (by decide))
            (oddZeta_shift_bound k 3 (by decide))) (by norm_num)
    have hs := ((hasSum_nat_add_iff' m).mpr hasSum_weightedDrop).mul_left ((9 : ℝ)^m)
    have hg := (hasSum_geometric_of_lt_one (r := (1 : ℝ) / 9) (by norm_num)
      (by norm_num)).mul_left (2 * (oddZeta 2 + oddZeta 3))
    rw [show 9 / 4 * (oddZeta 2 + oddZeta 3) =
      2 * (oddZeta 2 + oddZeta 3) * (1 - 1 / 9)⁻¹ by ring]
    apply hasSum_le _ hs hg
    intro i
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    convert hb (i + m) using 1
    rw [pow_add]
    ring

/-- 任意の非負な倍率列について、整数化誤差が消えるための必要十分な速度。 -/
theorem momentTail_scaled_iff (Q : ℕ → ℝ) (hq : ∀ m, 0 ≤ Q m) :
    Tendsto (fun m => Q m * momentTail m) atTop (𝓝 0) ↔
      Tendsto (fun m => Q m / 9 ^ m) atTop (𝓝 0) := by
  have he (m : ℕ) : Q m * momentTail m = Q m / 9 ^ m * (9 ^ m * momentTail m) := by
    field_simp
  have hp (m : ℕ) : 0 ≤ Q m / 9 ^ m := div_nonneg (hq m) (by positivity)
  constructor
  · intro h
    have ht := h.mul_const (9 / 2)
    rw [zero_mul] at ht
    apply squeeze_zero hp _ ht
    intro m
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (momentTail_bounds m).1 (hp m)]
  · intro h
    have ht := h.mul_const (9 / 4 * (oddZeta 2 + oddZeta 3))
    rw [zero_mul] at ht
    simp_rw [he]
    exact squeeze_zero (fun m => mul_nonneg (hp m) (by linarith [(momentTail_bounds m).1]))
      (fun m => mul_le_mul_of_nonneg_left (momentTail_bounds m).2 (hp m)) ht

end DkMath.EulerGamma
