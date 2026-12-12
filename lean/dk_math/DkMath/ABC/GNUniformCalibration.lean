/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ABCCalibrationSourceDecomposition
import DkMath.ABC.ABCUniformEquivalence

namespace DkMath.ABC
open DkMath.CosmicFormulaBinom

theorem Triple.GN_return_bounds (T : Triple) {n : ℕ} (hn : 1 ≤ n) :
    T.c ^ (n - 1) ≤ GN n T.a T.b ∧ GN n T.a T.b ≤ n * T.c ^ (n - 1) := by
  rw [GN_eq_geom_sum₂, T.hsum]
  constructor
  · simpa using (Finset.single_le_sum
      (f := fun i => T.c ^ i * T.b ^ (n - 1 - i))
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (show n - 1 < n by omega)))
  · calc
      _ ≤ ∑ _i ∈ Finset.range n, T.c ^ (n - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have hb : T.b ≤ T.c := by rw [← T.hsum]; omega
        have he : i + (n - 1 - i) = n - 1 := by
          have := Finset.mem_range.mp hi
          omega
        conv_rhs => rw [← he, pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
      _ = _ := by simp

theorem Triple.GNReturnSlack_bounds (T : Triple) {n : ℕ} (hn : 1 ≤ n)
    (ha : 0 < T.a) (hb : 0 < T.b) :
    0 ≤ GNReturnSlack T n ∧ GNReturnSlack T n ≤ Real.log n := by
  have hc : 0 < (T.c : ℝ) := by exact_mod_cast (show 0 < T.c by rw [← T.hsum]; omega)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hl, hu⟩ := T.GN_return_bounds hn
  have hlR : (T.c : ℝ) ^ (n - 1) ≤ (GN n T.a T.b : ℕ) := by exact_mod_cast hl
  have huR : ((GN n T.a T.b : ℕ) : ℝ) ≤ (n : ℝ) * (T.c : ℝ) ^ (n - 1) := by
    exact_mod_cast hu
  have hpow := pow_pos hc (n - 1)
  have hl' := Real.log_le_log hpow hlR
  have hu' := Real.log_le_log (hpow.trans_le hlR) huR
  rw [Real.log_pow] at hl'
  rw [Real.log_mul hnR.ne' hpow.ne', Real.log_pow] at hu'
  unfold GNReturnSlack
  constructor <;> linarith

theorem Triple.GNExceptional_log_bounds (T : Triple) {p : ℕ} (hp : p.Prime) :
    0 ≤ Real.log (GNExceptionalSupportProduct p T.a T.b : ℝ) ∧
      Real.log (GNExceptionalSupportProduct p T.a T.b : ℝ) ≤ Real.log p := by
  constructor
  · apply Real.log_nonneg
    exact_mod_cast (GNExceptionalSupportProduct_pos p T.a T.b)
  · simpa [rad, hp.primeFactors] using
      (log_GNExceptionalSupportProduct_le_log_rad (n := p) (a := T.a) (b := T.b) hp.one_le)

theorem Triple.GNChannelMass_eq_height (T : Triple) {p : ℕ} (hp : p.Prime)
    (ho : Odd p) (ha : 0 < T.a) (hb : 0 < T.b) :
    GNChannelMass T p = ((p - 1 : ℕ) : ℝ) * Real.log T.c + GNReturnSlack T p -
      Real.log (GNExceptionalSupportProduct p T.a T.b : ℝ) := by
  have h := T.log_GN_eq_log_exceptional_add_log_nonExceptional_add_excess hp ho ha hb
  unfold GNChannelMass GNChannelSupportMass GNChannelDepthMass GNReturnSlack
  linarith

theorem Triple.GNChannelMass_error (T : Triple) {p : ℕ} (hp : p.Prime)
    (ho : Odd p) (ha : 0 < T.a) (hb : 0 < T.b) :
    |GNChannelMass T p - ((p - 1 : ℕ) : ℝ) * Real.log T.c| ≤ Real.log p := by
  rw [T.GNChannelMass_eq_height hp ho ha hb, abs_le]
  obtain ⟨hl, hu⟩ := T.GNReturnSlack_bounds hp.one_le ha hb
  obtain ⟨xl, xu⟩ := T.GNExceptional_log_bounds hp
  constructor <;> linarith

theorem Triple.GNCalibrationResidual_eq_gap (T : Triple) {p : ℕ} (hp : p.Prime)
    (ho : Odd p) (ha : 0 < T.a) (hb : 0 < T.b) (ρ : ℝ) :
    GNCalibrationResidual T p ρ =
      ((p - 1 : ℕ) : ℝ) * T.abcGap + (((p - 1 : ℕ) : ℝ) - ρ) * T.radLog +
      GNReturnSlack T p - Real.log (GNExceptionalSupportProduct p T.a T.b : ℝ) := by
  rw [GNCalibrationResidual, T.GNChannelMass_eq_height hp ho ha hb]
  unfold Triple.abcGap Triple.radLog
  ring

theorem Triple.GNCalibrationResidual_error (T : Triple) {p : ℕ} (hp : p.Prime)
    (ho : Odd p) (ha : 0 < T.a) (hb : 0 < T.b) (ε : ℝ) :
    |GNCalibrationResidual T p (((p - 1 : ℕ) : ℝ) * (1 + ε)) -
      ((p - 1 : ℕ) : ℝ) * (T.abcGap - ε * T.radLog)| ≤ Real.log p := by
  rw [T.GNCalibrationResidual_eq_gap hp ho ha hb, abs_le]
  obtain ⟨hl, hu⟩ := T.GNReturnSlack_bounds hp.one_le ha hb
  obtain ⟨xl, xu⟩ := T.GNExceptional_log_bounds hp
  constructor <;> nlinarith

/-- Fixed exponent and slope, with a single constant for all positive triples. -/
def GNCalibrationBoundAt (p : ℕ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Triple, 0 < T.a → 0 < T.b →
    GNCalibrationResidual T p (((p - 1 : ℕ) : ℝ) * (1 + ε)) ≤ C

theorem abcBoundAt_iff_GNCalibrationBoundAt {p : ℕ} (hp : p.Prime) (ho : Odd p) (ε : ℝ) :
    ABCBoundAt ε ↔ GNCalibrationBoundAt p ε := by
  rw [abcBoundAt_iff_gap]
  let d : ℝ := ((p - 1 : ℕ) : ℝ)
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast (show 0 < p - 1 by have := hp.two_le; omega)
  have hpLog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨d * C + Real.log p, add_nonneg (mul_nonneg hd.le hC) hpLog, ?_⟩
    intro T ha hb
    have hscaled := mul_le_mul_of_nonneg_left (h T ha hb) hd.le
    have herr := (abs_le.mp (T.GNCalibrationResidual_error hp ho ha hb ε)).2
    dsimp [d] at *
    linarith
  · rintro ⟨C, hC, h⟩
    refine ⟨(C + Real.log p) / d, div_nonneg (add_nonneg hC hpLog) hd.le, ?_⟩
    intro T ha hb
    have herr := (abs_le.mp (T.GNCalibrationResidual_error hp ho ha hb ε)).1
    have hT := h T ha hb
    have hh : d * (T.abcGap - ε * T.radLog) ≤ C + Real.log p := by
      dsimp [d]
      linarith
    have hdiv : T.abcGap - ε * T.radLog ≤ (C + Real.log p) / d :=
      (le_div_iff₀ hd).mpr (by rwa [mul_comm])
    linarith

theorem abcConjecture_iff_cubicCalibration :
    ABCConjecture ↔ ∀ ε : ℝ, 0 < ε → GNCalibrationBoundAt 3 ε := by
  unfold ABCConjecture
  exact forall_congr' fun ε =>
    imp_congr_right fun _ => abcBoundAt_iff_GNCalibrationBoundAt Nat.prime_three (by decide) ε

end DkMath.ABC
