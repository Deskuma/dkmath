/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.NestedWindow
import DkMath.EulerGamma.SondowTheorems
import DkMath.Lib.NumberTheory.ObserverCoordinates

#print "file: DkMath.EulerGamma.PhaseLock"

/-! # 固定整数倍率の位相比の二分岐 -/
noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology Lib.NumberTheory

def phaseRatio (b n : ℕ) : ℝ := Int.fract (scaledUpper b n) / scaledWidth b n

theorem phaseRatio_tendsto_half {b : ℕ} (hb : 0 < b)
    (h : IntegerMultiple b eulerMascheroniConstant) :
    Tendsto (phaseRatio b) atTop (𝓝 (1 / 2)) := by
  obtain ⟨a, ha⟩ := h
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hu := tendsto_eulerMascheroniSeq'.const_mul (b : ℝ)
  rw [ha] at hu
  apply upper_relative_position.congr'
  filter_upwards [hu.eventually (gt_mem_nhds (show (a : ℝ) < a + 1 by linarith))]
    with n hn
  have hl : (a : ℝ) ≤ scaledUpper b n := by
    rw [← ha]
    exact mul_le_mul_of_nonneg_left (window_contains n).2.le hb'.le
  have hf : ⌊scaledUpper b n⌋ = a := Int.floor_eq_iff.mpr ⟨hl, hn⟩
  rw [phaseRatio, Int.fract, hf, ← ha, scaledUpper, ← mul_sub, scaledWidth,
    mul_div_mul_left _ _ hb'.ne']

theorem phaseRatio_tendsto_atTop {b : ℕ} (hb : 0 < b)
    (h : ¬ IntegerMultiple b eulerMascheroniConstant) :
    Tendsto (phaseRatio b) atTop atTop := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hne : Int.fract ((b : ℝ) * eulerMascheroniConstant) ≠ 0 :=
    fun he => h ((integerMultiple_iff_fract_zero b _).mpr he)
  have hp : 0 < Int.fract ((b : ℝ) * eulerMascheroniConstant) :=
    lt_of_le_of_ne (Int.fract_nonneg _) hne.symm
  have hc : ContinuousAt Int.fract ((b : ℝ) * eulerMascheroniConstant) :=
    continuousAt_fract (fun he => h ⟨⌊(b : ℝ) * eulerMascheroniConstant⌋, he⟩)
  have hu : Tendsto (fun n => Int.fract (scaledUpper b n)) atTop
      (𝓝 (Int.fract ((b : ℝ) * eulerMascheroniConstant))) :=
    hc.tendsto.comp (tendsto_eulerMascheroniSeq'.const_mul (b : ℝ))
  have hw : Tendsto (scaledWidth b) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => mul_pos hb' (windowWidth_pos n)⟩
    unfold scaledWidth
    simpa only [mul_zero] using windowWidth_tendsto.const_mul (b : ℝ)
  unfold phaseRatio
  simpa only [div_eq_mul_inv, Pi.inv_apply] using
    hu.pos_mul_atTop hp hw.inv_tendsto_nhdsGT_zero

theorem phaseRatio_half_iff {b : ℕ} (hb : 0 < b) :
    Tendsto (phaseRatio b) atTop (𝓝 (1 / 2)) ↔ IntegerMultiple b eulerMascheroniConstant := by
  refine ⟨fun ht => ?_, phaseRatio_tendsto_half hb⟩
  by_contra h
  exact not_tendsto_atTop_of_tendsto_nhds ht (phaseRatio_tendsto_atTop hb h)

theorem phaseRatio_atTop_iff {b : ℕ} (hb : 0 < b) :
    Tendsto (phaseRatio b) atTop atTop ↔ ¬ IntegerMultiple b eulerMascheroniConstant := by
  refine ⟨fun ht h => ?_, phaseRatio_tendsto_atTop hb⟩
  exact not_tendsto_atTop_of_tendsto_nhds (phaseRatio_tendsto_half hb h) ht

theorem gamma_irrational_iff_phaseRatio_atTop :
    Irrational eulerMascheroniConstant ↔ ∀ b : ℕ, 0 < b → Tendsto (phaseRatio b) atTop atTop := by
  rw [irrational_iff_no_integer_multiple]
  exact ⟨fun h b hb => (phaseRatio_atTop_iff hb).mpr (h b hb),
    fun h b hb => (phaseRatio_atTop_iff hb).mp (h b hb)⟩

theorem gamma_rational_iff_phaseRatio_half :
    ¬ Irrational eulerMascheroniConstant ↔ ∃ b : ℕ, 0 < b ∧
      Tendsto (phaseRatio b) atTop (𝓝 (1 / 2)) := by
  rw [irrational_iff_no_integer_multiple]
  push Not
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨b, hb, phaseRatio_tendsto_half hb h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨b, hb, (phaseRatio_half_iff hb).mp h⟩

theorem gamma_irrational_iff_cyclotomic_no_root :
    Irrational eulerMascheroniConstant ↔
      ∀ n : ℕ, 0 < n → ¬ (Polynomial.cyclotomic n ℂ).IsRoot (turnPhase eulerMascheroniConstant) :=
  irrational_iff_cyclotomic_no_root _

def sondowPhaseRatio (n : ℕ) : ℝ := Int.fract (reducedLog n) / reducedScaled n

theorem sondowPhaseRatio_eq_one_iff {n : ℕ} (hn : 0 < n) :
    sondowPhaseRatio n = 1 ↔ Int.fract (reducedLog n) = reducedScaled n := by
  rw [sondowPhaseRatio, div_eq_iff (reducedScaled_bounds hn).1.ne', one_mul]

theorem gamma_rational_iff_sondowPhaseRatio_one :
    ¬ Irrational eulerMascheroniConstant ↔ ∃ n : ℕ, 0 < n ∧ sondowPhaseRatio n = 1 := by
  rw [gamma_rational_iff_exists_reduced_fract]
  exact ⟨fun ⟨n, hn, he⟩ => ⟨n, hn, (sondowPhaseRatio_eq_one_iff hn).mpr he⟩,
    fun ⟨n, hn, he⟩ => ⟨n, hn, (sondowPhaseRatio_eq_one_iff hn).mp he⟩⟩

end DkMath.EulerGamma
