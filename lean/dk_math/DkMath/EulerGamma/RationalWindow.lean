/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.HarmonicTail
import DkMath.Analysis.DkReal.IntegerGrid

#print "file: DkMath.EulerGamma.RationalWindow"

/-! # 調和数だけを用いる γ の計算可能な有理区間 -/
namespace DkMath.EulerGamma
open Real Filter Topology Analysis Analysis.DkReal Lib.NumberTheory

def rawLowerQ (n : ℕ) : ℚ := squareApprox (n + 2)
def rawUpperQ (n : ℕ) : ℚ := rawLowerQ n + 1 / ((n : ℚ) + 1)

theorem raw_window_contains (n : ℕ) :
    (rawLowerQ n : ℝ) < eulerMascheroniConstant ∧
      eulerMascheroniConstant < (rawUpperQ n : ℝ) := by
  have h := square_error_lower (n := n + 2) (by omega)
  have h' := square_error (n := n + 2) (by omega)
  have hp := tail_pos ((n + 2)^2 - 1)
  have hu := tail_upper n
  rw [show n + 2 - 1 = n + 1 by omega] at h'
  unfold rawUpperQ rawLowerQ
  push_cast
  constructor
  · linarith [show 0 < 1 / (2 * ((n + 2 : ℕ) : ℝ)) by positivity]
  · have he : 2 * (1 / (2 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) := by field_simp
    linarith

def gammaLowerQ : ℕ → ℚ
  | 0 => rawLowerQ 0
  | n + 1 => max (gammaLowerQ n) (rawLowerQ (n + 1))

def gammaUpperQ : ℕ → ℚ
  | 0 => rawUpperQ 0
  | n + 1 => min (gammaUpperQ n) (rawUpperQ (n + 1))

theorem gammaQ_contains (n : ℕ) :
    (gammaLowerQ n : ℝ) < eulerMascheroniConstant ∧
      eulerMascheroniConstant < (gammaUpperQ n : ℝ) := by
  induction n with
  | zero => exact raw_window_contains 0
  | succ n ih =>
    obtain ⟨hl, hu⟩ := raw_window_contains (n + 1)
    simp only [gammaLowerQ, gammaUpperQ, Rat.cast_max, Rat.cast_min, max_lt_iff, lt_min_iff]
    exact ⟨⟨ih.1, hl⟩, ⟨ih.2, hu⟩⟩

theorem gammaQ_raw_subset (n : ℕ) :
    rawLowerQ n ≤ gammaLowerQ n ∧ gammaUpperQ n ≤ rawUpperQ n := by
  cases n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n => exact ⟨le_max_right _ _, min_le_right _ _⟩

def gammaInterval (n : ℕ) : GapInterval where
  lo := gammaLowerQ n
  hi := gammaUpperQ n
  le_lo_hi := by exact_mod_cast (gammaQ_contains n).1.le.trans (gammaQ_contains n).2.le

theorem gammaInterval_width (n : ℕ) : (gammaInterval n).width ≤ 1 / ((n : ℚ) + 1) := by
  have h := gammaQ_raw_subset n
  change gammaUpperQ n - gammaLowerQ n ≤ _
  unfold rawUpperQ at h
  linarith [h.1, h.2]

/-- 有理演算と max/min だけで構成した DkReal。 -/
def gammaDkReal : DkMath.Analysis.DkReal where
  interval := gammaInterval
  nested := fun n => ⟨le_max_left _ _, min_le_left _ _⟩
  width_tends_zero := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
      (fun n => (gammaInterval n).width_nonneg) gammaInterval_width
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem gammaDkReal_semantic : semanticValue gammaDkReal = eulerMascheroniConstant := by
  symm
  apply eq_semanticValue_of_mem_all_intervals
  intro n
  exact ⟨(gammaQ_contains n).1.le, (gammaQ_contains n).2.le⟩

theorem gamma_not_integerMultiple_iff_rational_window (b : ℕ) :
    ¬ IntegerMultiple b eulerMascheroniConstant ↔
      ∃ n : ℕ, ⌊(b : ℚ) * gammaUpperQ n⌋ < ⌈(b : ℚ) * gammaLowerQ n⌉ := by
  rw [← gammaDkReal_semantic]
  exact not_integerMultiple_iff_rational_window gammaDkReal b

theorem gamma_irrational_iff_rational_window :
    Irrational eulerMascheroniConstant ↔
      ∀ b : ℕ, 0 < b → ∃ n : ℕ,
        ⌊(b : ℚ) * gammaUpperQ n⌋ < ⌈(b : ℚ) * gammaLowerQ n⌉ := by
  rw [← gammaDkReal_semantic]
  exact irrational_iff_rational_window gammaDkReal

end DkMath.EulerGamma
