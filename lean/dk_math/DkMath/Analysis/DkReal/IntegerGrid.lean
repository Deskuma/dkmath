/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Analysis.DkReal.Semantic
import DkMath.Lib.NumberTheory.IntegerWindow

#print "file: DkMath.Analysis.DkReal.IntegerGrid"

/-! # 入れ子有理区間の整数格子排除 -/
namespace DkMath.Analysis.DkReal
open Filter Topology Lib.NumberTheory

theorem tendsto_upperReal_semanticValue (x : DkMath.Analysis.DkReal) :
    Tendsto (upperReal x) atTop (𝓝 (semanticValue x)) := by
  have h := (tendsto_lowerReal_semanticValue x).add (tendsto_widthReal_zero x)
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall fun n => by dsimp [widthReal]; ring)

/-- 個別の分母候補を除外する有限の有理証明書。 -/
theorem not_integerMultiple_iff_rational_window (x : DkMath.Analysis.DkReal) (b : ℕ) :
    ¬ IntegerMultiple b (semanticValue x) ↔
      ∃ n : ℕ, ⌊(b : ℚ) * (x.interval n).hi⌋ < ⌈(b : ℚ) * (x.interval n).lo⌉ := by
  have hcast (b n : ℕ) :
      ⌊(b : ℚ) * (x.interval n).hi⌋ < ⌈(b : ℚ) * (x.interval n).lo⌉ ↔
        ⌊(b : ℝ) * upperReal x n⌋ < ⌈(b : ℝ) * lowerReal x n⌉ := by
    change _ ↔ ⌊((b : ℚ) : ℝ) * ((x.interval n).hi : ℝ)⌋ <
      ⌈((b : ℚ) : ℝ) * ((x.interval n).lo : ℝ)⌉
    rw [← Rat.cast_mul, ← Rat.cast_mul, Rat.floor_cast, Rat.ceil_cast]
  constructor
  · intro h
    have he : (b : ℝ) * semanticValue x ∉ Set.range ((↑) : ℤ → ℝ) := by
      rintro ⟨a, ha⟩
      exact h ⟨a, ha.symm⟩
    obtain ⟨n, hn⟩ := (no_integer_eventually
      ((tendsto_lowerReal_semanticValue x).const_mul (b : ℝ))
      ((tendsto_upperReal_semanticValue x).const_mul (b : ℝ)) he).exists
    exact ⟨n, (hcast b n).mpr ((no_integer_iff_ceil_gt_floor _ _).mp hn)⟩
  · intro h
    rintro ⟨a, ha⟩
    obtain ⟨n, hn⟩ := h
    apply (no_integer_iff_ceil_gt_floor _ _).mpr ((hcast b n).mp hn)
    refine ⟨a, ?_⟩
    rw [← ha]
    exact ⟨mul_le_mul_of_nonneg_left (lowerReal_le_semanticValue x n) (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left (semanticValue_le_upperReal x n) (Nat.cast_nonneg _)⟩

theorem irrational_iff_rational_window (x : DkMath.Analysis.DkReal) :
    Irrational (semanticValue x) ↔
      ∀ b : ℕ, 0 < b → ∃ n : ℕ,
        ⌊(b : ℚ) * (x.interval n).hi⌋ < ⌈(b : ℚ) * (x.interval n).lo⌉ := by
  rw [irrational_iff_no_integer_multiple]
  exact ⟨fun h b hb => (not_integerMultiple_iff_rational_window x b).mp (h b hb),
    fun h b hb => (not_integerMultiple_iff_rational_window x b).mpr (h b hb)⟩

end DkMath.Analysis.DkReal
