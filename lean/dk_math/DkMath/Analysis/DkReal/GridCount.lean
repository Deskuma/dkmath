/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Analysis.DkReal.IntegerGrid
import DkMath.Lib.NumberTheory.FareyGap

#print "file: DkMath.Analysis.DkReal.GridCount"

namespace DkMath.Analysis.DkReal
open Lib.NumberTheory
variable (x : DkMath.Analysis.DkReal)

/-- 閉区間内の整数を両端込みで数える。 -/
def gridCount (q n : ℕ) : ℕ :=
  (⌊(q : ℚ) * (x.interval n).hi⌋ - ⌈(q : ℚ) * (x.interval n).lo⌉ + 1).toNat

theorem gridCount_zero_iff (q n : ℕ) :
    gridCount x q n = 0 ↔
      ⌊(q : ℚ) * (x.interval n).hi⌋ < ⌈(q : ℚ) * (x.interval n).lo⌉ := by
  unfold gridCount
  omega

theorem gridCount_antitone (q : ℕ) : Antitone (gridCount x q) := by
  intro n m h
  have hl := Int.ceil_mono (mul_le_mul_of_nonneg_left (x.lo_mono h) (Nat.cast_nonneg q))
  have hu := Int.floor_mono (mul_le_mul_of_nonneg_left (x.hi_antitone h) (Nat.cast_nonneg q))
  unfold gridCount
  omega

/-- 最初の排除深度。存在が未確定の分母には値を割り当てない。 -/
def FirstExclusion (q n : ℕ) : Prop := IsLeast {m | gridCount x q m = 0} n

theorem firstExclusion_iff (q : ℕ) :
    (∃ n, FirstExclusion x q n) ↔ ¬ IntegerMultiple q (semanticValue x) := by
  rw [not_integerMultiple_iff_rational_window]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (gridCount_zero_iff x q n).mp hn.1⟩
  · intro h
    have he : ∃ m, gridCount x q m = 0 := by
      simpa only [gridCount_zero_iff] using h
    exact ⟨Nat.find he, Nat.find_spec he, fun _ hm => Nat.find_min' he hm⟩

/-- 有限個の分母を一つの観測深度で同時に排除する。 -/
theorem common_depth_iff (B : ℕ) :
    (∃ n, ∀ q : ℕ, 0 < q → q ≤ B → gridCount x q n = 0) ↔
      ∀ q : ℕ, 0 < q → q ≤ B → ¬ IntegerMultiple q (semanticValue x) := by
  constructor
  · rintro ⟨n, h⟩ q hq hb
    exact (not_integerMultiple_iff_rational_window x q).mpr
      ⟨n, (gridCount_zero_iff x q n).mp (h q hq hb)⟩
  · induction B with
    | zero => exact fun _ => ⟨0, fun q hq hb => by omega⟩
    | succ B ih =>
      intro h
      obtain ⟨n, hn⟩ := ih (fun q hq hb => h q hq (by omega))
      obtain ⟨m, hm⟩ := (firstExclusion_iff x (B + 1)).mpr (h _ (by omega) le_rfl)
      refine ⟨max n m, ?_⟩
      intro q hq hb
      rcases Nat.eq_or_lt_of_le hb with rfl | ht
      · exact Nat.eq_zero_of_le_zero ((gridCount_antitone x _ (le_max_right n m)).trans
          (Nat.le_of_eq hm.1))
      · exact Nat.eq_zero_of_le_zero ((gridCount_antitone x _ (le_max_left n m)).trans
          (Nat.le_of_eq (hn q hq (by omega))))

theorem irrational_iff_common_depth :
    Irrational (semanticValue x) ↔
      ∀ B : ℕ, ∃ n, ∀ q : ℕ, 0 < q → q ≤ B → gridCount x q n = 0 := by
  simp only [common_depth_iff, irrational_iff_no_integer_multiple]
  exact ⟨fun h _ q hq _ => h q hq, fun h q hq => h q q hq le_rfl⟩

theorem common_depth_of_farey {w : FareyWindow} (hi : w.Inside (semanticValue x)) :
    ∃ n, ∀ q : ℕ, 0 < q → q ≤ w.b + w.d - 1 → gridCount x q n = 0 := by
  apply (common_depth_iff x _).mpr
  intro q hq hb hm
  have := w.denominator_lower _ hq hi hm
  omega

end DkMath.Analysis.DkReal
