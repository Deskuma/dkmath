/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.GNExcessCubicResearchFrontier
import DkMath.ABC.GNExcessCubicShellParameterBounds

/-! 三次 GN の b = 1 切片。全重複部分 m を一回ずつ数える。 -/
namespace DkMath.ABC

/-- 殻は長さ D の区間にあり、正の入力の像でもある。 -/
theorem cubicShellCount_le_min (X D : ℕ) :
    GNExcessCubicRealizedLargeModulusShellCount X D ≤ min X D := by
  apply le_min
  · apply (GNExcessCubicRealizedLargeModulusShellCount_le_witnessCount X D).trans
    have hs : GNExcessCubicRealizedLargeModulusShellWitnessSpace X D ⊆ Finset.Icc 1 X :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    simpa [GNExcessCubicRealizedLargeModulusShellWitnessCount, Nat.card_Icc] using
      Finset.card_le_card hs
  · have hs : GNExcessCubicRealizedLargeModulusShell X D ⊆ Finset.Ico D (2 * D) := by
      intro m hm
      exact Finset.mem_Ico.mpr (mem_GNExcessCubicRealizedLargeModulusShell_iff.mp hm).2
    apply (Finset.card_le_card hs).trans
    rw [Nat.card_Ico]
    omega

/-- 実現した dyadic 添字上で各殻の左端を重みとした和。 -/
noncomputable def cubicShellLowerMoment (X : ℕ) : ℝ :=
  ∑ k ∈ GNExcessCubicRealizedLargeDyadicIndexSpace X,
    (GNExcessCubicRealizedLargeModulusShellCount X (2 ^ k) : ℝ) *
      ((2 ^ k : ℕ) : ℝ) ^ (3 / 8 : ℝ)

/-- 左端重みの和と全重複部分の moment の間で失う因子は高々 2^(3/8)。 -/
theorem cubicShellMoment_comparison (X : ℕ) :
    cubicShellLowerMoment X ≤ GNExcessCubicRealizedLargeModulusMoment X ∧
    GNExcessCubicRealizedLargeModulusMoment X ≤ (2 : ℝ) ^ (3 / 8 : ℝ) *
      cubicShellLowerMoment X := by
  rw [GNExcessCubicRealizedLargeModulusMoment_eq_sum_dyadicShellMoments,
    cubicShellLowerMoment, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun k _ =>
      GNExcessCubicRealizedLargeModulusShell_card_mul_lowerWeight_le_moment X (2 ^ k)
  · apply Finset.sum_le_sum
    intro k _
    apply (GNExcessCubicRealizedLargeModulusShell_moment_le_card_mul_upperWeight X (2 ^ k)).trans
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
    exact le_of_eq (mul_left_comm _ _ _)

/-- この区間の素数族は a = 0 を含めて全過剰付値を捉える。 -/
theorem cubic_interval_mass_eq_valuationExcess {X a : ℕ} (ha : a ∈ Finset.Icc 0 X) :
    GNExcessMassAt (GNNonExceptionalIntervalPrimeFamily 3 1 X) 3 1 a =
      GNValuationExcess 3 a 1 := by
  let T : Triple := ⟨a, 1, a + 1, rfl, Nat.coprime_one_right a⟩
  have hex : GNExceptionalValuationExcess 3 a 1 = 0 :=
    T.GNExceptionalValuationExcess_eq_zero_of_oddPrime Nat.prime_three (by decide)
  rw [GNValuationExcess_eq_exceptional_add_nonExceptional, hex, zero_add,
    GNNonExceptionalValuationExcess_eq_log_sqTail, GNExcessMassAt_eq_activeProfileMass rfl]
  exact GNExcessActiveProfileMass_target_eq_log_sqTail Nat.prime_three Nat.zero_lt_one ha
    (Nat.coprime_one_right a)

/-- Pell 点では二次式の 1/3 がそのまま全重複部分になり、実現した大きな殻に入る。 -/
theorem exists_large_cubic_pell_shell (B : ℕ) :
    ∃ a z : ℕ, B < a ∧ 4 ≤ a ∧ a ^ 2 + 3 * a + 3 = 3 * z ^ 2 ∧
      GNNonExceptionalRepeatedPart 3 a 1 = z ^ 2 ∧
      a ^ 2 ≤ 3 * z ^ 2 ∧ z ^ 2 ∈ GNExcessCubicRealizedLargeModulusSpace a ∧
      0 < GNExcessCubicRealizedLargeModulusShellCount a (2 ^ Nat.log 2 (z ^ 2)) := by
  let n := B + 4
  let a := (GNCubicComplementPell n).1
  let z := (GNCubicComplementPell n).2
  have ha : B + 4 ≤ a := GNCubicComplementPell_strictMono.id_le n
  have he : a ^ 2 + 3 * a + 3 = 3 * z ^ 2 := (GNCubicComplementPell_invariant n).1
  have hm : GNNonExceptionalRepeatedPart 3 a 1 = z ^ 2 := GNCubicComplementPell_repeatedPart n
  clear_value a z
  have hlarge : a + 1 < z ^ 2 := by nlinarith
  have hmem := mem_GNExcessCubicRealizedLargeModulusSpace_of_fullRepeatedPart
    (X := a) (a := a) (M := z ^ 2) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩) hm hlarge
  obtain ⟨hl, hu⟩ := GNExcessCubicRealizedLargeModulus_dyadic_bounds hmem
  rw [pow_succ 2 (Nat.log 2 (z ^ 2)), Nat.mul_comm (2 ^ Nat.log 2 (z ^ 2)) 2] at hu
  refine ⟨a, z, by omega, by omega, he, hm, by omega, hmem, ?_⟩
  exact Finset.card_pos.mpr ⟨z ^ 2,
    mem_GNExcessCubicRealizedLargeModulusShell_iff.mpr ⟨hmem, hl, hu⟩⟩

end DkMath.ABC
