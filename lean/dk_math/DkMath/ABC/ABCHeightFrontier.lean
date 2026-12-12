/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ABCFiniteException
import DkMath.ABC.GNUniformCalibration

/-! 出力の高さで切る ABC と、固定した指数の上界が失敗するための必要十分条件。 -/
namespace DkMath.ABC

/-- 出力 c が十分大きい全ての正の三つ組で radical の対数に下限を課す。 -/
def ABCHeightFrontier : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∃ N : ℕ, ∀ T : Triple, 0 < T.a → 0 < T.b →
    N ≤ T.c → (1 - η) * Real.log T.c ≤ T.radLog

/-- 高さの下限に反することと、内在的な指数が閾値を超えることの対応。 -/
theorem Triple.height_lt_iff_epsilon_exception (T : Triple) (ha : 0 < T.a) (hb : 0 < T.b)
    {η : ℝ} (hη : η < 1) :
    T.radLog < (1 - η) * Real.log T.c ↔ η / (1 - η) < T.abcEpsilon := by
  have hr : 0 < T.radLog := T.log_rad_abc_pos ha hb
  rw [Triple.abcEpsilon, lt_div_iff₀ hr, div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.mpr hη)]
  change _ ↔ η * T.radLog < (Real.log (T.c : ℝ) - T.radLog) * (1 - η)
  constructor <;> intro h <;> linarith

theorem abcConjecture_iff_heightFrontier : ABCConjecture ↔ ABCHeightFrontier := by
  rw [abcConjecture_iff_finite_epsilonExceptions]
  constructor
  · intro h η hη hη'
    have hf := h (η / (1 - η)) (div_pos hη (sub_pos.mpr hη'))
    obtain ⟨N, hN⟩ := (hf.image Triple.c).bddAbove
    refine ⟨N + 1, fun T ha hb hc => le_of_not_gt fun hbad => ?_⟩
    have hex := (T.height_lt_iff_epsilon_exception ha hb hη').mp hbad
    exact Nat.not_succ_le_self N (hc.trans (hN ⟨T, ⟨ha, hb, hex⟩, rfl⟩))
  · intro h δ hδ
    let η := δ / (1 + δ)
    have hd : 0 < 1 + δ := by positivity
    have hη : 0 < η := div_pos hδ hd
    have hη' : η < 1 := (div_lt_one hd).mpr (by linarith)
    have he : η / (1 - η) = δ := by
      apply (div_eq_iff (sub_pos.mpr hη').ne').mpr
      dsimp [η]
      field_simp
      ring
    obtain ⟨N, hN⟩ := h η hη hη'
    apply finite_triples_of_c_bound N
    rintro T ⟨ha, hb, hexc⟩
    by_contra! hc
    have hbad := (T.height_lt_iff_epsilon_exception ha hb hη').mpr (he.symm ▸ hexc)
    exact (hN T ha hb hc.le).not_gt hbad

/-- 実数値関数が上に非有界なら、高さが有界な部分を除いても上に非有界である。 -/
private theorem failure_iff_high_witnesses (f : Triple → ℝ) :
    (¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Triple, 0 < T.a → 0 < T.b → f T ≤ C) ↔
      ∀ (B : ℝ) (N : ℕ), ∃ T : Triple, 0 < T.a ∧ 0 < T.b ∧ N ≤ T.c ∧ B < f T := by
  constructor
  · intro h B N
    have hf : {T : Triple | T.c ≤ N}.Finite := finite_triples_of_c_bound N (fun _ ht => ht)
    obtain ⟨D, hD⟩ := (hf.image f).bddAbove
    by_contra! hbad
    apply h
    refine ⟨max 0 (max B D), le_max_left _ _, fun T ha hb => ?_⟩
    apply le_max_of_le_right
    rcases le_total N T.c with hc | hc
    · exact le_max_of_le_left (hbad T ha hb hc)
    · exact le_max_of_le_right (hD ⟨T, hc, rfl⟩)
  · rintro h ⟨C, _, hC⟩
    obtain ⟨T, ha, hb, _, hgt⟩ := h C 0
    exact (hC T ha hb).not_gt hgt

theorem not_abcBoundAt_iff_high_gap (ε : ℝ) :
    ¬ ABCBoundAt ε ↔ ∀ (B : ℝ) (N : ℕ), ∃ T : Triple, 0 < T.a ∧ 0 < T.b ∧
      N ≤ T.c ∧ B < T.abcGap - ε * T.radLog := by
  rw [abcBoundAt_iff_gap, ABCGapBoundAt]
  simpa only [sub_le_iff_le_add'] using
    failure_iff_high_witnesses (fun T => T.abcGap - ε * T.radLog)

theorem not_abcBoundAt_iff_unbounded_gap (ε : ℝ) :
    ¬ ABCBoundAt ε ↔ ∀ B : ℝ, ∃ T : Triple, 0 < T.a ∧ 0 < T.b ∧
      B < T.abcGap - ε * T.radLog := by
  constructor
  · intro h B
    obtain ⟨T, ha, hb, _, hT⟩ := (not_abcBoundAt_iff_high_gap ε).mp h B 0
    exact ⟨T, ha, hb, hT⟩
  · intro h habc
    obtain ⟨C, _, hC⟩ := (abcBoundAt_iff_gap ε).mp habc
    obtain ⟨T, ha, hb, hgt⟩ := h C
    linarith [hC T ha hb]

theorem not_abcBoundAt_iff_high_cubic_residual (ε : ℝ) :
    ¬ ABCBoundAt ε ↔ ∀ (B : ℝ) (N : ℕ), ∃ T : Triple, 0 < T.a ∧ 0 < T.b ∧
      N ≤ T.c ∧ B < GNCalibrationResidual T 3 (2 * (1 + ε)) := by
  rw [abcBoundAt_iff_GNCalibrationBoundAt Nat.prime_three (by decide), GNCalibrationBoundAt]
  norm_num only [show 3 - 1 = (2 : ℕ) by decide, Nat.cast_ofNat]
  exact failure_iff_high_witnesses (fun T => GNCalibrationResidual T 3 (2 * (1 + ε)))

end DkMath.ABC
