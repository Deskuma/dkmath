/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.EulerGamma.SondowPascal
import DkMath.EulerGamma.ReductionGrowth

#print "file: DkMath.EulerGamma.SondowTheorems"

/-! # Sondow の評価式を用いた無理数性判定

すべての正の添字で評価式の入力を内部で満たす。
-/
noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology

theorem sondow_evaluation (n : ℕ) (hn : 0 < n) :
    sondow n = n.centralBinom * eulerMascheroniConstant +
      log (sondowProduct n) / Nat.lcmUpto (2 * n) - harmonicForm n :=
  sondowIdentity_proved n hn

/-- 元の Sondow 判定。十分大きなすべての添字での一致。 -/
theorem gamma_rational_iff_eventually_fract :
    ¬ Irrational eulerMascheroniConstant ↔
      ∀ᶠ n in atTop, Int.fract (log (sondowProduct n)) = scaled n :=
  rational_iff_eventually_fract sondowIdentity_proved

theorem gamma_irrational_iff_frequently_ne :
    Irrational eulerMascheroniConstant ↔
      ∃ᶠ n in atTop, Int.fract (log (sondowProduct n)) ≠ scaled n :=
  irrational_iff_frequently_ne sondowIdentity_proved

theorem gamma_rational_iff_exists_fract :
    ¬ Irrational eulerMascheroniConstant ↔
      ∃ n : ℕ, 0 < n ∧ Int.fract (log (sondowProduct n)) = scaled n := by
  constructor
  · intro hr
    obtain ⟨n, he, hp⟩ := ((gamma_rational_iff_eventually_fract.mp hr).and
      (eventually_gt_atTop 0)).exists
    exact ⟨n, hp, he⟩
  · rintro ⟨n, hp, he⟩
    exact rational_of_fract_eq (sondowIdentity_proved n hp) he

theorem gamma_irrational_of_fract_not_tendsto_zero
    (h : ¬ Tendsto (fun n => Int.fract (log (sondowProduct n))) atTop (𝓝 0)) :
    Irrational eulerMascheroniConstant := by
  by_contra hi
  exact h (scaled_tendsto.congr' ((gamma_rational_iff_eventually_fract.mp hi).mono
    fun _ he => he.symm))

theorem gamma_irrational_of_frequently_fract_gt
    (h : ∃ᶠ n : ℕ in atTop, 16 / √((n : ℝ) + 1) < Int.fract (log (sondowProduct n))) :
    Irrational eulerMascheroniConstant := by
  apply gamma_irrational_iff_frequently_ne.mpr
  refine (h.and_eventually (eventually_gt_atTop 0)).mono ?_
  intro n hn
  exact (ne_of_gt (hn.1.trans_le' (scaled_bounds hn.2).2))

/-- 削減後の小数部分の一致から、候補既約分母の素数付値を読む。 -/
theorem gamma_reduced_fract_iff_carries {n : ℕ} (hn : 256 ≤ n)
    {r : ℚ} (hr : (r : ℝ) = eulerMascheroniConstant) :
    Int.fract (reducedLog n) = reducedScaled n ↔
      ∀ p : ℕ, p.Prime → padicValNat p r.den ≤
        padicValNat p (reducedScale n) + Lib.Cosmic.Gap.pascalCarries p (2 * n) n :=
  reduced_fract_iff_carries (sondowIdentity_proved n (by omega)) hn hr

theorem gamma_irrational_of_reduced_fract_gt
    (hm : ∀ b : ℕ, 0 < b → ∃ n : ℕ, 256 ≤ n ∧ b ∣ reducedMultiplier n ∧
      16 / (√((n : ℝ) + 1) * reductionFactor n) < Int.fract (reducedLog n)) :
    Irrational eulerMascheroniConstant :=
  irrational_of_reduced_fract_gt sondowIdentity_proved hm

theorem sondow_one :
    sondow 1 = 2 * eulerMascheroniConstant + 2 * log 2 - 5 / 2 := by
  rw [sondow_evaluation 1 (by decide), show sondowProduct 1 = 16 by decide +kernel,
    show harmonicForm 1 = 5 / 2 by decide +kernel,
    show Nat.lcmUpto 2 = 2 by decide +kernel]
  norm_num [Nat.centralBinom]
  rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, log_pow]
  ring

/-- Catalan 数の整数性から、削減しても n+1 は γ の倍率を割る。 -/
theorem succ_dvd_reducedMultiplier (n : ℕ) : n + 1 ∣ reducedMultiplier n :=
  dvd_mul_of_dvd_right (Nat.succ_dvd_centralBinom n) (reducedScale n)

theorem rational_of_reduced_fract_eq {n : ℕ} (hn : 0 < n)
    (he : Int.fract (reducedLog n) = reducedScaled n) :
    ¬ Irrational eulerMascheroniConstant := by
  obtain ⟨z, hz⟩ := reduced_form (sondowIdentity_proved n hn)
  rw [hz, Int.fract] at he
  intro hi
  have hp : 0 < reducedMultiplier n :=
    Nat.mul_pos (reducedScale_pos n) (Nat.centralBinom_pos n)
  apply (hi.natCast_mul hp.ne').ne_int (z - ⌊reducedLog n⌋)
  push_cast
  linarith

/-- 有理な候補分母 b について n+1 が b の倍数なら、削減後の判定も一致する。 -/
theorem reduced_fract_eq_on_progression {n : ℕ} (hn : 256 ≤ n)
    {r : ℚ} (hr : (r : ℝ) = eulerMascheroniConstant) (hd : r.den ∣ n + 1) :
    Int.fract (reducedLog n) = reducedScaled n :=
  (reduced_fract_iff (sondowIdentity_proved n (by omega)) hn hr).mpr
    (hd.trans (succ_dvd_reducedMultiplier n))

/-- 実効分母には、任意の候補分母に対して共終な一致の添字がある。 -/
theorem gamma_rational_iff_frequently_reduced_fract :
    ¬ Irrational eulerMascheroniConstant ↔
      ∃ᶠ n in atTop, 0 < n ∧ Int.fract (reducedLog n) = reducedScaled n := by
  constructor
  · intro hr
    unfold Irrational at hr
    obtain ⟨r, hr⟩ := not_not.mp hr
    rw [frequently_atTop]
    intro N
    let m := r.den * (N + 257)
    have hm : N + 257 ≤ m := by
      change N + 257 ≤ r.den * (N + 257)
      nth_rw 1 [← one_mul (N + 257)]
      exact Nat.mul_le_mul_right _ (show 1 ≤ r.den from r.den_pos)
    refine ⟨m - 1, by omega, by omega, ?_⟩
    apply reduced_fract_eq_on_progression (by omega) hr
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact dvd_mul_right _ _
  · intro h
    obtain ⟨n, hp, he⟩ := h.exists
    exact rational_of_reduced_fract_eq hp he

theorem gamma_rational_iff_exists_reduced_fract :
    ¬ Irrational eulerMascheroniConstant ↔
      ∃ n : ℕ, 0 < n ∧ Int.fract (reducedLog n) = reducedScaled n := by
  constructor
  · intro hr
    exact (gamma_rational_iff_frequently_reduced_fract.mp hr).exists
  · rintro ⟨n, hn, he⟩
    exact rational_of_reduced_fract_eq hn he

theorem gamma_irrational_iff_all_reduced_ne :
    Irrational eulerMascheroniConstant ↔
      ∀ n : ℕ, 0 < n → Int.fract (reducedLog n) ≠ reducedScaled n := by
  classical
  rw [← not_iff_not, gamma_rational_iff_exists_reduced_fract]
  simp

/-- A finite reduced-fraction mismatch rules out every rational candidate whose
    denominator divides the effective multiplier at this index. -/
theorem reduced_mismatch_excludes_denominator {n : ℕ} (hn : 256 ≤ n)
    (hm : Int.fract (reducedLog n) ≠ reducedScaled n)
    (r : ℚ) (hr : (r : ℝ) = eulerMascheroniConstant) :
    ¬ r.den ∣ reducedMultiplier n := by
  intro hd
  exact hm ((reduced_fract_iff (sondowIdentity_proved n (by omega)) hn hr).mpr hd)

/-- A canonical test index for each hypothetical rational denominator.
    Irrationality is equivalent to mismatching at every index 257*b - 1,
    with b ranging over positive natural numbers. This is a reduction of
    the quantifier domain, not a proof of irrationality. -/
theorem gamma_irrational_iff_denominator_diagonal :
    Irrational eulerMascheroniConstant ↔
      ∀ b : ℕ, 0 < b →
        Int.fract (reducedLog (257 * b - 1)) ≠
          reducedScaled (257 * b - 1) := by
  constructor
  · intro hi b hb
    exact (gamma_irrational_iff_all_reduced_ne.mp hi) _ (by omega)
  · intro hm
    by_contra hi
    unfold Irrational at hi
    obtain ⟨r, hr⟩ := not_not.mp hi
    have hn : 256 ≤ 257 * r.den - 1 := by
      have hden := r.den_pos
      omega
    have hdiv : r.den ∣ (257 * r.den - 1) + 1 := by
      have hpositive : 1 ≤ 257 * r.den := by
        have hden := r.den_pos
        omega
      rw [Nat.sub_add_cancel hpositive]
      exact ⟨257, by omega⟩
    exact hm r.den r.den_pos
      (reduced_fract_eq_on_progression hn hr hdiv)

end DkMath.EulerGamma
