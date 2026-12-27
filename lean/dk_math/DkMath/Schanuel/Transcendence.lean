/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Schanuel.ExponentialSum
import DkMath.Schanuel.Criteria

#print "file: DkMath.Schanuel.Transcendence"

/-!
# 内在的定数と個別超越性

整数係数の関係式を正の指数の和と非零定数項に分ける。
-/
noncomputable section
namespace DkMath.Schanuel
open CosmicFormula CosmicFormula.Rotation.CF2D Polynomial Finset

/-- 正の整数における指数値の整数線形結合は非零の整数にならない。 -/
theorem exp_nat_sum_ne_int (s : Finset ℕ) (w : ℕ → ℤ)
    (hs : ∀ i ∈ s, i ≠ 0) {a : ℤ} (ha : a ≠ 0) :
    ∑ i ∈ s, (w i : ℂ) * Complex.exp i ≠ (a : ℂ) := by
  refine exp_sum_ne_int s (fun i => i) w (fun i hi =>
    ⟨isAlgebraic_natCast i, Nat.cast_ne_zero.mpr (hs i hi)⟩) (d := 1) one_ne_zero ?_ ha
  intro g _ _
  refine ⟨∑ i ∈ s, w i * g.eval (i : ℤ), ?_⟩
  push_cast
  rw [one_pow, one_mul]
  apply sum_congr rfl
  intro i _
  have h := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (i : ℤ) g
  simpa using congrArg ((w i : ℂ) * ·) h

theorem transcendental_cexp_one : Transcendental ℚ (Complex.exp 1) := by
  intro ha
  obtain ⟨p, hp, he⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr ha).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_iff_ne_zero.mpr (Complex.exp_ne_zero _))
  let s := Finset.range (p.natDegree + 1)
  have h0 : 0 ∈ s := mem_range.mpr (Nat.succ_pos _)
  apply exp_nat_sum_ne_int (s.erase 0) p.coeff (fun _ h => (mem_erase.mp h).1)
    (neg_ne_zero.mpr hp)
  rw [aeval_eq_sum_range, ← add_sum_erase _ _ h0] at he
  rw [Int.cast_neg]
  simp only [zsmul_eq_mul, pow_zero, mul_one, ← Complex.exp_nat_mul] at he
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)

theorem transcendental_intrinsicE : Transcendental ℚ intrinsicE := by
  rw [intrinsicE_eq_exp_one]
  intro ha
  apply transcendental_cexp_one
  have h := ha.algHom (Complex.ofRealAm.restrictScalars ℚ)
  change IsAlgebraic ℚ (Real.exp 1 : ℂ) at h
  rwa [Complex.ofReal_exp, Complex.ofReal_one] at h

/-- e の超越性だけで最大欠損を除外できる。 -/
theorem defect_unitHalfTurn_le_one : expDefect unitHalfTurn ≤ 1 := by
  have hn : expDefect unitHalfTurn ≠ 2 := fun h =>
    transcendental_intrinsicE (defect_unitHalfTurn_eq_two_iff.mp h).1
  have := defect_unitHalfTurn_le_two
  omega

theorem defect_unitHalfTurn_eq_one_iff_dependent :
    expDefect unitHalfTurn = 1 ↔ ¬ AlgebraicIndependent ℚ ![intrinsicE, intrinsicPi] :=
  defect_unitHalfTurn_eq_one_iff (.inl transcendental_intrinsicE)

end DkMath.Schanuel
