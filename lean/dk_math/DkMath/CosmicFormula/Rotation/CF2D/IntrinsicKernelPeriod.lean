/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelFamily

#print "file: DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelPeriod"

/-!
# 弦長評価の最適性と実数位相核の最小正周期

各段階の一辺から任意の Lipschitz 定数の下界を得る。一方、半周点と
恒等核との距離は 2 なので、周期の整数倍が半周点に近づく度合いに制限がある。
-/

noncomputable section
namespace DkMath.CosmicFormula.Rotation.CF2D
open QuadrantUnitKernel SignedDyadic

/-- 弦長と位相差の比は、一辺を取るだけで次の面積近似の二倍になる。 -/
theorem intrinsicPoint_step_ratio (n : ℕ) :
    phaseCount n * (intrinsicPoint (1 / phaseCount n)).d₂ (intrinsicPoint 0) =
      2 * areaApprox (n + 1) := by
  have h₁ : intrinsicKernel (1 / phaseCount n) = (sequence n).kernel := by
    rw [show 1 / phaseCount n = (sample n 1 : ℝ) by simp [phaseAt],
      intrinsicKernel_dyadic, dyadicKernel_sample, zpow_one]
  change phaseCount n * (intrinsicKernel _).val.d₂ (intrinsicKernel 0).val = _
  rw [h₁, intrinsicKernel_zero]
  exact phaseCount_mul_stepChord n

/-- 標準の積距離とは区別して、弦長に関する最良定数を確定する。 -/
theorem intrinsicPoint_optimal_lipschitz :
    IsLeast {C : ℝ | ∀ s t : ℝ, (intrinsicPoint s).d₂ (intrinsicPoint t) ≤ C * |s - t|}
      (2 * intrinsicPi) := by
  refine ⟨intrinsicPoint_bound_intrinsicPi, ?_⟩
  intro C hC
  suffices intrinsicPi ≤ C / 2 by linarith
  apply csSup_le (Set.range_nonempty areaApprox)
  rintro _ ⟨n, rfl⟩
  refine (areaApprox_monotone (Nat.le_succ n)).trans ?_
  have hp := phaseCount_pos n
  have h := hC (1 / phaseCount n) 0
  rw [sub_zero, abs_of_pos (by positivity), ← mul_div_assoc, mul_one, le_div_iff₀ hp,
    mul_comm, intrinsicPoint_step_ratio] at h
  linarith

theorem intrinsicKernel_periodic_iff (p : ℝ) :
    Function.Periodic intrinsicKernel p ↔ intrinsicKernel p = 1 := by
  constructor
  · intro h
    simpa only [zero_add, intrinsicKernel_zero] using h 0
  · intro h t
    rw [intrinsicKernel_add, h, mul_one]

/-- 半周点に最も近い周期の整数倍を選ぶと、正周期は少なくとも半周ある。 -/
private theorem half_le_of_periodic {p : ℝ} (hp : 0 < p)
    (h : Function.Periodic intrinsicKernel p) : 1 / 2 ≤ p := by
  let k := round ((1 / 2 : ℝ) / p)
  have hk : intrinsicKernel (k * p) = 1 := by
    simpa only [zsmul_eq_mul, intrinsicKernel_zero] using h.zsmul_eq k
  have hnear : |1 / 2 - (k : ℝ) * p| ≤ 1 / 2 * p := by
    rw [show (1 / 2 : ℝ) - k * p = (1 / 2 / p - k) * p by field_simp,
      abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right (abs_sub_round _) hp.le
  have hdist := intrinsicPoint_bound (1 / 2) (k * p)
  change (intrinsicKernel (1 / 2)).val.d₂ (intrinsicKernel (k * p)).val ≤ _ at hdist
  rw [intrinsicKernel_half, hk] at hdist
  have hd : (Vec.mk (-1 : ℝ) 0).d₂ (1 : UnitKernel ℝ).val = 2 := by
    change Real.sqrt (((-1 : ℝ) - 1) ^ 2 + (0 - 0) ^ 2) = 2
    norm_num
  rw [hd] at hdist
  linarith

/-- 正の位相が一周未満なら恒等核に戻らない。 -/
theorem intrinsicKernel_ne_one_of_pos_of_lt {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    intrinsicKernel t ≠ 1 := by
  intro ht
  have h := (intrinsicKernel_periodic_iff t).mpr ht
  have h₁ := half_le_of_periodic ht₀ h
  have h₂ := half_le_of_periodic (sub_pos.mpr ht₁) (intrinsicKernel_periodic.sub_period h)
  rw [show t = 1 / 2 by linarith] at ht
  have he := congrArg (fun z : UnitKernel ℝ => z.val.core) ht
  rw [intrinsicKernel_half] at he
  exact (by norm_num : (-1 : ℝ) ≠ 1) he

theorem intrinsicKernel_least_period :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic intrinsicKernel p} 1 := by
  refine ⟨⟨zero_lt_one, intrinsicKernel_periodic⟩, ?_⟩
  rintro p ⟨hp, h⟩
  exact le_of_not_gt fun hlt =>
    intrinsicKernel_ne_one_of_pos_of_lt hp hlt ((intrinsicKernel_periodic_iff p).mp h)

/-- 床関数で周回を除くと、恒等核の逆像はちょうど整数全体になる。 -/
theorem intrinsicKernel_eq_one_iff (t : ℝ) :
    intrinsicKernel t = 1 ↔ ∃ k : ℤ, t = (k : ℝ) := by
  constructor
  · intro ht
    refine ⟨⌊t⌋, (Int.floor_le t).eq_or_lt.elim Eq.symm fun h => ?_⟩
    exfalso
    apply intrinsicKernel_ne_one_of_pos_of_lt (sub_pos.mpr h)
      (by linarith [Int.lt_floor_add_one t])
    rw [sub_eq_add_neg, intrinsicKernel_add, intrinsicKernel_neg, intrinsicKernel_int, ht,
      inv_one, one_mul]
  · rintro ⟨k, rfl⟩
    exact intrinsicKernel_int k

theorem intrinsicKernel_eq_iff (s t : ℝ) :
    intrinsicKernel s = intrinsicKernel t ↔ ∃ k : ℤ, s - t = (k : ℝ) := by
  rw [← intrinsicKernel_eq_one_iff, sub_eq_add_neg, intrinsicKernel_add,
    intrinsicKernel_neg, mul_inv_eq_one]

end DkMath.CosmicFormula.Rotation.CF2D
