/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelFamily

#print "file: DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelSurjective"

/-!
# 単位二乗和境界への全射性

半周で第一座標は 1 から −1 に移る。中間値の定理で第一座標を合わせてから、
二乗和保存により残った第二座標の符号を、位相反転で合わせる。
-/

noncomputable section
namespace DkMath.CosmicFormula.Rotation.CF2D

/-- 任意の第一座標を半周区間で実現できる。単調性は不要。 -/
theorem intrinsicPoint_core_surjOn :
    Set.SurjOn (fun t => (intrinsicPoint t).core) (Set.Icc 0 (1 / 2)) (Set.Icc (-1) 1) := by
  have h := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (continuous_vec_iff.mp continuous_intrinsicPoint).1.continuousOn
  have h₀ : intrinsicPoint 0 = Vec.one ℝ := congrArg UnitKernel.val intrinsicKernel_zero
  have h₂ : intrinsicPoint (1 / 2) = ⟨-1, 0⟩ := intrinsicKernel_half
  rw [h₀, h₂] at h
  exact h

/-- 符号を選んだ後の位相は絶対値が半周以下になる。 -/
theorem intrinsicKernel_exists_half (z : UnitKernel ℝ) :
    ∃ t : ℝ, |t| ≤ 1 / 2 ∧ intrinsicKernel t = z := by
  have hq := z.q2_eq_one
  unfold Vec.q2 at hq
  have hx : z.val.core ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg z.val.beam]
  obtain ⟨t, ⟨ht, ht'⟩, hc⟩ := intrinsicPoint_core_surjOn hx
  change (intrinsicPoint t).core = z.val.core at hc
  have h := intrinsicPoint_q2 t
  rw [Vec.q2, hc] at h
  have hb : (intrinsicPoint t).beam ^ 2 = z.val.beam ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with hb | hb
  · exact ⟨t, by rwa [abs_of_nonneg ht], UnitKernel.ext (congrArg₂ Vec.mk hc hb)⟩
  · refine ⟨-t, by rwa [abs_neg, abs_of_nonneg ht], ?_⟩
    rw [intrinsicKernel_neg]
    exact UnitKernel.ext (congrArg₂ Vec.mk hc (neg_eq_iff_eq_neg.mpr hb))

theorem intrinsicKernel_surjective : Function.Surjective intrinsicKernel := by
  intro z
  obtain ⟨t, _, ht⟩ := intrinsicKernel_exists_half z
  exact ⟨t, ht⟩

theorem range_intrinsicPoint :
    Set.range intrinsicPoint = {z : Vec ℝ | z.q2 = 1} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact intrinsicPoint_q2 t
  · intro hz
    obtain ⟨t, ht⟩ := intrinsicKernel_surjective ⟨z, hz⟩
    exact ⟨t, congrArg UnitKernel.val ht⟩

end DkMath.CosmicFormula.Rotation.CF2D
