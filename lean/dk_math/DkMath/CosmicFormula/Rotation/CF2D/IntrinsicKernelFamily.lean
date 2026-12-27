/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseCompletion
import DkMath.CosmicFormula.Rotation.CF2D.CFSinCos

#print "file: DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelFamily"

/-!
# 内在的な実数位相核族

二つの位相を独立に稠密集合から動かし、加法則の成立する集合の閉性を使う。
一周を 1 とする。半周で両座標が反転し、整数周で元に戻る。
-/

noncomputable section
namespace DkMath.CosmicFormula.Rotation.CF2D
open QuadrantUnitKernel SignedDyadic
attribute [local instance] Vec.t2Space

theorem Vec.continuous_star {X : Type*} [TopologicalSpace X] {f g : X → Vec ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (f x).star (g x) := by
  obtain ⟨hc, hb⟩ := continuous_vec_iff.mp hf
  obtain ⟨hc', hb'⟩ := continuous_vec_iff.mp hg
  exact continuous_vec_iff.mpr ⟨(hc.mul hc').sub (hb.mul hb'), (hc.mul hb').add (hb.mul hc')⟩

/-- 床関数に加法性を仮定せず、稠密な位相対から積の等式を延長する。 -/
theorem intrinsicPoint_add (s t : ℝ) :
    intrinsicPoint (s + t) = (intrinsicPoint s).star (intrinsicPoint t) := by
  refine signedDyadics_dense.induction_on₂ ?_ ?_ s t
  · exact isClosed_eq (continuous_intrinsicPoint.comp (continuous_fst.add continuous_snd))
      (Vec.continuous_star (continuous_intrinsicPoint.comp continuous_fst)
        (continuous_intrinsicPoint.comp continuous_snd))
  · intro a b
    change intrinsicPoint ((a + b : SignedDyadic) : ℝ) = _
    rw [intrinsicPoint_dyadic, intrinsicPoint_dyadic, intrinsicPoint_dyadic, dyadicKernel_add]
    rfl

theorem intrinsicKernel_zero : intrinsicKernel 0 = 1 :=
  (intrinsicKernel_dyadic 0).trans dyadicKernel_zero

/-- 一周を 1 とする連続実数核族。座標演算には既存の cfcos, cfsin を使う。 -/
def intrinsicKernelFamily : KernelFamily ℝ ℝ where
  kernel := intrinsicKernel
  map_zero := by rw [intrinsicKernel_zero]; rfl
  map_add := intrinsicPoint_add

theorem intrinsicKernel_add (s t : ℝ) :
    intrinsicKernel (s + t) = intrinsicKernel s * intrinsicKernel t :=
  intrinsicKernelFamily.kernel_add_star s t

theorem intrinsicKernel_neg (t : ℝ) : intrinsicKernel (-t) = (intrinsicKernel t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← intrinsicKernel_add, neg_add_cancel, intrinsicKernel_zero]

theorem intrinsicKernel_int (k : ℤ) : intrinsicKernel k = 1 := by
  have h : (k : ℝ) = (sample 0 (4 * k) : ℝ) := by
    simp [phaseAt, phaseCount]
  rw [h, intrinsicKernel_dyadic, dyadicKernel_int]

theorem intrinsicKernel_periodic : Function.Periodic intrinsicKernel 1 := by
  intro t
  have h : intrinsicKernel 1 = 1 := by simpa using intrinsicKernel_int 1
  rw [intrinsicKernel_add, h, mul_one]

theorem intrinsicKernel_quarter : (intrinsicKernel (1 / 4)).val = ⟨0, 1⟩ := by
  rw [show (1 / 4 : ℝ) = (sample 0 1 : ℝ) by norm_num [phaseAt, phaseCount],
    intrinsicKernel_dyadic, dyadicKernel_quarter]

theorem intrinsicKernel_half : (intrinsicKernel (1 / 2)).val = ⟨-1, 0⟩ := by
  rw [show (1 / 2 : ℝ) = (sample 0 2 : ℝ) by norm_num [phaseAt, phaseCount],
    intrinsicKernel_dyadic, dyadicKernel_half]

theorem intrinsicPoint_add_half (t : ℝ) :
    intrinsicPoint (t + 1 / 2) = ⟨-(intrinsicPoint t).core, -(intrinsicPoint t).beam⟩ := by
  have h : intrinsicPoint (1 / 2) = ⟨-1, 0⟩ := intrinsicKernel_half
  rw [intrinsicPoint_add, h]
  simp [Vec.star]

end DkMath.CosmicFormula.Rotation.CF2D
