/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelPeriod
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelSurjective

#print "file: DkMath.CosmicFormula.Rotation.CF2D.IntrinsicArgument"

/-!
# 周期商と単位核の同相写像

一周を 1 とする商で位相の重複を除き、コンパクト性から連続な逆写像を得る。
偏角は商の点なので、継ぎ目で実数代表を選択する必要がない。
-/

noncomputable section
namespace DkMath.CosmicFormula.Rotation.CF2D

/-- 単位核の位相は、その二座標の位相から誘導する。 -/
instance UnitKernel.instTopologicalSpace {R : Type*} [Semiring R] [TopologicalSpace R] :
    TopologicalSpace (UnitKernel R) :=
  TopologicalSpace.induced UnitKernel.val inferInstance

theorem UnitKernel.continuous_val : Continuous (UnitKernel.val : UnitKernel ℝ → Vec ℝ) :=
  continuous_induced_dom

instance UnitKernel.instT2Space : T2Space (UnitKernel ℝ) := by
  let _ := Vec.t2Space
  have h : Function.Injective (UnitKernel.val : UnitKernel ℝ → Vec ℝ) :=
    fun _ _ he => UnitKernel.ext he
  exact h.isEmbedding_induced.t2Space

theorem continuous_intrinsicKernel : Continuous intrinsicKernel :=
  continuous_induced_rng.mpr continuous_intrinsicPoint

/-- 実数位相を整数周回で割った空間。 -/
abbrev IntrinsicPhase := AddCircle (1 : ℝ)

theorem intrinsicKernel_eq_iff_phase (a b : ℝ) :
    intrinsicKernel a = intrinsicKernel b ↔ (a : IntrinsicPhase) = b := by
  rw [intrinsicKernel_eq_iff, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, eq_comm (a := a - b)]

/-- 周期 1 による商写像の降下。 -/
def intrinsicPhaseKernel : IntrinsicPhase → UnitKernel ℝ := intrinsicKernel_periodic.lift

@[simp] theorem intrinsicPhaseKernel_coe (t : ℝ) :
    intrinsicPhaseKernel t = intrinsicKernel t := rfl

theorem continuous_intrinsicPhaseKernel : Continuous intrinsicPhaseKernel := by
  exact continuous_coinduced_dom.mpr continuous_intrinsicKernel

theorem intrinsicPhaseKernel_bijective : Function.Bijective intrinsicPhaseKernel := by
  constructor
  · intro a b
    induction a using QuotientAddGroup.induction_on with
    | _ a =>
      induction b using QuotientAddGroup.induction_on with
      | _ b => exact (intrinsicKernel_eq_iff_phase a b).mp
  · intro z
    obtain ⟨t, rfl⟩ := intrinsicKernel_surjective z
    exact ⟨t, rfl⟩

/-- コンパクトな周期商から Hausdorff な単位境界への連続全単射。 -/
def intrinsicPhaseHomeomorph : IntrinsicPhase ≃ₜ UnitKernel ℝ :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective intrinsicPhaseKernel intrinsicPhaseKernel_bijective)
    continuous_intrinsicPhaseKernel

/-- 単位状態から得られる一意な偏角。単位は周回数で、値は整数周を法とする。 -/
def intrinsicArgument : UnitKernel ℝ → IntrinsicPhase := intrinsicPhaseHomeomorph.symm

theorem continuous_intrinsicArgument : Continuous intrinsicArgument :=
  intrinsicPhaseHomeomorph.symm.continuous

@[simp] theorem intrinsicPhaseKernel_argument (z : UnitKernel ℝ) :
    intrinsicPhaseKernel (intrinsicArgument z) = z :=
  intrinsicPhaseHomeomorph.apply_symm_apply z

@[simp] theorem intrinsicArgument_phaseKernel (a : IntrinsicPhase) :
    intrinsicArgument (intrinsicPhaseKernel a) = a :=
  intrinsicPhaseHomeomorph.symm_apply_apply a

@[simp] theorem intrinsicArgument_kernel (t : ℝ) :
    intrinsicArgument (intrinsicKernel t) = (t : IntrinsicPhase) :=
  intrinsicArgument_phaseKernel t

theorem intrinsicArgument_mul (z w : UnitKernel ℝ) :
    intrinsicArgument (z * w) = intrinsicArgument z + intrinsicArgument w := by
  obtain ⟨s, rfl⟩ := intrinsicKernel_surjective z
  obtain ⟨t, rfl⟩ := intrinsicKernel_surjective w
  rw [← intrinsicKernel_add, intrinsicArgument_kernel, intrinsicArgument_kernel,
    intrinsicArgument_kernel, AddCircle.coe_add]

theorem intrinsicArgument_inv (z : UnitKernel ℝ) :
    intrinsicArgument z⁻¹ = -intrinsicArgument z := by
  obtain ⟨t, rfl⟩ := intrinsicKernel_surjective z
  rw [← intrinsicKernel_neg, intrinsicArgument_kernel, intrinsicArgument_kernel, AddCircle.coe_neg]

end DkMath.CosmicFormula.Rotation.CF2D
