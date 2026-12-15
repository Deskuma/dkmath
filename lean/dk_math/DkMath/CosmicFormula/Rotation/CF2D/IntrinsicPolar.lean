/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Rotation.CF2D.RealSquareMass
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicArgument

#print "file: DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPolar"

/-!
# 非零実二座標の内在的な極座標

原点を除くと二乗和の平方根は正であり、逆数倍で単位核が得られる。
正の半径と整数周を法とする偏角から、元の状態を連続に復元できる。
-/

noncomputable section
namespace DkMath.CosmicFormula.Rotation.CF2D

abbrev NonzeroState := {z : Vec ℝ // z ≠ ⟨0, 0⟩}

namespace NonzeroState

/-- 正の半径。原点を除く条件によって正値が保証される。 -/
def radius (z : NonzeroState) : Set.Ioi (0 : ℝ) :=
  ⟨Real.sqrt z.val.q2, Real.sqrt_pos.mpr ((Vec.q2_pos_iff_ne_zero _).mpr z.property)⟩

theorem radius_sq (z : NonzeroState) : (z.radius : ℝ) ^ 2 = z.val.q2 :=
  Real.sq_sqrt (Vec.q2_nonneg _)

/-- 半径の逆数倍で単位二乗和の核を抽出する。 -/
def direction (z : NonzeroState) : UnitKernel ℝ where
  val := ⟨(z.radius : ℝ)⁻¹ * z.val.core, (z.radius : ℝ)⁻¹ * z.val.beam⟩
  q2_eq_one := by
    rw [Vec.q2_scale, ← radius_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ z.radius.property.ne')]

def argument (z : NonzeroState) : IntrinsicPhase := intrinsicArgument z.direction

theorem continuous_radius : Continuous radius := by
  obtain ⟨hc, hb⟩ := continuous_vec_iff.mp
    (continuous_subtype_val : Continuous (fun z : NonzeroState => z.val))
  exact (Real.continuous_sqrt.comp ((hc.pow 2).add (hb.pow 2))).subtype_mk _

theorem continuous_direction : Continuous direction := by
  obtain ⟨hc, hb⟩ := continuous_vec_iff.mp
    (continuous_subtype_val : Continuous (fun z : NonzeroState => z.val))
  have hr := (continuous_subtype_val.comp continuous_radius).inv₀
    (fun z => z.radius.property.ne')
  exact continuous_induced_rng.mpr (continuous_vec_iff.mpr ⟨hr.mul hc, hr.mul hb⟩)

theorem continuous_argument : Continuous argument :=
  continuous_intrinsicArgument.comp continuous_direction

/-- 正の半径と周期商の点から非零状態を組み立てる。 -/
def ofPolar (r : Set.Ioi (0 : ℝ)) (a : IntrinsicPhase) : NonzeroState :=
  ⟨⟨r.val * (intrinsicPhaseKernel a).val.core, r.val * (intrinsicPhaseKernel a).val.beam⟩, by
    apply (Vec.q2_pos_iff_ne_zero _).mp
    rw [Vec.q2_scale, UnitKernel.coe_q2, mul_one]
    exact pow_pos r.property _⟩

@[simp] theorem radius_ofPolar (r : Set.Ioi (0 : ℝ)) (a : IntrinsicPhase) :
    (ofPolar r a).radius = r := by
  apply Subtype.ext
  change Real.sqrt (Vec.q2 (Vec.mk _ _)) = r.val
  rw [Vec.q2_scale, UnitKernel.coe_q2, mul_one, Real.sqrt_sq r.property.le]

@[simp] theorem direction_ofPolar (r : Set.Ioi (0 : ℝ)) (a : IntrinsicPhase) :
    (ofPolar r a).direction = intrinsicPhaseKernel a := by
  apply UnitKernel.ext
  simp only [direction, radius_ofPolar]
  simp only [ofPolar]
  exact congrArg₂ Vec.mk (inv_mul_cancel_left₀ r.property.ne' _)
    (inv_mul_cancel_left₀ r.property.ne' _)

@[simp] theorem argument_ofPolar (r : Set.Ioi (0 : ℝ)) (a : IntrinsicPhase) :
    (ofPolar r a).argument = a := by
  rw [argument, direction_ofPolar, intrinsicArgument_phaseKernel]

@[simp] theorem ofPolar_radius_argument (z : NonzeroState) :
    ofPolar z.radius z.argument = z := by
  apply Subtype.ext
  simp only [ofPolar, argument, intrinsicPhaseKernel_argument, direction]
  exact congrArg₂ Vec.mk (mul_inv_cancel_left₀ z.radius.property.ne' _)
    (mul_inv_cancel_left₀ z.radius.property.ne' _)

theorem continuous_ofPolar :
    Continuous (fun p : Set.Ioi (0 : ℝ) × IntrinsicPhase => ofPolar p.1 p.2) := by
  have hr : Continuous (fun p : Set.Ioi (0 : ℝ) × IntrinsicPhase => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  obtain ⟨hc, hb⟩ := continuous_vec_iff.mp
    (UnitKernel.continuous_val.comp (continuous_intrinsicPhaseKernel.comp
      (continuous_snd : Continuous (Prod.snd : Set.Ioi (0 : ℝ) × IntrinsicPhase → _))))
  exact (continuous_vec_iff.mpr ⟨hr.mul hc, hr.mul hb⟩).subtype_mk _

end NonzeroState

/-- 原点を除いた実二座標と、正の半径・周期商の直積との同相写像。 -/
def intrinsicPolarHomeomorph : NonzeroState ≃ₜ Set.Ioi (0 : ℝ) × IntrinsicPhase where
  toFun z := (z.radius, z.argument)
  invFun p := NonzeroState.ofPolar p.1 p.2
  left_inv := NonzeroState.ofPolar_radius_argument
  right_inv _ := Prod.ext (NonzeroState.radius_ofPolar _ _) (NonzeroState.argument_ofPolar _ _)
  continuous_toFun := NonzeroState.continuous_radius.prodMk NonzeroState.continuous_argument
  continuous_invFun := NonzeroState.continuous_ofPolar

end DkMath.CosmicFormula.Rotation.CF2D
