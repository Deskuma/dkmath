/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.Tensor
import DkMath.CosmicFormula.CosmicFormulaLinear

#print "file: DkMath.CosmicFormula.Multilinear.Tensor"

/-! # 中心と半差のテンソル宇宙式

積の順序を保ったまま展開し、内積が消す反対称部分を別に抽出する。 -/

open TensorProduct InnerProductSpace
open scoped TensorProduct

namespace DkMath.CosmicFormulaLinear

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A C : V)

theorem stereo_left : M A C - D A C = A := by unfold M D; module
theorem stereo_right : M A C + D A C = C := by unfold M D; module

theorem stereo_inverse :
    M (A - C) (A + C) = A ∧ D (A - C) (A + C) = C := by
  unfold M D
  constructor <;> module

theorem stereo_matrices :
    let encode : Matrix (Fin 2) (Fin 2) ℝ := (1/2 : ℝ) • !![1,1;-1,1]
    let decode : Matrix (Fin 2) (Fin 2) ℝ := !![1,-1;1,1]
    encode * decode = 1 ∧ decode * encode = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem stereo_scalar (x u : ℝ) : M x (x + 2*u) = x + u ∧ D x (x + 2*u) = u := by
  simp only [M, D, smul_eq_mul]
  constructor <;> ring

def symPart := (1/2 : ℝ) • (A ⊗ₜ[ℝ] C + C ⊗ₜ[ℝ] A)

def altPart := (1/2 : ℝ) • (A ⊗ₜ[ℝ] C - C ⊗ₜ[ℝ] A)

theorem flip_sym : TensorProduct.comm ℝ V V (symPart A C) = symPart A C := by
  simp [symPart, add_comm]

theorem flip_alt : TensorProduct.comm ℝ V V (altPart A C) = -altPart A C := by
  simp [altPart, ← smul_neg, neg_sub]

theorem tensor_split : A ⊗ₜ[ℝ] C = symPart A C + altPart A C := by
  unfold symPart altPart
  module

theorem tensor_cosmic :
    M A C ⊗ₜ[ℝ] M A C = symPart A C + D A C ⊗ₜ[ℝ] D A C := by
  unfold M D symPart
  simp only [← smul_tmul', tmul_smul, add_tmul, tmul_add, sub_tmul, tmul_sub]
  module

theorem tensor_alternating :
    altPart A C = M A C ⊗ₜ[ℝ] D A C - D A C ⊗ₜ[ℝ] M A C := by
  unfold M D altPart
  simp only [← smul_tmul', tmul_smul, add_tmul, tmul_add, sub_tmul, tmul_sub]
  module

def contraction : V ⊗[ℝ] V →ₗ[ℝ] ℝ := TensorProduct.lift (innerₗ V)

@[simp] theorem contraction_pure : contraction (A ⊗ₜ[ℝ] C) = inner ℝ A C := rfl

theorem contract_sym : contraction (symPart A C) = inner ℝ A C := by
  simp only [symPart, map_smul, map_add, contraction_pure, smul_eq_mul, real_inner_comm C A]
  ring

theorem contract_alt : contraction (altPart A C) = 0 := by
  simp [altPart, real_inner_comm C A]

/-- 展開済みの内積公式を仮定せず、テンソル等式に縮約写像を適用する。 -/
theorem cosmic_formula_LA_of_tensor :
    ‖M A C‖^2 - inner ℝ A C = ‖D A C‖^2 := by
  have h := congrArg contraction (tensor_cosmic A C)
  rw [map_add, contract_sym, contraction_pure, contraction_pure,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  linarith

theorem stereo_det (a c : EuclideanSpace ℝ (Fin 2)) :
    Matrix.det !![a 0,c 0;a 1,c 1] =
      2 * Matrix.det !![M a c 0,D a c 0;M a c 1,D a c 1] := by
  simp [M, D, Matrix.det_fin_two]
  ring

/-- 直交する単位ベクトルでは、縮約で消えた成分が実際に非零である。 -/
theorem altPart_ne_zero (ha : ‖A‖ = 1) (hc : ‖C‖ = 1) (ho : inner ℝ A C = 0) :
    altPart A C ≠ 0 := by
  intro h
  have he := congrArg (TensorProduct.lid ℝ ℝ)
    (congrArg (TensorProduct.map (innerₗ V A) (innerₗ V C)) h)
  norm_num [altPart, real_inner_self_eq_norm_sq, ha, hc, ho, real_inner_comm C A] at he

/-- 内積とは別の縮約。テンソルを外積代数へ送り、反対称部分を読む。 -/
def wedgeMap : V ⊗[ℝ] V →ₗ[ℝ] ExteriorAlgebra ℝ V :=
  (LinearMap.mul' ℝ _).comp (TensorProduct.map (ExteriorAlgebra.ι ℝ) (ExteriorAlgebra.ι ℝ))

open ExteriorAlgebra

theorem wedge_pure : wedgeMap (A ⊗ₜ[ℝ] C) = ι ℝ A * ι ℝ C := rfl

theorem wedge_sym : wedgeMap (symPart A C) = 0 := by
  rw [symPart, map_smul, map_add, wedge_pure, wedge_pure, ι_add_mul_swap, smul_zero]

theorem stereo_wedge : ι ℝ A * ι ℝ C = (2 : ℝ) • (ι ℝ (M A C) * ι ℝ (D A C)) := by
  rw [← wedge_pure, tensor_split, map_add, wedge_sym, zero_add, tensor_alternating,
    map_sub, wedge_pure, wedge_pure, eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := ℝ) (M := V) (D A C) (M A C)),
    sub_neg_eq_add, two_smul]

end
end DkMath.CosmicFormulaLinear
