/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Rotation.CF2D.Basic

#print "file: DkMath.CosmicFormula.Rotation.CF2D.Bridge.Matrix"

/-! # 共役積が同時に記録する内積と行列式 -/

open Matrix
namespace DkMath.CosmicFormula.Rotation.CF2D.Vec

variable {R : Type*} [CommRing R] (u v : Vec R)

def dot := u.core * v.core + u.beam * v.beam

def columns : Matrix (Fin 2) (Fin 2) R := !![u.core, v.core; u.beam, v.beam]

def phi : Matrix (Fin 2) (Fin 2) R := !![u.core, -u.beam; u.beam, u.core]

theorem det_columns : (columns u v).det = u.core * v.beam - u.beam * v.core := by
  simp [columns, det_fin_two, mul_comm]

theorem relative : star (conj u) v = ⟨dot u v, (columns u v).det⟩ := by
  simp [star, conj, dot, det_columns, sub_eq_add_neg]

theorem lagrange : (dot u v)^2 + (columns u v).det^2 = q2 u * q2 v := by
  simpa only [relative, q2_mk, q2_conj] using q2_star (conj u) v

theorem phi_star : phi (star u v) = phi u * phi v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phi, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem phi_det : (phi u).det = q2 u := by
  simp [phi, det_fin_two, q2, sq]

theorem phi_conj : phi (conj u) = (phi u)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phi]

theorem phi_relative : (phi u)ᵀ * phi v = phi ⟨dot u v, (columns u v).det⟩ := by
  rw [← phi_conj, ← phi_star, relative]

theorem phi_unit (h : q2 u = 1) : (phi u)ᵀ * phi u = 1 ∧ (phi u).det = 1 := by
  rw [← phi_conj, ← phi_star, conj_star_self, phi_det, h]
  exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [phi], rfl⟩

theorem det_swap : (columns v u).det = -(columns u v).det := by
  rw [det_columns, det_columns]
  ring

theorem det_add_of_nonpos (a b c d : ℝ) (hb : b ≤ 0) :
    (columns ⟨a,c⟩ ⟨b,d⟩).det = a*d + c*|b| := by
  rw [det_columns, abs_of_nonpos hb]
  ring

/-- 任意の閉じた頂点列の靴紐和。自己交差も許す符号付きの量。 -/
theorem shoelace {n : ℕ} (p : Fin n → Vec ℝ) :
    (∑ i, (star (p i).conj (p (finRotate n i))).beam) / 2 =
      (∑ i, (columns (p i) (p (finRotate n i))).det) / 2 := by
  simp only [relative]

end DkMath.CosmicFormula.Rotation.CF2D.Vec
