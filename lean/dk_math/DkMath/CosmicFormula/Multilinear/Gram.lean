/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Rotation.CF2D.Bridge.Matrix

#print "file: DkMath.CosmicFormula.Multilinear.Gram"

/-! # グラム行列と Hadamard の等号条件

列を正規化したグラム行列の固有値 λ に λ ≤ exp (λ - 1) を適用する。
対角和が次元に等しいので右辺の積は 1。等号なら全固有値が 1 となる。 -/

open Matrix Finset
namespace DkMath.CosmicFormula.Gram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_gram {R : Type*} [CommRing R] (A : Matrix ι ι R) :
    (Aᵀ * A).det = A.det ^ 2 := by rw [det_mul, det_transpose, sq]

private theorem correlation (G : Matrix ι ι ℝ) (hp : G.PosSemidef)
    (hd : ∀ i, G i i = 1) : G.det ≤ 1 ∧ (G.det = 1 → G = 1) := by
  let e := hp.isHermitian.eigenvalues
  have ht : ∑ i, e i = (Fintype.card ι : ℝ) := by
    simpa [trace, diag_apply, hd, e] using hp.isHermitian.trace_eq_sum_eigenvalues.symm
  have he : ∏ i, Real.exp (e i - 1) = 1 := by
    rw [← Real.exp_sum, sum_sub_distrib, ht]
    simp
  have hdet : G.det = ∏ i, e i := by
    simpa [e] using hp.isHermitian.det_eq_prod_eigenvalues
  have hle (i : ι) (_ : i ∈ univ) : e i ≤ Real.exp (e i - 1) := by
    linarith [Real.add_one_le_exp (e i - 1)]
  constructor
  · rw [hdet, ← he]
    exact prod_le_prod₀ (fun i _ => hp.eigenvalues_nonneg i) hle
  intro h
  have he1 : ∀ i, e i = 1 := by
    intro i
    by_contra hi
    have hpos (j : ι) (_ : j ∈ univ) : 0 < e j := by
      refine lt_of_le_of_ne (hp.eigenvalues_nonneg j) fun hj => ?_
      have hz := prod_eq_zero (s := univ) (f := e) (mem_univ j) hj.symm
      linarith
    have hlt := prod_lt_prod₀ hpos hle
      ⟨i, mem_univ _, by linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hi)]⟩
    linarith
  have hd1 : diagonal (RCLike.ofReal (K := ℝ) ∘ e) = (1 : Matrix ι ι ℝ) := by
    ext i j
    simp [diagonal_apply, Matrix.one_apply, he1]
  exact hp.isHermitian.spectral_theorem.trans (by rw [hd1, map_one])

noncomputable def mass (A : Matrix ι ι ℝ) (i : ι) := (Aᵀ * A) i i

noncomputable def gap (A : Matrix ι ι ℝ) := (∏ i, mass A i) - A.det^2

omit [DecidableEq ι] in
theorem mass_eq (A : Matrix ι ι ℝ) (i : ι) : mass A i = ∑ j, A j i ^ 2 := by
  rw [mass, Matrix.mul_apply]
  simp [sq, Matrix.transpose_apply]

omit [DecidableEq ι] in
theorem mass_pos (A : Matrix ι ι ℝ) (i : ι) (h : Aᵀ i ≠ 0) : 0 < mass A i := by
  rw [mass_eq]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, sq_pos_of_ne_zero hj⟩

private theorem normalized (A : Matrix ι ι ℝ) (h : ∀ i, Aᵀ i ≠ 0) :
    0 ≤ gap A ∧ (gap A = 0 → ∀ i j, i ≠ j → (Aᵀ * A) i j = 0) := by
  let d := fun i => (Real.sqrt (mass A i))⁻¹
  let B := A * diagonal d
  have hm (i : ι) := mass_pos A i (h i)
  have hd (i : ι) : d i ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hm i)).ne'
  have he (i j : ι) : (Bᵀ * B) i j = d i * (Aᵀ * A) i j * d j := by
    simp only [B, transpose_mul, diagonal_transpose, ← Matrix.mul_assoc, mul_diagonal]
    rw [Matrix.mul_assoc, diagonal_mul]
  have hdiag (i : ι) : (Bᵀ * B) i i = 1 := by
    rw [he, mul_comm (d i), mul_assoc, ← sq]
    change mass A i * (Real.sqrt (mass A i))⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt (hm i).le, mul_inv_cancel₀ (hm i).ne']
  have hp : (Bᵀ * B).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self B
  have hb : (Bᵀ * B).det = A.det^2 / ∏ i, mass A i := by
    rw [det_gram, show B = A * diagonal d from rfl, det_mul, det_diagonal, mul_pow,
      ← prod_pow, div_eq_mul_inv, ← prod_inv_distrib]
    simp only [d, inv_pow, Real.sq_sqrt (hm _).le]
  have hc := correlation _ hp hdiag
  rw [hb] at hc
  have hn := prod_pos (s := univ) (fun i _ => hm i)
  refine ⟨sub_nonneg.mpr ((div_le_one hn).mp hc.1), fun hz i j hij => ?_⟩
  have hone := hc.2 ((div_eq_one_iff_eq hn.ne').mpr (sub_eq_zero.mp hz).symm)
  have ho := he i j
  rw [hone, Matrix.one_apply_ne hij] at ho
  simpa [hd] using ho.symm

theorem hadamard (A : Matrix ι ι ℝ) : A.det^2 ≤ ∏ i, mass A i := by
  by_cases h : ∀ i, Aᵀ i ≠ 0
  · exact sub_nonneg.mp (normalized A h).1
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [det_eq_zero_of_column_eq_zero i (fun j => congrFun hi j), zero_pow (by decide : 2 ≠ 0)]
  exact prod_nonneg fun j _ => by rw [mass_eq]; exact sum_nonneg fun _ _ => sq_nonneg _

theorem gap_zero_iff (A : Matrix ι ι ℝ) (h : ∀ i, Aᵀ i ≠ 0) :
    gap A = 0 ↔ ∀ i j, i ≠ j → (Aᵀ * A) i j = 0 := by
  refine ⟨(normalized A h).2, fun ho => ?_⟩
  have he : Aᵀ * A = diagonal (mass A) := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq]; rfl
    rw [diagonal_apply_ne _ hij, ho i j hij]
  rw [gap, ← det_gram, he, det_diagonal, sub_self]

open Rotation.CF2D.Vec in
theorem gap_columns (u v : Rotation.CF2D.Vec ℝ) :
    gap (columns u v) = (dot u v)^2 := by
  rw [gap, Fin.prod_univ_two, sub_eq_iff_eq_add, lagrange]
  simp [mass_eq, Fin.sum_univ_two, columns, q2]

end DkMath.CosmicFormula.Gram
