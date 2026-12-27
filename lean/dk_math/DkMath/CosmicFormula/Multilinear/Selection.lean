/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib
import DkMath.Lib.Cosmic.CyclicDeterminant

#print "file: DkMath.CosmicFormula.Multilinear.Selection"

/-! # 行テンソルの成分選択

行ごとに列を一つずつ選ぶ。重複は写像の段階で取り分け、残った置換を
符号で二分する。偶奇は係数環へ写す前に判定するので標数 2 でも分類できる。 -/

open Finset Equiv Equiv.Perm Matrix Filter Topology

namespace DkMath.CosmicFormula.Selection

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def entry (A : Matrix ι ι R) (f : ι → ι) := ∏ i, A i (f i)

def big (A : Matrix ι ι R) := ∏ i, ∑ j, A i j

def choices (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι → ι) :=
  univ.map (⟨fun σ : Perm ι => ⇑σ, fun _ _ h => Equiv.ext (congrFun h)⟩)

theorem mem_choices {f : ι → ι} : f ∈ choices ι ↔ Function.Bijective f := by
  constructor
  · intro h
    obtain ⟨σ, _, rfl⟩ := mem_map.mp h
    exact σ.bijective
  · exact fun h => mem_map.mpr ⟨Equiv.ofBijective f h, mem_univ _, rfl⟩

theorem mem_repeats {f : ι → ι} : f ∈ (choices ι)ᶜ ↔ ¬ Function.Injective f := by
  rw [mem_compl, mem_choices, Finite.injective_iff_bijective]

def repeated (A : Matrix ι ι R) := ∑ f ∈ (choices ι)ᶜ, entry A f

def gap (A : Matrix ι ι R) := repeated A + A.detp (-1)

def core (A : Matrix ι ι R) := big A - gap A

def body (A : Matrix ι ι R) := core A - A.detp (-1)

theorem big_eq_sum (A : Matrix ι ι R) : big A = ∑ f, entry A f := by
  exact Fintype.prod_sum (κ := fun _ : ι => ι) (fun i j => A i j)

theorem permanent_eq_sum (A : Matrix ι ι R) :
    A.permanent = ∑ f ∈ choices ι, entry A f := by
  rw [← permanent_transpose, choices, sum_map]
  rfl

theorem permanent_split (A : Matrix ι ι R) :
    A.permanent = A.detp 1 + A.detp (-1) := by
  rw [← permanent_transpose, permanent, ← ofSign_disjUnion, sum_disjUnion]
  rfl

theorem big_split (A : Matrix ι ι R) :
    big A = repeated A + A.detp 1 + A.detp (-1) := by
  rw [add_assoc, ← permanent_split, permanent_eq_sum, big_eq_sum, add_comm]
  exact (sum_add_sum_compl (choices ι) (entry A)).symm

theorem core_eq (A : Matrix ι ι R) : core A = A.detp 1 := by
  unfold core gap
  rw [big_split]
  ring

theorem body_eq_det (A : Matrix ι ι R) : body A = A.det := by
  rw [body, core_eq, det_eq_detp_sub_detp]

theorem big_eq_nested (A : Matrix ι ι R) : big A = gap A + A.detp (-1) + body A := by
  unfold body core
  ring

theorem det_eq_sub (A : Matrix ι ι R) : A.det = big A - repeated A - 2 * A.detp (-1) := by
  rw [← body_eq_det]
  unfold body core gap
  ring

theorem card_repeats :
    ((choices ι)ᶜ).card = Fintype.card ι ^ Fintype.card ι - (Fintype.card ι).factorial := by
  rw [card_compl, choices, card_map, card_univ, Fintype.card_perm, Fintype.card_fun]

theorem card_signs [Nontrivial ι] :
    (ofSign 1 : Finset (Perm ι)).card = (Fintype.card ι).factorial / 2 ∧
    (ofSign (-1) : Finset (Perm ι)).card = (Fintype.card ι).factorial / 2 := by
  have h : (ofSign 1 : Finset (Perm ι)).card = Fintype.card (alternatingGroup ι) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun σ => mem_ofSign.trans
      (Equiv.Perm.mem_alternatingGroup (f := σ)).symm)
  have hsum := congrArg Finset.card (ofSign_disjUnion (α := ι))
  rw [card_disjUnion, card_univ] at hsum
  have htwo := two_mul_card_alternatingGroup (α := ι)
  rw [Fintype.card_perm] at hsum htwo
  omega

theorem permutation_fraction :
    Tendsto (fun n : ℕ => (Fintype.card (Perm (Fin n)) : ℝ) /
      Fintype.card (Fin n → Fin n)) atTop (𝓝 0) := by
  simpa [Fintype.card_perm, Fintype.card_fun] using tendsto_factorial_div_pow_self_atTop

theorem nested_two (a b c d : R) :
    body !![a,b;c,d] = (a+b)*(c+d) - (a*c + b*d + b*c) - b*c := by
  rw [body_eq_det, det_fin_two]
  simp
  ring

theorem nested_three (a b c d e f g h i : R) :
    body !![a,b,c;d,e,f;g,h,i] =
      (a*e*i + b*f*g + c*d*h) - (c*e*g + b*d*i + a*f*h) := by
  rw [body_eq_det, det_fin_three]
  simp
  ring

theorem cyclic_body (n : ℕ) (x u : R) :
    body (cyclicPencil n (x + u) u) = x * GTail (n + 1) 1 x u := by
  rw [body_eq_det, det_cyclicPencil_eq_mul_GN]


omit [DecidableEq ι] in
/-- 行を純テンソルにしたときの標準基底座標。 -/
theorem tensor_entry (A : Matrix ι ι R) (f : ι → ι) :
    (Basis.piTensorProduct (fun _ : ι => Pi.basisFun R ι)).repr
      (PiTensorProduct.tprod R (fun i => A i)) f = entry A f := by
  rw [Basis.piTensorProduct_repr_tprod_apply]
  simp [entry]

open scoped Fin.CommRing in
/-- 一つでも右隣を選べば、単射性によりその選択が全周へ伝播する。 -/
theorem cyclic_support {n : ℕ} (z u : R) (σ : Perm (Fin (n + 2)))
    (h : entry (cyclicPencil (n + 1) z u) σ ≠ 0) :
    σ = 1 ∨ σ = finRotate (n + 2) := by
  have step (i : Fin (n+2)) : σ i = i ∨ σ i = i + 1 := by
    by_contra! hi
    apply h
    apply prod_eq_zero (mem_univ i)
    simp [cyclicPencil, cyclicShift_apply, finRotate_apply, Ne.symm hi.1, Ne.symm hi.2]
  by_cases he : ∀ i, σ i = i
  · exact Or.inl (Equiv.ext he)
  push Not at he
  obtain ⟨i, hi⟩ := he
  have prop (k : ℕ) : σ (i + (k : Fin (n+2))) = i + (k : Fin (n+2)) + 1 := by
    induction k with
    | zero => simpa using (step i).resolve_left hi
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      refine (step _).resolve_left fun hc => ?_
      have heq := σ.injective (ih.trans hc.symm)
      have hn : finRotate (n + 2) (i + (k : Fin (n+2))) ≠ i + (k : Fin (n+2)) :=
        mem_support.mp (by rw [support_finRotate]; exact mem_univ _)
      exact hn (by rw [finRotate_apply, ← heq])
  right
  apply Equiv.ext
  intro j
  simpa [finRotate_apply] using prop (j - i).val

/-- 標準基底で正規化した体積は符号付き抽出の絶対値。 -/
theorem volume_columns (A : Matrix ι ι ℝ) :
    (Pi.basisFun ℝ ι).addHaar (parallelepiped fun j => Aᵀ j) =
      ENNReal.ofReal |body A| := by
  rw [MeasureTheory.Measure.addHaar_parallelepiped, Pi.basisFun_det, body_eq_det]
  change ENNReal.ofReal |Aᵀ.det| = _
  rw [det_transpose]

/-- 最上次数の外積を基底の外積で測る係数は行列式となる。 -/
theorem wedge_columns {d : ℕ} (A : Matrix (Fin d) (Fin d) R) :
    exteriorPower.ιMulti R d (fun j => Aᵀ j) =
      A.det • exteriorPower.ιMulti R d (Pi.basisFun R (Fin d)) := by
  let b := Pi.basisFun R (Fin d)
  let w := exteriorPower.ιMulti R d (M := Fin d → R)
  have hw : w = b.det.smulRight (w b) := by
    refine b.ext_alternating fun i hi => ?_
    let σ := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change w (b ∘ σ) = (b.det.smulRight (w b)) (b ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    simp [Module.Basis.det_self]
  have hd : b.det (fun j => Aᵀ j) = A.det := by
    rw [Pi.basisFun_det]
    exact det_transpose A
  exact (DFunLike.congr_fun hw (fun j => Aᵀ j)).trans (by rw [AlternatingMap.smulRight_apply, hd])

theorem body_zero_iff {K : Type*} [Field K] (A : Matrix ι ι K) :
    body A = 0 ↔ ¬ LinearIndependent K A.col := by
  rw [body_eq_det, linearIndependent_cols_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_ne_iff]

theorem cyclic_entries (n : ℕ) (z u : R) :
    entry (cyclicPencil (n+1) z u) id = z^(n+2) ∧
    entry (cyclicPencil (n+1) z u) (finRotate (n+2)) = (-u)^(n+2) := by
  simp [entry, cyclicPencil, cyclicShift_apply]

theorem core_two (a b c d : R) : core !![a,b;c,d] = a*d := by
  have he : (ofSign 1 : Finset (Perm (Fin 2))) = {1} := by
    refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_ofSign.mpr sign_one)) ?_).symm
    rw [(card_signs (ι := Fin 2)).1, card_singleton, Fintype.card_fin]
    decide
  simp [core_eq, detp, he, Fin.prod_univ_two]

theorem gap_two (a b c d : R) : gap !![a,b;c,d] = a*c + b*d + b*c := by
  have h := core_two a b c d
  simp only [core, big, Fin.prod_univ_two, Fin.sum_univ_two] at h
  simp at h
  linear_combination -h

/-- 三次の偶置換は恒等と二つの巡回方向。 -/
theorem core_three (a b c d e f g h i : R) :
    core !![a,b,c;d,e,f;g,h,i] = a*e*i + b*f*g + c*d*h := by
  let r := finRotate 3
  have h1 : (1 : Perm (Fin 3)) ≠ r := by decide
  have h2 : (1 : Perm (Fin 3)) ≠ r⁻¹ := by decide
  have h3 : r ≠ r⁻¹ := by decide
  have he : (ofSign 1 : Finset (Perm (Fin 3))) = {1,r,r⁻¹} := by
    have hr : sign r = 1 := by rw [show r = finRotate 3 from rfl, sign_finRotate]; decide
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, mem_ofSign, hr]
    rw [(card_signs (ι := Fin 3)).1, Fintype.card_fin, card_insert_of_notMem (by simp [h1,h2]),
      card_insert_of_notMem (by simp [h3]), card_singleton]
    decide
  rw [core_eq, detp, he, sum_insert (by simp [h1,h2]), sum_insert (by simp [h3]), sum_singleton]
  simp [Fin.prod_univ_succ, r, finRotate_apply, finRotate_symm_apply]
  ring

/-- 指定された列選択だけを足す線形写像。純テンソル以外にも作用する。 -/
noncomputable def extract (S : Finset (ι → ι)) :
    (PiTensorProduct R (fun _ : ι => ι → R)) →ₗ[R] R :=
  ∑ f ∈ S, (Basis.piTensorProduct (fun _ : ι => Pi.basisFun R ι)).coord f

omit [DecidableEq ι] in
theorem extract_rows (A : Matrix ι ι R) (S : Finset (ι → ι)) :
    extract S (PiTensorProduct.tprod R (fun i => A i)) = ∑ f ∈ S, entry A f := by
  rw [extract, LinearMap.sum_apply]
  exact sum_congr rfl fun f _ => tensor_entry A f

theorem extract_all (A : Matrix ι ι R) :
    extract (ι := ι) univ (PiTensorProduct.tprod R (fun i => A i)) = big A := by
  rw [extract_rows, big_eq_sum]

theorem extract_bijective (A : Matrix ι ι R) :
    extract (choices ι) (PiTensorProduct.tprod R (fun i => A i)) = A.permanent := by
  rw [extract_rows, permanent_eq_sum]

noncomputable def parity (s : ℤˣ) :
    (PiTensorProduct R (fun _ : ι => ι → R)) →ₗ[R] R :=
  ∑ σ ∈ (ofSign s : Finset (Perm ι)),
    (Basis.piTensorProduct (fun _ : ι => Pi.basisFun R ι)).coord (⇑σ)

theorem parity_rows (A : Matrix ι ι R) (s : ℤˣ) :
    parity s (PiTensorProduct.tprod R (fun i => A i)) = A.detp s := by
  rw [parity, LinearMap.sum_apply]
  exact sum_congr rfl fun σ _ => tensor_entry A σ

theorem extract_alternating (A : Matrix ι ι R) :
    (parity (ι := ι) (R := R) 1 - parity (ι := ι) (R := R) (-1)) (PiTensorProduct.tprod R (fun i => A i)) = A.det := by
  rw [LinearMap.sub_apply, parity_rows, parity_rows, det_eq_detp_sub_detp]

end DkMath.CosmicFormula.Selection
