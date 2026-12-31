/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib

#print "file: DkMath.Lib.Algebra.DifferentialCriterion"

/-!
# 標数ゼロの体における微分独立性

代数的独立な族を変数とする多項式環から体への写像を考える。
分数体を経る形式的滑らかさと Jacobi–Zariski 完全列により、変数の微分は
係数を拡大しても独立である。逆向きは各座標を読み取る微分を使う。
-/

noncomputable section
namespace DkMath.Lib.Algebra
open KaehlerDifferential

variable {K L ι : Type*} [Field K] [Field L] [CharZero L] [Algebra K L] {x : ι → L}

/-- 標数ゼロでは、有限生成性を仮定しなくても超越基底上の残りの拡大は分離的。 -/
private theorem smooth_field (F E : Type*) [Field F] [Field E] [CharZero E] [Algebra F E] :
    Algebra.FormallySmooth F E := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

private theorem smooth_domain (A : Type*) [CommRing A] [IsDomain A]
    [Algebra A L] [FaithfulSMul A L] : Algebra.FormallySmooth A L := by
  let _ := FractionRing.liftAlgebra A L
  have : Algebra.FormallySmooth A (FractionRing A) :=
    .of_isLocalization (nonZeroDivisors A)
  have := smooth_field (FractionRing A) L
  exact .comp _ (FractionRing A) _

theorem differential_independent (hx : AlgebraicIndependent K x) :
    LinearIndependent L (fun i => D K L (x i)) := by
  let _ : Algebra (MvPolynomial ι K) L := (MvPolynomial.aeval x).toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial ι K) L :=
    IsScalarTower.of_algebraMap_eq fun r => ((MvPolynomial.aeval x).commutes r).symm
  have : FaithfulSMul (MvPolynomial ι K) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hx
  have := smooth_domain (L := L) (MvPolynomial ι K)
  have hinj : Function.Injective (mapBaseChange K (MvPolynomial ι K) L) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange K (MvPolynomial ι K) L v).mp hv
    rw [Subsingleton.elim w 0, map_zero]
  have hb := ((mvPolynomialBasis K ι).baseChange L).linearIndependent.map'
    _ (LinearMap.ker_eq_bot.mpr hinj)
  convert hb using 1
  funext i
  rw [Function.comp_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply,
    mapBaseChange_tmul, one_smul, map_D]
  exact congrArg (D K L) (MvPolynomial.aeval_X x i).symm

omit [CharZero L] in
/-- 指定した任意の値を独立な微分族に割り当てる。 -/
theorem exists_derivation_of_differential_independent
    (h : LinearIndependent L (fun i => D K L (x i))) (v : ι → L) :
    ∃ δ : Derivation K L L, ∀ i, δ (x i) = v i := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (linearIndependent_iff_ker.mp h)
  refine ⟨((Finsupp.linearCombination L v).comp g).compDer (D K L), fun i => ?_⟩
  have hi := LinearMap.congr_fun hg (Finsupp.single i 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
    LinearMap.id_apply] at hi
  change Finsupp.linearCombination L v (g (D K L (x i))) = _
  rw [hi, Finsupp.linearCombination_single, one_smul]

/-- 係数と指定した生成元で消える微分は、それらの代数的閉包でも消える。 -/
theorem derivation_zero_of_isAlgebraic {s : Set L} (δ : Derivation K L L)
    (hs : ∀ a ∈ s, δ a = 0) {z : L} (hz : IsAlgebraic (Algebra.adjoin K s) z) :
    δ z = 0 := by
  let F := IntermediateField.adjoin K s
  have hF (a : F) : δ a.val = 0 := by
    refine IntermediateField.adjoin_induction (F := K) (s := s)
      (motive := fun y _ => δ y = 0) ?_ (fun r => δ.map_algebraMap r) ?_ ?_ ?_ a.property
    · intro x hx
      exact hs x hx
    · intro y w _ _ hy hw
      rw [map_add, hy, hw, add_zero]
    · intro y _ hy
      rw [Derivation.leibniz_inv, hy, smul_zero]
    · intro y w _ _ hy hw
      rw [Derivation.leibniz, hy, hw, smul_zero, smul_zero, add_zero]
  let δ' : Derivation F L L :=
    { toFun := δ
      map_add' := map_add δ
      map_smul' := by
        intro a b
        change δ (a.val * b) = a.val * δ b
        rw [Derivation.leibniz, hF, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := δ.map_one_eq_zero
      leibniz' := δ.leibniz }
  let _ : Algebra (Algebra.adjoin K s) F :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin K s)).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin K s) F L :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  have h : IsAlgebraic F z := hz.extendScalars (Subalgebra.inclusion_injective _)
  have hd := (minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval F z)
  have he := δ'.map_aeval (minpoly F z) z
  rw [minpoly.aeval, map_zero, smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hd

/-- 各座標を一つずつ分離できれば多項式関係は存在しない。 -/
theorem independent_of_derivations
    (h : ∀ i, ∃ δ : Derivation K L L, δ (x i) ≠ 0 ∧ ∀ j, j ≠ i → δ (x j) = 0) :
    AlgebraicIndependent K x := by
  refine algebraicIndependent_of_finite_type' (algebraMap K L).injective ?_
  intro t _ _ i hi ha
  obtain ⟨δ, hne, hz⟩ := h i
  apply hne
  refine derivation_zero_of_isAlgebraic δ ?_ ha
  rintro _ ⟨j, hj, rfl⟩
  exact hz j (ne_of_mem_of_not_mem hj hi)

/-- 標数ゼロでは代数的独立性は普遍微分の線形独立性と同値。添字は無限でもよい。 -/
theorem algebraicIndependent_iff_differential :
    AlgebraicIndependent K x ↔ LinearIndependent L (fun i => D K L (x i)) := by
  classical
  refine ⟨differential_independent, fun h => independent_of_derivations fun i => ?_⟩
  obtain ⟨δ, hd⟩ := exists_derivation_of_differential_independent h (Pi.single i 1)
  exact ⟨δ, by simp [hd], fun j hj => by simp [hd, hj]⟩

end DkMath.Lib.Algebra
