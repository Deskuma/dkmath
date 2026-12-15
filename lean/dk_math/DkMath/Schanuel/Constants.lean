/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Schanuel.ExponentialRank

#print "file: DkMath.Schanuel.Constants"

/-!
# e と π の判定、素数の対数への応用
-/

noncomputable section
namespace DkMath.Schanuel
open CosmicFormula CosmicFormula.Rotation.CF2D KaehlerDifferential

/-- 2 元の代数的独立性を、2 本の導分からなる行列式で判定する。 -/
theorem algebraicIndependent_pair_iff_det {K L : Type*} [Field K] [Field L]
    [CharZero L] [Algebra K L] (x y : L) :
    AlgebraicIndependent K ![x, y] ↔
      ∃ δ ε : Derivation K L L, δ x * ε y - δ y * ε x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨δ, hδ⟩ := exists_derivation_of_differential_independent
      (differential_independent h) ![1, 0]
    obtain ⟨ε, hε⟩ := exists_derivation_of_differential_independent
      (differential_independent h) ![0, 1]
    refine ⟨δ, ε, ?_⟩
    have h₀ : δ x = 1 := hδ 0
    have h₁ : δ y = 0 := hδ 1
    have h₂ : ε y = 1 := hε 1
    simp [h₀, h₁, h₂]
  · rintro ⟨δ, ε, h⟩
    apply independent_of_derivations
    intro i
    fin_cases i
    · refine ⟨ε y • δ - δ y • ε, ?_, ?_⟩
      · change ε y * δ x - δ y * ε x ≠ 0
        rwa [mul_comm (ε y)]
      · intro j hj
        fin_cases j
        · exact (hj rfl).elim
        · change ε y * δ y - δ y * ε y = 0
          ring
    · refine ⟨δ x • ε - ε x • δ, ?_, ?_⟩
      · change δ x * ε y - ε x * δ y ≠ 0
        rwa [mul_comm (ε x)]
      · intro j hj
        fin_cases j
        · change δ x * ε x - ε x * δ x = 0
          ring
        · exact (hj rfl).elim

/-- 実軸の単位点と虚軸の半周点。 -/
def unitHalfTurn : Set ℂ := Set.range ![(1 : ℂ), intrinsicPi * Complex.I]

theorem defect_unitHalfTurn_iff :
    expDefect unitHalfTurn = 0 ↔
      AlgebraicIndependent ℚ ![(intrinsicE : ℂ), (intrinsicPi : ℂ)] := by
  rw [unitHalfTurn, expDefect_range_eq_zero_iff one_halfTurn_linearIndependent,
    algebraicIndependent_iff_differential]
  have he : (intrinsicE : ℂ) ≠ 0 := by
    rw [intrinsicE_eq_exp_one]
    exact_mod_cast (Real.exp_pos 1).ne'
  have h₁ : expDifferentialGap ∘ ![(1 : ℂ), intrinsicPi * Complex.I] =
      ![expDifferentialGap 1, expDifferentialGap (intrinsicPi * Complex.I)] := by
    funext i
    fin_cases i <;> rfl
  have h₂ : (fun i => D ℚ ℂ (![(intrinsicE : ℂ), (intrinsicPi : ℂ)] i)) =
      ![D ℚ ℂ (intrinsicE : ℂ), D ℚ ℂ (intrinsicPi : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  rw [h₁, h₂, expDifferentialGap_one, expDifferentialGap_halfTurn_eq_I_smul]
  exact LinearIndependent.pair_smul_smul_iff (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr
    (inv_ne_zero he))) (isUnit_iff_ne_zero.mpr Complex.I_ne_zero)

theorem defect_unitHalfTurn_iff_real :
    expDefect unitHalfTurn = 0 ↔ AlgebraicIndependent ℚ ![intrinsicE, intrinsicPi] := by
  let f := Complex.ofRealAm.restrictScalars ℚ
  have hf : f ∘ ![intrinsicE, intrinsicPi] = ![(intrinsicE : ℂ), (intrinsicPi : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  rw [defect_unitHalfTurn_iff, ← hf]
  exact ⟨AlgebraicIndependent.of_comp f, fun h => h.map (f := f) f.injective.injOn⟩

theorem unitHalfTurn_vanishing :
    ∀ z ∈ unitHalfTurn, D ℚ ℂ z = 0 ∨ D ℚ ℂ (Complex.exp z) = 0 := by
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact Or.inl (D ℚ ℂ).map_one_eq_zero
  · right
    change D ℚ ℂ (Complex.exp (intrinsicPi * Complex.I)) = 0
    rw [intrinsicPi_eq_real_pi, Complex.exp_pi_mul_I, map_neg,
      Derivation.map_one_eq_zero, neg_zero]

theorem unitHalfTurn_bound_iff :
    Module.rank ℚ (Submodule.span ℚ unitHalfTurn) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (unitHalfTurn ∪ Complex.exp '' unitHalfTurn)) ↔
      AlgebraicIndependent ℚ ![intrinsicE, intrinsicPi] := by
  rw [← defect_unitHalfTurn_iff_real]
  exact (expDefect_eq_zero_iff_schanuel_bound (Set.finite_range _) unitHalfTurn_vanishing).symm

theorem SchanuelConjecture.e_pi (hc : SchanuelConjecture) :
    AlgebraicIndependent ℚ ![intrinsicE, intrinsicPi] :=
  unitHalfTurn_bound_iff.mp (hc unitHalfTurn (Set.finite_range _))

/-- 有理線形独立で指数値が代数的な族に対する条件付き結論。 -/
theorem SchanuelConjecture.logarithms (hc : SchanuelConjecture) {ι : Type*} {x : ι → ℂ}
    (hx : LinearIndependent ℚ x) (ha : ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) :
    AlgebraicIndependent ℚ x := by
  have hw : LinearIndependent ℂ (expDifferentialGap ∘ x) := by
    apply linearIndependent_iff_finset_linearIndependent.mpr
    intro s
    apply (expDefect_range_eq_zero_iff (hx.comp (Subtype.val : s → ι) Subtype.val_injective)).mp
    apply hc.defect_zero (Set.finite_range _)
    rintro _ ⟨i, rfl⟩
    exact Or.inr (ha i.val)
  have he : expDifferentialGap ∘ x = fun i => D ℚ ℂ (x i) := by
    funext i
    have hd : D ℚ ℂ (Complex.exp (x i)) = 0 := differential_eq_zero_iff.mpr (ha i)
    change D ℚ ℂ (x i) - expDifferentialBody (x i) = _
    rw [expDifferentialBody, hd, smul_zero, sub_zero]
  rwa [algebraicIndependent_iff_differential, ← he]

theorem SchanuelConjecture.halfTurn_primeLog (hc : SchanuelConjecture) :
    AlgebraicIndependent ℚ (fun o : Option Nat.Primes =>
      Option.casesOn' o (intrinsicPi * Complex.I) (fun p => (Real.log p.val : ℂ))) := by
  apply hc.logarithms halfTurn_primeLog_linearIndependent
  rintro (_ | p)
  · change IsAlgebraic ℚ (Complex.exp (intrinsicPi * Complex.I))
    rw [intrinsicPi_eq_real_pi, Complex.exp_pi_mul_I]
    exact isAlgebraic_one.neg
  · change IsAlgebraic ℚ (Complex.exp (Real.log p.val))
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast p.property.pos),
      Complex.ofReal_natCast]
    exact isAlgebraic_natCast _

/-- 半周座標から代数的な因子 i を除き、実数上の同時独立性に戻す。 -/
theorem SchanuelConjecture.pi_primeLog (hc : SchanuelConjecture) :
    AlgebraicIndependent ℚ (fun o : Option Nat.Primes =>
      Option.casesOn' o intrinsicPi (fun p => Real.log p.val)) := by
  let f := Complex.ofRealAm.restrictScalars ℚ
  apply AlgebraicIndependent.of_comp f
  rw [algebraicIndependent_iff_differential]
  let u : Option Nat.Primes → ℂˣ :=
    fun o => Option.casesOn' o (Units.mk0 Complex.I Complex.I_ne_zero) (fun _ => 1)
  rw [← LinearIndependent.units_smul_iff _ u]
  convert differential_independent hc.halfTurn_primeLog using 1
  funext o
  cases o with
  | none =>
    change Complex.I • D ℚ ℂ (intrinsicPi : ℂ) = D ℚ ℂ (intrinsicPi * Complex.I)
    rw [Derivation.leibniz, kaehlerDifferential_I, smul_zero, zero_add]
  | some p =>
    change (1 : ℂ) • D ℚ ℂ (Real.log p.val) = D ℚ ℂ (Real.log p.val)
    rw [one_smul]

end DkMath.Schanuel
