/-
Adapted from leanprover-community/flt-regular, commit
b8a5f23ab44a7be9fd49f6e3c831da54573c3c89,
FltRegular/NumberTheory/Cyclotomic/UnitLemmas.lean.
Licensed under Apache-2.0; see ../LICENSE.
DkMath changes: isolated namespace, Lean 4.34 compatibility, textbook commentary.
-/

module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import DkMath.Lib.NumberTheory.RegularKummer.Cyclotomic.MoreLemmas

#print "file: DkMath.Lib.NumberTheory.RegularKummer.Cyclotomic.UnitConjugation"

/-!
# Units in cyclotomic fields

This file records how complex conjugation acts on cyclotomic units and proves that the quotient
of a unit by its conjugate is a square of a root of unity.

ここは古典的な CM 単元の供給証明である。FLT 側では固定した
`CaseIConjugation.FactorPacketProvider` の既定実装からのみ接続する。
将来の GN 代替証明は別モジュールで同じ契約を満たす形とし、
この移植証明本体や整数ノルムの結論を新しい GN 証明と同一視しない。
-/

@[expose] public section

namespace DkMath.Lib.NumberTheory.RegularKummer

variable {p : ℕ} [NeZero p] {K : Type*} [Field K]

variable {ζ : K} (hζ : IsPrimitiveRoot ζ p)

open scoped nonZeroDivisors NumberField

open IsCyclotomicExtension NumberField Polynomial IsCMField

noncomputable section

local notation3 "η" => (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne p)).unit

set_option quotPrecheck false
local notation "I" => (Ideal.span ({(η - 1 : 𝓞 K)} : Set (𝓞 K)) : Ideal (𝓞 K))

theorem eq_one_mod_one_sub {A : Type*} [CommRing A] {t : A} :
    algebraMap A (A ⧸ Ideal.span ({t - 1} : Set A)) t = 1 :=
  (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr (Ideal.mem_span_singleton_self _)

variable [NumberField K] [IsCyclotomicExtension {p} ℚ K]

include hζ in
/-- Complex conjugation sends a primitive `p`-th root of unity to its inverse. -/
-- The primality instance is retained for compatibility with existing callers.
@[nolint unusedArguments]
theorem complexConj_zeta [Fact (p.Prime)] (hp : 2 < p) :
    haveI := IsCyclotomicExtension.Rat.isCMField (S := {p}) K ⟨p, rfl, hp⟩
    complexConj K ζ = ζ⁻¹ := by
  let _ := IsCyclotomicExtension.Rat.isCMField (S := {p}) K ⟨p, rfl, hp⟩
  have hη : η ∈ Units.torsion K := by
    refine (CommGroup.mem_torsion _).2 (isOfFinOrder_iff_pow_eq_one.2 ⟨p, NeZero.pos p, ?_⟩)
    ext
    exact hζ.pow_eq_one
  exact complexConj_torsion (K := K) ⟨η, hη⟩

/-- 分岐剰余体では共役が恒等作用となり、単元とその共役の比は1になる。 -/
lemma unit_inv_conj_not_neg_zeta_runity_aux (u : (𝓞 K)ˣ) [Fact (p.Prime)] (hp : 2 < p) :
    haveI := IsCyclotomicExtension.Rat.isCMField (S := {p}) K ⟨p, rfl, hp⟩
    algebraMap (𝓞 K) (𝓞 K ⧸ I) (unitsMulComplexConjInv K u).1 = 1 := by
  let _ := IsCyclotomicExtension.Rat.isCMField (S := {p}) K ⟨p, rfl, hp⟩
  have hmap := Units.coe_map_inv (N := 𝓞 K ⧸ I) (algebraMap (𝓞 K) (𝓞 K ⧸ I))
    (unitsComplexConj K u)
  rw [unitsMulComplexConjInv_apply, Units.val_mul, map_mul, ← MonoidHom.coe_ofClass, ← hmap,
    Units.mul_inv_eq_one, Units.coe_map, MonoidHom.coe_ofClass]
  exact (RingHom.congr_fun (quotient_zero_sub_one_comp_aut hζ
    (ringOfIntegersComplexConj K).toRingEquiv.toRingHom) (u : 𝓞 K)).symm

/-- 共役比の根-of-unity 表示から負号を排除する。剰余標数が奇数であることが必要。 -/
theorem unit_inv_conj_not_neg_zeta_runity (u : (𝓞 K)ˣ) (n : ℕ) [Fact (p.Prime)] (hp : 2 < p) :
    haveI := IsCyclotomicExtension.Rat.isCMField (S := {p}) K ⟨p, rfl, hp⟩
    u * (unitsComplexConj K u)⁻¹ ≠ -η ^ n := by
  by_contra H
  have hμ : algebraMap (𝓞 K) (𝓞 K ⧸ I) ((η : 𝓞 K) ^ n) = 1 := by
    rw [map_pow, eq_one_mod_one_sub, one_pow]
  have hμ' : algebraMap (𝓞 K) (𝓞 K ⧸ I) ((η : 𝓞 K) ^ n) = -1 := by
    rw [← neg_eq_iff_eq_neg, ← map_neg, ← Units.val_pow_eq_pow_val, ← Units.val_neg, ← H]
    apply unit_inv_conj_not_neg_zeta_runity_aux hζ u hp
  let _ := Fact.mk hp
  have hnot : (2 : 𝓞 K) ∉ I := by
    rw [Ideal.mem_span_singleton]
    change ¬ hζ.toInteger - 1 ∣ 2
    have : IsCyclotomicExtension {p ^ (0 + 1)} ℚ K := by simpa
    have hζpow : IsPrimitiveRoot ζ (p ^ (0 + 1)) := by simpa using hζ
    exact IsPrimitiveRoot.toInteger_sub_one_not_dvd_two hζpow hp.ne'
  apply hnot
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat, ← one_add_one_eq_two,
    ← neg_eq_iff_add_eq_zero]
  exact hμ'.symm.trans hμ

/-- CM 体の単元と共役の比は捩れ単元であり、奇数円分体では ζ の平方冪になる。
単元自体が p 乗になるとは主張しない。 -/
theorem unit_inv_conj_is_root_of_unity (u : (𝓞 K)ˣ) [H : Fact (p.Prime)] (hp : 2 < p) :
    haveI := IsCyclotomicExtension.Rat.isCMField (S := {p}) K ⟨p, rfl, hp⟩
    ∃ m : ℕ, u * (unitsComplexConj K u)⁻¹ = (η ^ m) ^ 2 := by
  let _ := IsCyclotomicExtension.Rat.isCMField (S := {p}) K ⟨p, rfl, hp⟩
  have hpo : Odd p := H.out.odd_of_ne_two hp.ne'
  have hη : (η : K) = ζ := by rw [IsUnit.unit_spec]; rfl
  have hroot : IsOfFinOrder (u * (unitsComplexConj K u)⁻¹ : K) := by
    have h : IsOfFinOrder (u * (unitsComplexConj K u)⁻¹) :=
      (CommGroup.mem_torsion _).mp (unitsMulComplexConjInv K u).property
    exact (Function.Injective.isOfFinOrder_iff
      (f := (algebraMap (𝓞 K) K).toMonoidHom.comp (Units.coeHom (𝓞 K)))
      (NumberField.Units.coe_injective K)).mpr h
  obtain ⟨n, -, hz | hz⟩ := hζ.exists_pow_or_neg_mul_pow_of_isOfFinOrder hpo hroot
  · have hz' : u * (unitsComplexConj K u)⁻¹ = η ^ n := by
      apply NumberField.Units.coe_injective
      simpa only [NumberField.Units.coe_mul, NumberField.Units.coe_pow, hη] using hz
    rw [hz']
    simpa only [pow_mul, mul_comm] using
      ((hζ.toInteger_isPrimitiveRoot.isUnit_unit (NeZero.ne p)).exists_pow_eq_pow_two_mul hpo n)
  · exfalso
    apply unit_inv_conj_not_neg_zeta_runity hζ u n hp
    apply NumberField.Units.coe_injective
    simpa only [NumberField.Units.coe_mul, NumberField.Units.coe_pow,
      Units.val_neg, map_neg, hη] using hz

end

end DkMath.Lib.NumberTheory.RegularKummer
