/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Schanuel.Constants

#print "file: DkMath.Schanuel.ExponentialQuotient"

/-!
# 指数差分を零とする商空間

商そのものは任意集合で作る。自然数値による次元比較には有限性を明示する。
-/

noncomputable section
namespace DkMath.Schanuel
open CosmicFormula KaehlerDifferential Submodule Module

/-- 有限性を引数の型で保証する欠損量。 -/
def expDefectFinset (s : Finset ℂ) : ℕ := expDefect (s : Set ℂ)

theorem expDefectFinset_eq_zero_iff (s : Finset ℂ) :
    expDefectFinset s = 0 ↔ finrank ℚ (span ℚ (s : Set ℂ)) =
      finrank ℂ (span ℂ (expDifferentialGap '' (s : Set ℂ))) :=
  expDefect_eq_zero_iff s.finite_toSet

/-- V(S) は入力と指数値の全微分を張る。 -/
abbrev expDifferentialSpace (s : Set ℂ) : Submodule ℂ Ω[ℂ⁄ℚ] :=
  span ℂ (D ℚ ℂ '' (s ∪ Complex.exp '' s))

/-- W(S) は指数差分を張る。 -/
abbrev expGapSpace (s : Set ℂ) : Submodule ℂ Ω[ℂ⁄ℚ] :=
  span ℂ (expDifferentialGap '' s)

/-- V(S) の中で W(S) の元を零と同一視する。 -/
abbrev ExpQuotient (s : Set ℂ) :=
  expDifferentialSpace s ⧸ (expGapSpace s).submoduleOf (expDifferentialSpace s)

variable {s : Set ℂ}

def inputDifferential (z : s) : expDifferentialSpace s :=
  ⟨D ℚ ℂ z, subset_span ⟨z, Or.inl z.property, rfl⟩⟩

def outputDifferential (z : s) : expDifferentialSpace s :=
  ⟨D ℚ ℂ (Complex.exp z), subset_span ⟨_, Or.inr ⟨z, z.property, rfl⟩, rfl⟩⟩

theorem expQuotient_relation (z : s) :
    (Submodule.Quotient.mk (inputDifferential z) : ExpQuotient s) =
      (Complex.exp z)⁻¹ • Submodule.Quotient.mk (outputDifferential z) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  exact (show expDifferentialGap z ∈ expGapSpace s from subset_span ⟨z, z.property, rfl⟩)

/-- 無限集合にも適用できる基数による次元公式。 -/
theorem trdeg_eq_expGap_rank_add_quotient (s : Set ℂ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (s ∪ Complex.exp '' s)) =
      Module.rank ℂ (expGapSpace s) + Module.rank ℂ (ExpQuotient s) := by
  rw [← rank_differential_eq_trdeg, add_comm,
    ← (submoduleOfEquivOfLe (expGap_span_le s)).rank_eq]
  exact ((expGapSpace s).submoduleOf (expDifferentialSpace s)).rank_quotient_add_rank.symm

theorem expDifferentialSpace_finite (hs : s.Finite) :
    Module.Finite ℂ (expDifferentialSpace s) :=
  Module.Finite.of_fg (fg_span ((hs.union (hs.image _)).image _))

theorem expDifferentialSpace_finrank (hs : s.Finite) :
    finrank ℂ (expDifferentialSpace s) =
      finrank ℂ (expGapSpace s) + finrank ℂ (ExpQuotient s) := by
  have := expDifferentialSpace_finite hs
  rw [add_comm, ← (submoduleOfEquivOfLe (expGap_span_le s)).finrank_eq]
  exact ((expGapSpace s).submoduleOf (expDifferentialSpace s)).finrank_quotient_add_finrank.symm

theorem schanuel_bound_iff_defect_le_quotient (hs : s.Finite) :
    Module.rank ℚ (span ℚ s) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (s ∪ Complex.exp '' s)) ↔
      expDefect s ≤ finrank ℂ (ExpQuotient s) := by
  have : Module.Finite ℚ (span ℚ s) := Module.Finite.of_fg (fg_span hs)
  have := expDifferentialSpace_finite hs
  rw [← rank_differential_eq_trdeg, ← finrank_eq_rank, ← finrank_eq_rank,
    Nat.cast_le, expDifferentialSpace_finrank hs, add_comm, expDefect, Nat.sub_le_iff_le_add]

theorem schanuel_iff_finset_defect_le_quotient :
    SchanuelConjecture ↔ ∀ s : Finset ℂ,
      expDefectFinset s ≤ finrank ℂ (ExpQuotient (s : Set ℂ)) := by
  constructor
  · exact fun h s => (schanuel_bound_iff_defect_le_quotient s.finite_toSet).mp
      (h _ s.finite_toSet)
  · intro h s hs
    apply (schanuel_bound_iff_defect_le_quotient hs).mpr
    rw [← hs.coe_toFinset]
    exact h hs.toFinset

theorem expQuotient_subsingleton_iff :
    Subsingleton (ExpQuotient s) ↔ expGapSpace s = expDifferentialSpace s := by
  constructor
  · intro h
    refine le_antisymm (expGap_span_le s) fun v hv => ?_
    exact (Submodule.Quotient.mk_eq_zero ((expGapSpace s).submoduleOf (expDifferentialSpace s))).mp
      (h.elim (Submodule.Quotient.mk (⟨v, hv⟩ : expDifferentialSpace s)) 0)
  · intro h
    have ht := submoduleOf_eq_top.mpr h.ge
    unfold ExpQuotient
    rw [ht]
    infer_instance

theorem expQuotient_unitHalfTurn_subsingleton : Subsingleton (ExpQuotient unitHalfTurn) :=
  expQuotient_subsingleton_iff.mpr (expGap_span_eq_of_vanishing unitHalfTurn_vanishing)

theorem expQuotient_unitHalfTurn_finrank :
    finrank ℂ (ExpQuotient unitHalfTurn) = 0 := by
  have := expQuotient_unitHalfTurn_subsingleton
  exact finrank_zero_of_subsingleton

/-- 商の残余方向を双対的に検出する。指数の連鎖律は s 上だけで課す。 -/
theorem expQuotient_nontrivial_iff_derivation :
    Nontrivial (ExpQuotient s) ↔ ∃ δ : Derivation ℚ ℂ ℂ,
      (∀ z ∈ s, δ (Complex.exp z) = Complex.exp z * δ z) ∧ ∃ z ∈ s, δ z ≠ 0 := by
  rw [← not_subsingleton_iff_nontrivial, expQuotient_subsingleton_iff]
  constructor
  · intro h
    have hx : ∃ z ∈ s, D ℚ ℂ z ∉ expGapSpace s := by
      by_contra! ha
      apply h
      refine le_antisymm (expGap_span_le s) (span_le.mpr ?_)
      rintro _ ⟨z, hz | ⟨y, hy, rfl⟩, rfl⟩
      · exact ha z hz
      · have hw : D ℚ ℂ y - (Complex.exp y)⁻¹ • D ℚ ℂ (Complex.exp y) ∈ expGapSpace s :=
          subset_span ⟨y, hy, rfl⟩
        have hg := sub_mem (ha y hy) hw
        rw [sub_sub_cancel] at hg
        exact ((expGapSpace s).smul_mem_iff (inv_ne_zero (Complex.exp_ne_zero y))).mp hg
    obtain ⟨z, hz, hn⟩ := hx
    obtain ⟨f, hf, hker⟩ := exists_le_ker_of_notMem hn
    refine ⟨f.compDer (D ℚ ℂ), ?_, z, hz, hf⟩
    intro y hy
    have he : f (D ℚ ℂ y - (Complex.exp y)⁻¹ • D ℚ ℂ (Complex.exp y)) = 0 :=
      hker (subset_span ⟨y, hy, rfl⟩)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he
    exact (by rw [he, mul_inv_cancel_left₀ (Complex.exp_ne_zero y)] :
      f (D ℚ ℂ (Complex.exp y)) = Complex.exp y * f (D ℚ ℂ y))
  · rintro ⟨δ, hδ, z, hz, hn⟩ he
    have hker : expGapSpace s ≤ LinearMap.ker δ.liftKaehlerDifferential := by
      apply span_le.mpr
      rintro _ ⟨y, hy, rfl⟩
      change δ.liftKaehlerDifferential (D ℚ ℂ y - (Complex.exp y)⁻¹ • D ℚ ℂ (Complex.exp y)) = 0
      rw [map_sub, map_smul, Derivation.liftKaehlerDifferential_comp_D,
        Derivation.liftKaehlerDifferential_comp_D, hδ y hy, smul_eq_mul,
        inv_mul_cancel_left₀ (Complex.exp_ne_zero y), sub_self]
    rw [he] at hker
    exact hn ((δ.liftKaehlerDifferential_comp_D z).symm.trans
      (hker (subset_span ⟨z, Or.inl hz, rfl⟩)))

end DkMath.Schanuel
