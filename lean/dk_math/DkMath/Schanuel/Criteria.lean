/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Schanuel.Constants
import DkMath.Schanuel.Rectangles

#print "file: DkMath.Schanuel.Criteria"

/-!
# 有限族による定式化と二点での欠損の分類
-/

noncomputable section
namespace DkMath.Schanuel
open CosmicFormula CosmicFormula.Rotation.CF2D KaehlerDifferential Submodule Module

/-- 有限集合の有理次元による予想は、有理線形独立な有限族で述べる予想に等しい。 -/
theorem schanuel_iff_independent_families :
    SchanuelConjecture ↔ ∀ (ι : Type) [Fintype ι] (x : ι → ℂ), LinearIndependent ℚ x →
      (Fintype.card ι : Cardinal) ≤ Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range x ∪ Set.range (Complex.exp ∘ x))) := by
  constructor
  · intro hc ι _ x hx
    have h := hc _ (Set.finite_range x)
    have : Module.Finite ℚ (span ℚ (Set.range x)) :=
      Module.Finite.of_fg (fg_span (Set.finite_range x))
    rw [← finrank_eq_rank, finrank_span_eq_card hx, ← rank_differential_eq_trdeg] at h
    rw [← rank_differential_eq_trdeg, Set.range_comp]
    exact h
  · intro hc s hs
    obtain ⟨t, hts, he, hi⟩ := exists_linearIndependent ℚ s
    let _ := (hs.subset hts).fintype
    have ht := hc t Subtype.val hi
    rw [Set.range_comp, Subtype.range_coe_subtype] at ht
    rw [← he, rank_span_set (show LinearIndepOn ℚ id t from hi), Cardinal.mk_fintype]
    refine ht.trans ?_
    rw [← rank_differential_eq_trdeg, ← rank_differential_eq_trdeg]
    exact Submodule.rank_mono (span_mono (Set.image_mono
      (Set.union_subset_union hts (Set.image_mono hts))))

theorem unitHalfTurn_finrank : finrank ℚ (span ℚ unitHalfTurn) = 2 := by
  rw [unitHalfTurn, finrank_span_eq_card one_halfTurn_linearIndependent, Fintype.card_fin]

theorem defect_unitHalfTurn_le_two : expDefect unitHalfTurn ≤ 2 := by
  rw [expDefect, unitHalfTurn_finrank]
  exact Nat.sub_le _ _

/-- 最大欠損の正確な条件。個別の超越性はここでは仮定しない。 -/
theorem defect_unitHalfTurn_eq_two_iff :
    expDefect unitHalfTurn = 2 ↔ IsAlgebraic ℚ intrinsicE ∧ IsAlgebraic ℚ intrinsicPi := by
  have hs : unitHalfTurn.Finite := Set.finite_range _
  have : Module.Finite ℂ (span ℂ (expDifferentialGap '' unitHalfTurn)) :=
    Module.Finite.of_fg (fg_span (hs.image _))
  have h₂ (n : ℕ) : 2 - n = 2 ↔ n = 0 := by omega
  rw [expDefect, unitHalfTurn_finrank, h₂, Submodule.finrank_eq_zero]
  let f := Complex.ofRealAm.restrictScalars ℚ
  have hd (x : ℝ) : D ℚ ℂ (x : ℂ) = 0 ↔ IsAlgebraic ℚ x :=
    differential_eq_zero_iff.trans (isAlgebraic_algHom_iff f f.injective)
  have he : (intrinsicE : ℂ) ≠ 0 := by
    rw [intrinsicE_eq_exp_one]
    exact_mod_cast (Real.exp_pos 1).ne'
  have h₁ : expDifferentialGap 1 = 0 ↔ IsAlgebraic ℚ intrinsicE := by
    rw [expDifferentialGap_one, smul_eq_zero_iff_right (neg_ne_zero.mpr (inv_ne_zero he)), hd]
  have hπ : expDifferentialGap (intrinsicPi * Complex.I) = 0 ↔ IsAlgebraic ℚ intrinsicPi := by
    rw [expDifferentialGap_halfTurn_eq_I_smul, smul_eq_zero_iff_right Complex.I_ne_zero, hd]
  rw [← h₁, ← hπ, eq_bot_iff, span_le]
  constructor
  · intro h
    exact ⟨h (Set.mem_image_of_mem _ (show (1 : ℂ) ∈ unitHalfTurn from ⟨0, rfl⟩)),
      h (Set.mem_image_of_mem _ (show (intrinsicPi : ℂ) * Complex.I ∈ unitHalfTurn from ⟨1, rfl⟩))⟩
  · rintro ⟨he', hπ'⟩ _ ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · exact he'
    · exact hπ'

theorem defect_unitHalfTurn_eq_one_iff
    (ht : Transcendental ℚ intrinsicE ∨ Transcendental ℚ intrinsicPi) :
    expDefect unitHalfTurn = 1 ↔ ¬ AlgebraicIndependent ℚ ![intrinsicE, intrinsicPi] := by
  have hn : expDefect unitHalfTurn ≠ 2 := fun h =>
    ht.elim (fun h' => h' (defect_unitHalfTurn_eq_two_iff.mp h).1)
      (fun h' => h' (defect_unitHalfTurn_eq_two_iff.mp h).2)
  rw [← defect_unitHalfTurn_iff_real]
  have := defect_unitHalfTurn_le_two
  omega

theorem defect_unitHalfTurn_iff_uniform_separation :
    expDefect unitHalfTurn = 0 ↔
      ∀ D H, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ × ℕ in Filter.atTop,
        ∀ p ∈ boundedPolys D H, ∀ z ∈ enclosure k.1 k.2, ε < |observe p z| :=
  defect_unitHalfTurn_iff_real.trans independent_iff_uniform_separation

/-- 有限近似では、任意の有理導分が両方向とも消える。 -/
theorem derivation_finite_endpoints (δ : Derivation ℚ ℝ ℝ) (d n : ℕ) :
    δ (normalizedGNQ d : ℝ) = 0 ∧ δ (cosmicExpUpperQ d : ℝ) = 0 ∧
      δ (areaApprox n) = 0 ∧ δ (outerApprox n) = 0 := by
  have h {x : ℝ} (hx : IsAlgebraic ℚ x) : δ x = 0 :=
    derivation_zero_of_isAlgebraic (s := ∅) δ (by simp)
      (hx.extendScalars (algebraMap ℚ _).injective)
  exact ⟨h (isAlgebraic_ratCast _ _), h (isAlgebraic_ratCast _ _),
    h (areaApprox_algebraic n), h (outerApprox_algebraic n)⟩

open Filter
open scoped Topology

/-- 座標導分が存在すれば、有限近似から極限への移行点で不連続になる。 -/
theorem defect_unitHalfTurn_iff_coordinate_derivations :
    expDefect unitHalfTurn = 0 ↔ ∃ δ ε : Derivation ℚ ℝ ℝ,
      δ intrinsicE = 1 ∧ δ intrinsicPi = 0 ∧ ε intrinsicE = 0 ∧ ε intrinsicPi = 1 ∧
      ¬ ContinuousAt δ intrinsicE ∧ ¬ ContinuousAt ε intrinsicPi := by
  rw [defect_unitHalfTurn_iff_real]
  constructor
  · intro h
    have hi := differential_independent h
    obtain ⟨δ, hd⟩ := exists_derivation_of_differential_independent hi ![1, 0]
    obtain ⟨ε, he⟩ := exists_derivation_of_differential_independent hi ![0, 1]
    have h₁ : δ intrinsicE = 1 := hd 0
    have h₂ : ε intrinsicPi = 1 := he 1
    refine ⟨δ, ε, h₁, hd 1, he 0, h₂, ?_, ?_⟩
    · intro hc
      have ht := hc.tendsto.comp tendsto_normalizedGNQ_intrinsicE
      have hz : Tendsto (fun d => δ (normalizedGNQ d : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr (fun d => (derivation_finite_endpoints δ d 0).1.symm)
      exact one_ne_zero (h₁.symm.trans (tendsto_nhds_unique ht hz))
    · intro hc
      have ht := hc.tendsto.comp tendsto_areaApprox_intrinsicPi
      have hz : Tendsto (fun n => ε (areaApprox n)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr (fun n => (derivation_finite_endpoints ε 0 n).2.2.1.symm)
      exact one_ne_zero (h₂.symm.trans (tendsto_nhds_unique ht hz))
  · rintro ⟨δ, ε, h₁, h₂, h₃, h₄, _⟩
    exact (algebraicIndependent_pair_iff_det _ _).mpr ⟨δ, ε, by simp [h₁, h₂, h₃, h₄]⟩

end DkMath.Schanuel
