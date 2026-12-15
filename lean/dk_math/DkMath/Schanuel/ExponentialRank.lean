/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Schanuel.DifferentialRank
import DkMath.CosmicFormula.ExponentialDifferential

#print "file: DkMath.Schanuel.ExponentialRank"

/-!
# 指数差分の階数とシャヌエル予想の有限集合版

差分の階数は有理線形階数と生成体の超越次数の両方の下界を与える。
前者との一致は追加の仮説として分離する。
-/

noncomputable section
namespace DkMath.Schanuel
open CosmicFormula KaehlerDifferential Submodule Module

/-- 有限集合で測る有理次元から複素次元への損失。 -/
def expDefect (s : Set ℂ) : ℕ :=
  finrank ℚ (span ℚ s) - finrank ℂ (span ℂ (expDifferentialGap '' s))

theorem expDefect_eq_zero_iff {s : Set ℂ} (hs : s.Finite) :
    expDefect s = 0 ↔
      finrank ℚ (span ℚ s) = finrank ℂ (span ℂ (expDifferentialGap '' s)) :=
  Nat.sub_eq_zero_iff_le.trans (expDifferentialGap_finrank_le hs).ge_iff_eq'

theorem expDefect_range_eq_zero_iff {ι : Type*} [Finite ι] {x : ι → ℂ}
    (hx : LinearIndependent ℚ x) :
    expDefect (Set.range x) = 0 ↔ LinearIndependent ℂ (expDifferentialGap ∘ x) := by
  let := Fintype.ofFinite ι
  rw [expDefect_eq_zero_iff (Set.finite_range _), finrank_span_eq_card hx,
    ← Set.range_comp, linearIndependent_iff_card_eq_finrank_span]
  rfl

theorem expGap_span_le (s : Set ℂ) :
    span ℂ (expDifferentialGap '' s) ≤ span ℂ (D ℚ ℂ '' (s ∪ Complex.exp '' s)) := by
  apply span_le.mpr
  rintro _ ⟨z, hz, rfl⟩
  change D ℚ ℂ z - (Complex.exp z)⁻¹ • D ℚ ℂ (Complex.exp z) ∈ _
  exact sub_mem (subset_span ⟨z, Or.inl hz, rfl⟩)
    (smul_mem _ _ (subset_span ⟨_, Or.inr ⟨z, hz, rfl⟩, rfl⟩))

/-- 差分は z と exp z の微分の線形結合なので、階数は生成体の超越次数以下。 -/
theorem expGap_rank_le_trdeg (s : Set ℂ) :
    Module.rank ℂ (span ℂ (expDifferentialGap '' s)) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (s ∪ Complex.exp '' s)) := by
  rw [← rank_differential_eq_trdeg]
  exact Submodule.rank_mono (expGap_span_le s)

/-- シャヌエル予想の有限集合版。 -/
def SchanuelConjecture : Prop :=
  ∀ s : Set ℂ, s.Finite → Module.rank ℚ (span ℚ s) ≤
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (s ∪ Complex.exp '' s))

/-- 有限集合で指数差分が階数を保存するという仮説。 -/
def ExpRankPreserved : Prop := ∀ s : Set ℂ, s.Finite → expDefect s = 0

theorem schanuel_bound_of_defect_zero {s : Set ℂ} (hs : s.Finite) (h : expDefect s = 0) :
    Module.rank ℚ (span ℚ s) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (s ∪ Complex.exp '' s)) := by
  have : Module.Finite ℚ (span ℚ s) := Module.Finite.of_fg (fg_span hs)
  have : Module.Finite ℂ (span ℂ (expDifferentialGap '' s)) :=
    Module.Finite.of_fg (fg_span (hs.image _))
  rw [← finrank_eq_rank, (expDefect_eq_zero_iff hs).mp h, finrank_eq_rank]
  exact expGap_rank_le_trdeg s

theorem ExpRankPreserved.schanuel (h : ExpRankPreserved) : SchanuelConjecture :=
  fun s hs => schanuel_bound_of_defect_zero hs (h s hs)

/-- 各点で二項の少なくとも片方が消えるとき、差分だけで全方向を回収できる。 -/
theorem expGap_span_eq_of_vanishing {s : Set ℂ}
    (h : ∀ z ∈ s, D ℚ ℂ z = 0 ∨ D ℚ ℂ (Complex.exp z) = 0) :
    span ℂ (expDifferentialGap '' s) = span ℂ (D ℚ ℂ '' (s ∪ Complex.exp '' s)) := by
  apply le_antisymm (expGap_span_le s)
  let M := span ℂ (expDifferentialGap '' s)
  have both (z : ℂ) (hz : z ∈ s) : D ℚ ℂ z ∈ M ∧ D ℚ ℂ (Complex.exp z) ∈ M := by
    have hw : D ℚ ℂ z - (Complex.exp z)⁻¹ • D ℚ ℂ (Complex.exp z) ∈ M :=
      subset_span ⟨z, hz, rfl⟩
    rcases h z hz with hd | hd
    · rw [hd, zero_sub, neg_mem_iff] at hw
      exact ⟨hd ▸ M.zero_mem, (M.smul_mem_iff (inv_ne_zero (Complex.exp_ne_zero z))).mp hw⟩
    · rw [hd, smul_zero, sub_zero] at hw
      exact ⟨hw, hd ▸ M.zero_mem⟩
  apply span_le.mpr
  rintro _ ⟨z, hz | ⟨w, hw, rfl⟩, rfl⟩
  · exact (both z hz).1
  · exact (both w hw).2

theorem expGap_rank_eq_of_vanishing {s : Set ℂ}
    (h : ∀ z ∈ s, D ℚ ℂ z = 0 ∨ D ℚ ℂ (Complex.exp z) = 0) :
    Module.rank ℂ (span ℂ (expDifferentialGap '' s)) =
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (s ∪ Complex.exp '' s)) := by
  rw [expGap_span_eq_of_vanishing h, rank_differential_eq_trdeg]

theorem expDefect_eq_zero_iff_schanuel_bound {s : Set ℂ} (hs : s.Finite)
    (h : ∀ z ∈ s, D ℚ ℂ z = 0 ∨ D ℚ ℂ (Complex.exp z) = 0) :
    expDefect s = 0 ↔ Module.rank ℚ (span ℚ s) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (s ∪ Complex.exp '' s)) := by
  refine ⟨schanuel_bound_of_defect_zero hs, fun hb => ?_⟩
  have : Module.Finite ℚ (span ℚ s) := Module.Finite.of_fg (fg_span hs)
  have : Module.Finite ℂ (span ℂ (expDifferentialGap '' s)) :=
    Module.Finite.of_fg (fg_span (hs.image _))
  rw [← expGap_rank_eq_of_vanishing h, ← finrank_eq_rank, ← finrank_eq_rank,
    Nat.cast_le] at hb
  exact Nat.sub_eq_zero_iff_le.mpr hb

theorem SchanuelConjecture.defect_zero (hc : SchanuelConjecture) {s : Set ℂ} (hs : s.Finite)
    (h : ∀ z ∈ s, IsAlgebraic ℚ z ∨ IsAlgebraic ℚ (Complex.exp z)) :
    expDefect s = 0 := by
  have hd {z : ℂ} (hz : IsAlgebraic ℚ z) : D ℚ ℂ z = 0 := by
    have hm := differential_mem_span_of_isAlgebraic (K := ℚ) (s := ∅)
      (hz.extendScalars (algebraMap ℚ _).injective)
    simpa using hm
  exact (expDefect_eq_zero_iff_schanuel_bound hs (fun z hz =>
    (h z hz).imp hd hd)).mpr (hc s hs)

end DkMath.Schanuel
