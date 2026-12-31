/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Algebra.DifferentialCriterion

#print "file: DkMath.Lib.Algebra.DifferentialRank"

/-!
# 生成体の超越次数と微分の階数
-/

noncomputable section
namespace DkMath.Lib.Algebra
open KaehlerDifferential Submodule

variable {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]

/-- 代数的な元を付け加えても微分の張る空間は増えない。 -/
theorem differential_mem_span_of_isAlgebraic {s : Set L} {z : L}
    (hz : IsAlgebraic (Algebra.adjoin K s) z) :
    D K L z ∈ span L (D K L '' s) := by
  by_contra h
  obtain ⟨f, hf, hker⟩ := exists_le_ker_of_notMem h
  exact hf (derivation_zero_of_isAlgebraic (f.compDer (D K L))
    (fun a ha => hker (subset_span ⟨a, ha, rfl⟩)) hz)

/-- 普遍微分が消えることは標数ゼロの体で代数性と同値。 -/
theorem differential_eq_zero_iff {K L : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] {z : L} : D K L z = 0 ↔ IsAlgebraic K z := by
  constructor
  · intro hz
    by_contra ht
    have hi : AlgebraicIndependent K ![z] := algebraicIndependent_iff_transcendental.mpr ht
    exact (differential_independent hi).ne_zero 0 hz
  · intro ha
    have hm := differential_mem_span_of_isAlgebraic (K := K) (s := ∅)
      (ha.extendScalars (algebraMap K _).injective)
    simpa using hm

omit [CharZero L] in
theorem differential_mem_span_of_mem_adjoin {s : Set L} {z : L}
    (hz : z ∈ IntermediateField.adjoin K s) :
    D K L z ∈ span L (D K L '' s) := by
  refine IntermediateField.adjoin_induction (F := K) (s := s)
    (motive := fun y _ => D K L y ∈ span L (D K L '' s))
    ?_ ?_ ?_ ?_ ?_ hz
  · intro a ha
    exact subset_span ⟨a, ha, rfl⟩
  · intro r
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a _ ha
    rw [Derivation.leibniz_inv]
    exact smul_mem _ _ ha
  · intro a b _ _ ha hb
    rw [Derivation.leibniz]
    exact add_mem (smul_mem _ _ hb) (smul_mem _ _ ha)

/-- 中間体の超越基底の微分は、拡大体内でも中間体の全微分を張る。 -/
theorem differential_mem_span_of_basis {E : IntermediateField K L} {ι : Type*}
    {x : ι → E} (hx : IsTranscendenceBasis K x) (z : E) :
    D K L z ∈ span L (Set.range fun i => D K L (x i)) := by
  let M := span L (Set.range fun i => D K L (x i))
  have hz := differential_mem_span_of_isAlgebraic (hx.isAlgebraic.1 z)
  change D K L (algebraMap E L z) ∈ M
  rw [← map_D K K E L]
  refine span_induction (p := fun v _ => KaehlerDifferential.map K K E L v ∈ M)
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [map_D]
    exact subset_span ⟨i, rfl⟩
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [map_smul]
    exact M.smul_of_tower_mem a hb

/-- 任意集合の微分の階数は、その生成体の超越次数に等しい。 -/
theorem rank_differential_eq_trdeg (K : Type*) [Field K] [Algebra K L] (s : Set L) :
    Module.rank L (span L (D K L '' s)) = Algebra.trdeg K (IntermediateField.adjoin K s) := by
  let E := IntermediateField.adjoin K s
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K E
  let v := fun i : t => D K L (i.val : L)
  have hv : LinearIndependent L v :=
    differential_independent (ht.1.map (f := E.val) E.val.injective.injOn)
  have he : span L (D K L '' s) = span L (Set.range v) := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      exact differential_mem_span_of_basis ht ⟨a, IntermediateField.subset_adjoin K s ha⟩
    · apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact differential_mem_span_of_mem_adjoin i.val.property
  rw [he, rank_span hv, Cardinal.mk_congr (Equiv.ofInjective v hv.injective).symm]
  exact ht.cardinalMk_eq_trdeg

end DkMath.Lib.Algebra
