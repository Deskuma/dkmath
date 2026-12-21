/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.BSD.Continuation
import DkMath.Lib.Cosmic.Gap.Analytic
import Mathlib.LinearAlgebra.Dimension.Finite

#print "file: DkMath.BSD.Rank"

/-! # BSD 階数等式の同値条件

有理点の有限生成性を明示した上で、階数等式を二方向の算術命題に分解する。
このファイルはどちらの算術命題も仮定なしには主張しない。
-/
noncomputable section
namespace DkMath.BSD
open Lib.Cosmic.Gap Filter Topology

def algebraicRank (E : WeierstrassCurve ℚ) [E.IsElliptic]
    [Module.Finite ℤ E.toAffine.Point] : ℕ :=
  Module.finrank ℤ E.toAffine.Point

def IndependentPoints (E : WeierstrassCurve ℚ) (m : ℕ) : Prop :=
  ∃ P : Fin m → E.toAffine.Point, LinearIndependent ℤ P

variable {E : WeierstrassCurve ℚ} (F : Continuation E)

/-- L(E,1+u) の u^i の係数。 -/
def centralCoeff (i : ℕ) : ℂ := PowerSeries.coeff i (taylorSeries F.L 1)

def VanishingFromPoints : Prop :=
  ∀ m, IndependentPoints E m → ∀ i < m, centralCoeff F i = 0

def PointsFromVanishing : Prop :=
  ∀ m, (∀ i < m, centralCoeff F i = 0) → IndependentPoints E m

theorem vanish_iff (m : ℕ) :
    (∀ i < m, centralCoeff F i = 0) ↔ (m : ℕ∞) ≤ analyticOrderAt F.L 1 := by
  rw [← taylor_order (F.entire 1)]
  exact ⟨PowerSeries.nat_le_order _ m, fun h i hi =>
    PowerSeries.coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le h)⟩

variable [E.IsElliptic] [Module.Finite ℤ E.toAffine.Point]

def RankFormula : Prop := analyticOrderAt F.L 1 = (algebraicRank E : ℕ∞)

theorem points_iff (m : ℕ) : IndependentPoints E m ↔ m ≤ algebraicRank E := by
  refine ⟨?_, exists_linearIndependent_of_le_finrank⟩
  rintro ⟨P, hP⟩
  simpa [algebraicRank] using hP.fintype_card_le_finrank

theorem vanishingFromPoints_iff :
    VanishingFromPoints F ↔ (algebraicRank E : ℕ∞) ≤ analyticOrderAt F.L 1 := by
  constructor
  · intro h
    exact (vanish_iff F _).mp (h _ ((points_iff _).mpr le_rfl))
  · intro h m hm
    exact (vanish_iff F m).mpr ((Nat.cast_le.mpr ((points_iff _).mp hm)).trans h)

theorem pointsFromVanishing_iff :
    PointsFromVanishing F ↔ analyticOrderAt F.L 1 ≤ (algebraicRank E : ℕ∞) := by
  rw [← ENat.forall_natCast_le_iff_le]
  simp only [PointsFromVanishing, vanish_iff, points_iff, Nat.cast_le]

theorem rankFormula_iff_directions :
    RankFormula F ↔ VanishingFromPoints F ∧ PointsFromVanishing F := by
  rw [vanishingFromPoints_iff, pointsFromVanishing_iff, and_comm]
  exact le_antisymm_iff

theorem rankFormula_iff_first_nonzero :
    RankFormula F ↔ centralCoeff F (algebraicRank E) ≠ 0 ∧
      ∀ i < algebraicRank E, centralCoeff F i = 0 := by
  rw [RankFormula, ← taylor_order (F.entire 1), PowerSeries.order_eq_nat]
  rfl

theorem rankFormula_iff_factor :
    RankFormula F ↔ ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g 1 ≠ 0 ∧
        ∀ᶠ s in 𝓝 1, F.L s = (s - 1) ^ algebraicRank E * g s :=
  local_factor_iff (F.entire 1)

theorem rankFormula_iff_limit :
    RankFormula F ↔ Tendsto (fun s => (s - 1) * logDeriv F.L s)
      (𝓝[≠] 1) (𝓝 (algebraicRank E : ℂ)) :=
  order_iff_logDeriv_limit (F.entire 1) (F.order_finite 1)

theorem rankFormula_leading_limit (h : RankFormula F) :
    Tendsto (fun s => F.L s / (s - 1) ^ algebraicRank E)
      (𝓝[≠] 1) (𝓝 (centralCoeff F (algebraicRank E))) :=
  leading_limit (F.entire 1) h

theorem rank_zero_iff (h : RankFormula F) : algebraicRank E = 0 ↔ F.L 1 ≠ 0 := by
  rw [← (F.entire 1).analyticOrderAt_eq_zero, show analyticOrderAt F.L 1 = _ from h]
  simp

end DkMath.BSD
