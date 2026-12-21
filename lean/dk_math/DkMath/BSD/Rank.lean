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

/-- 階数等式から、中心を u = 0 に移した会話の Gap 表現を得る。 -/
theorem rankFormula_shifted (h : RankFormula F) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 0, F.L (1 + u) / g u = u ^ algebraicRank E := by
  obtain ⟨g, hg, hne, he⟩ := (rankFormula_iff_factor F).mp h
  have ht : Tendsto (fun u : ℂ => 1 + u) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun u : ℂ => 1 + u) := by fun_prop
    simpa only [add_zero] using hc.tendsto 0
  refine ⟨fun u => g (1 + u), ?_, by simpa using hne, ?_⟩
  · exact AnalyticAt.comp (by simpa using hg : AnalyticAt ℂ g (1 + 0))
      (show AnalyticAt ℂ (fun u => 1 + u) 0 by fun_prop)
  · filter_upwards [ht.eventually he, ht.eventually (hg.continuousAt.eventually_ne hne)]
      with u hu hgu
    rw [hu, mul_div_cancel_right₀ _ hgu, add_sub_cancel_left]

/-- 有限生成性と解析接続の存在を含めた ℚ 上の階数版の主張。 -/
def RankConjecture : Prop :=
  ∀ (C : WeierstrassCurve ℚ) [C.IsElliptic],
    ∃ (_ : Module.Finite ℤ C.toAffine.Point) (G : Continuation C), RankFormula G

/-- 両方向の算術的主張は個別の解析接続の選択に依存しない。 -/
theorem rankConjecture_iff :
    RankConjecture ↔ ∀ (C : WeierstrassCurve ℚ) [C.IsElliptic],
      Module.Finite ℤ C.toAffine.Point ∧ Nonempty (Continuation C) ∧
      ∀ G : Continuation C, VanishingFromPoints G ∧ PointsFromVanishing G := by
  constructor
  · intro h C hC
    obtain ⟨hfin, G, hG⟩ := h C
    refine ⟨hfin, ⟨G⟩, fun H => (rankFormula_iff_directions H).mp ?_⟩
    unfold RankFormula at *
    rw [H.unique G]
    exact hG
  · intro h C hC
    obtain ⟨hfin, ⟨G⟩, hd⟩ := h C
    exact ⟨hfin, G, (rankFormula_iff_directions G).mpr (hd G)⟩

end DkMath.BSD
