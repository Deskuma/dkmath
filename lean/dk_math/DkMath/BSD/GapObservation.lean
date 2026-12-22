/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.BSD.Rank
import DkMath.BSD.Observation
import DkMath.Lib.Cosmic.Gap.Generation

#print "file: DkMath.BSD.GapObservation"

/-! # 中心次数を再帰と Hasse 微分で観測する -/
namespace DkMath.BSD
open Lib.Cosmic.Gap Filter Topology Polynomial CosmicFormula
variable {E : WeierstrassCurve ℚ} (F : Continuation E)

/-- 任意の x で生成した第二成分が、解析的な非消失因子を除いた中心形になる。 -/
theorem analyticRank_gapState :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 0, ∀ x, F.L (1 + u) / g u = (gapState x u (analyticRank F)).2 := by
  obtain ⟨g, hg, _, hn, he⟩ := analyticRank_shifted F
  refine ⟨g, hg, hn, ?_⟩
  filter_upwards [he, hg.continuousAt.eventually_ne hn] with u hu hgu x
  rw [hu, mul_div_cancel_right₀ _ hgu, gapState_gap]

/-- 中心変数を有限段で分割し、残りを保持したまま L の局所形を復元する。 -/
theorem analyticRank_nested :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 0, ∀ a b : ℕ → ℂ, b 0 = u → (∀ i, b i = a i + b (i + 1)) →
        ∀ N, F.L (1 + u) = ((∑ i ∈ Finset.range N,
          a i * GTail (analyticRank F) 1 (a i) (b (i + 1))) + b N ^ analyticRank F) * g u := by
  obtain ⟨g, hg, _, hn, he⟩ := analyticRank_shifted F
  refine ⟨g, hg, hn, ?_⟩
  filter_upwards [he] with u hu a b hb h N
  rw [nested_gap_conservation _ _ _ h, hb, hu]

/-- KUS の整数多項式に保存した中心次数と実際の Taylor 係数の照合。 -/
theorem central_hasse_iff (k : ℕ) :
    (hasseDeriv k (observe 0 (analyticRank F)).blueprint).eval 0 = 1 ↔
      centralCoeff F k ≠ 0 ∧ ∀ i < k, centralCoeff F i = 0 := by
  change (hasseDeriv k (gap (analyticRank F) : ℤ[X])).eval 0 = 1 ↔ _
  have h : analyticOrderAt F.L 1 = (k : ℕ∞) ↔
      centralCoeff F k ≠ 0 ∧ ∀ i < k, centralCoeff F i = 0 := by
    rw [← taylor_order (F.entire 1), PowerSeries.order_eq_nat]
    rfl
  rw [← h, analyticRank_spec, Nat.cast_inj, hasse_gap_origin]
  split <;> simp_all

theorem rankFormula_iff_hasse [E.IsElliptic] [Module.Finite ℤ E.toAffine.Point] :
    RankFormula F ↔
      (hasseDeriv (algebraicRank E) (observe 0 (analyticRank F)).blueprint).eval 0 = 1 := by
  rw [central_hasse_iff, rankFormula_iff_first_nonzero]

end DkMath.BSD
