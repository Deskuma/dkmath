/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.Analysis.Analytic.Order

#print "file: DkMath.BSD.Continuation"

/-! # 楕円曲線の L 級数と解析接続
右半平面での収束と一致、および全平面での解析性を入力とする。
恒等零でないことは Euler 積の第 1 係数から導く。
-/
noncomputable section
namespace DkMath.BSD
open Filter Topology ArithmeticFunction

/-- すべての因子が正規化されていれば Euler 積の第 1 係数も 1。 -/
theorem eulerProduct_one {ι : Type*} (f : ι → ArithmeticFunction ℤ)
    (h : ∀ i, f i 1 = 1) : eulerProduct f 1 = 1 := by
  let : UniformSpace (ArithmeticFunction ℤ) := ArithmeticFunction.uniformSpace
  classical
  by_cases hf : Multipliable f
  · have hprod (s : Finset ι) : (∏ i ∈ s, f i) 1 = 1 := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.prod_insert ha, mul_apply_one, h, ih, one_mul]
    let : UniformSpace ℤ := ⊥
    have hi : Topology.IsInducing ((↑) : ArithmeticFunction ℤ → (ℕ → ℤ)) := ⟨rfl⟩
    have ht : Tendsto (fun s : Finset ι => ∏ i ∈ s, f i) atTop (𝓝 (eulerProduct f)) :=
      hf.hasProd
    rw [hi.tendsto_nhds_iff, tendsto_pi_nhds] at ht
    have ht1 : Tendsto (fun _ : Finset ι => (1 : ℤ)) atTop (𝓝 (eulerProduct f 1)) := by
      simpa only [Function.comp_apply, hprod] using ht 1
    exact tendsto_nhds_unique ht1 tendsto_const_nhds
  · rw [eulerProduct, tprod_eq_one_of_not_multipliable hf, one_one]

variable (E : WeierstrassCurve ℚ)

theorem LFunction_one : E.LFunction 1 = 1 := by
  unfold WeierstrassCurve.LFunction
  apply eulerProduct_one
  intro p
  simp [WeierstrassCurve.localEulerFactor, ofPowerSeries_apply_one,
    WeierstrassCurve.localPowerSeries]

/-- 収束する右半平面で Mathlib の級数に一致する整関数。 -/
structure Continuation where
  L : ℂ → ℂ
  entire : ∀ z, AnalyticAt ℂ L z
  σ : ℝ
  summable : ∀ s : ℂ, σ < s.re → LSeriesSummable ((↑) ∘ E.LFunction) s
  agrees : ∀ s : ℂ, σ < s.re → L s = E.LSeries s

namespace Continuation
variable {E} (F G : Continuation E)

theorem unique : F.L = G.L := by
  have h : AnalyticOnNhd ℂ F.L Set.univ := fun z _ => F.entire z
  apply h.eq_of_eventuallyEq (fun z _ => G.entire z) (z₀ := ((max F.σ G.σ + 1 : ℝ) : ℂ))
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show max F.σ G.σ < (((max F.σ G.σ + 1 : ℝ) : ℂ)).re by simp))] with s hs
  exact (F.agrees s (max_lt_iff.mp hs).1).trans (G.agrees s (max_lt_iff.mp hs).2).symm

theorem tendsto_one : Tendsto (fun x : ℝ => F.L x) atTop (𝓝 1) := by
  have hs := F.summable ((F.σ + 1 : ℝ) : ℂ) (by simp)
  have ht := LSeries.tendsto_atTop (hs.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
  simp only [Function.comp_apply, LFunction_one, Int.cast_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop F.σ] with x hx
  exact (F.agrees x hx).symm

theorem order_finite (z : ℂ) : analyticOrderAt F.L z ≠ ⊤ := by
  rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z F.entire]
  intro h
  have ht := F.tendsto_one
  rw [h] at ht
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

end Continuation
end DkMath.BSD
