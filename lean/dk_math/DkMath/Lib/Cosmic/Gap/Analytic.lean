/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.Gap.Series
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic

#print "file: DkMath.Lib.Cosmic.Gap.Analytic"

/-! # 複素解析における消失次数の二つの観測 -/
noncomputable section
namespace DkMath.Lib.Cosmic.Gap
open Filter Topology

variable {f : ℂ → ℂ} {a : ℂ} {n : ℕ}

/-- 中心 a の Taylor 係数を持つ形式冪級数。 -/
def taylorSeries (f : ℂ → ℂ) (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun i => iteratedDeriv i f a / i.factorial

theorem taylor_order (hf : AnalyticAt ℂ f a) :
    (taylorSeries f a).order = analyticOrderAt f a := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro m
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
  have hc (i : ℕ) : PowerSeries.coeff i (taylorSeries f a) = 0 ↔ iteratedDeriv i f a = 0 := by
    simp [taylorSeries, Nat.factorial_ne_zero]
  constructor
  · intro h i hi
    exact (hc i).mp (PowerSeries.coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le h))
  · intro h
    exact PowerSeries.nat_le_order _ m (fun i hi => (hc i).mpr (h i hi))

theorem local_factor_iff (hf : AnalyticAt ℂ f a) :
    analyticOrderAt f a = (n : ℕ∞) ↔
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
        ∀ᶠ z in 𝓝 a, f z = (z - a) ^ n * g z :=
  hf.analyticOrderAt_eq_natCast

theorem mul_logDeriv_pow (d : ℕ) {u : ℂ} (hu : u ≠ 0) :
    u * logDeriv (· ^ d) u = d := by rw [logDeriv_pow, mul_div_cancel₀ _ hu]

/-- 解析的な非消失因子の寄与は中心に近づくと消える。 -/
theorem tendsto_mul_logDeriv (hf : AnalyticAt ℂ f a)
    (h : analyticOrderAt f a = (n : ℕ∞)) :
    Tendsto (fun z => (z - a) * logDeriv f z) (𝓝[≠] a) (𝓝 (n : ℂ)) := by
  obtain ⟨g, hg, hga, he⟩ := (local_factor_iff hf).mp h
  have hlog : ContinuousAt (logDeriv g) a :=
    hg.deriv.continuousAt.div hg.continuousAt hga
  have ht : Tendsto (fun z => (n : ℂ) + (z - a) * logDeriv g z) (𝓝[≠] a) (𝓝 (n : ℂ)) := by
    have hc : ContinuousAt (fun z => (n : ℂ) + (z - a) * logDeriv g z) a :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hlog)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have he' : f =ᶠ[𝓝[≠] a] (fun z => (z - a) ^ n) * g := he.filter_mono nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [logDeriv_congr_nhdsNE he', self_mem_nhdsWithin,
    (hg.continuousAt.eventually_ne hga).filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hz hza hn hd
  have hu : z - a ≠ 0 := sub_ne_zero.mpr hza
  have hd' : DifferentiableAt ℂ (fun y => y - a) z := (differentiableAt_id (𝕜 := ℂ) (x := z)).sub_const a
  rw [hz, logDeriv_mul (f := fun w => (w - a) ^ n) z (pow_ne_zero n hu) hn (hd'.pow n) hd.differentiableAt,
    logDeriv_fun_pow hd', mul_add]
  simp [logDeriv_apply]
  field_simp

theorem order_iff_logDeriv_limit (hf : AnalyticAt ℂ f a) (hfin : analyticOrderAt f a ≠ ⊤) :
    analyticOrderAt f a = (n : ℕ∞) ↔
      Tendsto (fun z => (z - a) * logDeriv f z) (𝓝[≠] a) (𝓝 (n : ℂ)) := by
  refine ⟨tendsto_mul_logDeriv hf, fun ht => ?_⟩
  have he := (ENat.natCast_toNat_eq_self.mpr hfin).symm
  have hn := tendsto_nhds_unique (tendsto_mul_logDeriv hf he) ht
  exact he.trans (congrArg Nat.cast (Nat.cast_injective (R := ℂ) hn))

theorem iteratedDeriv_of_factor {g : ℂ → ℂ} (hg : AnalyticAt ℂ g a)
    (he : ∀ᶠ z in 𝓝 a, f z = (z - a) ^ n * g z) :
    iteratedDeriv n f a = n.factorial * g a := by
  induction n generalizing f g with
  | zero => simpa using he.self_of_nhds
  | succ n ih =>
    let r := fun z => ((n + 1 : ℕ) : ℂ) * g z + (z - a) * deriv g z
    have hr : AnalyticAt ℂ r a := by unfold r; have := hg.deriv; fun_prop
    have hd : deriv f =ᶠ[𝓝 a] deriv (fun z => (z - a) ^ (n + 1) * g z) :=
      Filter.EventuallyEq.deriv he
    have hr' : ∀ᶠ z in 𝓝 a, deriv f z = (z - a) ^ n * r z := by
      filter_upwards [hd, hg.eventually_analyticAt] with z hz hgz
      have hsub : HasDerivAt (fun w => w - a) 1 z := (hasDerivAt_id' z).sub_const a
      erw [hz, ((hsub.pow (n + 1)).mul hgz.differentiableAt.hasDerivAt).deriv]
      simp [r, pow_succ]
      ring
    rw [iteratedDeriv_succ', ih hr hr', Nat.factorial_succ]
    simp [r]
    ring

theorem leading_limit (hf : AnalyticAt ℂ f a) (h : analyticOrderAt f a = (n : ℕ∞)) :
    Tendsto (fun z => f z / (z - a) ^ n) (𝓝[≠] a)
      (𝓝 (PowerSeries.coeff n (taylorSeries f a))) := by
  obtain ⟨g, hg, _, he⟩ := (local_factor_iff hf).mp h
  rw [taylorSeries, PowerSeries.coeff_mk, iteratedDeriv_of_factor hg he,
    mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)]
  apply (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hza
  rw [hz, mul_div_cancel_left₀ _ (pow_ne_zero n (sub_ne_zero.mpr hza))]

end DkMath.Lib.Cosmic.Gap
