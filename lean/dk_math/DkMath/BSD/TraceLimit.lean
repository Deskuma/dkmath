/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.BSD.PascalTrace
import Mathlib.NumberTheory.Padics.RingHoms

#print "file: DkMath.BSD.TraceLimit"

/-! # 局所係数の p 進極限と Teichmüller 代表 -/
namespace DkMath.BSD
open Filter Topology CosmicFormula Lib.Cosmic
variable {p : ℕ} [Fact p.Prime]

private theorem norm_p_lt : ‖(p : ℤ_[p])‖ < 1 :=
  (PadicInt.norm_lt_one_iff_dvd _).mpr (dvd_refl _)

private theorem cast_bound {t : ℕ} {x : ℤ} (h : (p : ℤ) ^ t ∣ x) :
    ‖(x : ℤ_[p])‖ ≤ ‖(p : ℤ_[p])‖ ^ t := by
  obtain ⟨k, rfl⟩ := h
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

private theorem residue_eq (x y : ℤ_[p]) :
    PadicInt.toZMod x = PadicInt.toZMod y ↔ (p : ℤ_[p]) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

/-- 同じ剰余の二つの固定点を引くと、GN が差に掛かる。GN は p の倍数なので
差が非零ならば GN = 1 と矛盾する。剰余 0 と p = 2 も含む。 -/
theorem fixed_unique {x y : ℤ_[p]} (hx : x ^ p = x) (hy : y ^ p = y)
    (h : PadicInt.toZMod x = PadicInt.toZMod y) : x = y := by
  have hg := prime_dvd_gn_of_dvd (Fact.out : p.Prime) ((residue_eq x y).mp h) y
  have he := powerCore_eq_gtail_one p y (x - y)
  rw [powerCore, add_sub_cancel, hx, hy] at he
  by_contra hne
  have hone : GN p (x - y) y = 1 :=
    mul_left_cancel₀ (sub_ne_zero.mpr hne) (he.symm.trans (mul_one _).symm)
  rw [hone, ← PadicInt.norm_lt_one_iff_dvd, norm_one] at hg
  exact lt_irrefl _ hg

theorem exists_fixed_limit (p : ℕ) [Fact p.Prime] (x : ℤ) :
    ∃ w : ℤ_[p], Tendsto (fun t : ℕ => (x : ℤ_[p]) ^ (p ^ t)) atTop (𝓝 w) ∧
      w ^ p = w ∧ PadicInt.toZMod w = (x : ZMod p) := by
  have hc : CauchySeq (fun t : ℕ => (x : ℤ_[p]) ^ (p ^ t)) := by
    apply cauchySeq_of_le_geometric _ 1 (norm_p_lt (p := p))
    intro t
    rw [one_mul, dist_comm, dist_eq_norm]
    simpa only [Int.cast_sub, Int.cast_pow] using cast_bound
      ((pow_dvd_pow (p : ℤ) (Nat.le_succ t)).trans (fermat_gn_lift Fact.out x t))
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨w, hw, tendsto_nhds_unique (hw.pow p) ?_, ?_⟩
  · simpa only [Function.comp_def, pow_succ p, pow_mul] using
      hw.comp (tendsto_add_atTop_nat 1)
  · obtain ⟨t, ht⟩ := (Metric.tendsto_nhds.mp hw 1 zero_lt_one).exists
    rw [dist_eq_norm, PadicInt.norm_lt_one_iff_dvd, ← residue_eq] at ht
    simpa only [map_pow, map_intCast, ZMod.pow_card_pow] using ht.symm

/-- Teichmüller 代表を剰余類ごとに選ぶ。 -/
noncomputable def teichLift (c : ZMod p) : ℤ_[p] :=
  (exists_fixed_limit p c.val).choose

theorem teichLift_spec (c : ZMod p) :
    teichLift c ^ p = teichLift c ∧ PadicInt.toZMod (teichLift c) = c := by
  simpa [teichLift] using (exists_fixed_limit p c.val).choose_spec.2

theorem tendsto_teichLift (p : ℕ) [Fact p.Prime] (x : ℤ) :
    Tendsto (fun t : ℕ => (x : ℤ_[p]) ^ (p ^ t)) atTop (𝓝 (teichLift (x : ZMod p))) := by
  obtain ⟨w, hw, h₁, h₂⟩ := exists_fixed_limit p x
  obtain ⟨h₃, h₄⟩ := teichLift_spec (x : ZMod p)
  rwa [← fixed_unique h₁ h₃ (h₂.trans h₄.symm)]


/-- 反復ごとに少なくとも一桁ずつ代表に近づく。 -/
theorem teichLift_precision (p : ℕ) [Fact p.Prime] (x : ℤ) (t : ℕ) :
    (p : ℤ_[p]) ^ (t + 1) ∣ (x : ℤ_[p]) ^ (p ^ t) - teichLift (x : ZMod p) := by
  obtain ⟨hw, hc⟩ := teichLift_spec (x : ZMod p)
  induction t with
  | zero =>
    rw [pow_zero, pow_one, pow_one, ← residue_eq, map_intCast, hc]
  | succ t ih =>
    have hg := prime_dvd_gn_of_dvd (Fact.out : p.Prime)
      ((dvd_pow_self _ (Nat.succ_ne_zero t)).trans ih) (teichLift (x : ZMod p))
    have h := powerCore_eq_gtail_one p (teichLift (x : ZMod p))
      ((x : ℤ_[p]) ^ (p ^ t) - teichLift (x : ZMod p))
    rw [powerCore, add_sub_cancel, hw] at h
    rw [pow_succ p, pow_mul, h, pow_succ]
    exact mul_dvd_mul ih hg

/-- 合同列を直接 Teichmüller 代表と比較する。 -/
theorem tendsto_of_lift (x : ℤ) (A : ℕ → ℤ)
    (h : ∀ t, (p : ℤ) ^ t ∣ x ^ (p ^ t) - A t) :
    Tendsto (fun t => (A t : ℤ_[p])) atTop (𝓝 (teichLift (x : ZMod p))) := by
  have he : Tendsto (fun t => ((x ^ (p ^ t) - A t : ℤ) : ℤ_[p])) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => cast_bound (h t))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p_lt)
  simpa only [Int.cast_sub, Int.cast_pow, sub_sub_cancel, sub_zero] using
    (tendsto_teichLift p x).sub he

theorem tendsto_tracePower {q : ℤ} (hq : (p : ℤ) ∣ q) (a : ℤ) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun t : ℕ => (tracePower q a (n * p ^ t) : ℤ_[p])) atTop
      (𝓝 (teichLift (tracePower q a n : ZMod p))) :=
  tendsto_of_lift _ (fun t => tracePower q a (n * p ^ t))
    fun t => (dvd_mul_right _ _).trans (tracePower_lift Fact.out hq a hn t)

section Local
variable (R₀ : Type*) [CommRing R₀] [IsDomain R₀] [IsDiscreteValuationRing R₀]
  {K : Type*} [Field K] [Algebra R₀ K] [IsFractionRing R₀ K] (E : WeierstrassCurve K)
  [Finite (IsLocalRing.ResidueField R₀)] [CharP (IsLocalRing.ResidueField R₀) p]

/-- 良い還元の局所係数の極限。n = 0 は局所対数微分の定数項なので除外する。 -/
theorem tendsto_localTrace (h : (E.minimal R₀).HasGoodReduction R₀) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun t : ℕ => (localTrace R₀ E (n * p ^ t) : ℤ_[p])) atTop
      (𝓝 (teichLift (localTrace R₀ E n : ZMod p))) :=
  tendsto_of_lift _ (fun t => localTrace R₀ E (n * p ^ t))
    fun t => (dvd_mul_right _ _).trans (localTrace_lift R₀ E h hn t)

end Local


@[simp] theorem teichLift_zero : teichLift (0 : ZMod p) = 0 := by
  obtain ⟨hw, hc⟩ := teichLift_spec (0 : ZMod p)
  exact fixed_unique hw (zero_pow (Fact.out : p.Prime).ne_zero) (by simpa using hc)

/-- 有限段でも極限と少なくとも t+1 桁一致する。 -/
theorem tracePower_precision {q : ℤ} (hq : (p : ℤ) ∣ q) (a : ℤ) {n : ℕ}
    (hn : 0 < n) (t : ℕ) :
    (p : ℤ_[p]) ^ (t + 1) ∣ (tracePower q a (n * p ^ t) : ℤ_[p]) -
      teichLift (tracePower q a n : ZMod p) := by
  have h := (mul_dvd_mul_left ((p : ℤ) ^ t) (hq.trans (dvd_pow_self q hn.ne'))).trans
    (tracePower_lift Fact.out hq a hn t)
  rw [← pow_succ] at h
  have hc := map_dvd (Int.castRingHom ℤ_[p]) h
  simp only [map_pow, map_sub, map_natCast, Int.coe_castRingHom] at hc
  simpa only [sub_sub_sub_cancel_left] using
    dvd_sub (teichLift_precision p (tracePower q a n) t) hc

end DkMath.BSD
