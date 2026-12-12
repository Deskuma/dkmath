/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.GNUniformCalibration
import DkMath.ABC.GNGeneralHenselLift
import DkMath.ABC.GNBalanceDepthLayers

namespace DkMath.ABC
open DkMath.CosmicFormulaBinom

/-- Finite induction along the simple cubic root modulo seven. -/
theorem exists_pos_cubic_GN_seven_pow_dvd (k : ℕ) :
    ∃ a : ℕ, 0 < a ∧ 7 ^ (k + 1) ∣ GN 3 a 1 := by
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨a, ha, hdiv⟩ := ih
    let T : Triple := ⟨a, 1, a + 1, rfl, Nat.coprime_one_right a⟩
    obtain ⟨t, ht, _⟩ := T.existsUnique_GN_lift_digit (d := 3) (q := 7) (j := k + 1)
      (by decide) ha Nat.zero_lt_one (by decide) (by decide) (by omega) hdiv
    exact ⟨a + t * 7 ^ (k + 1), by omega, ht.2⟩

theorem exists_cubic_seven_depth (K : ℕ) :
    ∃ T : Triple, 0 < T.a ∧ 0 < T.b ∧ 7 ∈ GNNonExceptionalSupport 3 T.a T.b ∧
      K + 1 ≤ padicValNat 7 (GN 3 T.a T.b) := by
  obtain ⟨a, ha, hd⟩ := exists_pos_cubic_GN_seven_pow_dvd K
  have hq : Nat.Prime 7 := by decide
  have hn := GN_ne_zero_nat_of_two_le (d := 3) (by decide) ha (by decide : 0 < (1 : ℕ))
  refine ⟨⟨a, 1, a + 1, rfl, Nat.coprime_one_right a⟩, ha, Nat.zero_lt_one, ?_,
    (padicValNat_le_iff_dvd hq hn _).mpr hd⟩
  exact Finset.mem_filter.mpr ⟨mem_support_factorization_iff.mpr
    ⟨hn, hq, dvd_trans (dvd_pow_self 7 (by omega)) hd⟩, by decide⟩

/-- A bound on output debt relative to input support controls the residual. -/
theorem Triple.GNCalibrationResidual_le_of_output_debt (T : Triple) {p B : ℕ}
    (hp : p.Prime) (ho : Odd p) (ha : 0 < T.a) (hb : 0 < T.b)
    (hB : 1 ≤ B) {ε : ℝ} (he : 0 ≤ ε)
    (hdebt : sqTail T.c ≤ B * rad (T.a * T.b)) :
    GNCalibrationResidual T p (((p - 1 : ℕ) : ℝ) * (1 + ε)) ≤
      ((p - 1 : ℕ) : ℝ) * Real.log B + Real.log p := by
  have hc : T.c ≠ 0 := by rw [← T.hsum]; omega
  have hs : sqTail T.c ≠ 0 := by
    intro hz
    have hh := nat_eq_sqTail_mul_rad T.c hc
    rw [hz, zero_mul] at hh
    exact hc hh
  have hr := rad_pos (mul_pos ha hb)
  have hl := Real.log_le_log (show 0 < (sqTail T.c : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hs)
    (show (sqTail T.c : ℝ) ≤ (B : ℝ) * (rad (T.a * T.b) : ℝ) by exact_mod_cast hdebt)
  rw [Real.log_mul (by exact_mod_cast (show B ≠ 0 by omega))
    (by exact_mod_cast hr.ne')] at hl
  have hg : T.abcGap ≤ Real.log B := by
    change Real.log (T.c : ℝ) - Real.log (rad (T.a * T.b * T.c) : ℝ) ≤ _
    rw [T.log_abcGap_eq_log_sqTail_sub_log_rad_ab ha hb]
    linarith
  have hR : 0 ≤ T.radLog := Real.log_nonneg (by
    exact_mod_cast rad_pos (mul_pos (mul_pos ha hb) (Nat.pos_of_ne_zero hc)))
  have h := mul_le_mul_of_nonneg_left (show T.abcGap - ε * T.radLog ≤ Real.log B by
    linarith [mul_nonneg he hR]) (show 0 ≤ ((p - 1 : ℕ) : ℝ) by positivity)
  have herr := (abs_le.mp (T.GNCalibrationResidual_error hp ho ha hb ε)).2
  linarith

theorem Triple.GNCalibrationResidual_le_of_bounded_output (T : Triple) {p B : ℕ}
    (hp : p.Prime) (ho : Odd p) (ha : 0 < T.a) (hb : 0 < T.b)
    (hB : 1 ≤ B) {ε : ℝ} (he : 0 ≤ ε) (hdebt : sqTail T.c ≤ B) :
    GNCalibrationResidual T p (((p - 1 : ℕ) : ℝ) * (1 + ε)) ≤
      ((p - 1 : ℕ) : ℝ) * Real.log B + Real.log p :=
  T.GNCalibrationResidual_le_of_output_debt hp ho ha hb hB he
    (hdebt.trans (Nat.le_mul_of_pos_right B (rad_pos (mul_pos ha hb))))

theorem Triple.GNCalibrationResidual_le_of_squarefree (T : Triple) {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (ha : 0 < T.a) (hb : 0 < T.b)
    {ε : ℝ} (he : 0 ≤ ε) (hsf : Squarefree T.c) :
    GNCalibrationResidual T p (((p - 1 : ℕ) : ℝ) * (1 + ε)) ≤ Real.log p := by
  have hc : T.c ≠ 0 := by rw [← T.hsum]; omega
  simpa using T.GNCalibrationResidual_le_of_output_debt hp ho ha hb (B := 1) le_rfl he
    (by rw [sqTail_eq_one_of_squarefree hc hsf, one_mul]; exact rad_pos (mul_pos ha hb))

/-- The finite sum of repeated layers strictly beyond the cutoff. -/
noncomputable def GNCalibrationDepthTail (T : Triple) (p K : ℕ) : ℝ :=
  ∑ k ∈ ((Finset.range (GN p T.a T.b)).filter (fun k => 2 ≤ k)).filter (fun k => K < k),
    GNNonExceptionalDepthMass p T.a T.b k

theorem GNChannelMass_le_cutoff_add_tail (T : Triple) (p K : ℕ) (hK : 1 ≤ K) :
    GNChannelMass T p ≤ (K : ℝ) * GNChannelSupportMass T p + GNCalibrationDepthTail T p K := by
  classical
  let s := (Finset.range (GN p T.a T.b)).filter (fun k => 2 ≤ k)
  let L := GNNonExceptionalDepthMass p T.a T.b
  let S := GNNonExceptionalSupportLogMass p T.a T.b
  have hlog : ∀ q ∈ GNNonExceptionalSupport p T.a T.b, 0 ≤ Real.log (q : ℝ) := by
    intro q hq
    have hp := (mem_support_factorization_iff.mp (Finset.mem_filter.mp hq).1).2.1
    exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hS : 0 ≤ S := Finset.sum_nonneg hlog
  have hL (k : ℕ) : L k ≤ S :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun q hq _ => hlog q hq)
  have hsub : s.filter (fun k => ¬ K < k) ⊆ Finset.Icc 2 K := by
    intro k hk
    have hh := Finset.mem_filter.mp hk
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hh.1).2, Nat.le_of_not_gt hh.2⟩
  have hshallow : (∑ k ∈ s.filter (fun k => ¬ K < k), L k) ≤ ((K - 1 : ℕ) : ℝ) * S := by
    calc
      _ ≤ ∑ _k ∈ s.filter (fun k => ¬ K < k), S := Finset.sum_le_sum fun k _ => hL k
      _ ≤ ∑ _k ∈ Finset.Icc 2 K, S :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hS
      _ = _ := by simp [Nat.card_Icc]
  rw [GNChannelMass_eq_firstLayer_add_repeatedLayers,
    GNChannelSupportMass_eq_nonExceptionalSupportLogMass]
  change S + (∑ k ∈ s, L k) ≤ (K : ℝ) * S + ∑ k ∈ s.filter (fun k => K < k), L k
  rw [← Finset.sum_filter_add_sum_filter_not (s := s) (p := fun k => K < k) (f := L)]
  rw [Nat.cast_sub hK, Nat.cast_one] at hshallow
  linarith

theorem abcBoundAt_of_GN_depth_tail_budget {p K : ℕ} (hp : p.Prime) (ho : Odd p)
    (hK : 1 ≤ K) {ε σ τ Cs Ct : ℝ}
    (hm : (K : ℝ) * σ + τ ≤ ((p - 1 : ℕ) : ℝ) * (1 + ε))
    (hs : ∀ T : Triple, 0 < T.a → 0 < T.b → GNChannelSupportMass T p ≤ σ * T.radLog + Cs)
    (ht : ∀ T : Triple, 0 < T.a → 0 < T.b → GNCalibrationDepthTail T p K ≤ τ * T.radLog + Ct) :
    ABCBoundAt ε := by
  apply (abcBoundAt_iff_GNCalibrationBoundAt hp ho ε).mpr
  refine ⟨max 0 ((K : ℝ) * Cs + Ct), le_max_left _ _, ?_⟩
  intro T ha hb
  have hc : 0 < T.c := by rw [← T.hsum]; omega
  have hR : 0 ≤ T.radLog := Real.log_nonneg (by exact_mod_cast rad_pos (mul_pos (mul_pos ha hb) hc))
  have hh := GNChannelMass_le_cutoff_add_tail T p K hK
  have hS := mul_le_mul_of_nonneg_left (hs T ha hb) (show 0 ≤ (K : ℝ) by positivity)
  have hT := ht T ha hb
  have hM := mul_le_mul_of_nonneg_right hm hR
  unfold GNCalibrationResidual
  linarith [le_max_right 0 ((K : ℝ) * Cs + Ct)]

end DkMath.ABC
