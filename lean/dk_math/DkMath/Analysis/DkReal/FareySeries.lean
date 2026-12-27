/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Analysis.DkReal.AdaptiveFarey
import Mathlib.Topology.Algebra.InfiniteSum.Real

#print "file: DkMath.Analysis.DkReal.FareySeries"

namespace DkMath.Analysis.DkReal
open Lib.NumberTheory Lib.NumberTheory.FareyWindow FareyState Filter Topology

/-- 保留時は 0、更新時は新旧の媒介分数の差を出力する。 -/
def fareyTerm (obs : ℕ → GapInterval) (n : ℕ) : ℚ :=
  mediantQ (run obs (n + 1)).window - mediantQ (run obs n).window

noncomputable section

def radius (w : FareyWindow) : ℝ := 1 / ((w.b : ℝ) + w.d)

theorem mediant_error {w : FareyWindow} {x : ℝ} (hi : w.Inside x) :
    |w.mediant - x| ≤ radius w := by
  have hb : (1 : ℝ) ≤ w.b := by exact_mod_cast w.hb
  have hd : (1 : ℝ) ≤ w.d := by exact_mod_cast w.hd
  have hp : 0 < (w.b : ℝ) + w.d := by linarith
  have hl := le_mul_of_one_le_left hi.1.le hd
  have hr := le_mul_of_one_le_left hi.2.le hb
  rw [mediant, radius, div_sub' hp.ne', abs_div, abs_of_pos hp,
    div_le_div_iff_of_pos_right hp, abs_le]
  have h := w.mediant_gap_eq_sub x
  constructor <;> linarith [hi.1, hi.2, w.conservation x]

/-- 媒介分数の移動量は分母和の逆数の減少量以下。 -/
theorem observe_variation (s : FareyState) (I : GapInterval) :
    |(s.observe I).window.mediant - s.window.mediant| ≤
      radius s.window - radius (s.observe I).window := by
  have hchild (v : FareyWindow) (h : v = s.window.lowerRight ∨ v = s.window.raiseLeft) :
      |v.mediant - s.window.mediant| ≤ radius s.window - radius v := by
    rw [child_distance _ h]
    simpa only [radius, denomSum, Nat.cast_add] using
      reciprocal_drop s.window.denomSum_pos (s.window.child_growth h)
  unfold observe selectStep
  split_ifs
  · exact hchild _ (.inl rfl)
  · exact hchild _ (.inr rfl)
  · simp

/-- 決定時の項は連続する二つの媒介分母の積を分母とする符号付き単位分数。 -/
theorem observe_term (s : FareyState) (I : GapInterval) :
    (s.observe I).window.mediant - s.window.mediant =
      (if I.hi < mediantQ s.window then (-1 : ℝ)
        else if mediantQ s.window < I.lo then 1 else 0) *
        radius s.window * radius (s.observe I).window := by
  unfold observe selectStep
  split_ifs
  · simp only [lowerRight_delta, radius, denomSum, Nat.cast_add, div_eq_mul_inv, mul_inv_rev]
    ring
  · simp only [raiseLeft_delta, radius, denomSum, Nat.cast_add, div_eq_mul_inv, mul_inv_rev]
    ring
  · simp

theorem variation_bound (obs : ℕ → GapInterval) (N : ℕ) :
    ∑ i ∈ Finset.range N, ‖(fareyTerm obs i : ℝ)‖ ≤
      1 / 2 - radius (run obs N).window := by
  calc
    _ ≤ ∑ i ∈ Finset.range N, (radius (run obs i).window -
        radius (run obs (i + 1)).window) := by
      apply Finset.sum_le_sum
      intro i _
      rw [fareyTerm, Rat.cast_sub, cast_mediantQ, cast_mediantQ, Real.norm_eq_abs]
      exact observe_variation (run obs i) (obs i)
    _ = _ := by
      rw [Finset.sum_range_sub' (fun i => radius (run obs i).window)]
      norm_num [run, start, initial, radius]

theorem fareyTerm_summable (obs : ℕ → GapInterval) :
    Summable (fun n => ‖(fareyTerm obs n : ℝ)‖) := by
  apply summable_of_sum_range_le (c := 1 / 2) (fun _ => norm_nonneg _)
  intro N
  exact (variation_bound obs N).trans (sub_le_self _ (by unfold radius; positivity))

/-- 任意の開始時点で、以後の総変動は現在の媒介分母の逆数以下。 -/
theorem variation_tail (obs : ℕ → GapInterval) (k : ℕ) :
    ∑' n : ℕ, ‖(fareyTerm obs (k + n) : ℝ)‖ ≤ radius (run obs k).window := by
  apply Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _)
  intro N
  let r := fun n => radius (run obs (k + n)).window
  calc
    _ ≤ ∑ i ∈ Finset.range N, (r i - r (i + 1)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [fareyTerm, Rat.cast_sub, cast_mediantQ, cast_mediantQ, Real.norm_eq_abs]
      exact observe_variation (run obs (k + i)) (obs (k + i))
    _ = r 0 - r N := Finset.sum_range_sub' r N
    _ ≤ _ := sub_le_self _ (by unfold r radius; positivity)

variable (x : DkMath.Analysis.DkReal) {depth : ℕ → ℕ}

/-- 最初の衝突段に有限時間で到達し、その後は媒介分数が対象そのものになる。 -/
theorem adaptive_stops (hd : Tendsto depth atTop atTop)
    (hc : ∃ j, Collision (semanticValue x) j) :
    ∀ᶠ n in atTop, (adaptive x depth n).window.mediant = semanticValue x := by
  classical
  obtain ⟨n, hn⟩ := (adaptive_reaches_iff x hd (Nat.find hc)).mpr
    (fun _ hj => Nat.find_min hc hj)
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨he, hne⟩ := adaptive_valid x depth m
  have hl : Nat.find hc ≤ (adaptive x depth m).moves :=
    hn.trans (moves_mono (fun i => x.interval (depth i)) hm)
  have hu := le_of_not_gt (fun h => hne _ h (Nat.find_spec hc))
  rw [he, le_antisymm hu hl]
  exact ((collision_iff _ _).mp (Nat.find_spec hc)).symm

theorem adaptive_denomSum_atTop (hd : Tendsto depth atTop atTop)
    (hx : semanticValue x ∈ Set.Ioo (0 : ℝ) 1) (hi : Irrational (semanticValue x)) :
    Tendsto (fun n => (adaptive x depth n).window.denomSum) atTop atTop := by
  apply tendsto_atTop_mono _ ((adaptive_unbounded_iff x hd hx).mpr hi)
  intro n
  obtain ⟨he, hn⟩ := adaptive_valid x depth n
  rw [he]
  exact Nat.le_trans (Nat.le_add_right _ 2) (growth _ hn)

theorem adaptive_tendsto (hd : Tendsto depth atTop atTop)
    (hx : semanticValue x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (adaptive x depth n).window.mediant) atTop (𝓝 (semanticValue x)) := by
  by_cases hi : Irrational (semanticValue x)
  · have hs := adaptive_denomSum_atTop x hd hx hi
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_one_div_atTop_nhds_zero_nat.comp hs)
    intro n
    simp only [Real.dist_eq, Function.comp_apply, denomSum, Nat.cast_add]
    apply mediant_error
    rw [(adaptive_valid x depth n).1]
    exact orbit_inside hx _
  · rw [irrational_iff_no_collision hx] at hi
    push Not at hi
    exact tendsto_const_nhds.congr' ((adaptive_stops x hd hi).mono fun _ he => he.symm)

/-- 有理・無理の双方に共通の絶対収束展開。 -/
theorem farey_hasSum (hd : Tendsto depth atTop atTop)
    (hx : semanticValue x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun n => (fareyTerm (fun i => x.interval (depth i)) n : ℝ))
      (semanticValue x - 1 / 2) := by
  let obs := fun i => x.interval (depth i)
  apply (hasSum_iff_tendsto_nat_of_summable_norm (fareyTerm_summable obs)).mpr
  apply ((adaptive_tendsto x hd hx).sub_const (1 / 2)).congr'
  refine Eventually.of_forall fun n => ?_
  simp only [fareyTerm, Rat.cast_sub, cast_mediantQ]
  rw [Finset.sum_range_sub (fun i => (run obs i).window.mediant)]
  norm_num [adaptive, obs, run, start, initial, mediant]

/-- 無限個の非零項があることと無理性の同値。保留による零項を許す。 -/
theorem irrational_iff_frequently_term (hd : Tendsto depth atTop atTop)
    (hx : semanticValue x ∈ Set.Ioo (0 : ℝ) 1) :
    Irrational (semanticValue x) ↔
      ∃ᶠ n in atTop, fareyTerm (fun i => x.interval (depth i)) n ≠ 0 := by
  let obs := fun i => x.interval (depth i)
  have he (n : ℕ) : fareyTerm obs n = 0 ↔
      (adaptive x depth (n + 1)).window.mediant = (adaptive x depth n).window.mediant := by
    rw [fareyTerm, sub_eq_zero, ← Rat.cast_inj (α := ℝ), cast_mediantQ, cast_mediantQ]
    rfl
  constructor
  · intro hi hf
    obtain ⟨N, hN⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, fareyTerm obs n = 0 from
      hf.mono fun _ h => not_not.mp h)
    have hconst : ∀ᶠ n in atTop, (adaptive x depth n).window.mediant =
        (adaptive x depth N).window.mediant := by
      filter_upwards [eventually_ge_atTop N] with n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih => exact ((he n).mp (hN n hn)).trans ih
    apply hi
    refine ⟨mediantQ (adaptive x depth N).window, ?_⟩
    rw [cast_mediantQ]
    exact tendsto_nhds_unique tendsto_const_nhds ((adaptive_tendsto x hd hx).congr' hconst)
  · intro hf
    by_contra hi
    rw [irrational_iff_no_collision hx] at hi
    push Not at hi
    obtain ⟨N, hN⟩ := eventually_atTop.1 (adaptive_stops x hd hi)
    apply hf
    filter_upwards [eventually_ge_atTop N] with n hn
    exact not_not.mpr ((he n).mpr ((hN _ (Nat.le_succ_of_le hn)).trans (hN n hn).symm))

end

/-- 任意の固定倍率について、媒介分母の可除性は対象の整数化判定に安定する。 -/
theorem eventual_mediant_dvd (x : DkMath.Analysis.DkReal) {depth : ℕ → ℕ}
    (hd : Tendsto depth atTop atTop) (hx : semanticValue x ∈ Set.Ioo (0 : ℝ) 1)
    (q : ℕ) :
    ∀ᶠ n in atTop, (adaptive x depth n).window.b + (adaptive x depth n).window.d ∣ q ↔
      IntegerMultiple q (semanticValue x) := by
  simp only [← mediant_integerMultiple_iff]
  by_cases hi : Irrational (semanticValue x)
  · by_cases hq : q = 0
    · subst q
      simp [IntegerMultiple]
    have hn := (irrational_iff_no_integer_multiple _).mp hi q (by omega)
    have ht := (adaptive_tendsto x hd hx).const_mul (q : ℝ)
    have he := no_integer_eventually ht ht (fun ⟨z, hz⟩ => hn ⟨z, hz.symm⟩)
    filter_upwards [he] with n h
    exact iff_of_false (fun ⟨z, hz⟩ => h ⟨z, hz.le, hz.ge⟩) hn
  · rw [irrational_iff_no_collision hx] at hi
    push Not at hi
    filter_upwards [adaptive_stops x hd hi] with n hn
    rw [hn]

end DkMath.Analysis.DkReal
