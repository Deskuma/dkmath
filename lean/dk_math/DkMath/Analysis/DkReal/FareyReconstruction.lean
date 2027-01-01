/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Analysis.DkReal.FareySeries

#print "file: DkMath.Analysis.DkReal.FareyReconstruction"

namespace DkMath.Analysis.DkReal
open Filter Topology Lib.NumberTheory Lib.NumberTheory.FareyWindow FareyState

/-- 初期媒介分数と有限個の移動量の和。 -/
def partialCenter (a : ℕ → ℚ) (n : ℕ) : ℚ := 1 / 2 + ∑ i ∈ Finset.range n, a i

theorem partialCenter_eq_mediant (obs : ℕ → GapInterval) (n : ℕ) :
    partialCenter (fareyTerm obs) n = mediantQ (run obs n).window := by
  unfold partialCenter fareyTerm
  rw [Finset.sum_range_sub (fun i => mediantQ (run obs i).window)]
  norm_num [run, start, initial, mediantQ]

/-- 復号に必要な有理数データは項と誤差だけ。 -/
structure FareyExpansion where
  term : ℕ → ℚ
  error : ℕ → ℚ
  tends : Tendsto error atTop (𝓝 0)
  valid : ∃ y : ℝ, ∀ n, |(partialCenter term n : ℝ) - y| ≤ error n

namespace FareyExpansion

variable (e : FareyExpansion)

def lower : ℕ → ℚ
  | 0 => partialCenter e.term 0 - e.error 0
  | n + 1 => max (lower n) (partialCenter e.term (n + 1) - e.error (n + 1))

def upper : ℕ → ℚ
  | 0 => partialCenter e.term 0 + e.error 0
  | n + 1 => min (upper n) (partialCenter e.term (n + 1) + e.error (n + 1))

theorem contains {y : ℝ} (h : ∀ n, |(partialCenter e.term n : ℝ) - y| ≤ e.error n)
    (n : ℕ) : (e.lower n : ℝ) ≤ y ∧ y ≤ (e.upper n : ℝ) := by
  induction n with
  | zero =>
    simp only [lower, upper, Rat.cast_sub, Rat.cast_add]
    constructor <;> linarith [abs_le.mp (h 0)]
  | succ n ih =>
    simp only [lower, upper, Rat.cast_max, Rat.cast_min, Rat.cast_sub, Rat.cast_add,
      max_le_iff, le_min_iff]
    exact ⟨⟨ih.1, by linarith [abs_le.mp (h (n + 1))]⟩,
      ⟨ih.2, by linarith [abs_le.mp (h (n + 1))]⟩⟩

def interval (n : ℕ) : GapInterval where
  lo := e.lower n
  hi := e.upper n
  le_lo_hi := by
    obtain ⟨_, h⟩ := e.valid
    obtain ⟨hl, hu⟩ := e.contains h n
    exact_mod_cast hl.trans hu

theorem width_le (n : ℕ) : (e.interval n).width ≤ 2 * e.error n := by
  have hl : partialCenter e.term n - e.error n ≤ e.lower n := by
    cases n
    · exact le_rfl
    · exact le_max_right _ _
  have hu : e.upper n ≤ partialCenter e.term n + e.error n := by
    cases n
    · exact le_rfl
    · exact min_le_right _ _
  change e.upper n - e.lower n ≤ _
  linarith

def decode : DkMath.Analysis.DkReal where
  interval := e.interval
  nested := fun _ => ⟨le_max_left _ _, min_le_left _ _⟩
  width_tends_zero := by
    have ht := e.tends.const_mul (2 : ℚ)
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (e.interval n).width_nonneg) e.width_le

set_option maxHeartbeats 1000000 in
-- The all-interval semantic-value characterization reduces the nested decoder.
theorem decode_value {y : ℝ} (h : ∀ n, |(partialCenter e.term n : ℝ) - y| ≤ e.error n) :
    semanticValue e.decode = y :=
  by
    have hmem : ∀ n, y ∈ Set.Icc (lowerReal e.decode n) (upperReal e.decode n) := by
      intro n
      change (e.lower n : ℝ) ≤ y ∧ y ≤ (e.upper n : ℝ)
      exact e.contains h n
    exact (eq_semanticValue_of_mem_all_intervals e.decode y hmem).symm

end FareyExpansion

/-- 分母和だけで作る、部分和を中心とした閉区間。 -/
def tailInterval (w : FareyWindow) : GapInterval where
  lo := mediantQ w - 1 / (w.denomSum : ℚ)
  hi := mediantQ w + 1 / (w.denomSum : ℚ)
  le_lo_hi := by
    have h : (0 : ℚ) ≤ 1 / (w.denomSum : ℚ) := by positivity
    linarith

theorem tailInterval_contains {w : FareyWindow} {y : ℝ} (hi : w.Inside y) :
    y ∈ Set.Icc ((tailInterval w).lo : ℝ) ((tailInterval w).hi : ℝ) := by
  have he := abs_le.mp (mediant_error hi)
  simp only [tailInterval, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast, cast_mediantQ, denomSum, Nat.cast_add, Set.mem_Icc]
  unfold radius at he
  constructor <;> linarith

theorem tailInterval_nested (s : FareyState) (I : GapInterval) :
    (tailInterval s.window).lo ≤ (tailInterval (s.observe I).window).lo ∧
      (tailInterval (s.observe I).window).hi ≤ (tailInterval s.window).hi := by
  have he := abs_le.mp (observe_variation s I)
  unfold radius at he
  constructor
  all_goals
    apply (Rat.cast_le (K := ℝ)).mp
    simp only [tailInterval, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, cast_mediantQ, denomSum, Nat.cast_add]
    linarith

theorem tailInterval_width (w : FareyWindow) :
    (tailInterval w).width = 2 * (1 / (w.denomSum : ℚ)) := by
  unfold GapInterval.width tailInterval
  dsimp
  ring

/-- 保留時は媒介分数と対象がともに観測区間内にある。 -/
def observationError (I : GapInterval) (w : FareyWindow) : ℚ :=
  if selectStep I w = none then min (1 / (w.denomSum : ℚ)) I.width
  else 1 / (w.denomSum : ℚ)

theorem observationError_bound {I : GapInterval} {w : FareyWindow} {y : ℝ}
    (hi : w.Inside y) (hy : y ∈ Set.Icc (I.lo : ℝ) (I.hi : ℝ)) :
    |w.mediant - y| ≤ (observationError I w : ℝ) := by
  have hr : |w.mediant - y| ≤ ((1 / (w.denomSum : ℚ) : ℚ) : ℝ) := by
    simpa [radius, denomSum] using mediant_error hi
  unfold observationError
  split
  · rename_i hp
    rw [Rat.cast_min, le_min_iff]
    refine ⟨hr, ?_⟩
    obtain ⟨hl, hu⟩ := (pending_iff _ _).mp hp
    have hl' : (I.lo : ℝ) ≤ (mediantQ w : ℝ) := by exact_mod_cast hl
    have hu' : (mediantQ w : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast hu
    rw [← cast_mediantQ, GapInterval.width, Rat.cast_sub, abs_le]
    constructor <;> linarith [hy.1, hy.2]
  · exact hr

variable (x : DkMath.Analysis.DkReal) (depth : ℕ → ℕ)

def adaptiveError (n : ℕ) : ℚ :=
  observationError (x.interval (depth n)) (adaptive x depth n).window

theorem adaptiveError_bound (hx : semanticValue x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    |(partialCenter (fareyTerm (fun i => x.interval (depth i))) n : ℝ) - semanticValue x| ≤
      (adaptiveError x depth n : ℝ) := by
  rw [partialCenter_eq_mediant, cast_mediantQ]
  apply observationError_bound _ (semanticValue_mem_interval x (depth n))
  change (adaptive x depth n).window.Inside _
  rw [(adaptive_valid x depth n).1]
  exact orbit_inside hx _

theorem adaptiveError_tendsto (hd : Tendsto depth atTop atTop)
    (hx : semanticValue x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (adaptiveError x depth) atTop (𝓝 0) := by
  have he (n : ℕ) : 0 ≤ adaptiveError x depth n := by
    exact_mod_cast (abs_nonneg _).trans (adaptiveError_bound x depth hx n)
  by_cases hi : Irrational (semanticValue x)
  · have hs := adaptive_denomSum_atTop x hd hx hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_atTop_nhds_zero_nat.comp hs) he
    intro n
    unfold adaptiveError observationError
    split
    · exact min_le_left _ _
    · exact le_rfl
  · rw [irrational_iff_no_collision hx] at hi
    push Not at hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (x.tendsto_width_zero.comp hd) (Eventually.of_forall he)
    filter_upwards [adaptive_stops x hd hi] with n hn
    have hp : selectStep (x.interval (depth n)) (adaptive x depth n).window = none :=
      (always_pending_iff x _).mpr hn.symm _
    rw [adaptiveError, observationError, ite_eq_left hp]
    exact min_le_right _ _

def encodeFarey (hd : Tendsto depth atTop atTop)
    (hx : semanticValue x ∈ Set.Ioo (0 : ℝ) 1) : FareyExpansion where
  term := fareyTerm (fun i => x.interval (depth i))
  error := adaptiveError x depth
  tends := adaptiveError_tendsto x depth hd hx
  valid := ⟨_, adaptiveError_bound x depth hx⟩

theorem decode_encodeFarey (hd : Tendsto depth atTop atTop)
    (hx : semanticValue x ∈ Set.Ioo (0 : ℝ) 1) :
    Equiv (encodeFarey x depth hd hx).decode x := by
  apply equiv_of_forall_overlaps
  intro n
  obtain ⟨hl, hu⟩ := (encodeFarey x depth hd hx).contains (adaptiveError_bound x depth hx) n
  have hm := semanticValue_mem_interval x n
  unfold lowerReal upperReal at hm
  exact ⟨by exact_mod_cast hl.trans hm.2, by exact_mod_cast hm.1.trans hu⟩


/-- 証明済みの停止段だけを使って有限列を保存し、以後は 0 で延長する。 -/
def finiteTerms {k : ℕ} (a : Fin k → ℚ) (n : ℕ) : ℚ :=
  if h : n < k then a ⟨n, h⟩ else 0

theorem finiteCenter_stable {k : ℕ} (a : Fin k → ℚ) {n : ℕ} (hn : k ≤ n) :
    partialCenter (finiteTerms a) n = partialCenter (finiteTerms a) k := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih]
    simp [partialCenter, Finset.sum_range_succ, finiteTerms, hn.not_gt]

def finiteExpansion {k : ℕ} (a : Fin k → ℚ) : FareyExpansion where
  term := finiteTerms a
  error n := |partialCenter (finiteTerms a) n - partialCenter (finiteTerms a) k|
  tends := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [finiteCenter_stable a hn]
  valid := by
    refine ⟨(partialCenter (finiteTerms a) k : ℝ), ?_⟩
    intro n
    simp

theorem finiteExpansion_width {k : ℕ} (a : Fin k → ℚ) {n : ℕ} (hn : k ≤ n) :
    ((finiteExpansion a).decode.interval n).width = 0 := by
  apply le_antisymm _ ((finiteExpansion a).decode.width_nonneg n)
  apply ((finiteExpansion a).width_le n).trans
  simp [finiteExpansion, finiteCenter_stable a hn]

theorem finiteExpansion_semantic {k : ℕ} (a : Fin k → ℚ) :
    semanticValue (finiteExpansion a).decode = (partialCenter (finiteTerms a) k : ℝ) := by
  apply FareyExpansion.decode_value
  intro n
  simp [finiteExpansion]

/-- 有理数の場合、有限個の項だけで復元可能な観測段が存在する。 -/
theorem finite_capture_iff (hd : Tendsto depth atTop atTop)
    (hx : semanticValue x ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ Irrational (semanticValue x) ↔ ∃ k : ℕ,
      semanticValue (finiteExpansion (fun j : Fin k =>
        fareyTerm (fun i => x.interval (depth i)) j)).decode = semanticValue x := by
  constructor
  · intro hr
    rw [irrational_iff_no_collision hx] at hr
    push Not at hr
    obtain ⟨k, hk⟩ := (adaptive_stops x hd hr).exists
    let obs := fun i => x.interval (depth i)
    have he : partialCenter (finiteTerms (fun j : Fin k => fareyTerm obs j)) k =
        partialCenter (fareyTerm obs) k := by
      unfold partialCenter
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      simp [finiteTerms, Finset.mem_range.mp hi]
    refine ⟨k, ?_⟩
    rw [finiteExpansion_semantic, he, partialCenter_eq_mediant, cast_mediantQ]
    exact hk
  · rintro ⟨k, hk⟩ hi
    rw [finiteExpansion_semantic] at hk
    exact hi ⟨_, hk⟩

end DkMath.Analysis.DkReal
