/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.HarmonicTail
import DkMath.Lib.NumberTheory.IntegerWindow

#print "file: DkMath.EulerGamma.NestedWindow"

/-! # γ の調和数・対数観測窓 -/
noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology DynamicHarmonic Lib.NumberTheory

abbrev lowerWindow := eulerMascheroniSeq
abbrev upperWindow := eulerMascheroniSeq'
def windowWidth (n : ℕ) := upperWindow n - lowerWindow n

theorem window_contains (n : ℕ) :
    lowerWindow n < eulerMascheroniConstant ∧ eulerMascheroniConstant < upperWindow n :=
  ⟨eulerMascheroniSeq_lt_eulerMascheroniConstant n, eulerMascheroniConstant_lt_eulerMascheroniSeq' n⟩

theorem window_nested {m n : ℕ} (h : m ≤ n) :
    Set.Icc (lowerWindow n) (upperWindow n) ⊆ Set.Icc (lowerWindow m) (upperWindow m) :=
  Set.Icc_subset_Icc (strictMono_eulerMascheroniSeq.monotone h)
    (strictAnti_eulerMascheroniSeq'.antitone h)

theorem window_intersection : (⋂ n : ℕ, Set.Icc (lowerWindow n) (upperWindow n)) =
    {eulerMascheroniConstant} := by
  ext x
  simp only [Set.mem_iInter, Set.mem_Icc, Set.mem_singleton_iff]
  constructor
  · intro h
    exact le_antisymm
      (ge_of_tendsto tendsto_eulerMascheroniSeq' (Eventually.of_forall fun n => (h n).2))
      (le_of_tendsto tendsto_eulerMascheroniSeq (Eventually.of_forall fun n => (h n).1))
  · rintro rfl n
    exact ⟨(window_contains n).1.le, (window_contains n).2.le⟩

theorem windowWidth_eq_adjacent {n : ℕ} (hn : 0 < n) :
    windowWidth n = adjacent n := by
  change eulerMascheroniSeq' n - eulerMascheroniSeq n = adjacent n
  simp only [eulerMascheroniSeq', eulerMascheroniSeq, hn.ne', ite_false]
  rw [adjacent, logGap_eq (by positivity) (by positivity)]
  ring

theorem windowWidth_pos (n : ℕ) : 0 < windowWidth n :=
  sub_pos.mpr ((window_contains n).1.trans (window_contains n).2)

theorem windowWidth_tendsto : Tendsto windowWidth atTop (𝓝 0) := by
  unfold windowWidth
  simpa only [sub_self] using tendsto_eulerMascheroniSeq'.sub tendsto_eulerMascheroniSeq

theorem windowWidth_asymptotic :
    Tendsto (fun n : ℕ => (n : ℝ) * windowWidth n) atTop (𝓝 1) := by
  apply adjacent_asymptotic.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [windowWidth_eq_adjacent hn]

theorem upper_error_asymptotic :
    Tendsto (fun n : ℕ => (n : ℝ) * (upperWindow n - eulerMascheroniConstant))
      atTop (𝓝 (1 / 2)) := by
  have h := windowWidth_asymptotic.sub tail_asymptotic
  norm_num at h
  apply h.congr'
  exact Eventually.of_forall fun n => by dsimp [windowWidth, tail]; ring

theorem upper_relative_position :
    Tendsto (fun n : ℕ => (upperWindow n - eulerMascheroniConstant) / windowWidth n)
      atTop (𝓝 (1 / 2)) := by
  have h := upper_error_asymptotic.div windowWidth_asymptotic (by norm_num)
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp
  rw [mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- n ≥ b > 0 で膨張した閉区間内の整数候補は高々一つ。 -/
theorem scaled_window_lt_one {b n : ℕ} (hb : 0 < b) (hn : b ≤ n) :
    (b : ℝ) * windowWidth n < 1 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hb.trans_le hn
  rw [windowWidth_eq_adjacent (hb.trans_le hn), adjacent, logGap, ratio]
  have h := log_lt_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < n + 1) hp)
    (by intro he; have := (div_eq_iff hp.ne').mp he; linarith)
  have he : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
  rw [he] at h
  apply (mul_lt_mul_of_pos_left h (by exact_mod_cast hb)).trans_le
  rw [mul_one_div]
  exact (div_le_one hp).mpr (by exact_mod_cast hn)

def scaledUpper (b n : ℕ) : ℝ := (b : ℝ) * upperWindow n
def scaledWidth (b n : ℕ) : ℝ := (b : ℝ) * windowWidth n

theorem window_exclusion_iff (b n : ℕ) :
    ⌊scaledUpper b n⌋ < ⌈(b : ℝ) * lowerWindow n⌉ ↔
      scaledWidth b n < Int.fract (scaledUpper b n) := by
  rw [← no_integer_iff_ceil_gt_floor, no_integer_iff_fract_gt_width]
  rw [scaledWidth, scaledUpper, windowWidth, mul_sub]

theorem gamma_irrational_iff_window :
    Irrational eulerMascheroniConstant ↔
      ∀ b : ℕ, 0 < b → ∃ n : ℕ, b ≤ n ∧ ⌊scaledUpper b n⌋ < ⌈(b : ℝ) * lowerWindow n⌉ := by
  rw [irrational_iff_no_integer_multiple]
  constructor
  · intro h b hb
    have hn : (b : ℝ) * eulerMascheroniConstant ∉ Set.range ((↑) : ℤ → ℝ) := by
      rintro ⟨a, ha⟩
      exact h b hb ⟨a, ha.symm⟩
    have he := no_integer_eventually
      (tendsto_eulerMascheroniSeq.const_mul (b : ℝ))
      (tendsto_eulerMascheroniSeq'.const_mul (b : ℝ)) hn
    obtain ⟨n, hn, hne⟩ := ((eventually_ge_atTop b).and he).exists
    exact ⟨n, hn, (no_integer_iff_ceil_gt_floor _ _).mp hne⟩
  · intro h b hb
    rintro ⟨a, ha⟩
    obtain ⟨n, _, hn⟩ := h b hb
    apply (no_integer_iff_ceil_gt_floor _ _).mpr hn
    refine ⟨a, ?_, ?_⟩
    · rw [← ha]; exact mul_le_mul_of_nonneg_left (window_contains n).1.le (Nat.cast_nonneg _)
    · rw [← ha]; exact mul_le_mul_of_nonneg_left (window_contains n).2.le (Nat.cast_nonneg _)

theorem gamma_irrational_iff_fract_window :
    Irrational eulerMascheroniConstant ↔
      ∀ b : ℕ, 0 < b → ∃ n : ℕ, b ≤ n ∧ scaledWidth b n < Int.fract (scaledUpper b n) := by
  simp only [← window_exclusion_iff, gamma_irrational_iff_window]

end DkMath.EulerGamma
