/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ABCMainTheorem
import DkMath.ABC.ABCEpsilonIdentity

namespace DkMath.ABC

/-- The ABC bound and its logarithmic affine form use the same positive constant. -/
theorem Triple.abc_bound_iff_abcGap_le_affine
    (T : Triple) {ε K : ℝ} (ha : 0 < T.a) (hb : 0 < T.b) (hK : 0 < K) :
    (T.c : ℝ) ≤ K * (rad (T.a * T.b * T.c) : ℝ) ^ (1 + ε) ↔
      T.abcGap ≤ ε * T.radLog + Real.log K := by
  constructor
  · exact T.abcGap_le_mul_radLog_add_log_of_abc_bound ha hb hK
  · intro h
    have hcN : 0 < T.c := by rw [← T.hsum]; omega
    have hc : 0 < (T.c : ℝ) := by exact_mod_cast hcN
    have hr : 0 < (rad (T.a * T.b * T.c) : ℝ) := by
      exact_mod_cast rad_pos (Nat.mul_pos (Nat.mul_pos ha hb) hcN)
    have hp := Real.rpow_pos_of_pos hr (1 + ε)
    apply (Real.log_le_log_iff hc (mul_pos hK hp)).1
    rw [Real.log_mul hK.ne' hp.ne', Real.log_rpow hr]
    simp only [Triple.abcGap, Triple.radLog] at h
    linarith

/-- Multiplicity and input radical support express exactly the same bound. -/
theorem Triple.abc_bound_iff_squareTail_bound
    (T : Triple) {ε K : ℝ} (ha : 0 < T.a) (hb : 0 < T.b) (_hK : 0 < K) :
    (T.c : ℝ) ≤ K * (rad (T.a * T.b * T.c) : ℝ) ^ (1 + ε) ↔
      (sqTail T.c : ℝ) ≤ K * (rad (T.a * T.b) : ℝ) *
        (rad (T.a * T.b * T.c) : ℝ) ^ ε := by
  have hc : T.c ≠ 0 := by rw [← T.hsum]; exact (add_pos ha hb).ne'
  have hr : 0 < (rad (T.a * T.b * T.c) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (rad_ne_zero (T.a * T.b * T.c))
  have hA : 0 < (rad (T.a * T.b) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (rad_ne_zero (T.a * T.b))
  have hid := T.c_div_rad_abc_eq_sqTail_div_rad_ab hc
  rw [Real.rpow_add hr, Real.rpow_one]
  constructor
  · intro h
    have h1 : (T.c : ℝ) / (rad (T.a * T.b * T.c) : ℝ) ≤ K *
        (rad (T.a * T.b * T.c) : ℝ) ^ ε := by
      apply (div_le_iff₀ hr).2
      nlinarith
    rw [hid] at h1
    apply (div_le_iff₀ hA).1 at h1
    nlinarith
  · intro h
    have h1 : (sqTail T.c : ℝ) / (rad (T.a * T.b) : ℝ) ≤ K *
        (rad (T.a * T.b * T.c) : ℝ) ^ ε := by
      apply (div_le_iff₀ hA).2
      nlinarith
    rw [← hid] at h1
    apply (div_le_iff₀ hr).1 at h1
    nlinarith

/-- The normalized signed epsilon form is equivalent to the affine gap form. -/
theorem Triple.abcGap_le_affine_iff_abcEpsilon_le
    (T : Triple) {ε C : ℝ} (ha : 0 < T.a) (hb : 0 < T.b) :
    T.abcGap ≤ ε * T.radLog + C ↔ T.abcEpsilon ≤ ε + C / T.radLog := by
  have hL : 0 < T.radLog := by simpa [Triple.radLog] using T.log_rad_abc_pos ha hb
  constructor
  · exact T.abcEpsilon_le_add_div_of_abcGap_le_affine ha hb
  · intro h
    rw [Triple.abcEpsilon, div_le_iff₀ hL] at h
    have h' : (ε + C / T.radLog) * T.radLog = ε * T.radLog + C := by
      rw [add_mul, div_mul_cancel₀ C (ne_of_gt hL)]
    rwa [h'] at h

/-- Valuation excess, after paying for input support, is the same affine gap. -/
theorem Triple.abc_bound_iff_valuationExcess_le
    (T : Triple) {ε K : ℝ} (ha : 0 < T.a) (hb : 0 < T.b) (hK : 0 < K) :
    (T.c : ℝ) ≤ K * (rad (T.a * T.b * T.c) : ℝ) ^ (1 + ε) ↔
      valuationExcess T.c - Real.log (rad (T.a * T.b) : ℝ) ≤
        ε * T.radLog + Real.log K := by
  rw [← T.abcGap_eq_valuationExcess_sub_log_rad_ab ha hb]
  exact T.abc_bound_iff_abcGap_le_affine ha hb hK

/-- Same-constant ABC and intrinsic epsilon bounds. -/
theorem Triple.abc_bound_iff_abcEpsilon_le
    (T : Triple) {ε K : ℝ} (ha : 0 < T.a) (hb : 0 < T.b) (hK : 0 < K) :
    (T.c : ℝ) ≤ K * (rad (T.a * T.b * T.c) : ℝ) ^ (1 + ε) ↔
      T.abcEpsilon ≤ ε + Real.log K / T.radLog :=
  (T.abc_bound_iff_abcGap_le_affine ha hb hK).trans
    (T.abcGap_le_affine_iff_abcEpsilon_le ha hb)

/-- Same-constant ABC and quality bounds. -/
theorem Triple.abc_bound_iff_quality_le
    (T : Triple) {ε K : ℝ} (ha : 0 < T.a) (hb : 0 < T.b) (hK : 0 < K) :
    (T.c : ℝ) ≤ K * (rad (T.a * T.b * T.c) : ℝ) ^ (1 + ε) ↔
      quality T ≤ 1 + ε + Real.log K / T.radLog := by
  rw [T.quality_eq_one_add_abcEpsilon ha hb]
  have h := T.abc_bound_iff_abcEpsilon_le (ε := ε) ha hb hK
  constructor
  · intro hbnd
    have he := h.mp hbnd
    linarith
  · intro hq
    apply h.mpr
    linarith

/-- A single multiplicative constant controls all positive triples. -/
def ABCSquareTailBoundAt (ε : ℝ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ T : Triple, 0 < T.a → 0 < T.b →
    (sqTail T.c : ℝ) ≤ K * (rad (T.a * T.b) : ℝ) *
      (rad (T.a * T.b * T.c) : ℝ) ^ ε

/-- A single nonnegative additive constant controls all positive triples. -/
def ABCGapBoundAt (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Triple, 0 < T.a → 0 < T.b →
    T.abcGap ≤ ε * T.radLog + C

/-- Uniform signed intrinsic-epsilon formulation. -/
def ABCEpsilonBoundAt (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Triple, 0 < T.a → 0 < T.b →
    T.abcEpsilon ≤ ε + C / T.radLog

/-- Uniform quality formulation. -/
def ABCQualityBoundAt (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Triple, 0 < T.a → 0 < T.b →
    quality T ≤ 1 + ε + C / T.radLog

/-- Same K works in the square-tail and ordinary ABC formulations. -/
theorem abcBoundAt_iff_squareTail (ε : ℝ) : ABCBoundAt ε ↔ ABCSquareTailBoundAt ε := by
  rw [abcBoundAt_iff_triple]
  constructor <;> rintro ⟨K, hK, h⟩
  · refine ⟨K, hK, ?_⟩
    intro T ha hb
    exact (T.abc_bound_iff_squareTail_bound ha hb (by linarith)).1 (h T ha hb)
  · refine ⟨K, hK, ?_⟩
    intro T ha hb
    exact (T.abc_bound_iff_squareTail_bound ha hb (by linarith)).2 (h T ha hb)

/-- Constants are transported by C = log K and K = exp C. -/
theorem abcBoundAt_iff_gap (ε : ℝ) : ABCBoundAt ε ↔ ABCGapBoundAt ε := by
  rw [abcBoundAt_iff_triple]
  constructor
  · rintro ⟨K, hK, h⟩
    refine ⟨Real.log K, Real.log_nonneg hK, ?_⟩
    intro T ha hb
    exact (T.abc_bound_iff_abcGap_le_affine ha hb (by linarith)).1 (h T ha hb)
  · rintro ⟨C, hC, h⟩
    refine ⟨Real.exp C, Real.one_le_exp_iff.mpr hC, ?_⟩
    intro T ha hb
    apply (T.abc_bound_iff_abcGap_le_affine ha hb (Real.exp_pos C)).2
    simpa using h T ha hb

/-- Uniform gap and signed epsilon bounds retain the same additive constant. -/
theorem abcGapBoundAt_iff_epsilon (ε : ℝ) : ABCGapBoundAt ε ↔ ABCEpsilonBoundAt ε := by
  constructor <;> rintro ⟨C, hC, h⟩ <;> refine ⟨C, hC, ?_⟩
  · intro T ha hb
    exact (T.abcGap_le_affine_iff_abcEpsilon_le ha hb).1 (h T ha hb)
  · intro T ha hb
    exact (T.abcGap_le_affine_iff_abcEpsilon_le ha hb).2 (h T ha hb)

/-- Uniform signed epsilon and quality bounds retain the same additive constant. -/
theorem abcEpsilonBoundAt_iff_quality (ε : ℝ) : ABCEpsilonBoundAt ε ↔ ABCQualityBoundAt ε := by
  constructor <;> rintro ⟨C, hC, h⟩ <;> refine ⟨C, hC, ?_⟩
  · intro T ha hb
    rw [T.quality_eq_one_add_abcEpsilon ha hb]
    have := h T ha hb
    linarith
  · intro T ha hb
    have hq := h T ha hb
    rw [T.quality_eq_one_add_abcEpsilon ha hb] at hq
    linarith

/-- Uniform signed intrinsic epsilon is equivalent to the fixed-exponent ABC bound. -/
theorem abcBoundAt_iff_epsilon (ε : ℝ) : ABCBoundAt ε ↔ ABCEpsilonBoundAt ε :=
  (abcBoundAt_iff_gap ε).trans (abcGapBoundAt_iff_epsilon ε)

/-- Uniform quality is equivalent to the fixed-exponent ABC bound. -/
theorem abcBoundAt_iff_quality (ε : ℝ) : ABCBoundAt ε ↔ ABCQualityBoundAt ε :=
  (abcBoundAt_iff_epsilon ε).trans (abcEpsilonBoundAt_iff_quality ε)

/-- The conjecture is equivalent to the uniform square-tail formulation. -/
theorem abcConjecture_iff_squareTail : ABCConjecture ↔ ∀ ε : ℝ, 0 < ε → ABCSquareTailBoundAt ε := by
  simp only [ABCConjecture, abcBoundAt_iff_squareTail]

/-- The conjecture is equivalent to the uniform affine-gap formulation. -/
theorem abcConjecture_iff_gap : ABCConjecture ↔ ∀ ε : ℝ, 0 < ε → ABCGapBoundAt ε := by
  simp only [ABCConjecture, abcBoundAt_iff_gap]

/-- The conjecture is equivalent to the uniform intrinsic-epsilon formulation. -/
theorem abcConjecture_iff_epsilon : ABCConjecture ↔ ∀ ε : ℝ, 0 < ε → ABCEpsilonBoundAt ε := by
  simp only [ABCConjecture, abcBoundAt_iff_epsilon]

/-- The conjecture is equivalent to the uniform quality formulation. -/
theorem abcConjecture_iff_quality : ABCConjecture ↔ ∀ ε : ℝ, 0 < ε → ABCQualityBoundAt ε := by
  simp only [ABCConjecture, abcBoundAt_iff_quality]

end DkMath.ABC
