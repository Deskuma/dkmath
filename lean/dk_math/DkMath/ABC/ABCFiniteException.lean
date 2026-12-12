/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ABCUniformEquivalence

namespace DkMath.ABC

/-- Positive triples whose signed intrinsic epsilon strictly exceeds δ. -/
def abcEpsilonExceptions (δ : ℝ) : Set Triple :=
  {T | 0 < T.a ∧ 0 < T.b ∧ δ < T.abcEpsilon}

/-- Finite exceptions can be absorbed into one additive constant, even when empty. -/
theorem abcBoundAt_of_finite_epsilonExceptions {δ : ℝ}
    (hfinite : (abcEpsilonExceptions δ).Finite) : ABCBoundAt δ := by
  have hbdd : BddAbove ((fun T : Triple => T.abcGap - δ * T.radLog) ''
      abcEpsilonExceptions δ) := (hfinite.image _).bddAbove
  obtain ⟨B, hB⟩ := hbdd
  apply (abcBoundAt_iff_gap δ).2
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro T ha hb
  by_cases hex : T ∈ abcEpsilonExceptions δ
  · have h := hB (show T.abcGap - δ * T.radLog ∈
        (fun T : Triple => T.abcGap - δ * T.radLog) '' abcEpsilonExceptions δ from ⟨T, hex, rfl⟩)
    have := le_max_left B 0
    linarith
  · have he : T.abcEpsilon ≤ δ := by
      have : ¬ δ < T.abcEpsilon := by
        intro he
        exact hex ⟨ha, hb, he⟩
      exact le_of_not_gt this
    apply (T.abcGap_le_affine_iff_abcEpsilon_le ha hb).2
    have hL : 0 < T.radLog := by simpa [Triple.radLog] using T.log_rad_abc_pos ha hb
    have hc : 0 ≤ max B 0 / T.radLog := div_nonneg (le_max_right _ _) (le_of_lt hL)
    linarith

/-- With exponent slack, every exceptional triple has bounded radical logarithm. -/
theorem radLog_lt_of_exception_of_abcBoundAt {ε δ : ℝ}
    (h : ABCBoundAt ε) (_hεδ : ε < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ abcEpsilonExceptions δ,
      (δ - ε) * T.radLog < C := by
  obtain ⟨C, hC, hbound⟩ := (abcBoundAt_iff_epsilon ε).1 h
  refine ⟨C, hC, ?_⟩
  intro T hT
  have hL : 0 < T.radLog := by simpa [Triple.radLog] using T.log_rad_abc_pos hT.1 hT.2.1
  have he := hbound T hT.1 hT.2.1
  have hmul : T.abcEpsilon * T.radLog ≤ ε * T.radLog + C := by
    have := (mul_le_mul_of_nonneg_right he (le_of_lt hL))
    have hEq : (ε + C / T.radLog) * T.radLog = ε * T.radLog + C := by
      rw [add_mul, div_mul_cancel₀ C (ne_of_gt hL)]
    rwa [hEq] at this
  have hlt := mul_lt_mul_of_pos_right hT.2.2 hL
  nlinarith

/-- Exponent slack and the ABC bound give a common upper bound on c. -/
theorem exists_c_bound_of_abcBoundAt_of_lt {ε δ : ℝ}
    (h : ABCBoundAt ε) (hε : 0 ≤ ε) (hεδ : ε < δ) :
    ∃ M : ℝ, ∀ T ∈ abcEpsilonExceptions δ, (T.c : ℝ) ≤ M := by
  obtain ⟨C, hC, hgap⟩ := (abcBoundAt_iff_gap ε).1 h
  obtain ⟨D, hD, hrad⟩ := radLog_lt_of_exception_of_abcBoundAt h hεδ
  refine ⟨Real.exp ((1 + ε) * (D / (δ - ε)) + C), ?_⟩
  intro T hT
  have hdiff : 0 < δ - ε := sub_pos.mpr hεδ
  have hlog : T.radLog ≤ D / (δ - ε) := by
    apply le_of_lt
    exact (lt_div_iff₀ hdiff).2 (by nlinarith [hrad T hT])
  have hcN : 0 < T.c := by
    rw [← T.hsum]
    exact add_pos hT.1 hT.2.1
  have hc : 0 < (T.c : ℝ) := by exact_mod_cast hcN
  have hlogc : Real.log (T.c : ℝ) ≤ (1 + ε) * (D / (δ - ε)) + C := by
    have hg := hgap T hT.1 hT.2.1
    have hm := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 1 + ε)
    change Real.log (T.c : ℝ) - T.radLog ≤ ε * T.radLog + C at hg
    linarith
  calc
    (T.c : ℝ) = Real.exp (Real.log (T.c : ℝ)) := (Real.exp_log hc).symm
    _ ≤ Real.exp ((1 + ε) * (D / (δ - ε)) + C) := Real.exp_le_exp.mpr hlogc

/-- A uniform bound on c makes additive natural-number triples finite. -/
theorem finite_triples_of_c_bound {S : Set Triple} (N : ℕ)
    (hN : ∀ T ∈ S, T.c ≤ N) : S.Finite := by
  let f : Triple → ℕ × ℕ := fun T => (T.a, T.b)
  apply Set.Finite.of_injOn (f := f) (t := Set.Iic N ×ˢ Set.Iic N)
  · intro T hT
    have hc := hN T hT
    have hs := T.hsum
    change T.a ≤ N ∧ T.b ≤ N
    omega
  · intro T hT U hU heq
    cases T with
    | mk a b c hs hc =>
      cases U with
      | mk a' b' c' hs' hc' =>
        change (a, b) = (a', b') at heq
        have ha : a = a' := congrArg Prod.fst heq
        have hb : b = b' := congrArg Prod.snd heq
        subst a'
        subst b'
        cases hs
        cases hs'
        rfl
  · exact (Set.finite_le_nat N).prod (Set.finite_le_nat N)

/-- An exponent gap turns an ABC bound into finite strict exceptions. -/
theorem finite_epsilonExceptions_of_abcBoundAt {ε δ : ℝ}
    (h : ABCBoundAt ε) (hε : 0 ≤ ε) (hεδ : ε < δ) :
    (abcEpsilonExceptions δ).Finite := by
  obtain ⟨M, hM⟩ := exists_c_bound_of_abcBoundAt_of_lt h hε hεδ
  obtain ⟨N, hN⟩ := exists_nat_gt M
  apply finite_triples_of_c_bound N
  intro T hT
  have hc := hM T hT
  have : (T.c : ℝ) ≤ N := le_trans hc (le_of_lt hN)
  exact_mod_cast this

/-- ABC is exactly finite strict intrinsic-epsilon exceptions at every positive threshold. -/
theorem abcConjecture_iff_finite_epsilonExceptions :
    ABCConjecture ↔ ∀ δ : ℝ, 0 < δ → (abcEpsilonExceptions δ).Finite := by
  constructor
  · intro h δ hδ
    exact finite_epsilonExceptions_of_abcBoundAt (h (δ / 2) (by linarith)) (by linarith) (by linarith)
  · intro h ε hε
    exact abcBoundAt_of_finite_epsilonExceptions (h ε hε)

end DkMath.ABC
