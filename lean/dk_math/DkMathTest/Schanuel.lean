/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Schanuel
import Lean.Util.CollectAxioms

#print "file: DkMathTest.Schanuel"

open DkMath.Schanuel
-- 代数的な定数には微分方向がない。
example (z : ℂ) (h : IsAlgebraic ℚ z) (δ : Derivation ℚ ℂ ℂ) : δ z = 0 := by
  refine derivation_zero_of_isAlgebraic (s := ∅) δ (by simp) ?_
  exact h.extendScalars (algebraMap ℚ _).injective

example {ι : Type*} (x : ι → ℂ) (h : AlgebraicIndependent ℚ x) (v : ι → ℂ) :
    ∃ δ : Derivation ℚ ℂ ℂ, ∀ i, δ (x i) = v i :=
  exists_derivation_of_differential_independent (differential_independent h) v

open DkMath.CosmicFormula KaehlerDifferential

example (s : Set ℂ) : Module.rank ℂ (Submodule.span ℂ (D ℚ ℂ '' s)) =
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s) :=
  rank_differential_eq_trdeg ℚ s

example (h : ExpRankPreserved) : SchanuelConjecture := h.schanuel

example (h : SchanuelConjecture) (s : Set ℂ) (hs : s.Finite)
    (ha : ∀ z ∈ s, IsAlgebraic ℚ (Complex.exp z)) : expDefect s = 0 :=
  h.defect_zero hs (fun z hz => Or.inr (ha z hz))

open DkMath.CosmicFormula.Rotation.CF2D

example : expDefect unitHalfTurn = 0 ↔ ∃ δ ε : Derivation ℚ ℝ ℝ,
    δ intrinsicE * ε intrinsicPi - δ intrinsicPi * ε intrinsicE ≠ 0 :=
  defect_unitHalfTurn_iff_real.trans (algebraicIndependent_pair_iff_det _ _)

example (hc : SchanuelConjecture) :
    AlgebraicIndependent ℚ ![Real.exp 1, Real.pi] := by
  simpa only [intrinsicE_eq_exp_one, intrinsicPi_eq_real_pi] using hc.e_pi

example (hc : SchanuelConjecture) :
    AlgebraicIndependent ℚ (fun p : Nat.Primes => Real.log p.val) :=
  hc.pi_primeLog.comp some (Option.some_injective _)

example : expDefect unitHalfTurn = 0 ↔
    ∀ p : IntPoly, p ≠ 0 → ∃ d n, ∀ z ∈ enclosure d n, observe p z ≠ 0 :=
  defect_unitHalfTurn_iff_real.trans independent_iff_exclusion

example (d n : ℕ) (δ : Derivation ℚ ℝ ℝ) :
    δ (normalizedGNQ d : ℝ) = 0 ∧ δ (areaApprox n) = 0 ∧ δ (outerApprox n) = 0 := by
  exact ⟨(derivation_finite_endpoints δ d n).1, (derivation_finite_endpoints δ d n).2.2⟩

example (h : SchanuelConjecture) :
    ∃ δ : Derivation ℚ ℝ ℝ, δ intrinsicE = 1 ∧ δ intrinsicPi = 0 ∧ ¬ ContinuousAt δ intrinsicE := by
  obtain ⟨δ, _, h₁, h₂, _, _, h₃, _⟩ := defect_unitHalfTurn_iff_coordinate_derivations.mp
    (defect_unitHalfTurn_iff_real.mpr h.e_pi)
  exact ⟨δ, h₁, h₂, h₃⟩

open Filter
open scoped Topology

example (t : ℝ) :
    Tendsto (fun m => complexGN m 1 ((2 * areaApprox m * t : ℝ) * Complex.I))
      atTop (𝓝 (kernelComplex (intrinsicKernel t))) :=
  tendsto_complexGN_intrinsicKernel t

example (z : ℂ) : complexGN 1 1 z = 1 := by
  rw [complexGN_eq (by decide) one_ne_zero]
  simp

example : ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℝ,
    Real.exp k ^ intrinsicPi = intrinsicPi ^ Real.exp k ↔ k = a ∨ k = Real.log intrinsicPi :=
  scale_pow_two_roots (by
    rw [← intrinsicE_eq_exp_one]
    exact intrinsicE_lt_intrinsicPi)

example {z : ℝ × ℝ} (hz : z ∈ enclosure 4 2) :
    observe (MvPolynomial.X 0 - MvPolynomial.X 1) z ≠ 0 := by
  obtain ⟨he, hp⟩ := enclosure_separated_by_three le_rfl le_rfl hz
  simp [observe, sub_ne_zero.mpr (he.trans hp).ne]

open Polynomial in
example (u : ℤ) :
    eulerExtract 3 ((X + C u) ^ 4 - C (u ^ 4)) = C (-6) * X ^ 4 := by
  simpa [Nat.factorial, show (-1 : ℤ) ^ 3 * 6 = -6 by decide] using eulerExtract_cosmic u 3

example (s : Finset ℂ) (h : SchanuelConjecture) :
    expDefectFinset s ≤ Module.finrank ℂ (ExpQuotient (s : Set ℂ)) :=
  schanuel_iff_finset_defect_le_quotient.mp h s

example : Module.finrank ℂ (ExpQuotient unitHalfTurn) = 0 :=
  expQuotient_unitHalfTurn_finrank

example {s : Set ℂ} (z : s) :
    (Submodule.Quotient.mk (inputDifferential z) : ExpQuotient s) =
      (Complex.exp z)⁻¹ • Submodule.Quotient.mk (outputDifferential z) :=
  expQuotient_relation z

example : Transcendental ℚ (Real.exp 1) := by
  simpa only [intrinsicE_eq_exp_one] using transcendental_intrinsicE

example : expDefect unitHalfTurn = 0 ∨ expDefect unitHalfTurn = 1 := by
  have := defect_unitHalfTurn_le_one
  omega

example : Transcendental ℚ Real.pi := by
  simpa only [intrinsicPi_eq_real_pi] using transcendental_intrinsicPi

example : Transcendental ℚ (-(Real.pi * Complex.I)) :=
  transcendental_of_exp_eq_neg_one Complex.exp_neg_pi_mul_I

example : ¬ Function.Bijective (fun w : ℂˣ => w ^ (2 : ℤ)) := by
  rw [units_zpow_bijective_iff]
  norm_num

example : Function.Bijective (fun w : ℂˣ => w ^ (-1 : ℤ)) :=
  (units_zpow_bijective_iff _).mpr (.inr rfl)

example (t : ℝ) :
    Tendsto (fun m : ℕ => (1 + ((2 * intrinsicPi * t : ℝ) * Complex.I) / m) ^ m)
      atTop (𝓝 (kernelComplex (intrinsicKernel t))) :=
  tendsto_linear_pow_intrinsicKernel (u := fun _ => t) tendsto_const_nhds

open DkMath.Schanuel.Certificate in
example : check 5 [(1, 1, 0)] [(1, 0, 1)] = true := by decide +kernel

example : (Certificate.candidates 1 (Certificate.monomials 1)).length = 27 := by decide +kernel

example : Certificate.unresolved 1 1 5 = [] := Certificate.linear_height_one

open Lean Elab Command in
run_cmd do
  let modules := #[`DkMath.Schanuel.SeparationCertificate,
    `DkMath.Schanuel.DirectGN,
    `DkMath.Schanuel.EulerGate,
    `DkMath.Schanuel.HalfTurnTranscendence,
    `DkMath.Schanuel.ExponentialSum,
    `DkMath.Schanuel.Transcendence,
    `DkMath.Schanuel.ExponentialQuotient,
    `DkMath.Schanuel.Criteria,
    `DkMath.Lib.Algebra.DifferentialCriterion,
    `DkMath.Lib.Algebra.DifferentialRank,
    `DkMath.Schanuel.ExponentialRank,
    `DkMath.Schanuel.Constants,
    `DkMath.Schanuel.Rectangles,
    `DkMath.Schanuel.ComplexGN,
    `DkMath.Schanuel.PhaseBridge,
    `DkMath.Schanuel.ScaleExchange,
    `DkMath.Schanuel.EulerExtraction,
    `DkMath.Lib.Cosmic.ExpAccumulation]
  let env ← getEnv
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for decl in env.header.moduleData[(idx : Nat)]!.constants do
      if decl.isTheorem || decl.isAxiom then
        for ax in (← liftCoreM <| Lean.collectAxioms decl.name) do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{decl.name} uses {ax}"
