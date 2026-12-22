/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.BSD
import Lean.Util.CollectAxioms

#print "file: DkMathTest.BSD"

open DkMath.Lib.Cosmic.Gap Polynomial

example : (gap 0).eval (0 : ℤ) = 1 := by simp
example : rootMultiplicity (0 : ℤ) (gap 13) = 13 := gap_order _
example : (euler^[3] (gap 5)).eval (1 : ℤ) = 125 := by
  rw [euler_iterate_eval_one]
  decide

example : derivative (gap 5 : (ZMod 5)[X]) = 0 := derivative_gap_char 5
example : hasseDeriv 5 (gap 5 : (ZMod 5)[X]) = 1 := hasse_gap_top 5
example : (digitPoly 10 123).eval (1 : ℤ) = 6 := by
  rw [digitPoly_one]
  decide
example : (DkMath.BSD.observe 0 2).coeff = (DkMath.BSD.observe 0 3).coeff := rfl
example : DkMath.KUS.toUS (DkMath.BSD.observe 0 2) ≠
    DkMath.KUS.toUS (DkMath.BSD.observe 0 3) :=
  fun h => absurd (DkMath.BSD.observe_support_injective 0 h) (by decide)

open Filter Topology

example : analyticOrderAt (fun z : ℂ => (z - 1) ^ 3 * (z + 1)) 1 = (3 : ℕ) := by
  apply (local_factor_iff (by fun_prop)).mpr
  exact ⟨fun z => z + 1, by fun_prop, by norm_num, by simp⟩

example : (taylorSeries (fun _ : ℂ => 0) 1).order = ⊤ := by
  rw [taylor_order analyticAt_const, analyticOrderAt_eq_top]
  simp

section
open DkMath.BSD
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] [Module.Finite ℤ E.toAffine.Point]
  (F : Continuation E)

example (hp : VanishingFromPoints F) (hv : PointsFromVanishing F) :
    analyticOrderAt F.L 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞) :=
  (rankFormula_iff_directions F).mpr ⟨hp, hv⟩

example (h : RankFormula F) (hr : algebraicRank E = 2) :
    centralCoeff F 0 = 0 ∧ centralCoeff F 1 = 0 ∧ centralCoeff F 2 ≠ 0 := by
  obtain ⟨hne, hz⟩ := (rankFormula_iff_first_nonzero F).mp h
  rw [hr] at hne hz
  exact ⟨hz 0 (by decide), hz 1 (by decide), hne⟩
end

open DkMath.BSD

example : (Set.range (paired 5)).ncard = 5 := (paired_count 5).2

example : tracePower 5 (-2) 2 = -6 := by decide

example (x : ℤ) : rootMultiplicity 0 ((C x + X) ^ 2 - C x * (C x + 2 * X)) = 2 := by
  rw [show (C x + X) ^ 2 - C x * (C x + 2 * X) = gap 2 by unfold gap; ring, gap_order]

example : triangle 10 (-3) = 7 := by norm_num [triangle]
example : frequency 10 0 = 1 := frequency_zero _
example : (2, 1) ∉ primePowers 6 10 := by simp [mem_primePowers]
example : (2, 1) ∈ primePowers 1 2 := by
  rw [mem_primePowers]
  refine ⟨Nat.prime_two, by decide, by decide, ?_⟩
  push_cast
  linarith [Real.add_one_le_exp 2]

-- 同じ 18 行目を 3, 9, 27 の精度で観測する。
example : rootMultiplicity 0 (DkMath.CosmicFormula.GTail 18 1 X
    (C (1 : ZMod (3 ^ 1)))) = 8 := by
  rw [gn_order Nat.prime_three (by decide) (by decide) isUnit_one]
  decide +kernel

example : rootMultiplicity 0 (DkMath.CosmicFormula.GTail 18 1 X
    (C (1 : ZMod (3 ^ 2)))) = 2 := by
  rw [gn_order Nat.prime_three (by decide) (by decide) isUnit_one]
  decide +kernel

example : rootMultiplicity 0 (DkMath.CosmicFormula.GTail 18 1 X
    (C (1 : ZMod (3 ^ 3)))) = 0 := by
  rw [gn_order Nat.prime_three (by decide) (by decide) isUnit_one]
  decide +kernel

example : rootMultiplicity 0 (DkMath.CosmicFormula.GTail (3 ^ 3) 10 X
    (C (1 : ZMod (3 ^ 2)))) = 8 := by
  rw [tail_order_prime_pow Nat.prime_three 3 (by decide) (by decide) (by decide) isUnit_one]
  decide

section
open DkMath.CosmicFormula.CoreBeamGap

example : Beam 9 X (C (1 : ZMod 3)) = 0 := by
  rw [DkMath.CosmicFormula.beam_zero_iff_content (by decide) isUnit_one]
  decide +kernel

example : Beam 9 X (C (1 : ZMod 9)) ≠ 0 := by
  rw [Ne, DkMath.CosmicFormula.beam_zero_iff_content (by decide) isUnit_one]
  decide +kernel

example : Beam 18 X (C (1 : ZMod 3)) ≠ 0 := by
  rw [Ne, DkMath.CosmicFormula.beam_zero_iff_content (by decide) isUnit_one]
  decide +kernel
end

-- 符号付きの二根の冪和と p 進精度。第 9 項の差は 27 で割れ、81 では割れない。
example : tracePower 3 2 9 = -190 := by decide
example : (3 : ℤ) ^ 3 ∣ 2 ^ 9 - tracePower 3 2 9 :=
  tracePower_prime_power Nat.prime_three (q := 3) (by decide) 2 2
example : ¬ (3 : ℤ) ^ 4 ∣ 2 ^ 9 - tracePower 3 2 9 := by decide
example : (3 : ℤ) ^ 2 ∣ tracePower 3 2 9 - tracePower 3 2 3 :=
  tracePower_successive Nat.prime_three (q := 3) (by decide) 2 Nat.one_pos 1
example : (2 : ℤ) ^ 2 * 2 ∣ 1 ^ 4 - tracePower 2 1 4 :=
  tracePower_prime_power Nat.prime_two (q := 2) (by decide) 1 2

-- d=10 の初区間は 2 まで。第 3 列からの法 2 の最初の生存列は 8。
example : carryOrder Nat.prime_two (show 3 ≤ 10 by decide) (show 0 < 1 by decide) = 5 :=
  by decide +kernel

example : rootMultiplicity 0 (DkMath.CosmicFormula.GTail 10 3 X
    (C (1 : ZMod (2 ^ 1)))) = 5 := by
  rw [tail_order_eq_carryOrder Nat.prime_two (by decide) (by decide) isUnit_one]
  decide +kernel

example : pascalCarries 2 12 5 = 3 := by decide +kernel

example : carryOrder Nat.prime_three (show 9 ≤ 9 by decide) (show 0 < 2 by decide) = 0 :=
  by decide +kernel

example : carryOrder Nat.prime_three (show 0 ≤ 9 by decide) (show 0 < 1 by decide) = 0 :=
  by decide +kernel

-- 第 9 行の第 3 列は 84、Euler 作用後は 252 = 3^2 * 28。
example : padicValNat 3 ((euler (DkMath.Lib.Cosmic.powerCore (3 ^ 2) 1
    (X : ℤ[X]))).coeff (2 + 1)).natAbs = 2 :=
  DkMath.KUS.CosmicBridge.euler_body_prime_pow Nat.prime_three 2 (by decide)

example : (DkMath.CosmicFormula.GN (8 + 1) (X : (ZMod 3)[X]) 1).coeff 2 = 0 := by
  rw [DkMath.KUS.CosmicBridge.gn_coeff_cancellation 3 (show 2 ≤ 8 by decide),
    DkMath.NumberTheory.pascalCancellationDefect_eq_zero_iff]
  decide +kernel

example : gapState (1 : ℕ) 1 8 = (255, 1) := by decide +kernel
example : gapState (0 : ℕ) 0 0 = (0, 1) := rfl
example : (gapState (0 : ℕ) 1 7).1 = 7 := by decide +kernel

example : DkMath.BSD.teichLift (0 : ZMod 2) = 0 := by simp
example : (3 : ℤ_[3]) ^ 3 ∣ (DkMath.BSD.tracePower 3 (-1) 9 : ℤ_[3]) -
    DkMath.BSD.teichLift (-1 : ZMod 3) := by
  simpa [DkMath.BSD.tracePower] using DkMath.BSD.tracePower_precision
    (p := 3) (q := 3) (dvd_refl _) (-1) Nat.one_pos 2

example {E : WeierstrassCurve ℚ} (F : DkMath.BSD.Continuation E) :
    (hasseDeriv (DkMath.BSD.analyticRank F)
      (DkMath.BSD.observe 0 (DkMath.BSD.analyticRank F)).blueprint).eval 0 = 1 :=
  (DkMath.BSD.central_hasse_iff F _).mpr (DkMath.BSD.analyticRank_first_nonzero F)

example : Fintype.card (radixSpace 0 0) = 1 := radix_empty 0
example : Nonempty (radixSpace 2 8 ≃ radixSpace 16 2) := (radix_equiv_iff ..).mpr (by decide)
example : pascalWeight (1 / 2 : ℝ) (1 / 2) 8 4 = 70 / 256 := by
  rw [pascalWeight_half (by decide)]
  norm_num [Nat.choose]
example : (∑ k ∈ Finset.range 8, pascalWeight (1 : ℕ) 1 8 (k + 1)) = 255 := by
  rw [pascalWeight_body, ← gapState_gn]
  decide +kernel

open DkMath.DynamicHarmonic in
example : exponentGap 2 4 * Real.log 2 = exponentGap 4 2 * Real.log 4 :=
  exponentGap_invariant (by norm_num) (by decide) (by norm_num) (by decide) (by norm_num)

open DkMath.DynamicHarmonic in
example : exponentGap 2 8 * Real.log 2 = adjacent 255 := by
  simpa only [Nat.cast_ofNat, card_radixSpace, show 2 ^ 8 - 1 = (255 : ℕ) by decide] using
    exponentGap_radix (m := 2) (d := 8) (by decide) (by decide)

open DkMath.DynamicHarmonic in
example : baseGap 2 8 * DkMath.CosmicFormula.GTail 8 1 (baseGap 2 8) (2 - baseGap 2 8) = 1 :=
  baseGap_gn (by norm_num) (by decide)

example : Nat.card (DkMath.BSD.Binary.curve (GaloisField 2 3)).toAffine.Point = 9 := by
  let := Fintype.ofFinite (GaloisField 2 3)
  apply DkMath.BSD.Binary.card_odd _ (m := 1)
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 3 (by decide)

example : Nat.card (IsLocalRing.ResidueField (DkMath.BSD.localRing ⟨2, Nat.prime_two⟩)) = 2 :=
  DkMath.BSD.card_local_residue ⟨2, Nat.prime_two⟩

open DkMath.DynamicHarmonic in
example : bodyRatio 1 1 8 = 255 / 256 := by
  rw [bodyRatio_eq (by norm_num)]
  norm_num

open DkMath.DynamicHarmonic in
example : bodyRatio 2 2 8 = bodyRatio 1 1 8 := by
  simpa using (scale_invariant (x := 1) (u := 1) (s := 2) (by norm_num) (by norm_num) 8).1

open Lean Elab Command in
run_cmd do
  let modules := #[`DkMath.BSD.LocalWindow,
    `DkMath.BSD.BinaryPointCount,
    `DkMath.DynamicHarmonic.Relative,
    `DkMath.DynamicHarmonic.Projection,
    `DkMath.Lib.Cosmic.Gap.Structure,
    `DkMath.BSD.GapObservation,
    `DkMath.BSD.TraceLimit,
    `DkMath.Lib.Cosmic.Gap.Generation,
    `DkMath.Lib.Cosmic.Gap.Closure,
    `DkMath.KUS.PascalObservation,
    `DkMath.Lib.Cosmic.Gap.CarryOrder,
    `DkMath.BSD.PascalTrace,
    `DkMath.CosmicFormula.PascalBeam,
    `DkMath.Lib.NumberTheory.PascalInitial,
    `DkMath.Lib.Cosmic.Gap.PascalTail,
    `DkMath.BSD, `DkMath.Lib.Cosmic.Gap,
    `DkMath.BSD.Window,
    `DkMath.BSD.PrimeSum,
    `DkMath.BSD.Intersection,
    `DkMath.BSD.Local,
    `DkMath.BSD.Continuation,
    `DkMath.BSD.Rank,
    `DkMath.Lib.Cosmic.Gap.Series,
    `DkMath.Lib.Cosmic.Gap.Analytic,
    `DkMath.BSD.Observation,
    `DkMath.Lib.Cosmic.Gap.Hasse,
    `DkMath.Lib.Cosmic.Gap.Moment,
    `DkMath.Lib.Cosmic.Gap.Basic,
    `DkMath.Lib.Cosmic.Gap.Euler,
    `DkMath.Lib.Cosmic.GTail]
  let env ← getEnv
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for decl in env.header.moduleData[(idx : Nat)]!.constants do
      if decl.isTheorem || decl.isAxiom then
        for ax in (← liftCoreM <| Lean.collectAxioms decl.name) do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{decl.name} uses {ax}"
