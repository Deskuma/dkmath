/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.EulerGamma
import DkMath.Lib.NumberTheory.UnitDetChain
import DkMath.Analysis.DkReal.FareyUpdate
import DkMath.Analysis.DkReal.AdaptiveFarey
import DkMath.Analysis.DkReal.FareyReconstruction
import DkMath.Lib.NumberTheory.RationalGrid
import Lean.Util.CollectAxioms

#print "file: DkMathTest.EulerGamma"

open DkMath.Lib.NumberTheory

example : 1 / (3 : ℝ) ≤ |(2 : ℝ) * (1 / 3) - 1| := by
  simpa using rational_gap_lower (1 / 3) 1 2 (by norm_num)

open DkMath.EulerGamma in
example : 1 / 4 < localGap 1 ∧ localGap 1 < 1 / 2 := by
  convert localGap_bounds (n := 1) (by norm_num) using 2 <;> norm_num

open DkMath.EulerGamma Real in
example : 0 < remainder 2 ∧ remainder 2 ≤ eulerMascheroniConstant / 81 := by
  convert remainder_bounds 2 using 2
  ring

open DkMath.EulerGamma in
example : fraction 1 1 = 1 / 9 := by norm_num [fraction]

open DkMath.EulerGamma in
example : squareApprox 2 = 1 / 6 := by norm_num [squareApprox, harmonic, Finset.sum_range_succ]

open DkMath.EulerGamma in
example : padicValNat 2 (squareApprox 10).den = 6 := by
  rw [square_den_two (by decide)]
  decide +kernel

open DkMath.EulerGamma Real in
example : 1 < (squareApprox 4).den * eulerMascheroniConstant - (squareApprox 4).num := by
  simpa using square_cleared_lower (n := 4) (by decide)

open DkMath.EulerGamma
example : effective 8 4 = 12 := by decide +kernel

example : padicValNat 2 (effective 8 4) = 2 := by
  rw [effective_valuation Nat.prime_two (by decide)]
  decide +kernel

example : padicValNat 2 (Nat.lcmUpto 8 * Nat.centralBinom 4) = 4 := by
  rw [central_multiplier_valuation Nat.prime_two 4]
  decide +kernel

example : (∑ i ∈ Finset.range 2, ((if i = 0 then 2 else -1 : ℤ) : ℝ) *
    Real.log ((if i = 0 then 2 else 4 : ℕ) : ℝ)) = 0 := by
  apply (log_sum_zero_iff_bounded _ _ (by intro i _; split <;> decide) _).mpr
  decide +kernel

example : weight (1 / 2) (1 / 2) = 1 / 16 := by norm_num [weight]
example : scaled 256 < 1 := by
  apply (scaled_bounds (n := 256) (by decide)).2.trans_lt
  rw [div_lt_iff₀ (by positivity), one_mul]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

example : sondowProduct 1 = 16 := by decide +kernel
example : sondowProduct 2 = 12 ^ 36 := by decide +kernel
example : harmonicForm 1 = 5 / 2 := by
  norm_num [harmonicForm, Finset.sum_range_succ, harmonic, Nat.choose]
example : multiplier 1 = 4 := by decide +kernel

example : reducedScale 3 = 12 := by decide +kernel
example : Nat.lcmUpto 6 = 60 := by decide +kernel
example : reducedScale 5 = 1260 := by decide +kernel
example : reducedMultiplier 3 = 240 := by decide +kernel
example : multiplier 3 = 1200 := by decide +kernel

example : reducedScaled 3 < 1 := by
  have h := (sondow_bounds 2).2
  rw [reducedScaled, show reducedScale 3 = 12 by decide +kernel]
  norm_num at h ⊢
  linarith

example : reductionFactor 3 = 5 := by decide +kernel
example : reductionFactor 5 = 2 := by decide +kernel

example : (∫ z in square, monomialKernel 0 0 z) = 1 := by
  rw [(monomialKernel_integral 0 0).2]
  norm_num [rationalIntegralValue]

example : (∫ z in square, monomialKernel 0 1 z) = Real.log 2 := by
  rw [(monomialKernel_integral 0 1).2]
  norm_num [rationalIntegralValue]

example : SondowIdentity 3 := sondowIdentity_proved 3 (by decide)

open DkMath.Lib.NumberTheory in
example : gridCorrection 10 3 ((1 : ℝ) / 7) = 1 / 7 := by
  have h := gridCorrection_nat_fraction 10 3 1 7 (by decide)
  norm_num at h
  exact h

example : gammaLowerQ 0 = 1 / 6 := by decide +kernel

example : ¬ IntegerMultiple 1 Real.eulerMascheroniConstant :=
  (gamma_not_integerMultiple_iff_rational_window 1).mpr ⟨1, by decide +kernel⟩

example : ¬ IntegerMultiple 3 Real.eulerMascheroniConstant :=
  (gamma_not_integerMultiple_iff_rational_window 3).mpr ⟨3, by decide +kernel⟩

-- レビューの各窓の包含と行列式を最終窓から検証する。
example :
    ∀ t ∈ ([(1, 2, 2, 3), (1, 2, 3, 5), (4, 7, 3, 5), (4, 7, 7, 12),
      (4, 7, 11, 19), (15, 26, 11, 19), (15, 26, 26, 45),
      (15, 26, 41, 71)] : List (ℕ × ℕ × ℕ × ℕ)),
      let (a, b, c, d) := t
      b * c = a * d + 1 ∧ (a : ℝ) / b < Real.eulerMascheroniConstant ∧
        Real.eulerMascheroniConstant < (c : ℝ) / d := by
  obtain ⟨hl, hu⟩ := gamma_farey_bounds
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num <;> constructor <;> linarith

open DkMath.Analysis DkMath.Analysis.DkReal FareyWindow in
example : selectStep ⟨0, 1 / 2, by norm_num⟩ initial = none ∧
    selectStep ⟨1 / 2, 1, by norm_num⟩ initial = none ∧
    follow ⟨1 / 2, 1 / 2, by norm_num⟩ initial 1 = none := by
  simp [follow, pending_iff, mediantQ, initial]
  norm_num

-- 17 回目と 23 回目に精度不足で保留し、再開後も同じ 24 手に到達する。
open DkMath.Analysis.DkReal in
example : FareyState.run (fun n =>
    if n < 17 then observation512 else if n < 23 then observation1024 else observation2048)
    26 = ⟨gammaFarey4468, 24⟩ := by decide +kernel

open DkMath.Analysis.DkReal in
example : ((finiteExpansion (fun _ : Fin 1 => 1 / 6)).decode.interval 1) =
    GapInterval.singleton (2 / 3) := by
  ext <;> decide +kernel

open DkMath.Analysis.DkReal in
example : adaptiveError (ofRat (2 / 3)) id 1 = 0 := by decide +kernel

-- S = 2 は 3 より小さい。保留時の誤差を使う第二の分岐で排除する。
example : gammaMediantDen 6 = 2 ∧ fareyExcludes 3 6 = true := by decide +kernel

example : ∃ p : ℕ, p.Prime ∧ padicValNat p (reducedScale 1) +
    DkMath.Lib.Cosmic.Gap.pascalCarries p (2 * 1) 1 < padicValNat p (gammaMediantDen 12) :=
  (farey_not_dvd_iff_carry_deficit 12 1).mp (by decide +kernel)

example : Int.fract (reducedLog 3) ≠ reducedScaled 3 :=
  reduced_mismatch_of_small_multiplier (by decide) (by decide +kernel)

-- 行列式が 1 でも n/(n+1) の整数化誤差は 1 のまま残る。
private def linearChain : UnitDetChain where
  A n := n
  B n := n + 1
  pos n := Nat.succ_pos n
  mono := strictMono_nat_of_lt_succ fun n => by omega
  det n := by push_cast; ring

example (n : ℕ) : linearChain.step n = 1 ∧
    (linearChain.B n : ℝ) * 1 - linearChain.A n = 1 := by
  simp [UnitDetChain.step, linearChain]

example : ¬ Summable (fun k : ℕ => layerDrop k * (-9) ^ k) := by
  rw [summable_layerSeries_iff]
  norm_num

open DkMath.Analysis.DkReal in
example : FareyState.run (fun n => if n < 24 then stagedObservation n else corrected2048)
    31 = ⟨gammaFarey21427, 30⟩ := by decide +kernel

example : ¬ IntegerMultiple 4468 Real.eulerMascheroniConstant := fun hm => by
  have := gamma_denominator_lower_21427 (by decide : 0 < 4468) hm
  omega

-- 主項の過小評価から過大評価に切り替わる隣接二段。
example : 1 / 3 < 9 ^ 2 * momentTail 2 ∧ 9 ^ 3 * momentTail 3 < 1 / 3 :=
  ⟨momentTail_above le_rfl, momentTail_below le_rfl⟩

-- 固定倍率 2 で 54 = 2·3³ を消すには、3 以外の付値だけを検査すればよい。
example : ∀ p : ℕ, p.Prime → p ≠ 3 → padicValNat p 54 ≤ padicValNat p 2 :=
  (ternary_dvd_iff (by decide : 0 < 54) (by decide : 0 < 2)).mp ⟨1, by decide⟩

example : oddLead 2 = 1 / 21 ∧
    1 / (oddBase 2 * (oddBase 2 ^ 2 - 1)) = 1 / 336 := by
  norm_num [oddLead, oddBase]

example : 5 ^ 3 ∣ (-(34 / 375 : ℚ) + fiveWindow 0 0).den := by
  rcases fiveWindow_shift_pair 0 (-(34 / 375 : ℚ)) with h | h
  · simpa using h
  · exfalso
    have he : (-(34 / 375 : ℚ) + fiveWindow 0 1).den = 1 := by decide +kernel
    rw [show 4 * (0 : ℕ) + 1 = 1 by decide, he] at h
    norm_num at h

example :
    7 ∣ (fiveCorrectedWindow 1 4).den ∧ 7 ∣ (fiveCorrectedWindow 1 5).den := by
  exact ⟨(fiveCorrectedWindow_prime_dvd_den_iff (p := 7) (by decide)
      (by decide) (by decide) (by decide)).mpr (by decide),
    (fiveCorrectedWindow_prime_dvd_den_iff (p := 7) (by decide)
      (by decide) (by decide) (by decide)).mpr (by decide)⟩

example : gammaDeformation 2 = 2 * Real.eulerMascheroniConstant + Real.log 2 := by
  simpa using gammaDeformation_nat 2

example : oddComponent 0 0 = 1 - Real.log 2 := by
  rw [oddComponent_zero_harmonicGap]
  norm_num [localGap, DkMath.DynamicHarmonic.logGap, DkMath.DynamicHarmonic.ratio]

example : fivePrimeProduct 1 = 77 := by decide +kernel

example : fiveSurvivingProduct 1 (1 / 7) = 11 := by decide +kernel

example : fiveApprox 0 = 34 / 375 := by
  norm_num [fiveApprox, fiveLength, fiveWindow, fiveAtomQ]

example : ¬ ((3 * 9 ^ 1 : ℚ) * fiveApprox 1).den ∣ reducedMultiplier 2036 := by
  intro h
  have := (fiveApprox_clearing_cost h).2
  norm_num at this

open Lean Elab Command in
run_cmd do
  let modules := #[`DkMath.Lib.NumberTheory.ObserverCoordinates, `DkMath.Lib.NumberTheory.RationalGrid, `DkMath.Analysis.DkReal.IntegerGrid,
    `DkMath.Lib.NumberTheory.UnitDetChain,
    `DkMath.Lib.NumberTheory.FareyGap, `DkMath.Lib.NumberTheory.SternBrocot,
    `DkMath.EulerGamma.FareyCertificate,
    `DkMath.EulerGamma.FareyUpdate,
    `DkMath.Analysis.DkReal.GridCount,
    `DkMath.Analysis.DkReal.FareyUpdate,
    `DkMath.Analysis.DkReal.AdaptiveFarey, `DkMath.EulerGamma.FareyRefinement,
    `DkMath.Analysis.DkReal.FareySeries, `DkMath.EulerGamma.FareySeries,
    `DkMath.Analysis.DkReal.FareyReconstruction,
    `DkMath.EulerGamma.FareyMultiplier,
    `DkMath.EulerGamma.FareyEscape,
    `DkMath.EulerGamma.RationalWindow,
    `DkMath.Lib.NumberTheory.IntegerWindow, `DkMath.EulerGamma.ObserverGap,
    `DkMath.EulerGamma.NestedWindow, `DkMath.EulerGamma.PhaseLock,
    `DkMath.EulerGamma.SondowPascal,
    `DkMath.EulerGamma.SondowTheorems,
    `DkMath.EulerGamma.SondowMoments,
    `DkMath.EulerGamma.SondowSeries,
    `DkMath.EulerGamma.ZetaLayers,
    `DkMath.EulerGamma.ZetaMoments,
    `DkMath.EulerGamma.LayerGenerating,
    `DkMath.EulerGamma.MomentAsymptotic, `DkMath.EulerGamma.TailReturn,
    `DkMath.EulerGamma.OddComponent,
    `DkMath.EulerGamma.MomentSign, `DkMath.EulerGamma.TernaryPhase,
    `DkMath.EulerGamma.TernaryCarries,
    `DkMath.EulerGamma.OddHierarchy, `DkMath.EulerGamma.RadixReturn,
    `DkMath.EulerGamma.FiveWindow, `DkMath.EulerGamma.FiveCorrection,
    `DkMath.EulerGamma.FivePrimeProduct, `DkMath.EulerGamma.LogThreeHalvesPade,
    `DkMath.EulerGamma.OddComponentLog, `DkMath.EulerGamma.OddComponentIrrational,
    `DkMath.DHNT.Lattices, `DkMath.EulerGamma.ExponentialGap, `DkMath.EulerGamma.DHNTGate,
    `DkMath.EulerGamma.AdjacentPade,
    `DkMath.Lib.NumberTheory.RatDenominator,
    `DkMath.EulerGamma.SecondCorrection,
    `DkMath.EulerGamma.ReductionGrowth,
    `DkMath.EulerGamma.EffectiveScale,
    `DkMath.EulerGamma.Wallis,
    `DkMath.EulerGamma.Criterion,
    `DkMath.EulerGamma.Sondow,
    `DkMath.EulerGamma.Pascal,
    `DkMath.EulerGamma.LogCancellation,
    `DkMath.EulerGamma.HarmonicTail,
    `DkMath.EulerGamma.Denominator,
    `DkMath.EulerGamma.Expansion,
    `DkMath.EulerGamma.Kernel,
    `DkMath.Lib.NumberTheory.IntegerGap, `DkMath.EulerGamma]
  let env ← getEnv
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for decl in env.header.moduleData[(idx : Nat)]!.constants do
      if decl.isTheorem || decl.isAxiom then
        for ax in (← liftCoreM <| Lean.collectAxioms decl.name) do
          -- Explicit `sorry` declarations remain visible as compiler warnings;
          -- this migration audit checks for other unexpected axioms.
          unless #[``propext, ``Classical.choice, ``Quot.sound, ``sorryAx].contains ax do
            throwError "{decl.name} uses {ax}"
