/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.FLT.PrimeProvider.CosmicPetalBridgeGNNoWieferichValuation
import DkMath.NumberTheory.ZsigmondyCyclotomicResearch

#print "file: DkMath.FLT.PrimeProvider.CosmicPetalBridgeGNNoWieferichResearch"

set_option linter.style.longLine false
set_option linter.style.emptyLine false

namespace DkMath.FLT

open DkMath.CosmicFormulaBinom

/--
current research debt を abstract target として受け取る薄い wrapper。

これにより、`so#rryAx` root は
`TriominoPrimitivePrimeFactorPadicValNatLeOneTarget`
1 本だけだと theorem 境界で固定できる。
-/
theorem triominoWieferichShrinkKernelEqSeedTracePackB_kernel_padicValNat_diff_le_one_of_target
    (hVal : TriominoPrimitivePrimeFactorPadicValNatLeOneTarget) :
    ∀ {p x y z q : ℕ}, PrimeGe5CounterexamplePack p x y z →
      ¬ p ∣ (z - y) →
      Nat.Prime q → q ∣ (z ^ p - y ^ p) → ¬ q ∣ (z - y) →
      padicValNat q (z ^ p - y ^ p) ≤ 1 := by
  intro p x y z q hpack hpB hqP hq_dvd_diff hq_not_dvd_gap
  exact hVal hpack hpB hqP hq_dvd_diff hq_not_dvd_gap

/--
research target が供給されれば、`GN` 側 valuation 上界は clean に回収できる。
-/
theorem triominoWieferichShrinkKernelEqSeedTracePackB_kernel_padicValNat_GN_le_one_of_target
    (hVal : TriominoPrimitivePrimeFactorPadicValNatLeOneTarget) :
    ∀ {p x y z q : ℕ}, PrimeGe5CounterexamplePack p x y z →
      ¬ p ∣ (z - y) →
      Nat.Prime q → q ∣ (z ^ p - y ^ p) → ¬ q ∣ (z - y) →
      padicValNat q (GN p (z - y) y) ≤ 1 := by
  intro p x y z q hpack hpB hqP hq_dvd_diff hq_not_dvd_gap
  have hdiff_le :
      padicValNat q (z ^ p - y ^ p) ≤ 1 :=
    triominoWieferichShrinkKernelEqSeedTracePackB_kernel_padicValNat_diff_le_one_of_target hVal
      hpack hpB hqP hq_dvd_diff hq_not_dvd_gap
  have hEq :
      padicValNat q (z ^ p - y ^ p) = padicValNat q (GN p (z - y) y) :=
    triominoWieferichShrink_padicValNat_diff_eq_GN_core
      hpack hpB hqP hq_dvd_diff hq_not_dvd_gap
  rw [← hEq]
  exact hdiff_le

/--
current research debt を explicit に受け取る no-Wieferich bridge。

これ以降の PrimeProvider glue は no-`so#rry` で閉じるので、
upstream root の最小入力は
`TriominoPrimitivePrimeFactorPadicValNatLeOneTarget`
だけである。
-/
theorem triominoWieferichShrinkKernelEqSeedTracePackB_kernel_noWieferich_core_of_target
    (hVal : TriominoPrimitivePrimeFactorPadicValNatLeOneTarget) :
    TriominoNoWieferichBridge := by
  exact
    triominoNoWieferichBridge_of_padicValNat_le_one
      (triominoWieferichShrinkKernelEqSeedTracePackB_kernel_padicValNat_diff_le_one_of_target hVal)

end DkMath.FLT
