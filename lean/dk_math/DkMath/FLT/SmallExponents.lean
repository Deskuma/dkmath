/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.FLT.MathlibBridge.FLT34
import DkMath.FLT.Five.Main
import DkMath.FLT.Seven.SevenRamifiedFusionCyclotomicSevenPID
import DkMath.FLT.Kummer.ElevenThirteenFLT

#print "file: DkMath.FLT.SmallExponents"

namespace DkMath.FLT.Five

/-- 正の自然数での完成済み FLT5 を Mathlib の標準述語へ接続する。 -/
theorem fermatLastTheoremFor_five : FermatLastTheoremFor 5 := by
  intro a b c ha hb hc he
  exact fermatFive_no_positive_solution a b c
    (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hc) he

end DkMath.FLT.Five

namespace DkMath.FLT

open scoped NumberField

/-- 七次円分整数環の PID 性から、正則素数の共通ルートでも FLT7 が従う。 -/
theorem fermatLastTheoremFor_seven_of_cyclotomic_pid : FermatLastTheoremFor 7 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let K := CyclotomicField 7 ℚ
  let : IsCyclotomicExtension {7} ℚ K :=
    CyclotomicField.isCyclotomicExtension (n := 7) (K := ℚ)
  have hζ := IsCyclotomicExtension.zeta_spec 7 ℚ K
  let : IsPrincipalIdealRing (𝓞 K) := Seven.CyclotomicSeven.ringOfIntegers_isPrincipalIdealRing K
  have hcard : Fintype.card (ClassGroup (𝓞 K)) = 1 := by
    simpa only [Fintype.card_eq_nat_card] using card_classGroup_eq_one (R := 𝓞 K)
  exact Kummer.fermatLastTheoremFor_of_regular_prime hζ (by decide) (by rw [hcard]; decide)

/-- 証明済みの指数のいずれかが `n` を割れば、指数 `n` の FLT が従う。 -/
theorem fermatLastTheoremFor_of_small_exponent_dvd {n : ℕ}
    (h : 3 ∣ n ∨ 4 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n ∨ 13 ∣ n) :
    FermatLastTheoremFor n := by
  rcases h with h3 | h4 | h5 | h7 | h11 | h13
  · exact FermatLastTheoremFor.mono h3 FLT3_core
  · exact FermatLastTheoremFor.mono h4 FLT4_core
  · exact FermatLastTheoremFor.mono h5 Five.fermatLastTheoremFor_five
  · exact FermatLastTheoremFor.mono h7 fermatLastTheoremFor_seven_of_cyclotomic_pid
  · exact FermatLastTheoremFor.mono h11 Kummer.fermatLastTheoremFor_eleven
  · exact FermatLastTheoremFor.mono h13 Kummer.fermatLastTheoremFor_thirteen

/-- 既存の指数別証明から連続する範囲 `3 ≤ n ≤ 16` の FLT を得る。 -/
theorem fermatLastTheoremFor_three_through_sixteen {n : ℕ}
    (hn3 : 3 ≤ n) (hn16 : n ≤ 16) : FermatLastTheoremFor n := by
  apply fermatLastTheoremFor_of_small_exponent_dvd
  interval_cases n <;> decide

end DkMath.FLT
