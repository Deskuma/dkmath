/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.OddComponentLog
import DkMath.Schanuel.Transcendence

/-! # e の超越性から奇数基底の固定成分の無理性へ -/

namespace DkMath.EulerGamma
open Real DkMath.CosmicFormula

/-- 正の有理数 q > 1 の対数が有理数なら、e の正整数冪が有理数になってしまう。 -/
theorem irrational_log_rat_of_one_lt (q : ℚ) (hq : 1 < q) :
    Irrational (log (q : ℝ)) := by
  rintro ⟨r, hr⟩
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  have hrp : 0 < r := by exact_mod_cast (hr ▸ Real.log_pos hqr)
  have hn : 0 < r.num := Rat.num_pos.mpr hrp
  have hd : (r.den : ℝ) ≠ 0 := by positivity
  have h : (r.den : ℝ) * log (q : ℝ) = (r.num.natAbs : ℝ) := by
    rw [← hr, Rat.cast_def, mul_div_cancel₀ _ hd]
    exact (congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hn.le)).symm
  have hp : (q : ℝ) ^ r.den = intrinsicE ^ r.num.natAbs := by
    rw [intrinsicE_eq_exp_one, ← exp_nat_mul, mul_one, ← h, ← log_pow,
      exp_log (pow_pos (zero_lt_one.trans hqr) _)]
  apply DkMath.Schanuel.transcendental_intrinsicE.pow (Int.natAbs_pos.mpr hn.ne')
  rw [← hp, ← Rat.cast_pow]
  exact isAlgebraic_ratCast ℚ _

theorem irrational_log_adjacent (a : ℕ) (ha : 0 < a) :
    Irrational (log (((a : ℝ) + 1) / (a : ℝ))) := by
  have h : (1 : ℚ) < ((a : ℚ) + 1) / a := by
    rw [lt_div_iff₀ (by positivity), one_mul]
    linarith
  simpa using irrational_log_rat_of_one_lt _ h

theorem irrational_oddComponent (j m : ℕ) : Irrational (oddComponent j m) := by
  let q : ℚ := oddIndex j
  have hq : (q : ℝ) = oddBase j := by exact_mod_cast cast_oddIndex j
  have hlead : ((2 / (q * (q - 1)) / (q ^ 2) ^ m : ℚ) : ℝ) =
      oddLead j / (oddBase j ^ 2) ^ m := by
    simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_sub, Rat.cast_one,
      Rat.cast_pow, hq, oddLead]
  have hlog := irrational_log_adjacent (j + 1) (Nat.succ_pos j)
  rw [oddComponent_log_identity, ← hlead, sub_add_eq_add_sub, ← Rat.cast_add]
  apply Irrational.ratCast_sub
  push_cast at hlog
  convert hlog using 2
  ring

end DkMath.EulerGamma
