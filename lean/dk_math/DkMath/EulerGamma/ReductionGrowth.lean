/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.EulerGamma.EffectiveScale

#print "file: DkMath.EulerGamma.ReductionGrowth"

/-! # 実効分母の削減因子と整数化後の残余 -/
namespace DkMath.EulerGamma
open Nat Real Filter Topology

/-- D_{2n} / E_n。実効分母を求めた後の正整数の削減因子。 -/
def reductionFactor (n : ℕ) : ℕ := lcmUpto (2 * n) / reducedScale n

theorem reductionFactor_spec (n : ℕ) :
    reducedScale n * reductionFactor n = lcmUpto (2 * n) := by
  rw [mul_comm, reductionFactor, Nat.div_mul_cancel (reducedScale_dvd n)]

theorem reductionFactor_pos (n : ℕ) : 0 < reductionFactor n := by
  have h := lcmUpto_pos (2 * n)
  rw [← reductionFactor_spec] at h
  exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at h)

theorem reductionFactor_valuation (n p : ℕ) (hp : p.Prime) :
    padicValNat p (reductionFactor n) =
      Nat.log p (2 * n) - padicValNat p (reducedScale n) := by
  simp only [Nat.padicValNat_def]
  rw [← factorization_def _ hp, reductionFactor, factorization_div (reducedScale_dvd n),
    Finsupp.tsub_apply, factorization_lcmUpto _ hp, factorization_def _ hp]

theorem reductionFactor_valuation_balance (n p : ℕ) (hp : p.Prime) :
    padicValNat p (reducedScale n) + padicValNat p (reductionFactor n) =
      Nat.log p (2 * n) := by
  letI : Fact p.Prime := ⟨hp⟩
  simp only [Nat.padicValNat_def]
  rw [← Nat.multiplicity_mul (reducedScale_pos n).ne' (reductionFactor_pos n).ne',
    reductionFactor_spec, ← factorization_def _ hp, factorization_lcmUpto _ hp]

theorem reductionFactor_multiplier (n : ℕ) :
    reductionFactor n * reducedMultiplier n = multiplier n := by
  rw [reducedMultiplier, multiplier, ← mul_assoc, mul_comm (reductionFactor n), reductionFactor_spec]

theorem reductionFactor_le (n : ℕ) : reductionFactor n ≤ 16 ^ n := by
  have h := Nat.le_of_dvd (lcmUpto_pos (2 * n))
    (show reductionFactor n ∣ lcmUpto (2 * n) from
      ⟨reducedScale n, (reductionFactor_spec n).symm.trans (mul_comm _ _)⟩)
  have h' := lcm_le_four_pow (2 * n)
  rw [pow_mul] at h'
  exact h.trans h'

theorem reductionFactor_scaled (n : ℕ) :
    (reductionFactor n : ℝ) * reducedScaled n = scaled n := by
  simp only [reducedScaled, scaled, ← mul_assoc, ← Nat.cast_mul, mul_comm (reductionFactor n),
    reductionFactor_spec]

theorem reducedScaled_upper {n : ℕ} (hn : 0 < n) :
    reducedScaled n ≤ 16 / (√((n : ℝ) + 1) * reductionFactor n) := by
  have hf : 0 < (reductionFactor n : ℝ) := by exact_mod_cast reductionFactor_pos n
  have h := (scaled_bounds hn).2
  rw [← reductionFactor_scaled] at h
  apply (le_div_iff₀ (mul_pos (by positivity) hf)).mpr
  have hh := (le_div_iff₀ (show 0 < √((n : ℝ) + 1) by positivity)).mp h
  convert hh using 1
  ring

/-- 削減因子が指数的に大きい添字では、同じ指数率を整数化後の残余に移せる。 -/
theorem reducedScaled_exp_bound {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (hF : c ^ n ≤ (reductionFactor n : ℝ)) :
    reducedScaled n ≤ 16 / (√((n : ℝ) + 1) * c ^ n) := by
  apply (reducedScaled_upper hn).trans
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left hF (by positivity))

/-- 候補分母を割る添字を一つずつ確保すれば、小数部分の不一致から無理数性に帰着する。 -/
theorem irrational_of_reduced_mismatch
    (h : ∀ n, 0 < n → SondowIdentity n)
    (hm : ∀ b : ℕ, 0 < b → ∃ n : ℕ, 256 ≤ n ∧ b ∣ reducedMultiplier n ∧
      Int.fract (reducedLog n) ≠ reducedScaled n) :
    Irrational eulerMascheroniConstant := by
  rintro ⟨r, hr⟩
  obtain ⟨n, hn, hd, hne⟩ := hm r.den r.den_pos
  exact hne ((reduced_fract_iff (h n (by omega)) hn hr).mpr hd)

/-- 明示上界を越える小数部分を使う判定。 -/
theorem irrational_of_reduced_fract_gt
    (h : ∀ n, 0 < n → SondowIdentity n)
    (hm : ∀ b : ℕ, 0 < b → ∃ n : ℕ, 256 ≤ n ∧ b ∣ reducedMultiplier n ∧
      16 / (√((n : ℝ) + 1) * reductionFactor n) < Int.fract (reducedLog n)) :
    Irrational eulerMascheroniConstant := by
  apply irrational_of_reduced_mismatch h
  intro b hb
  obtain ⟨n, hn, hd, hf⟩ := hm b hb
  exact ⟨n, hn, hd, Ne.symm (ne_of_lt ((reducedScaled_upper (by omega)).trans_lt hf))⟩

end DkMath.EulerGamma
