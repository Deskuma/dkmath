/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Lib.NumberTheory.SternBrocot
import DkMath.EulerGamma.ObserverGap
import DkMath.EulerGamma.RationalWindow
import DkMath.Analysis.DkReal.GridCount
import Mathlib.Analysis.Complex.ExponentialBounds

#print "file: DkMath.EulerGamma.FareyCertificate"

noncomputable section
namespace DkMath.EulerGamma
open Real Lib.NumberTheory Lib.NumberTheory.FareyWindow
local notation "γ" => eulerMascheroniConstant

theorem gamma_unit_interval : γ ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨lt_trans (by norm_num) one_half_lt_eulerMascheroniConstant,
    lt_trans eulerMascheroniConstant_lt_two_thirds (by norm_num)⟩

theorem gamma_irrational_iff_no_collision :
    Irrational γ ↔ ∀ n, ¬ Collision γ n :=
  irrational_iff_no_collision gamma_unit_interval

theorem gamma_irrational_iff_farey_enclosure :
    Irrational γ ↔ ∀ B : ℕ, ∃ w : FareyWindow, w.Inside γ ∧ B < w.b + w.d :=
  irrational_iff_farey_enclosure gamma_unit_interval

/-- 64 = 2^6 に合わせて H₆₃ と対数 2 の上下界だけで判定する。 -/
theorem gamma_farey_bounds : 15 / 26 < γ ∧ γ < 56 / 97 := by
  have hh : harmonic 63 = 310559566510213034489743057 / 65681493561267903750631200 := by
    decide +kernel
  have hl := tail_lower 63
  have hu := tail_upper 62
  change tail 63 < _ at hu
  unfold tail eulerMascheroniSeq at hl hu
  rw [hh] at hl hu
  norm_num at hl hu
  have he : log 64 = 6 * log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, log_pow]
    norm_num
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

def gammaFarey123 : FareyWindow := ⟨15, 26, 56, 97, by decide, by decide, by decide⟩

theorem gamma_inside_123 : gammaFarey123.Inside γ := by
  rw [inside_iff]
  norm_num [gammaFarey123]
  exact gamma_farey_bounds

theorem gamma_denominator_lower {q : ℕ} (hq : 0 < q) (hm : IntegerMultiple q γ) :
    123 ≤ q :=
  gammaFarey123.denominator_lower γ hq gamma_inside_123 hm

theorem gamma_exclusion_122 {q : ℕ} (hq : 0 < q) (hu : q ≤ 122) :
    ∃ n : ℕ, ⌊(q : ℚ) * gammaUpperQ n⌋ < ⌈(q : ℚ) * gammaLowerQ n⌉ :=
  (gamma_not_integerMultiple_iff_rational_window q).mp fun hm =>
    (show ¬ 123 ≤ q by omega) (gamma_denominator_lower hq hm)

/-- 前後の局所残差の総和に共通の正整数倍があることと有理性。 -/
theorem gamma_rational_iff_gap_sums :
    ¬ Irrational γ ↔ ∃ p q : ℕ, 0 < p ∧ 0 < q ∧
      (p : ℝ) * (∑' i : ℕ, localGap (i + 1)) =
        (q : ℝ) * (∑' i : ℕ, backwardGap ((i : ℝ) + 2)) := by
  rw [localGap_hasSum.tsum_eq, backwardGap_hasSum.tsum_eq,
    irrational_iff_no_integer_multiple]
  push Not
  constructor
  · rintro ⟨b, hb, a, ha⟩
    have hp : (0 : ℝ) < b := by exact_mod_cast hb
    have ha₀ : (0 : ℤ) < a := by
      exact_mod_cast (ha ▸ mul_pos hp gamma_unit_interval.1 : (0 : ℝ) < a)
    have hab : a < (b : ℤ) := by
      have he := mul_lt_mul_of_pos_left gamma_unit_interval.2 hp
      rw [ha, mul_one] at he
      exact_mod_cast he
    refine ⟨b - a.toNat, a.toNat, by omega, by omega, ?_⟩
    have hc : (a.toNat : ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg ha₀.le
    rw [Nat.cast_sub (by omega), hc]
    linarith
  · rintro ⟨p, q, hp, hq, he⟩
    refine ⟨p + q, by omega, q, ?_⟩
    push_cast
    linarith

theorem gamma_common_depth_122 :
    ∃ n, ∀ q : ℕ, 0 < q → q ≤ 122 → Analysis.DkReal.gridCount gammaDkReal q n = 0 := by
  apply Analysis.DkReal.common_depth_of_farey gammaDkReal (w := gammaFarey123)
  rw [gammaDkReal_semantic]
  exact gamma_inside_123

theorem gamma_irrational_iff_common_depth :
    Irrational γ ↔ ∀ B : ℕ, ∃ n, ∀ q : ℕ, 0 < q → q ≤ B →
      Analysis.DkReal.gridCount gammaDkReal q n = 0 := by
  rw [← gammaDkReal_semantic]
  exact Analysis.DkReal.irrational_iff_common_depth gammaDkReal

end DkMath.EulerGamma
