/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecificLimits.Normed

#print "file: DkMath.Lib.NumberTheory.IntegerGap"

/-! # 整数線形形式の非零な差による無理数性の判定 -/
namespace DkMath.Lib.NumberTheory
open Filter Topology

theorem rational_gap_lower (r : ℚ) (P Q : ℤ) (h : (Q : ℝ) * r - P ≠ 0) :
    1 / (r.den : ℝ) ≤ |(Q : ℝ) * r - P| := by
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have he : ((Q : ℝ) * r - P) * r.den = ((Q * r.num - P * (r.den : ℤ) : ℤ) : ℝ) := by
    push_cast
    rw [Rat.cast_def]
    field_simp
  have hn := mul_ne_zero h hd.ne'
  rw [he, Int.cast_ne_zero] at hn
  rw [div_le_iff₀ hd, ← abs_of_pos hd, ← abs_mul, he]
  exact_mod_cast Int.one_le_abs hn

theorem irrational_of_integer_gap (x : ℝ) (P Q : ℕ → ℤ)
    (hne : ∀ n, (Q n : ℝ) * x - P n ≠ 0)
    (hlim : Tendsto (fun n => (Q n : ℝ) * x - P n) atTop (𝓝 0)) : Irrational x := by
  rintro ⟨r, rfl⟩
  have h := ge_of_tendsto hlim.abs
    (Eventually.of_forall fun n => rational_gap_lower r (P n) (Q n) (hne n))
  rw [abs_zero] at h
  exact (not_lt.mpr h) (one_div_pos.mpr (by exact_mod_cast r.den_pos))

/-- Dirichlet 近似により必要性も成り立つ。 -/
theorem irrational_iff_integer_gap (x : ℝ) :
    Irrational x ↔ ∃ P Q : ℕ → ℤ, (∀ n, (Q n : ℝ) * x - P n ≠ 0) ∧
      Tendsto (fun n => (Q n : ℝ) * x - P n) atTop (𝓝 0) := by
  refine ⟨fun hx => ?_, ?_⟩
  · choose P Q h using fun n : ℕ => Real.exists_int_int_abs_mul_sub_le x (Nat.succ_pos n)
    refine ⟨P, Q, fun n => sub_ne_zero.mpr ((hx.intCast_mul (h n).1.ne').ne_int _), ?_⟩
    apply squeeze_zero_norm (fun n => (Real.norm_eq_abs _).trans_le (h n).2.2)
    apply tendsto_const_nhds.div_atTop
    apply tendsto_atTop_add_const_right
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  · rintro ⟨P, Q, hn, ht⟩
    exact irrational_of_integer_gap x P Q hn ht

/-- 近似値 A の収束率と整数化倍率の増大率を比較する。 -/
theorem irrational_of_geometric_gap {x C D ρ L : ℝ} (A : ℕ → ℝ) (P Q : ℕ → ℤ)
    (hQ : ∀ n, Q n ≠ 0) (hint : ∀ n, (Q n : ℝ) * A n = P n)
    (hne : ∀ n, A n ≠ x) (herr : ∀ n, |x - A n| ≤ C * ρ ^ n)
    (hgrowth : ∀ n, |(Q n : ℝ)| ≤ D * L ^ n) (hrate : L * ρ ∈ Set.Ico 0 1) :
    Irrational x := by
  have he (n : ℕ) : (Q n : ℝ) * x - P n = Q n * (x - A n) := by rw [mul_sub, hint]
  apply irrational_of_integer_gap x P Q
  · intro n
    rw [he]
    exact mul_ne_zero (by exact_mod_cast hQ n) (sub_ne_zero.mpr (hne n).symm)
  · have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hrate.1 hrate.2).const_mul (D * C)
    rw [mul_zero] at ht
    apply squeeze_zero_norm _ ht
    intro n
    rw [Real.norm_eq_abs, he, abs_mul, mul_pow]
    convert mul_le_mul (hgrowth n) (herr n) (abs_nonneg _) ((abs_nonneg _).trans (hgrowth n)) using 1
    ring

end DkMath.Lib.NumberTheory
