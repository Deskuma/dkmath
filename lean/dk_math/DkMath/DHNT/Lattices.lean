/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.DHNT.DHNT_Base
import DkMath.Lib.NumberTheory.IntegerGap

/-! # 単位に相対的な有理数と整数の格子 -/

namespace DkMath.DHNT
open Filter Topology

def RationalAt (u : Unit) (x : ℝ) : Prop := ∃ q : ℚ, x = (q : ℝ) * u.val

def IrrationalAt (u : Unit) (x : ℝ) : Prop := ¬ RationalAt u x

def IntegerAt (u : Unit) (x : ℝ) : Prop := ∃ z : ℤ, x = (z : ℝ) * u.val

theorem rationalAt_iff (u : Unit) (x : ℝ) :
    RationalAt u x ↔ ∃ q : ℚ, x / u.val = q := by
  exact exists_congr fun _ => (div_eq_iff u.val_ne_zero).symm

theorem irrationalAt_iff (u : Unit) (x : ℝ) :
    IrrationalAt u x ↔ Irrational (x / u.val) := by
  rw [IrrationalAt, rationalAt_iff, Irrational, Set.mem_range]
  exact not_congr (exists_congr fun _ => eq_comm)

theorem irrationalAt_scale (u : Unit) (x : ℝ) :
    IrrationalAt u (x * u.val) ↔ Irrational x := by
  rw [irrationalAt_iff, mul_div_cancel_right₀ _ u.val_ne_zero]

theorem integerAt_abs_lower {u : Unit} {x : ℝ} (h : IntegerAt u x) (hx : x ≠ 0) :
    u.val ≤ |x| := by
  obtain ⟨z, rfl⟩ := h
  have hz : z ≠ 0 := by intro he; simp [he] at hx
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rw [abs_mul, abs_of_pos u.pos]
  simpa using mul_le_mul_of_nonneg_right h1 u.pos.le

theorem relative_error_scale (u : Unit) (x y : ℝ) :
    |x * u.val - y * u.val| / u.val = |x - y| := by
  rw [← sub_mul, abs_mul, abs_of_pos u.pos, mul_div_cancel_right₀ _ u.val_ne_zero]

theorem rationalAt_relative_gap_lower {u : Unit} {x : ℝ} (r : ℚ)
    (hr : x = (r : ℝ) * u.val) (P Q : ℤ) (hne : (Q : ℝ) * x - P * u.val ≠ 0) :
    1 / (r.den : ℝ) ≤ |(Q : ℝ) * x - P * u.val| / u.val := by
  rw [hr, ← mul_assoc, relative_error_scale]
  apply Lib.NumberTheory.rational_gap_lower
  rw [hr, ← mul_assoc, ← sub_mul] at hne
  exact (mul_ne_zero_iff.mp hne).1

/-- 単位列を動かした整数線形形式でも、判定量は正規化した差である。 -/
theorem irrational_iff_relative_integer_gap (x : ℝ) (u : ℕ → Unit) :
    Irrational x ↔ ∃ P Q : ℕ → ℤ,
      (∀ n, (Q n : ℝ) * (x * (u n).val) - P n * (u n).val ≠ 0) ∧
      Tendsto (fun n => ((Q n : ℝ) * (x * (u n).val) - P n * (u n).val) /
        (u n).val) atTop (𝓝 0) := by
  have h (n : ℕ) (P Q : ℤ) :
      (Q : ℝ) * (x * (u n).val) - P * (u n).val = ((Q : ℝ) * x - P) * (u n).val := by ring
  have hn (n : ℕ) : (u n).val ≠ 0 := (u n).val_ne_zero
  have hd (n : ℕ) (y : ℝ) : y * (u n).val / (u n).val = y :=
    mul_div_cancel_right₀ _ (hn n)
  have hf (n : ℕ) (y : ℝ) : y * (u n).val ≠ 0 ↔ y ≠ 0 :=
    mul_ne_zero_iff.trans (and_iff_left (hn n))
  simp only [Lib.NumberTheory.irrational_iff_integer_gap, h, hf, hd]

end DkMath.DHNT
