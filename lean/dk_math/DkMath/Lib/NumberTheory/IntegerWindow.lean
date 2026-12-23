/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Lib.NumberTheory.IntegerGap
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Data.Nat.Factorial.Basic

#print "file: DkMath.Lib.NumberTheory.IntegerWindow"

/-! # 実区間の整数格子判定と固定倍率の有理性 -/
namespace DkMath.Lib.NumberTheory
open Filter Topology

def IntegerMultiple (b : ℕ) (x : ℝ) : Prop :=
  ∃ a : ℤ, (b : ℝ) * x = a

theorem integerMultiple_iff_fract_zero (b : ℕ) (x : ℝ) :
    IntegerMultiple b x ↔ Int.fract ((b : ℝ) * x) = 0 := by
  rw [Int.fract_eq_zero_iff]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

theorem irrational_iff_no_integer_multiple (x : ℝ) :
    Irrational x ↔ ∀ b : ℕ, 0 < b → ¬ IntegerMultiple b x := by
  constructor
  · intro hx b hb
    rintro ⟨a, ha⟩
    exact (hx.natCast_mul hb.ne').ne_int a ha
  · intro h
    rintro ⟨r, rfl⟩
    apply h r.den r.den_pos
    refine ⟨r.num, ?_⟩
    rw [Rat.cast_def]
    field_simp [show (r.den : ℝ) ≠ 0 by exact_mod_cast r.den_ne_zero]

theorem integerMultiple_of_dvd {b c : ℕ} {x : ℝ} (hbc : b ∣ c)
    (hb : IntegerMultiple b x) : IntegerMultiple c x := by
  obtain ⟨k, rfl⟩ := hbc
  obtain ⟨a, ha⟩ := hb
  refine ⟨(k : ℤ) * a, ?_⟩
  push_cast
  rw [mul_comm (b : ℝ), mul_assoc, ha]

theorem irrational_iff_factorial_grid (x : ℝ) :
    Irrational x ↔ ∀ n : ℕ, ¬ IntegerMultiple n.factorial x := by
  rw [irrational_iff_no_integer_multiple]
  constructor
  · intro h n
    exact h _ (Nat.factorial_pos n)
  · intro h b hb he
    exact h b (integerMultiple_of_dvd (Nat.dvd_factorial hb le_rfl) he)

/-- 閉区間に整数がないことを、床・天井で厳密に判定する。 -/
theorem no_integer_iff_ceil_gt_floor (l u : ℝ) :
    (¬ ∃ a : ℤ, (a : ℝ) ∈ Set.Icc l u) ↔ ⌊u⌋ < ⌈l⌉ := by
  constructor
  · intro h
    by_contra! he
    apply h
    exact ⟨⌊u⌋, Int.ceil_le.mp he, Int.floor_le _⟩
  · intro h
    rintro ⟨a, ha⟩
    exact (not_le_of_gt h) ((Int.ceil_le.mpr ha.1).trans (Int.le_floor.mpr ha.2))

theorem no_integer_iff_fract_gt_width (l u : ℝ) :
    (¬ ∃ a : ℤ, (a : ℝ) ∈ Set.Icc l u) ↔ u - l < Int.fract u := by
  rw [no_integer_iff_ceil_gt_floor, Int.lt_ceil, Int.fract]
  constructor <;> intro h <;> linarith

theorem integer_unique_of_width_lt_one {l u : ℝ} (hw : u - l < 1)
    {a b : ℤ} (ha : (a : ℝ) ∈ Set.Icc l u) (hb : (b : ℝ) ∈ Set.Icc l u) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have he : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
    linarith [ha.1, hb.2]
  · have he : (b : ℝ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a by omega)
    linarith [hb.1, ha.2]

/-- 閉区間の縮小と非整数点の分離。端点の有理性は必要ない。 -/
theorem no_integer_eventually {x : ℝ} {l u : ℕ → ℝ}
    (hl : Tendsto l atTop (𝓝 x)) (hu : Tendsto u atTop (𝓝 x))
    (hx : x ∉ Set.range ((↑) : ℤ → ℝ)) :
    ∀ᶠ n in atTop, ¬ ∃ a : ℤ, (a : ℝ) ∈ Set.Icc (l n) (u n) := by
  have hlow := Int.floor_lt_self_iff.mpr hx
  filter_upwards [hl.eventually (lt_mem_nhds hlow), hu.eventually (gt_mem_nhds (Int.lt_floor_add_one x))]
    with n hn hn'
  rintro ⟨a, ha⟩
  have h₁ : ⌊x⌋ < a := by exact_mod_cast hn.trans_le ha.1
  have h₂ : a < ⌊x⌋ + 1 := by exact_mod_cast ha.2.trans_lt hn'
  omega

end DkMath.Lib.NumberTheory
