/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Lib.NumberTheory.IntegerWindow
import Mathlib.Data.Fintype.Pigeonhole

#print "file: DkMath.Lib.NumberTheory.RationalGrid"

/-! # 整数基数による観測格子と位相の再帰 -/
noncomputable section
namespace DkMath.Lib.NumberTheory
open Filter Topology

def gridPhase (B n : ℕ) (x : ℝ) := Int.fract ((B : ℝ)^n * x)
def gridCorrection (B n : ℕ) (x : ℝ) := (⌈(B : ℝ)^n * x⌉ : ℝ) - (B : ℝ)^n * x

theorem gridCorrection_bounds (B n : ℕ) (x : ℝ) :
    0 ≤ gridCorrection B n x ∧ gridCorrection B n x < 1 := by
  unfold gridCorrection
  constructor
  · exact sub_nonneg.mpr (Int.le_ceil _)
  · linarith [Int.ceil_lt_add_one ((B : ℝ)^n * x)]

theorem gridPhase_succ (B n : ℕ) (x : ℝ) :
    gridPhase B (n + 1) x = Int.fract ((B : ℝ) * gridPhase B n x) := by
  unfold gridPhase
  rw [pow_succ']
  apply Int.fract_eq_fract.mpr
  refine ⟨(B : ℤ) * ⌊(B : ℝ)^n * x⌋, ?_⟩
  rw [Int.fract, Int.cast_mul, Int.cast_natCast]
  ring

theorem gridPhase_nat_fraction (B n a b : ℕ) :
    gridPhase B n ((a : ℝ) / b) = (((B^n * a) % b : ℕ) : ℝ) / b := by
  rw [gridPhase, ← mul_div_assoc, ← Nat.cast_pow, ← Nat.cast_mul,
    Int.fract_div_natCast_eq_div_natCast_mod]

theorem gridCorrection_nat_fraction (B n a b : ℕ) (hb : 0 < b) :
    gridCorrection B n ((a : ℝ) / b) =
      (((b - (B^n * a) % b) % b : ℕ) : ℝ) / b := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  have he := gridPhase_nat_fraction B n a b
  by_cases hr : (B^n * a) % b = 0
  · have hz : Int.fract ((B : ℝ)^n * ((a : ℝ) / b)) = 0 := by
      rw [← gridPhase, he, hr]; simp
    obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp hz
    unfold gridCorrection
    rw [← hz, Int.ceil_intCast, sub_self]
    simp [hr]
  · have hlt := Nat.mod_lt (B^n * a) hb
    have hlt' : b - (B^n * a) % b < b := by omega
    have hn : Int.fract ((B : ℝ)^n * ((a : ℝ) / b)) ≠ 0 := by
      rw [← gridPhase, he]
      exact div_ne_zero (Nat.cast_ne_zero.mpr hr) hp.ne'
    rw [gridCorrection, Int.ceil_sub_self_eq hn, ← gridPhase, he,
      Nat.mod_eq_of_lt hlt', Nat.cast_sub hlt.le]
    field_simp

theorem gridCorrection_irrational {B : ℕ} (hB : B ≠ 0) {x : ℝ} (hx : Irrational x) (n : ℕ) :
    Irrational (gridCorrection B n x) := by
  unfold gridCorrection
  rw [← Nat.cast_pow]
  exact (hx.natCast_mul (pow_ne_zero _ hB)).intCast_sub _

theorem gridPhase_injective_of_irrational {B : ℕ} (hB : 1 < B) {x : ℝ} (hx : Irrational x) :
    Function.Injective (fun n => gridPhase B n x) := by
  intro m n he
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp he
  have hpow : Function.Injective (fun n : ℕ => (B : ℤ)^n) :=
    (pow_right_strictMono₀ (show (1 : ℤ) < B by exact_mod_cast hB)).injective
  by_contra hne
  have hdiff : (B : ℤ)^m - (B : ℤ)^n ≠ 0 := sub_ne_zero.mpr (fun h => hne (hpow h))
  apply (hx.intCast_mul hdiff).ne_int z
  push_cast
  rw [sub_mul]
  exact hz

/-- 有理数の位相は有限個の剰余類に入るため、必ず再訪する。 -/
theorem gridPhase_repeat_of_rational {x : ℝ} (hx : ¬ Irrational x) (B : ℕ) :
    ∃ m n : ℕ, m < n ∧ gridPhase B m x = gridPhase B n x := by
  obtain ⟨b, hb, h⟩ : ∃ b : ℕ, 0 < b ∧ IntegerMultiple b x := by
    by_contra he
    apply hx
    apply (irrational_iff_no_integer_multiple x).mpr
    exact fun b hb hh => he ⟨b, hb, hh⟩
  obtain ⟨a, ha⟩ := h
  have hval (n : ℕ) : ∃ z : ℤ, (b : ℝ) * gridPhase B n x = z := by
    refine ⟨(B : ℤ)^n * a - (b : ℤ) * ⌊(B : ℝ)^n * x⌋, ?_⟩
    rw [gridPhase, Int.fract, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Int.cast_natCast, mul_sub, mul_left_comm (b : ℝ), ha]
  let code (n : ℕ) : {z : ℤ // z ∈ Finset.Ico 0 (b : ℤ)} :=
    ⟨⌊(b : ℝ) * gridPhase B n x⌋, by
      obtain ⟨z, hz⟩ := hval n
      rw [hz, Int.floor_intCast, Finset.mem_Ico]
      have hp : 0 < (b : ℝ) := by exact_mod_cast hb
      have he := mul_nonneg hp.le (Int.fract_nonneg ((B : ℝ)^n * x))
      have hf := mul_lt_mul_of_pos_left (Int.fract_lt_one ((B : ℝ)^n * x)) hp
      change 0 ≤ (b : ℝ) * gridPhase B n x at he
      change (b : ℝ) * gridPhase B n x < (b : ℝ) * 1 at hf
      rw [hz] at he hf
      exact ⟨by exact_mod_cast he, by exact_mod_cast (by simpa using hf : (z : ℝ) < b)⟩⟩
  obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite code
  have heq : gridPhase B m x = gridPhase B n x := by
    obtain ⟨z, hz⟩ := hval m
    obtain ⟨w, hw⟩ := hval n
    have hh := congrArg Subtype.val he
    change ⌊(b : ℝ) * gridPhase B m x⌋ = ⌊(b : ℝ) * gridPhase B n x⌋ at hh
    rw [hz, hw, Int.floor_intCast, Int.floor_intCast] at hh
    rw [hh] at hz
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hb.ne') (hz.trans hw.symm)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨m, n, h, heq⟩
  · exact ⟨n, m, h, heq.symm⟩

theorem gridPhase_eventually_periodic_iff {B : ℕ} (hB : 1 < B) (x : ℝ) :
    (¬ Irrational x) ↔ ∃ m n : ℕ, m < n ∧
      ∀ k : ℕ, gridPhase B (m + k) x = gridPhase B (n + k) x := by
  constructor
  · intro h
    obtain ⟨m, n, hmn, he⟩ := gridPhase_repeat_of_rational h B
    refine ⟨m, n, hmn, ?_⟩
    intro k
    induction k with
    | zero => exact he
    | succ k ih => rw [Nat.add_succ, Nat.add_succ, gridPhase_succ, gridPhase_succ, ih]
  · rintro ⟨m, n, hmn, h⟩ hi
    exact hmn.ne ((gridPhase_injective_of_irrational hB hi) (by simpa using h 0))

end DkMath.Lib.NumberTheory
