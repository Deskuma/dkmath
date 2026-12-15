/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.GTail
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

#print "file: DkMath.Lib.Cosmic.ExpAccumulation"

/-!
# 同じ単位を積み重ねたときの相対成長量

正の次数 d で x = d u と置くと (x+u)^d / x^d は単位量に依存しない。
一段進むときの比に Bernoulli の不等式を適用し、下側と上側の有理近似を
指数関数や対数を使わずに比較する。次数 0 の値 1 は列の始点としてのみ使う。
-/

namespace DkMath.CosmicFormula

/-- 有理数だけで計算できる有限近似。 -/
def cosmicExpQ (d : ℕ) : ℚ := ((d : ℚ) + 1) ^ d / (d : ℚ) ^ d

noncomputable section

/-- 相対増分 1/d を d 回掛ける。 -/
def cosmicExp (d : ℕ) : ℝ := (1 + 1 / (d : ℝ)) ^ d

/-- 同じ因子をもう一度掛けた上側の近似。上界としては d ≥ 1 で用いる。 -/
def cosmicExpUpper (d : ℕ) : ℝ := (1 + 1 / (d : ℝ)) ^ (d + 1)

theorem cosmicExp_unit_invariant (d : ℕ) {u : ℝ} (hu : u ≠ 0) :
    (((d : ℝ) + 1) * u) ^ d / ((d : ℝ) * u) ^ d = cosmicExp d := by
  by_cases hd : d = 0
  · simp [hd, cosmicExp]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [← div_pow, cosmicExp]
  congr 1
  field_simp

theorem cosmicExpQ_cast (d : ℕ) : (cosmicExpQ d : ℝ) = cosmicExp d := by
  simpa [cosmicExpQ] using cosmicExp_unit_invariant d (u := 1) one_ne_zero

theorem cosmicExp_pos (d : ℕ) : 0 < cosmicExp d := by
  unfold cosmicExp
  positivity

/-- d から d+1 への増加を、因子の比 1 − 1/(d+1)² に帰着する。 -/
theorem cosmicExp_strictMono : StrictMono cosmicExp := by
  apply strictMono_nat_of_lt_succ
  intro d
  by_cases hd : d = 0
  · norm_num [hd, cosmicExp]
  have hp : 0 < (d : ℝ) := by positivity
  let a := 1 + 1 / (d : ℝ)
  let b := 1 + 1 / ((d : ℝ) + 1)
  let r := -(1 / ((d : ℝ) + 1) ^ 2)
  have hr : -2 ≤ r := by
    dsimp [r]
    rw [le_neg, div_le_iff₀ (by positivity)]
    nlinarith
  have hratio : b / a = 1 + r := by
    dsimp [a, b, r]
    field_simp
    ring
  have hstep : 1 < b * (1 + d * r) := by
    dsimp [b, r]
    field_simp
    nlinarith
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  simp only [cosmicExp, Nat.cast_succ, pow_succ _ d]
  change a ^ d < b ^ d * b
  rw [mul_comm, ← one_lt_div (pow_pos ha d), mul_div_assoc, ← div_pow, hratio]
  exact hstep.trans_le (mul_le_mul_of_nonneg_left (one_add_mul_le_pow hr d) hb.le)

/-- 正次数から始めた上側近似では、逆向きの比が 1 より大きい。 -/
theorem cosmicExpUpper_strictAnti : StrictAnti (fun n => cosmicExpUpper (n + 1)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  let d := n + 1
  have hp : 0 < (d : ℝ) := by unfold d; positivity
  let a := 1 + 1 / (d : ℝ)
  let b := 1 + 1 / ((d : ℝ) + 1)
  let r := 1 / ((d : ℝ) * (d + 2))
  have hb : 0 < b := by unfold b; positivity
  have hr : 0 < r := by unfold r; positivity
  have hratio : a / b = 1 + r := by
    dsimp [a, b, r]
    field_simp
    ring
  have hstep : b < 1 + ↑(d + 1) * r := by
    dsimp [b, r]
    simp only [Nat.cast_succ]
    field_simp
    nlinarith
  change cosmicExpUpper (d + 1) < cosmicExpUpper d
  rw [cosmicExpUpper, cosmicExpUpper, Nat.cast_succ, pow_succ _ (d + 1)]
  change b ^ (d + 1) * b < a ^ (d + 1)
  rw [mul_comm, ← lt_div_iff₀ (pow_pos hb _), ← div_pow, hratio]
  exact hstep.trans_le (one_add_mul_le_pow (by linarith : -2 ≤ r) _)

theorem cosmicExpUpper_eq (d : ℕ) :
    cosmicExpUpper d = cosmicExp d + cosmicExp d / d := by
  rw [cosmicExpUpper, pow_succ, cosmicExp]
  ring

/-- 任意の下側近似は、正次数のどの上側近似よりも小さい。 -/
theorem cosmicExp_lt_upper (n : ℕ) {d : ℕ} (hd : 0 < d) :
    cosmicExp n < cosmicExpUpper d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  refine (cosmicExp_strictMono.monotone (show n ≤ n + m + 1 by omega)).trans_lt ?_
  refine lt_of_lt_of_le ?_ (cosmicExpUpper_strictAnti.antitone (Nat.le_add_left m n))
  rw [cosmicExpUpper_eq]
  exact lt_add_of_pos_right _ (div_pos (cosmicExp_pos _) (by positivity))

theorem cosmicExp_lt_three (d : ℕ) : cosmicExp d < 3 := by
  exact (cosmicExp_lt_upper d (d := 5) (by decide)).trans (by norm_num [cosmicExpUpper])

/-- 既存 GN は GTail の r = 1 の場合。単位累積 x = d u での正規化。 -/
def normalizedGN (d : ℕ) (u : ℝ) : ℝ :=
  GTail d 1 ((d : ℝ) * u) u / ((d : ℝ) * u) ^ (d - 1)

/-- 一般の基点で単位項と GN 項を分離する。 -/
theorem relative_power_eq_gap_add_GN {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : x ≠ 0) (u : ℝ) :
    (x + u) ^ d / x ^ d = (u / x) ^ d + GTail d 1 x u / x ^ (d - 1) := by
  rw [add_pow_eq_mul_GTail_one_add_gap, add_div, div_pow, add_comm]
  congr 1
  rw [show x ^ d = x * x ^ (d - 1) by rw [← pow_succ', Nat.sub_add_cancel hd]]
  exact mul_div_mul_left _ _ hx

theorem cosmicExp_eq_gap_add_normalizedGN {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : u ≠ 0) :
    cosmicExp d = 1 / (d : ℝ) ^ d + normalizedGN d u := by
  have hd' : 0 < (d : ℝ) := by positivity
  rw [← cosmicExp_unit_invariant d hu, add_mul, one_mul,
    relative_power_eq_gap_add_GN hd (mul_ne_zero hd'.ne' hu),
    show u / (↑d * u) = 1 / (d : ℝ) by field_simp, div_pow, one_pow]
  rfl

end
end DkMath.CosmicFormula
