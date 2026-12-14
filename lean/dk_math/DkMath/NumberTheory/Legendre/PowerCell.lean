/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib
import DkMath.Lib.Cosmic.GTail
import DkMath.NumberTheory.Legendre.GnomonPascalCell

#print "file: DkMath.NumberTheory.Legendre.PowerCell"

/-! # 冪の開区間に付随する Pascal Cell

上端そのものを含めず、幅には正の次数・正の増分を課す。
素数計数と Kummer の繰り上がりは別々の観測量である。 -/

open Finset DkMath.CosmicFormula
namespace DkMath.NumberTheory.Legendre.PowerCell

def width (P u d : ℕ) := (P+u)^d - P^d - 1

def cell (P u d : ℕ) := Nat.choose ((P+u)^d-1) (width P u d)

theorem width_eq (P u d : ℕ) : width P u d = u * GTail d 1 u P - 1 := by
  unfold width
  rw [add_comm P, add_pow_eq_mul_GTail_one_add_gap, Nat.add_sub_cancel]

theorem endpoint (P : ℕ) {u d : ℕ} (hu : 0 < u) (hd : 0 < d) :
    (P+u)^d - 1 = P^d + width P u d := by
  have h := Nat.pow_lt_pow_left (show P < P+u by omega) hd.ne'
  unfold width
  omega

theorem factorial (P : ℕ) {u d : ℕ} (hu : 0 < u) (hd : 0 < d) :
    cell P u d = ((P+u)^d-1).factorial / ((P^d).factorial * (width P u d).factorial) := by
  rw [cell, endpoint P hu hd, Nat.choose_eq_factorial_div_factorial (Nat.le_add_left _ _),
    Nat.add_sub_cancel, mul_comm]

theorem square (n : ℕ) : cell n 1 2 = GnomonPascalCell n := by
  have h : (n+1)^2 = n^2 + 2*n + 1 := by ring
  simp [cell, width, h, GnomonPascalCell]
  congr 1; omega

/-- 各桁の三つの床関数の差は 0 または 1。最上位より先は寄与しない。 -/
theorem kummer (P : ℕ) {u d q b : ℕ} (hu : 0 < u) (hd : 0 < d) (hq : q.Prime)
    (hb : Nat.log q ((P + u) ^ d - 1) < b) :
    (cell P u d).factorization q =
      ∑ j ∈ Ico 1 b, (((P+u)^d-1) / q^j - P^d / q^j - width P u d / q^j) := by
  rw [endpoint P hu hd] at hb
  rw [cell, endpoint P hu hd, Nat.factorization_choose' hq hb, card_filter]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.add_div (pow_pos hq.pos _), add_comm (P^d % q^j)]
  split <;> omega

theorem increment (P g d : ℕ) :
    (P+g+1)^d - (P+1)^d =
      ∑ k ∈ range d, d.choose (k+1) * g^(k+1) * (P+1)^(d-1-k) := by
  rw [show P+g+1 = g+(P+1) by omega, add_pow_eq_mul_GTail_one_add_gap, Nat.add_sub_cancel,
    GTail_one_eq_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [Nat.cast_id, pow_succ]
  ring

theorem increment_two (P g : ℕ) : (P+g+1)^2 - (P+1)^2 = 2*(P+1)*g + g^2 := by
  rw [show (P+g+1)^2 = 2*(P+1)*g + g^2 + (P+1)^2 by ring, Nat.add_sub_cancel]

theorem unit_boundary (P d : ℕ) :
    (P+1)^d = P * (∑ k ∈ range d, (P+1)^k) + 1 := by
  simpa [mul_comm] using (geom_sum_mul_add P d).symm

theorem unit_dvd {P : ℕ} (hp : P.Prime) (d : ℕ) :
    P ∣ (P+1)^d - 1 ∧ ¬ P ∣ (P+1)^d := by
  rw [unit_boundary, Nat.add_sub_cancel]
  exact ⟨dvd_mul_right _ _, fun h => hp.not_dvd_one
    ((Nat.dvd_add_iff_right (dvd_mul_right P _)).mpr h)⟩

theorem signed_gap (P u d : ℕ) :
    ((P * GTail d 1 P u : ℕ) : ℤ) - ((P+u)^d : ℕ) = -(u^d : ℕ) := by
  rw [add_pow_eq_mul_GTail_one_add_gap, Nat.cast_add]
  ring

def count (d X : ℕ) := ((Nat.primesLE X).filter fun p => (p+1)^d ≤ X).card

theorem count_eq {d : ℕ} (hd : d ≠ 0) (X : ℕ) :
    count d X = Nat.primeCounting (Nat.nthRoot d X - 1) := by
  rw [count, ← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  rw [mem_filter, Nat.mem_primesLE, Nat.mem_primesLE, ← Nat.le_nthRoot_iff hd]
  have h := Nat.le_self_pow hd (Nat.nthRoot d X)
  have he := (Nat.le_nthRoot_iff (a := Nat.nthRoot d X) (b := X) hd).mp le_rfl
  by_cases hp : p.Prime
  · have := hp.pos
    simp [hp]; omega
  simp [hp]

theorem count_square {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    count d (n^(2*d)) = Nat.primeCounting (n^2) := by
  rw [count_eq hd, pow_mul, Nat.nthRoot_pow hd, ← Nat.primesLE_card_eq_primeCounting,
    ← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  rw [Nat.mem_primesLE, Nat.mem_primesLE]
  have h : ¬ (n^2).Prime := Nat.Prime.not_prime_pow le_rfl
  by_cases hp : p.Prime
  · have := hp.pos
    have : p ≠ n^2 := by rintro rfl; contradiction
    simp [hp]; omega
  simp [hp]

def shell (n : ℕ) := (Ioc (n^2) (n^2 + 2*n)).filter Nat.Prime

theorem mem_shell {n p : ℕ} : p ∈ shell n ↔ p.Prime ∧ SquareCell n p := by
  rw [shell, mem_filter, mem_Ioc, SquareCell, show (n+1)^2 = n^2+2*n+1 by ring]
  by_cases h : p.Prime <;> simp [h]

theorem count_delta {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    count d ((n+1)^(2*d)) - count d (n^(2*d)) = (shell n).card := by
  rw [count_square hd, count_square hd, ← Nat.primesLE_card_eq_primeCounting,
    ← Nat.primesLE_card_eq_primeCounting, ← card_sdiff_of_subset (by
      intro p hp
      rw [Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.trans (Nat.pow_le_pow_left (Nat.le_succ n) 2), hp.2⟩)]
  congr 1
  ext p
  rw [mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, mem_shell, SquareCell]
  by_cases h : p = (n+1)^2
  · subst p
    simp [Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)]
  by_cases hp : p.Prime <;> simp [hp]; omega

theorem legendre_iff {d : ℕ} (hd : d ≠ 0) :
    LegendreConjecture ↔ ∀ n : ℕ, 0 < n →
      1 ≤ count d ((n+1)^(2*d)) - count d (n^(2*d)) := by
  simp only [LegendreConjecture, count_delta hd, Nat.one_le_iff_ne_zero,
    ← Nat.pos_iff_ne_zero, card_pos, Finset.Nonempty, mem_shell]

open Asymptotics Filter

/-- 実数の根を取ってから床を取る表示。素数が正なので負の引数は 0 に丸めてよい。 -/
theorem count_real {d : ℕ} (hd : d ≠ 0) (X : ℕ) :
    count d X = Nat.primeCounting ⌊(X : ℝ)^((d : ℝ)⁻¹) - 1⌋₊ := by
  have hr : Nat.nthRoot d X = ⌊(X : ℝ)^((d : ℝ)⁻¹)⌋₊ := by
    refine eq_of_forall_le_iff fun m => ?_
    rw [Nat.le_nthRoot_iff hd, Nat.le_floor_iff (by positivity),
      Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
      Real.rpow_natCast]
    norm_cast
  rw [count_eq hd, hr, Nat.floor_sub_one]

/-- 素数計数誤差の仮定を C_d へ移す。比較関数 L は任意で、
対数積分に関する評価そのものは仮定に残る。 -/
theorem count_error {d : ℕ} (hd : d ≠ 0) (L : ℝ → ℝ)
    (h : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - L x)
      =O[atTop] (fun x => Real.sqrt x * Real.log x)) :
    (fun X : ℕ => (count d X : ℝ) - L ((X : ℝ)^((d : ℝ)⁻¹) - 1))
      =O[atTop] (fun X => (X : ℝ)^(1/(2*(d:ℝ)) : ℝ) * Real.log X) := by
  let y := fun X : ℕ => (X : ℝ)^((d : ℝ)⁻¹) - 1
  have hy : Tendsto y atTop atTop := by
    simp only [y, sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _
      ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop)
  simp_rw [count_real hd]
  refine (h.comp_tendsto hy).trans (IsBigO.of_bound' ?_)
  filter_upwards [hy.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with X h1 hx
  have hX : 1 ≤ (X : ℝ) := by exact_mod_cast hx
  have hyX : y X ≤ X := by
    refine (sub_le_self _ zero_le_one).trans ?_
    exact Real.rpow_le_self_of_one_le hX (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd))
  have hs : Real.sqrt (y X) ≤ (X : ℝ)^(1/(2*(d:ℝ)) : ℝ) := by
    rw [show (1/(2*(d:ℝ)) : ℝ) = (d:ℝ)⁻¹ * (1/2) by ring, Real.rpow_mul (by positivity),
      ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (sub_le_self _ zero_le_one)
  change ‖Real.sqrt (y X) * Real.log (y X)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg h1)),
    Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hX))]
  exact mul_le_mul hs (Real.log_le_log (by linarith) hyX) (Real.log_nonneg h1) (by positivity)

/-- 正の単位を取り除いた分だけ、自然数の Body は Big より小さい。 -/
theorem body_lt (P d : ℕ) {u : ℕ} (hu : 0 < u) :
    P * GTail d 1 P u < (P + u) ^ d := by
  rw [add_pow_eq_mul_GTail_one_add_gap]
  exact Nat.lt_add_of_pos_right (pow_pos hu d)

/-- 期待値として使われる式の増大。実際の殻内素数の個数については主張しない。 -/
theorem model_growth :
    Tendsto (fun n : ℕ => 2 * (n : ℝ) / Real.log ((n : ℝ) ^ 2)) atTop atTop := by
  have ht : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hp : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ht, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos (Real.log_pos hx) (by linarith)
  refine (hp.inv_tendsto_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards with n
  simp [Real.log_pow, inv_div, mul_div_mul_left]

end DkMath.NumberTheory.Legendre.PowerCell
