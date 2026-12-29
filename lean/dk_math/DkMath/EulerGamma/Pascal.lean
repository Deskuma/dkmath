/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.Gap.CarryOrder
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds

#print "file: DkMath.EulerGamma.Pascal"

/-! # Pascal 行の一係数で最小公倍数を約分する

各素数冪の境界を越える桁上がりを使って、残る分母とその大きさを求める。
-/
namespace DkMath.EulerGamma
open Nat Chebyshev Lib.Cosmic.Gap CosmicFormula Polynomial

variable {d k p : ℕ}

def effective (d k : ℕ) := lcmUpto d / d.choose k

theorem effective_spec (hk : k ≤ d) : effective d k * d.choose k = lcmUpto d :=
  Nat.div_mul_cancel (choose_dvd_lcmUpto hk)

/-- GTail の第 k 項を D_d で割ったときの最小の整数化倍率。 -/
theorem effective_clears_iff {r Q : ℕ} (hk : r + k ≤ d) :
    (lcmUpto d : ℤ) ∣ (Q : ℤ) * (GTail d r X (C 1) : ℤ[X]).coeff k ↔
      effective d (r + k) ∣ Q := by
  rw [tail_coeff _ _ _ _ hk, hasse_gap, eval_mul, eval_C, eval_gap, one_pow, mul_one,
    ← Int.natCast_mul, Int.natCast_dvd_natCast, ← effective_spec hk]
  exact Nat.mul_dvd_mul_iff_right (Nat.choose_pos hk)

theorem effective_valuation (hp : p.Prime) (hk : k ≤ d) :
    padicValNat p (effective d k) = Nat.log p d - pascalCarries p d k := by
  rw [Nat.padicValNat_def]
  rw [← factorization_def _ hp, effective, factorization_div (choose_dvd_lcmUpto hk),
    Finsupp.tsub_apply, factorization_lcmUpto _ hp, factorization_def _ hp]
  have hcarry : pascalCarries p d k = multiplicity p (d.choose k) := by
    simpa [Nat.padicValNat_def] using pascalCarries_eq hp hk
  rw [hcarry]

/-- Sondow 型の整数係数では D と中央二項係数を掛ける。 -/
theorem central_multiplier_valuation (hp : p.Prime) (n : ℕ) :
    padicValNat p (lcmUpto (2 * n) * n.centralBinom) =
      Nat.log p (2 * n) + pascalCarries p (2 * n) n := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, Nat.multiplicity_mul (lcmUpto_ne_zero _) (centralBinom_pos n).ne',
    ← factorization_def (lcmUpto _) hp, factorization_lcmUpto _ hp]
  have hcarry : pascalCarries p (2 * n) n = multiplicity p (Nat.choose (2 * n) n) := by
    simpa [Nat.padicValNat_def] using pascalCarries_eq hp (by omega)
  rw [hcarry]
  rfl

/-- k と d-k の両方が p^j より小さく、その和が p^j に達すれば必ず一回繰り上がる。 -/
theorem carry_at_top (hp : p.Prime) (hk : k ≤ d)
    {j : ℕ} (hj : 0 < j) (hl : k < p ^ j) (hr : d - k < p ^ j) (hd : p ^ j ≤ d) :
    0 < pascalCarries p d k := by
  apply Finset.card_pos.mpr
  refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
    ⟨hj, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hd)⟩, ?_⟩⟩
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr, Nat.add_sub_of_le hk]
  exact hd

/-- Pascal 行を二分すると、中央係数が D の増分を全て含む。 -/
theorem lcm_split (hk : k ≤ d - k) (hk' : k ≤ d) :
    lcmUpto d ∣ lcmUpto (d - k) * d.choose k := by
  have ha := lcmUpto_ne_zero (d - k)
  have hb := Nat.choose_ne_zero hk'
  rw [← factorization_prime_le_iff_dvd (lcmUpto_ne_zero _) (mul_ne_zero ha hb)]
  intro p hp
  rw [factorization_mul ha hb, Finsupp.add_apply, factorization_lcmUpto _ hp,
    factorization_lcmUpto _ hp, factorization_def _ hp, ← Nat.padicValNat_def,
    ← pascalCarries_eq hp hk']
  by_cases he : Nat.log p d ≤ Nat.log p (d - k)
  · omega
  have hj : 0 < Nat.log p d := by omega
  have hd := Nat.pow_log_le_self p (show d ≠ 0 by rintro rfl; simp at hj)
  have hr : d - k < p ^ Nat.log p d := by
    by_contra! h
    exact he (Nat.le_log_of_pow_le hp.one_lt h)
  have hc := carry_at_top hp hk' hj (hk.trans_lt hr) hr hd
  have hu := Nat.lt_pow_succ_log_self hp.one_lt (d - k)
  rw [Nat.succ_eq_add_one] at hu
  have hle : Nat.log p d < (Nat.log p (d - k) + 1) + 1 := by
    apply (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr
    rw [pow_succ]
    have hh := Nat.mul_le_mul_left (p ^ (Nat.log p (d - k) + 1)) hp.two_le
    omega
  omega

theorem lcm_le_four_pow (d : ℕ) : lcmUpto d ≤ 4 ^ d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd : d ≤ 1
    · interval_cases d <;> norm_num [lcmUpto]
    let k := d / 2
    have hk : k ≤ d - k := by unfold k; omega
    have he : k ≤ d := by omega
    have hl := le_of_dvd (Nat.mul_pos (lcmUpto_pos _) (Nat.choose_pos he)) (lcm_split hk he)
    have hc : d.choose k ≤ 2 ^ (2 * k) := by
      have h := Nat.choose_succ_le_two_pow (d - 1) k
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h
      exact h.trans (Nat.pow_le_pow_right (by decide) (by unfold k; omega))
    apply hl.trans
    rw [pow_mul] at hc
    have h := Nat.mul_le_mul (ih (d - k) (by unfold k; omega)) hc
    change _ ≤ 4 ^ (d - k) * 4 ^ k at h
    rwa [← pow_add, Nat.sub_add_cancel he] at h


/-- 漸化式だけで中央係数の平方に 1/(n+1) の改善を得る。 -/
theorem central_sq_bound (n : ℕ) : (n + 1) * n.centralBinom ^ 2 ≤ (4 ^ n) ^ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (n + 1) ^ 2 by positivity)
    have h : (n + 1 + 1) * (2 * (2 * n + 1)) ^ 2 ≤ (n + 1) ^ 2 * 16 * (n + 1) := by
      nlinarith
    calc
      _ = (n + 1 + 1) * ((n + 1) * (n + 1).centralBinom) ^ 2 := by ring
      _ = (n + 1 + 1) * (2 * (2 * n + 1)) ^ 2 * n.centralBinom ^ 2 := by
        rw [succ_mul_centralBinom_succ, mul_pow, mul_assoc]
      _ ≤ (n + 1) ^ 2 * 16 * (n + 1) * n.centralBinom ^ 2 := Nat.mul_le_mul_right _ h
      _ ≤ (n + 1) ^ 2 * 16 * (4 ^ n) ^ 2 := by rw [mul_assoc]; gcongr
      _ = _ := by rw [pow_succ 4]; ring

theorem lcm_even_sq_bound (n : ℕ) :
    (n + 1) * lcmUpto (2 * n) ^ 2 ≤ (16 ^ n) ^ 2 := by
  have hd := lcm_split (d := 2 * n) (k := n) (by omega) (by omega)
  rw [show 2 * n - n = n by omega, ← centralBinom_eq_two_mul_choose] at hd
  have hl := le_of_dvd (Nat.mul_pos (lcmUpto_pos n) (centralBinom_pos n)) hd
  calc
    _ ≤ (n + 1) * (4 ^ n * n.centralBinom) ^ 2 := by
      gcongr
      exact hl.trans (Nat.mul_le_mul_right _ (lcm_le_four_pow n))
    _ = (4 ^ n) ^ 2 * ((n + 1) * n.centralBinom ^ 2) := by ring
    _ ≤ (4 ^ n) ^ 2 * (4 ^ n) ^ 2 := Nat.mul_le_mul_left _ (central_sq_bound n)
    _ = _ := by rw [← mul_pow, ← mul_pow]; rfl

end DkMath.EulerGamma
