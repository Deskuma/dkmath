/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.EulerGamma.HarmonicTail
import Mathlib.NumberTheory.Harmonic.Int
import Mathlib.NumberTheory.Chebyshev

#print "file: DkMath.EulerGamma.Denominator"

/-! # 対数消去後にも残る 2 進分母

n と n² の組で対数を消せる。既約分母に残る 2 の冪だけで、
整数化後の誤差が少なくとも線形に増大する。
-/
noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology Nat

variable {n : ℕ}

theorem square_valuation (hn : 2 ≤ n) :
    padicValRat 2 (squareApprox n) = -(Nat.log 2 (n ^ 2 - 1) : ℤ) := by
  have hl : n - 1 ≤ n ^ 2 - 1 := Nat.sub_le_sub_right (Nat.le_self_pow (by decide) n) _
  have ha : (2 : ℚ) * harmonic (n - 1) ≠ 0 :=
    mul_ne_zero (by decide) (harmonic_pos (by omega)).ne'
  have hb := (harmonic_pos (n := n ^ 2 - 1) (by omega)).ne'
  have hv : padicValRat 2 (-harmonic (n ^ 2 - 1)) <
      padicValRat 2 (2 * harmonic (n - 1)) := by
    rw [padicValRat.neg, padicValRat_two_harmonic,
      padicValRat.mul (by decide) (harmonic_pos (by omega)).ne', padicValRat_two_harmonic,
      show padicValRat 2 2 = 1 by simpa using padicValRat.self (by decide : 1 < 2)]
    have := Nat.log_mono_right (b := 2) hl
    omega
  have hne : -harmonic (n ^ 2 - 1) + 2 * harmonic (n - 1) ≠ 0 := by
    intro he
    rw [neg_add_eq_zero.mp he, padicValRat.neg] at hv
    exact lt_irrefl _ hv
  rw [squareApprox, sub_eq_neg_add, padicValRat.add_eq_of_lt hne (neg_ne_zero.mpr hb) ha hv,
    padicValRat.neg, padicValRat_two_harmonic]

theorem square_den_two (hn : 2 ≤ n) :
    padicValNat 2 (squareApprox n).den = Nat.log 2 (n ^ 2 - 1) := by
  rw [Nat.padicValNat_def]
  have hv := square_valuation hn
  rw [padicValRat_def] at hv
  rcases Rat.num_or_den_zero_padicVal (squareApprox n) Nat.prime_two with hnum | hden
  · rw [hnum] at hv
    omega
  · have hsq : 4 ≤ n ^ 2 := by nlinarith
    have hn2 : 2 ≤ n ^ 2 - 1 := by omega
    have hlog : 0 < Nat.log 2 (n ^ 2 - 1) := Nat.log_pos (by decide) hn2
    rw [hden] at hv
    omega

theorem square_den_lower (hn : 2 ≤ n) : n ^ 2 ≤ 2 * (squareApprox n).den := by
  have h : 2 ^ Nat.log 2 (n ^ 2 - 1) ∣ (squareApprox n).den := by
    rw [← square_den_two hn]
    simpa only [Nat.padicValNat_def] using
      (pow_multiplicity_dvd 2 (squareApprox n).den)
  have hle := Nat.le_of_dvd (squareApprox n).den_pos h
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n ^ 2 - 1)
  rw [pow_succ 2 (Nat.log 2 (n ^ 2 - 1))] at ht
  omega

/-- 最小の正の整数化倍率を使っても、誤差は n/4 を超える。 -/
theorem square_cleared_lower (hn : 2 ≤ n) :
    (n : ℝ) / 4 < (squareApprox n).den * eulerMascheroniConstant - (squareApprox n).num := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd : (0 : ℝ) < (squareApprox n).den := by exact_mod_cast (squareApprox n).den_pos
  have he : (n : ℝ) ^ 2 ≤ 2 * (squareApprox n).den := by exact_mod_cast square_den_lower hn
  have h := mul_lt_mul_of_pos_left (square_error_lower (n := n) (by omega)) hd
  rw [mul_sub, Rat.cast_def (squareApprox n), mul_div_cancel₀ _ hd.ne'] at h
  apply lt_of_le_of_lt _ h
  field_simp
  linarith

theorem square_cleared_diverges :
    Tendsto (fun n => (squareApprox n).den * eulerMascheroniConstant - (squareApprox n).num)
      atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (square_cleared_lower hn).le


theorem harmonic_den_dvd_lcm (N : ℕ) : (harmonic N).den ∣ lcmUpto N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [harmonic_succ]
    apply (Rat.add_den_dvd_lcm _ _).trans
    apply Nat.lcm_dvd
    · apply ih.trans
      apply Finset.lcm_dvd
      intro k hk
      exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ N)⟩)
    · rw [Rat.inv_natCast_den_of_pos (Nat.succ_pos N)]
      exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨Nat.succ_pos N, le_rfl⟩)

theorem harmonic_cleared (N : ℕ) : ∃ z : ℤ, (lcmUpto N : ℚ) * harmonic N = z := by
  obtain ⟨k, hk⟩ := harmonic_den_dvd_lcm N
  refine ⟨k * (harmonic N).num, ?_⟩
  rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  calc
    _ = ((harmonic N).den : ℚ) * k * ((harmonic N).num / ((harmonic N).den : ℚ)) :=
      congrArg (_ * ·) (Rat.num_div_den (harmonic N)).symm
    _ = _ := by have := (harmonic N).den_pos; field_simp

/-- 素数定理は不要。連続する二整数の積だけで、残余の発散が従う。 -/
theorem lcm_tail_lower (hn : 2 ≤ n) : ((n : ℝ) - 1) / 4 < lcmUpto n * tail n := by
  have ha : n ∣ lcmUpto n := Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hb : n - 1 ∣ lcmUpto n := Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hc : Nat.Coprime n (n - 1) := (Nat.coprime_self_sub_right (by omega)).mpr (by simp)
  have h := Nat.le_of_dvd (lcmUpto_pos n) (hc.mul_dvd_of_dvd_of_dvd ha hb)
  have he : (n : ℝ) * (n - 1) ≤ lcmUpto n := by
    have hh : (n : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ lcmUpto n := by exact_mod_cast h
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hh
  have hp : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < lcmUpto n := by exact_mod_cast lcmUpto_pos n
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left (tail_lower n) hd)
  field_simp
  nlinarith

theorem lcm_tail_diverges : Tendsto (fun n => (lcmUpto n : ℝ) * tail n) atTop atTop := by
  have h := (tendsto_atTop_add_const_right atTop (-1 : ℝ)
    tendsto_natCast_atTop_atTop).atTop_div_const (show (0 : ℝ) < 4 by norm_num)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (lcm_tail_lower hn).le

end DkMath.EulerGamma
