/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.EvaluationDepthFamily
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Field.ZMod

open Polynomial

namespace DkMath.ABC.IntegerPolynomialTransport

/-- Taylor's first-order congruence, including the case h=0. -/
theorem eval_add_sub_linear_dvd_sq (F : ℤ[X]) (n h : ℤ) :
    h ^ 2 ∣ F.eval (n + h) - F.eval n - h * F.derivative.eval n := by
  obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add F n h
  refine ⟨c, ?_⟩
  linear_combination -hc

/-- A step of size t*p^j has the expected linear approximation modulo p^(j+1). -/
theorem eval_add_prime_power_linear (F : ℤ[X]) (n t : ℤ) (p j : ℕ) (hj : 1 ≤ j) :
    (p : ℤ) ^ (j + 1) ∣
      F.eval (n + t * (p : ℤ) ^ j) - F.eval n -
        t * (p : ℤ) ^ j * F.derivative.eval n := by
  have hs := eval_add_sub_linear_dvd_sq F n (t * (p : ℤ) ^ j)
  have hpow : (p : ℤ) ^ (j + 1) ∣ ((p : ℤ) ^ j) ^ 2 := by
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have hsq : (p : ℤ) ^ (j + 1) ∣ (t * (p : ℤ) ^ j) ^ 2 := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_right hpow _
  exact hsq.trans hs

end DkMath.ABC.IntegerPolynomialTransport

namespace DkMath.ABC.IntegerPolynomialTransport

/-- For a nonzero derivative residue there is exactly one next base-p digit. -/
theorem unique_lift_digit_mod {p : ℕ} [Fact p.Prime] (a b : ℤ)
    (hb : ¬ (p : ℤ) ∣ b) :
    ∃! t : ZMod p, (a : ZMod p) + t * (b : ZMod p) = 0 := by
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro hz
    exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).1 hz)
  refine ⟨-(a : ZMod p) / (b : ZMod p), ?_, ?_⟩
  · field_simp; ring
  · intro t ht
    apply (eq_div_iff hb0).2
    linear_combination ht

/-- The one-digit residue equation is equivalent to the actual next divisibility. -/
theorem lift_digit_iff {p j : ℕ} [Fact p.Prime] (hj : 1 ≤ j)
    (F : ℤ[X]) (n t q : ℤ) (hq : F.eval n = (p : ℤ) ^ j * q) :
    (p : ℤ) ^ (j + 1) ∣ F.eval (n + t * (p : ℤ) ^ j) ↔
      (q : ZMod p) + (t : ZMod p) * ((F.derivative.eval n : ℤ) : ZMod p) = 0 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hbase : (p : ℤ) ^ j ≠ 0 := pow_ne_zero _ hp
  have hs := eval_add_prime_power_linear F n t p j hj
  have hfac : F.eval n + t * (p : ℤ) ^ j * F.derivative.eval n =
      (p : ℤ) ^ j * (q + t * F.derivative.eval n) := by rw [hq]; ring
  have hdiff : (p : ℤ) ^ (j + 1) ∣
      F.eval (n + t * (p : ℤ) ^ j) -
        (F.eval n + t * (p : ℤ) ^ j * F.derivative.eval n) := by
    convert hs using 1; ring
  have hiff : (p : ℤ) ^ (j + 1) ∣ F.eval (n + t * (p : ℤ) ^ j) ↔
      (p : ℤ) ^ (j + 1) ∣ F.eval n + t * (p : ℤ) ^ j * F.derivative.eval n := by
    constructor
    · intro h
      have hh := dvd_sub h hdiff
      convert hh using 1; ring
    · intro h
      have hh := dvd_add hdiff h
      convert hh using 1; ring
  rw [hiff, hfac, pow_succ, mul_dvd_mul_iff_left hbase,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

/-- A simple root has a unique digit 0 ≤ t < p that lifts divisibility by one power. -/
theorem existsUnique_lift_digit {p j : ℕ} [hp : Fact p.Prime] (hj : 1 ≤ j)
    (F : ℤ[X]) (n : ℤ) (hdiv : (p : ℤ) ^ j ∣ F.eval n)
    (hderiv : ¬ (p : ℤ) ∣ F.derivative.eval n) :
    ∃! t : ℕ, t < p ∧ (p : ℤ) ^ (j + 1) ∣ F.eval (n + (t : ℤ) * (p : ℤ) ^ j) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  let q : ℤ := F.eval n / (p : ℤ) ^ j
  have hq : F.eval n = (p : ℤ) ^ j * q := by
    dsimp [q]
    simpa [mul_comm] using (Int.ediv_mul_cancel hdiv).symm
  obtain ⟨z, hz, hunique⟩ := unique_lift_digit_mod (p := p) q (F.derivative.eval n) hderiv
  refine ⟨z.val, ⟨ZMod.val_lt z, ?_⟩, ?_⟩
  · apply (lift_digit_iff hj F n (z.val : ℤ) q hq).2
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hz
  · intro t ht
    have htres := (lift_digit_iff hj F n (t : ℤ) q hq).1 ht.2
    have heq : (t : ZMod p) = z := hunique (t : ZMod p) (by simpa only [Int.cast_natCast] using htres)
    have hv := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast_of_lt ht.1] using hv

end DkMath.ABC.IntegerPolynomialTransport
