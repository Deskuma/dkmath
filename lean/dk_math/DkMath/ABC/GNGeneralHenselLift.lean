/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.GNKummerChannels
import DkMath.ABC.IntegerPolynomialTaylor

open Polynomial DkMath.CosmicFormula

namespace DkMath.ABC

/-- Polynomial GN with fixed base b, using the existing GTail kernel. -/
noncomputable def gnPolynomial (d b : ℕ) : ℤ[X] := GTail d 1 X (Polynomial.C (b : ℤ))

/-- Evaluation at a natural boundary returns the natural GN, with no truncation. -/
theorem gnPolynomial_eval (d b a : ℕ) :
    (gnPolynomial d b).eval (a : ℤ) = ((DkMath.CosmicFormulaBinom.GN d a b : ℕ) : ℤ) := by
  unfold gnPolynomial DkMath.CosmicFormulaBinom.GN DkMath.CosmicFormula.GN
  rw [IntegerPolynomialTransport.eval_GTail]
  simp

/-- Differentiated GN identity over the integers; no nonzero input is assumed. -/
theorem gnPolynomial_derivative_identity (d b : ℕ) :
    gnPolynomial d b + X * (gnPolynomial d b).derivative =
      (d : ℤ[X]) * (X + Polynomial.C (b : ℤ)) ^ (d - 1) := by
  have h := add_pow_eq_mul_GTail_one_add_gap d (X : ℤ[X]) (Polynomial.C (b : ℤ))
  change (X + Polynomial.C (b : ℤ)) ^ d = X * gnPolynomial d b + Polynomial.C (b : ℤ) ^ d at h
  have hh := congrArg Polynomial.derivative h
  simp only [derivative_add, derivative_mul, derivative_X, derivative_C, mul_one,
    add_zero, derivative_pow] at hh
  have hc : Polynomial.C (d : ℤ) = (d : ℤ[X]) := by simp
  rw [hc] at hh
  simpa [mul_comm, add_comm] using hh.symm

/-- A non-exceptional GN root has nonzero derivative modulo the observing prime. -/
theorem Triple.gnPolynomial_derivative_not_dvd (T : Triple) {d q : ℕ}
    (hd : 2 ≤ d) (ha : 0 < T.a) (hb : 0 < T.b) (hq : q.Prime)
    (hqexp : ¬ q ∣ d) (hqGN : q ∣ DkMath.CosmicFormulaBinom.GN d T.a T.b) :
    ¬ (q : ℤ) ∣ (gnPolynomial d T.b).derivative.eval (T.a : ℤ) := by
  let : Fact q.Prime := ⟨hq⟩
  have hfresh := T.prime_fresh_of_dvd_GN hd ha hb hq hqexp hqGN
  have hqc : ¬ q ∣ T.c := fun h => hfresh (dvd_mul_of_dvd_right h _)
  have hc : (T.c : ZMod q) ≠ 0 := fun h => hqc ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have he : (d : ZMod q) ≠ 0 := fun h => hqexp ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hg : ((DkMath.CosmicFormulaBinom.GN d T.a T.b : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hqGN
  intro hder
  have hz : (((gnPolynomial d T.b).derivative.eval (T.a : ℤ) : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hder
  have hi := congrArg (fun f : ℤ[X] => f.eval (T.a : ℤ))
    (gnPolynomial_derivative_identity d T.b)
  simp only [eval_add, eval_mul, eval_X, eval_natCast, eval_pow, eval_C,
    gnPolynomial_eval] at hi
  have hi' := congrArg (fun x : ℤ => (x : ZMod q)) hi
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hg, hz,
    mul_zero, add_zero] at hi'
  have hsum : (T.a : ZMod q) + (T.b : ZMod q) = (T.c : ZMod q) := by
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod q)) T.hsum
  rw [hsum] at hi'
  exact (mul_ne_zero he (pow_ne_zero _ hc)) hi'.symm

/-- Every non-exceptional GN root has a unique next base-q lifting digit. -/
theorem Triple.existsUnique_GN_lift_digit (T : Triple) {d q j : ℕ}
    (hd : 2 ≤ d) (ha : 0 < T.a) (hb : 0 < T.b) (hq : q.Prime)
    (hqexp : ¬ q ∣ d) (hj : 1 ≤ j)
    (hdiv : q ^ j ∣ DkMath.CosmicFormulaBinom.GN d T.a T.b) :
    ∃! t : ℕ, t < q ∧ q ^ (j + 1) ∣
      DkMath.CosmicFormulaBinom.GN d (T.a + t * q ^ j) T.b := by
  let : Fact q.Prime := ⟨hq⟩
  have hqGN : q ∣ DkMath.CosmicFormulaBinom.GN d T.a T.b :=
    dvd_trans (dvd_pow_self q (by omega : j ≠ 0)) hdiv
  have hdiv' : (q : ℤ) ^ j ∣ (gnPolynomial d T.b).eval (T.a : ℤ) := by
    rw [gnPolynomial_eval]
    exact_mod_cast hdiv
  have h := IntegerPolynomialTransport.existsUnique_lift_digit hj
    (gnPolynomial d T.b) (T.a : ℤ) hdiv'
    (T.gnPolynomial_derivative_not_dvd hd ha hb hq hqexp hqGN)
  simpa only [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add,
    gnPolynomial_eval, Int.natCast_dvd_natCast] using h

end DkMath.ABC
