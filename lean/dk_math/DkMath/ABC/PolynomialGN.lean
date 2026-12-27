/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.MasonStothersBridge
import DkMath.Lib.Cosmic.GNProductDegree
import DkMath.Lib.Cosmic.GNSuccessor
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Separable

/-! Polynomial observations of the existing GTail kernel.  The boundary P=0
and positive characteristic are retained; no integer ABC statement is assumed. -/

open Polynomial DkMath.CosmicFormula UniqueFactorizationMonoid
open DkMath.ABC.PolynomialBridge

namespace DkMath.ABC.PolynomialGN

variable {k : Type*} [Field k]

/-- The additive cosmic identity, valid including degree zero and zero gap. -/
theorem pow_add_GTail (d : ℕ) (P U : k[X]) :
    (P + U) ^ d = U ^ d + P * GTail d 1 P U := by
  simpa [add_comm] using add_pow_eq_mul_GTail_one_add_gap d P U

/-- The gap times the existing normalized kernel is the difference of powers. -/
theorem mul_GTail_eq_pow_sub (d : ℕ) (P U : k[X]) :
    P * GTail d 1 P U = (P + U) ^ d - U ^ d := by
  have h := pow_add_GTail d P U
  linear_combination -h

/-- Evaluation commutes with the normalized tail, including P=0. -/
theorem eval_GTail (d : ℕ) (P U : k[X]) (x : k) :
    (GTail d 1 P U).eval x = GTail d 1 (P.eval x) (U.eval x) := by
  exact map_GN (Polynomial.evalRingHom x) d P U

/-- The product-degree law remains valid for polynomial inputs. -/
theorem GTail_mul_degree (a b : ℕ) (P U : k[X]) :
    GTail (a * b) 1 P U = GTail a 1 P U * GTail b 1 (P * GTail a 1 P U) (U ^ a) :=
  GN_mul_degree a b P U

/-- Degree zero gives the zero tail. -/
theorem GTail_zero (P U : k[X]) : GTail 0 1 P U = 0 := by simp [GTail]

/-- Degree one gives the unit tail. -/
theorem GTail_one (P U : k[X]) : GTail 1 1 P U = 1 := GTail_self_eq_one 1 P U

/-- At zero gap the normalized tail is still defined. -/
theorem GTail_gap_zero (d : ℕ) (U : k[X]) :
    GTail d 1 0 U = (d : k[X]) * U ^ (d - 1) := by
  simpa using GN_zero_eval d U

/-- Zero base leaves the top binomial term. -/
theorem GTail_base_zero (d : ℕ) (P : k[X]) (hd : 1 ≤ d) :
    GTail d 1 P 0 = P ^ (d - 1) := by
  by_cases hp : P = 0
  · subst P
    by_cases hd1 : d = 1
    · subst d
      simp [GTail]
    · have hn : d - 1 ≠ 0 := by omega
      simpa only [zero_pow hn, mul_zero] using (GTail_gap_zero d (0 : k[X]))
  · have h := mul_GTail_eq_pow_sub d P 0
    have hd0 : d ≠ 0 := by omega
    simp only [add_zero, zero_pow hd0, sub_zero] at h
    apply mul_left_cancel₀ hp
    calc
      P * GTail d 1 P 0 = P ^ d := h
      _ = P * P ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
        ring

/-- Coprime inputs remain coprime after taking their sum and equal powers. -/
theorem coprime_power_sum (d : ℕ) {P U : k[X]} (h : IsCoprime P U) :
    IsCoprime (U ^ d) ((P + U) ^ d) :=
  (coprime_sum_right h rfl).pow

/-- The gap boundary U^d is coprime to H=P*G. -/
theorem coprime_gap_body (d : ℕ) {P U : k[X]} (h : IsCoprime P U) :
    IsCoprime (U ^ d) (P * GTail d 1 P U) := by
  have hp := coprime_power_sum d h
  have hi := pow_add_GTail d P U
  rw [hi] at hp
  simpa using (IsCoprime.of_add_mul_left_right (x := U ^ d) (y := P * GTail d 1 P U)
    (z := 1) (by simpa only [mul_one, add_comm] using hp))

/-- U is coprime to the normalized kernel. -/
theorem coprime_base_GTail (d : ℕ) (hd : 1 ≤ d) {P U : k[X]} (h : IsCoprime P U) :
    IsCoprime U (GTail d 1 P U) := by
  have hpow := (coprime_gap_body d h).of_mul_right_right
  exact hpow.of_isCoprime_of_dvd_left (dvd_pow_self U (by omega))

/-- The other completed power is coprime to the gap body. -/
theorem coprime_sum_body (d : ℕ) {P U : k[X]} (h : IsCoprime P U) :
    IsCoprime ((P + U) ^ d) (P * GTail d 1 P U) := by
  have hp := (coprime_power_sum d h).symm
  have hi := pow_add_GTail d P U
  have hh : IsCoprime ((P + U) ^ d) (-(U ^ d)) := hp.neg_right
  have ht := hh.add_mul_left_right 1
  have he : -(U ^ d) + (P + U) ^ d = P * GTail d 1 P U := by linear_combination hi
  simpa only [mul_one, he] using ht

/-- The sum boundary and GN are coprime when the exponent is positive. -/
theorem coprime_sum_GTail (d : ℕ) (hd : 1 ≤ d) {P U : k[X]} (h : IsCoprime P U) :
    IsCoprime (P + U) (GTail d 1 P U) := by
  have hpow := (coprime_sum_body d h).of_mul_right_right
  exact hpow.of_isCoprime_of_dvd_left (dvd_pow_self (P + U) (by omega))

/-- The constant term in the gap coordinate gives the exact boundary congruence. -/
theorem GTail_sub_head_dvd (d : ℕ) (P U : k[X]) (hd : 1 ≤ d) :
    P ∣ GTail d 1 P U - (d : k[X]) * U ^ (d - 1) := by
  by_cases hd1 : d = 1
  · subst d
    simp
  · have hn : 1 < d := by omega
    rw [GN_tail_rec d P U hn]
    simp only [Nat.choose_one_right]
    exact ⟨GTail d 2 P U, by ring⟩

/-- Vanishing of the exponent in the field forces P to divide the GN kernel. -/
theorem dvd_GTail_of_cast_eq_zero (d : ℕ) (P U : k[X]) (hd : 1 ≤ d)
    (hchar : (d : k) = 0) : P ∣ GTail d 1 P U := by
  have h := GTail_sub_head_dvd d P U hd
  have hd0 : (d : k[X]) = 0 := by
    change Polynomial.C (d : k) = 0
    rw [hchar, map_zero]
  simpa only [hd0, zero_mul, sub_zero] using h

/-- The constant coefficient of the unit-base GN is the exponent in k. -/
theorem GTail_X_one_coeff_zero (d : ℕ) :
    (GTail d 1 (X : k[X]) 1).coeff 0 = (d : k) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_GTail]
  simpa using (GN_zero_eval d (1 : k))

/-- Unit-base GN is monic in every characteristic for positive d. -/
theorem GTail_X_one_monic (d : ℕ) (hd : 1 ≤ d) :
    (GTail d 1 (X : k[X]) 1).Monic := by
  have hbase : (X + 1 : k[X]).Monic := by simpa using (monic_X_add_C (1 : k))
  have hp := hbase.pow d
  have hdeg : ((1 : k[X]).degree) < ((X + 1 : k[X]) ^ d).degree := by
    rw [Polynomial.degree_eq_natDegree (hp.ne_zero), natDegree_pow,
      show (X + 1 : k[X]).natDegree = 1 by simp]
    simp only [mul_one, Polynomial.degree_one]
    exact_mod_cast hd
  have hm := hp.sub_of_left hdeg
  have hid := mul_GTail_eq_pow_sub d (X : k[X]) 1
  simp only [one_pow] at hid
  rw [← hid] at hm
  exact monic_X.of_mul_monic_left hm

/-- Unit-base GN has degree exactly d−1, including d=1. -/
theorem GTail_X_one_natDegree (d : ℕ) (hd : 1 ≤ d) :
    (GTail d 1 (X : k[X]) 1).natDegree = d - 1 := by
  have hG := GTail_X_one_monic (k := k) d hd
  have hdeg := natDegree_mul monic_X.ne_zero hG.ne_zero
  rw [mul_GTail_eq_pow_sub] at hdeg
  simp only [one_pow] at hdeg
  have hpow : ((X + 1 : k[X]) ^ d).natDegree = d := by
    rw [natDegree_pow]
    simp
  have hh : ((X + 1 : k[X]) ^ d - 1).natDegree = d := by
    change ((X + 1 : k[X]) ^ d - Polynomial.C (1 : k)).natDegree = d
    rw [natDegree_sub_C, hpow]
  rw [hh, natDegree_X] at hdeg
  omega

/-- The gap and normalized kernel are coprime when d is nonzero in the field. -/
theorem coprime_gap_GTail (d : ℕ) (hd : 1 ≤ d) {P U : k[X]}
    (h : IsCoprime P U) (hcast : (d : k) ≠ 0) :
    IsCoprime P (GTail d 1 P U) := by
  have hu : IsUnit (d : k[X]) := by
    change IsUnit (Polynomial.C (d : k))
    exact (isUnit_iff_ne_zero.mpr hcast).map Polynomial.C
  have hunit : IsCoprime P (d : k[X]) := by
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.1 hu
    exact ⟨0, v, by simpa [mul_comm] using hv⟩
  have hhead := hunit.mul_right (h.pow_right (n := d - 1))
  obtain ⟨T, hT⟩ := GTail_sub_head_dvd d P U hd
  have hEq : GTail d 1 P U = (d : k[X]) * U ^ (d - 1) + P * T := by
    linear_combination hT
  rw [hEq]
  exact hhead.add_mul_left_right T

/-- The unit-base gap body is coprime to its successor base. -/
theorem unit_body_coprime_succ (d : ℕ) (hd : 1 ≤ d) :
    IsCoprime ((X + 1 : k[X]) ^ d - 1) (X + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  refine ⟨-1, (X + 1 : k[X]) ^ n, ?_⟩
  rw [pow_succ]
  ring

/-- The unit-base body is separable when the exponent is nonzero in k. -/
theorem unit_body_separable (d : ℕ) (hd : 1 ≤ d) (hcast : (d : k) ≠ 0) :
    ((X + 1 : k[X]) ^ d - 1).Separable := by
  rw [Polynomial.separable_def]
  have hc := unit_body_coprime_succ (k := k) d hd
  have hu : IsUnit (Polynomial.C (d : k)) := (isUnit_iff_ne_zero.mpr hcast).map Polynomial.C
  have hunit : IsCoprime ((X + 1 : k[X]) ^ d - 1) (Polynomial.C (d : k)) := by
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.1 hu
    exact ⟨0, v, by simpa [mul_comm] using hv⟩
  have h := hunit.mul_right (hc.pow_right (n := d - 1))
  simpa [Polynomial.derivative_pow] using h

/-- The unit-base body is squarefree under the same nonvanishing condition. -/
theorem unit_body_squarefree (d : ℕ) (hd : 1 ≤ d) (hcast : (d : k) ≠ 0) :
    Squarefree ((X + 1 : k[X]) ^ d - 1) :=
  (unit_body_separable d hd hcast).squarefree

/-- Every unit-base GN factor is separable when d is nonzero in k. -/
theorem unit_GTail_separable (d : ℕ) (hd : 1 ≤ d) (hcast : (d : k) ≠ 0) :
    (GTail d 1 (X : k[X]) 1).Separable := by
  apply (unit_body_separable d hd hcast).of_dvd
  refine ⟨X, ?_⟩
  simpa [mul_comm] using (mul_GTail_eq_pow_sub d (X : k[X]) 1).symm

/-- In particular the unit-base GN has no repeated irreducible factor. -/
theorem unit_GTail_squarefree (d : ℕ) (hd : 1 ≤ d) (hcast : (d : k) ≠ 0) :
    Squarefree (GTail d 1 (X : k[X]) 1) :=
  (unit_GTail_separable d hd hcast).squarefree

section Support
variable [DecidableEq k]

/-- Nonzero squarefree polynomials have full support degree and zero depth. -/
theorem squarefree_support_depth {P : k[X]} (hp : P ≠ 0) (hs : Squarefree P) :
    supportDegree P = P.natDegree ∧ depthDegree P = 0 := by
  have hd : P ∣ radical P := ((isRadical_iff_squarefree_of_ne_zero hp).2 hs).dvd_radical hp
  have hle : P.natDegree ≤ (radical P).natDegree := natDegree_le_of_dvd hd radical_ne_zero
  have hge : (radical P).natDegree ≤ P.natDegree := natDegree_radical_le
  have heq : supportDegree P = P.natDegree := le_antisymm hge hle
  have hsplit := natDegree_eq_support_add_depth hp
  constructor
  · exact heq
  · omega

/-- For nonvanishing exponent, unit GN has exact full support and zero depth. -/
theorem unit_GTail_support_depth (d : ℕ) (hd : 1 ≤ d) (hcast : (d : k) ≠ 0) :
    supportDegree (GTail d 1 (X : k[X]) 1) = d - 1 ∧
    depthDegree (GTail d 1 (X : k[X]) 1) = 0 := by
  have h := squarefree_support_depth (GTail_X_one_monic d hd).ne_zero
    (unit_GTail_squarefree d hd hcast)
  rw [GTail_X_one_natDegree d hd] at h
  exact h

end Support
/-- A strict degree gap prevents leading-term cancellation after substitution. -/
theorem GTail_natDegree_of_lt (d : ℕ) (hd : 1 ≤ d) {P U : k[X]}
    (hPU : U.natDegree < P.natDegree) :
    (GTail d 1 P U).natDegree = (d - 1) * P.natDegree := by
  have hP : P ≠ 0 := by
    intro h
    rw [h] at hPU
    simp at hPU
  have hlt : (U ^ d).natDegree < ((P + U) ^ d).natDegree := by
    rw [natDegree_pow, natDegree_pow, natDegree_add_eq_left_of_natDegree_lt hPU]
    exact Nat.mul_lt_mul_of_pos_left hPU (by omega)
  have hdeg : ((P + U) ^ d - U ^ d).natDegree = d * P.natDegree := by
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_pow,
      natDegree_add_eq_left_of_natDegree_lt hPU]
  have hG : GTail d 1 P U ≠ 0 := by
    intro hzero
    have hzero' := mul_GTail_eq_pow_sub d P U
    rw [hzero, mul_zero] at hzero'
    rw [← hzero'] at hdeg
    simp only [natDegree_zero] at hdeg
    have : 0 < d * P.natDegree := Nat.mul_pos (by omega) (by omega)
    omega
  have hmul := natDegree_mul hP hG
  rw [mul_GTail_eq_pow_sub, hdeg] at hmul
  have hdecomp : d = (d - 1) + 1 := by omega
  have harith : d * P.natDegree = (d - 1) * P.natDegree + P.natDegree := by
    nth_rw 1 [hdecomp]
    simp [Nat.add_mul]
  omega

section Frobenius
variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- Frobenius separates the characteristic part of the exponent in the body. -/
theorem body_frobenius (r m : ℕ) (P U : k[X]) :
    P * GTail (p ^ r * m) 1 P U = (P * GTail m 1 P U) ^ (p ^ r) := by
  rw [mul_GTail_eq_pow_sub, mul_GTail_eq_pow_sub, sub_pow_char_pow]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm (p ^ r) m]

/-- Cancel only a nonzero P to obtain the Frobenius factorization of GN. -/
theorem GTail_frobenius (r m : ℕ) {P U : k[X]} (hP : P ≠ 0) :
    GTail (p ^ r * m) 1 P U = P ^ (p ^ r - 1) * (GTail m 1 P U) ^ (p ^ r) := by
  have hq : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos _
  apply mul_left_cancel₀ hP
  rw [body_frobenius, mul_pow, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel (show 1 ≤ p ^ r by omega)]

section Degrees
variable [DecidableEq k]

/-- A positive power has the same radical support degree. -/
theorem supportDegree_pow (P : k[X]) {q : ℕ} (hq : q ≠ 0) :
    supportDegree (P ^ q) = supportDegree P := by
  simp only [supportDegree, radical_pow P hq]

/-- Positive Frobenius depth adds the gap factor X to the unit GN support. -/
theorem unit_GTail_frobenius_support_depth (r m : ℕ) (hr : r ≠ 0)
    (hm : 1 ≤ m) (hpm : ¬ p ∣ m) :
    supportDegree (GTail (p ^ r * m) 1 (X : k[X]) 1) = m ∧
    depthDegree (GTail (p ^ r * m) 1 (X : k[X]) 1) + m + 1 = p ^ r * m := by
  have hq : 1 < p ^ r := Nat.one_lt_pow hr (Fact.out : p.Prime).one_lt
  have hq0 : p ^ r ≠ 0 := by omega
  have hq1 : p ^ r - 1 ≠ 0 := by omega
  have hcast : (m : k) ≠ 0 := by
    intro hzero
    exact hpm ((CharP.cast_eq_zero_iff k p m).mp hzero)
  have hXg : IsCoprime (X : k[X]) (GTail m 1 X 1) :=
    coprime_gap_GTail m hm isCoprime_one_right hcast
  have hsupport := unit_GTail_support_depth m hm hcast
  have hsX : supportDegree (X : k[X]) = 1 := by
    unfold supportDegree
    rw [radical_of_prime (Polynomial.prime_X : Prime (X : k[X])), natDegree_normalize, natDegree_X]
  have hs : supportDegree (GTail (p ^ r * m) 1 (X : k[X]) 1) = m := by
    rw [GTail_frobenius r m (Polynomial.X_ne_zero (R := k)),
      supportDegree_mul (hXg.pow), supportDegree_pow _ hq1,
      supportDegree_pow _ hq0, hsX, hsupport.1]
    omega
  have hd : 1 ≤ p ^ r * m := by nlinarith
  have hdeg := GTail_X_one_natDegree (k := k) (p ^ r * m) hd
  have hnz := (GTail_X_one_monic (k := k) (p ^ r * m) hd).ne_zero
  have hsplit := natDegree_eq_support_add_depth hnz
  constructor
  · exact hs
  · omega

omit [Fact p.Prime] in
/-- When r=0 the nonvanishing exponent case has no excess depth. -/
theorem unit_GTail_frobenius_zero_support_depth (m : ℕ) (hm : 1 ≤ m) (hpm : ¬ p ∣ m) :
    supportDegree (GTail (p ^ 0 * m) 1 (X : k[X]) 1) = m - 1 ∧
    depthDegree (GTail (p ^ 0 * m) 1 (X : k[X]) 1) = 0 := by
  have hcast : (m : k) ≠ 0 := by
    intro hzero
    exact hpm ((CharP.cast_eq_zero_iff k p m).mp hzero)
  simpa using unit_GTail_support_depth (k := k) m hm hcast

end Degrees
end Frobenius
/-- Wronskians of positive powers factor into the characteristic coefficient,
known power factors, and the Wronskian of the original coordinates. -/
theorem wronskian_pow (d : ℕ) (hd : 1 ≤ d) (U V : k[X]) :
    wronskian (U ^ d) (V ^ d) = (d : k[X]) * (U * V) ^ (d - 1) * wronskian U V := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [wronskian, derivative_pow, derivative_pow]
  simp only [Nat.succ_sub_one, pow_succ, mul_pow, Nat.cast_succ, map_add, map_one, map_natCast, wronskian]
  ring

/-- The sum coordinate preserves the orientation W(U,P+U)=W(U,P). -/
theorem wronskian_pow_sum (d : ℕ) (hd : 1 ≤ d) (U P : k[X]) :
    wronskian (U ^ d) ((P + U) ^ d) =
      (d : k[X]) * (U * (P + U)) ^ (d - 1) * wronskian U P := by
  rw [wronskian_pow d hd, wronskian_add_right, wronskian_self_eq_zero, add_zero]

/-- A nonvanishing coefficient and bases preserve Wronskian nonvanishing. -/
theorem wronskian_pow_ne_zero_iff (d : ℕ) (hd : 1 ≤ d) {U V : k[X]}
    (hU : U ≠ 0) (hV : V ≠ 0) (hdcast : (d : k) ≠ 0) :
    wronskian (U ^ d) (V ^ d) ≠ 0 ↔ wronskian U V ≠ 0 := by
  rw [wronskian_pow d hd]
  have hc : (d : k[X]) ≠ 0 := by
    change Polynomial.C (d : k) ≠ 0
    exact Polynomial.C_ne_zero.mpr hdcast
  have hp : (U * V) ^ (d - 1) ≠ 0 := pow_ne_zero _ (mul_ne_zero hU hV)
  simp [hc, hp]

/-- A vanishing characteristic coefficient annihilates the power Wronskian. -/
theorem wronskian_pow_eq_zero_of_cast_eq_zero (d : ℕ) (hd : 1 ≤ d) (U V : k[X])
    (hdcast : (d : k) = 0) : wronskian (U ^ d) (V ^ d) = 0 := by
  rw [wronskian_pow d hd]
  have hc : (d : k[X]) = 0 := by
    change Polynomial.C (d : k) = 0
    rw [hdcast, map_zero]
  simp [hc]

section Budget
variable [DecidableEq k]

/-- The GN completion inherits the NOTE-004 divRadical divisibility. -/
theorem completion_divRadical_dvd_wronskian (d : ℕ) {P U : k[X]} (h : IsCoprime P U) :
    EuclideanDomain.divRadical (U ^ d * (P * GTail d 1 P U) * (P + U) ^ d) ∣
      wronskian (U ^ d) ((P + U) ^ d) := by
  have hs : U ^ d + P * GTail d 1 P U = (P + U) ^ d := (pow_add_GTail d P U).symm
  have ht := divRadical_triple_dvd_wronskian (coprime_gap_body d h) hs
  rw [← wronskian_sum_right hs] at ht
  exact ht

/-- The body is the second coordinate in NOTE-004's symmetric depth budget. -/
theorem completion_body_depth_budget (d : ℕ) {P U : k[X]} (h : IsCoprime P U)
    (hU : U ^ d ≠ 0) (hH : P * GTail d 1 P U ≠ 0) (hV : (P + U) ^ d ≠ 0)
    (hw : wronskian (U ^ d) ((P + U) ^ d) ≠ 0) :
    depthDegree (P * GTail d 1 P U) + 1 ≤
      supportDegree (U ^ d) + supportDegree ((P + U) ^ d) := by
  have hs : U ^ d + P * GTail d 1 P U = (P + U) ^ d := (pow_add_GTail d P U).symm
  have hc := coprime_gap_body d h
  have hne : wronskian (U ^ d) (P * GTail d 1 P U) ≠ 0 := by
    rwa [← wronskian_sum_right hs]
  have hder : derivative (U ^ d) ≠ 0 ∨ derivative (P * GTail d 1 P U) ≠ 0 ∨
      derivative ((P + U) ^ d) ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hne ((hc.wronskian_eq_zero_iff).2 ⟨hh.1, hh.2.1⟩)
  exact second_depth_budget hU hH hV hc hs hder

end Budget
end DkMath.ABC.PolynomialGN
