/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.PolynomialGNReducedBudget
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! Local derivative multiplicity, including characteristic and inseparability. -/

open Polynomial

namespace DkMath.ABC.PolynomialMultiplicityDerivative

variable {k : Type*} [Field k]

/-- Exact product-rule factorization; positive m permits extraction of f^(m−1). -/
theorem derivative_pow_mul (f Q : k[X]) (m : ℕ) (hm : 1 ≤ m) :
    derivative (f ^ m * Q) = f ^ (m - 1) *
      ((m : k[X]) * derivative f * Q + f * derivative Q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [derivative_mul, derivative_pow]
  simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ, map_add, map_one, map_natCast]
  ring

/-- The unavoidable lower bound, valid in every characteristic and for zero derivative. -/
theorem pow_pred_dvd_derivative (f Q : k[X]) (m : ℕ) (hm : 1 ≤ m) :
    f ^ (m - 1) ∣ derivative (f ^ m * Q) := by
  rw [derivative_pow_mul f Q m hm]
  exact dvd_mul_right _ _

/-- The next power divides exactly when the exponent or the factor derivative vanishes. -/
theorem pow_dvd_derivative_iff (f Q : k[X]) (m : ℕ) (hm : 1 ≤ m)
    (hf : Irreducible f) (hQ : ¬ f ∣ Q) :
    f ^ m ∣ derivative (f ^ m * Q) ↔ (m : k) = 0 ∨ derivative f = 0 := by
  have hf0 : f ≠ 0 := hf.ne_zero
  have hp : Prime f := irreducible_iff_prime.mp hf
  have hmdecomp : m = (m - 1) + 1 := by omega
  have hpow : f ^ m = f ^ (m - 1) * f := by
    nth_rw 1 [hmdecomp]
    rw [pow_succ]
  rw [derivative_pow_mul f Q m hm, hpow,
    mul_dvd_mul_iff_left (pow_ne_zero _ hf0)]
  have hsub : f ∣ (m : k[X]) * derivative f * Q + f * derivative Q ↔
      f ∣ (m : k[X]) * derivative f * Q := by
    constructor
    · intro h
      have hs : f ∣ f * derivative Q := dvd_mul_right _ _
      have := dvd_sub h hs
      simpa using this
    · intro h
      exact dvd_add h (dvd_mul_right _ _)
  rw [hsub, hp.dvd_mul, hp.dvd_mul]
  have hnconst : f ∣ (m : k[X]) ↔ (m : k) = 0 := by
    constructor
    · intro h
      by_contra hc
      have hu : IsUnit (m : k[X]) := by
        change IsUnit (Polynomial.C (m : k))
        exact (isUnit_iff_ne_zero.mpr hc).map Polynomial.C
      exact hf.not_isUnit (isUnit_of_dvd_unit h hu)
    · intro h
      have : (m : k[X]) = 0 := by
        change Polynomial.C (m : k) = 0
        rw [h, map_zero]
      rw [this]
      exact dvd_zero _
  rw [hnconst, Polynomial.dvd_derivative_iff]
  tauto

/-- For an exact factorization the derivative always has multiplicity at least m−1. -/
theorem emultiplicity_derivative_lower_of_factor (f Q : k[X]) (m : ℕ) (hm : 1 ≤ m) :
    (m - 1 : ℕ) ≤ emultiplicity f (derivative (f ^ m * Q)) :=
  le_emultiplicity_of_pow_dvd (pow_pred_dvd_derivative f Q m hm)

/-- A nonvanishing exponent and separable factor give exact one-step decrease. -/
theorem emultiplicity_derivative_exact_of_factor (f Q : k[X]) (m : ℕ) (hm : 1 ≤ m)
    (hf : Irreducible f) (hQ : ¬ f ∣ Q) (hcast : (m : k) ≠ 0)
    (hderiv : derivative f ≠ 0) :
    emultiplicity f (derivative (f ^ m * Q)) = (m - 1 : ℕ) := by
  apply emultiplicity_eq_of_dvd_of_not_dvd (pow_pred_dvd_derivative f Q m hm)
  have hn : ¬ f ^ m ∣ derivative (f ^ m * Q) := by
    intro hd
    rcases (pow_dvd_derivative_iff f Q m hm hf hQ).1 hd with h | h
    · exact hcast h
    · exact hderiv h
  have : m - 1 + 1 = m := by omega
  simpa only [this] using hn

/-- Either vanishing mechanism preserves at least m copies, possibly infinitely many. -/
theorem emultiplicity_derivative_ge_of_factor (f Q : k[X]) (m : ℕ) (hm : 1 ≤ m)
    (hf : Irreducible f) (hQ : ¬ f ∣ Q)
    (hvanish : (m : k) = 0 ∨ derivative f = 0) :
    (m : ℕ∞) ≤ emultiplicity f (derivative (f ^ m * Q)) :=
  le_emultiplicity_of_pow_dvd ((pow_dvd_derivative_iff f Q m hm hf hQ).2 hvanish)

/-- An irreducible factor of a nonzero polynomial has a finite exact factorization. -/
theorem exists_factor_at_multiplicity {f F : k[X]} (hf : Irreducible f) (hF : F ≠ 0) :
    ∃ Q : k[X], F = f ^ multiplicity f F * Q ∧ ¬ f ∣ Q :=
  (FiniteMultiplicity.of_not_isUnit hf.not_isUnit hF).exists_eq_pow_mul_and_not_dvd

/-- The finite multiplicity of a nonzero polynomial agrees with emultiplicity. -/
theorem emultiplicity_eq_multiplicity_of_irreducible {f F : k[X]}
    (hf : Irreducible f) (hF : F ≠ 0) :
    emultiplicity f F = multiplicity f F :=
  (FiniteMultiplicity.of_not_isUnit hf.not_isUnit hF).emultiplicity_eq_multiplicity

/-- For an actual irreducible factor, the derivative has at least m−1 copies. -/
theorem emultiplicity_derivative_lower {f F : k[X]} (hf : Irreducible f) (hF : F ≠ 0)
    (hm : 1 ≤ multiplicity f F) :
    ((multiplicity f F - 1 : ℕ) : ℕ∞) ≤ emultiplicity f (derivative F) := by
  obtain ⟨Q, hfac, hQ⟩ := exists_factor_at_multiplicity hf hF
  have h := emultiplicity_derivative_lower_of_factor f Q (multiplicity f F) hm
  rwa [← hfac] at h

/-- Exact local derivative multiplicity, with separability and characteristic explicit. -/
theorem emultiplicity_derivative_exact {f F : k[X]} (hf : Irreducible f) (hF : F ≠ 0)
    (hm : 1 ≤ multiplicity f F) (hcast : (multiplicity f F : k) ≠ 0)
    (hderiv : derivative f ≠ 0) :
    emultiplicity f (derivative F) = ((multiplicity f F - 1 : ℕ) : ℕ∞) := by
  obtain ⟨Q, hfac, hQ⟩ := exists_factor_at_multiplicity hf hF
  have h := emultiplicity_derivative_exact_of_factor f Q (multiplicity f F) hm hf hQ hcast hderiv
  rwa [← hfac] at h

/-- The characteristic or inseparable branch retains at least the original multiplicity. -/
theorem emultiplicity_derivative_ge {f F : k[X]} (hf : Irreducible f) (hF : F ≠ 0)
    (hm : 1 ≤ multiplicity f F)
    (hvanish : (multiplicity f F : k) = 0 ∨ derivative f = 0) :
    (multiplicity f F : ℕ∞) ≤ emultiplicity f (derivative F) := by
  obtain ⟨Q, hfac, hQ⟩ := exists_factor_at_multiplicity hf hF
  have h := emultiplicity_derivative_ge_of_factor f Q (multiplicity f F) hm hf hQ hvanish
  rwa [← hfac] at h

/-- In characteristic zero every irreducible polynomial has nonzero derivative. -/
theorem irreducible_derivative_ne_zero [CharZero k] {f : k[X]} (hf : Irreducible f) :
    derivative f ≠ 0 := by
  apply Polynomial.derivative_ne_zero.mpr
  intro hdeg
  obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hdeg
  have ha0 : a ≠ 0 := by
    intro ha0
    simp [ha0] at ha
    exact hf.ne_zero ha.symm
  have hu : IsUnit f := by
    rw [← ha]
    exact (isUnit_iff_ne_zero.mpr ha0).map Polynomial.C
  exact hf.not_isUnit hu

/-- In characteristic zero each actual irreducible factor loses exactly one copy. -/
theorem emultiplicity_derivative_charZero [CharZero k] {f F : k[X]}
    (hf : Irreducible f) (hF : F ≠ 0) (hm : 1 ≤ multiplicity f F) :
    emultiplicity f (derivative F) = ((multiplicity f F - 1 : ℕ) : ℕ∞) := by
  apply emultiplicity_derivative_exact hf hF hm
  · exact Nat.cast_ne_zero.mpr (by omega)
  · exact irreducible_derivative_ne_zero hf

/-- At prime characteristic, exponent vanishing is exactly divisibility by p. -/
theorem exponent_cast_eq_zero_iff {p m : ℕ} [CharP k p] : (m : k) = 0 ↔ p ∣ m :=
  CharP.cast_eq_zero_iff k p m

section GCD
variable [DecidableEq k]

/-- The radical quotient always divides the gcd, including derivative zero. -/
theorem divRadical_dvd_gcd_derivative (F : k[X]) :
    EuclideanDomain.divRadical F ∣ EuclideanDomain.gcd F (derivative F) :=
  EuclideanDomain.dvd_gcd (EuclideanDomain.divRadical_dvd_self F) (divRadical_dvd_derivative F)

omit [DecidableEq k] in
/-- In an exact factorization no power beyond m divides the original polynomial. -/
theorem next_pow_not_dvd_factor (f Q : k[X]) (m : ℕ)
    (hf : Irreducible f) (hQ : ¬ f ∣ Q) : ¬ f ^ (m + 1) ∣ f ^ m * Q := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hf.ne_zero)]
  exact hQ

/-- A nonvanishing exponent and factor derivative leave m−1 copies in the gcd. -/
theorem emultiplicity_gcd_exact_of_factor (f Q : k[X]) (m : ℕ) (hm : 1 ≤ m)
    (hf : Irreducible f) (hQ : ¬ f ∣ Q) (hcast : (m : k) ≠ 0)
    (hderiv : derivative f ≠ 0) :
    emultiplicity f (EuclideanDomain.gcd (f ^ m * Q) (derivative (f ^ m * Q))) =
      ((m - 1 : ℕ) : ℕ∞) := by
  apply emultiplicity_eq_of_dvd_of_not_dvd
  · apply EuclideanDomain.dvd_gcd
    · exact (pow_dvd_pow f (by omega : m - 1 ≤ m)).trans (dvd_mul_right _ _)
    · exact pow_pred_dvd_derivative f Q m hm
  · have hn : ¬ f ^ m ∣ derivative (f ^ m * Q) := by
      intro hd
      rcases (pow_dvd_derivative_iff f Q m hm hf hQ).1 hd with h | h
      · exact hcast h
      · exact hderiv h
    have heq : m - 1 + 1 = m := by omega
    rw [heq]
    intro hd
    exact hn (hd.trans (EuclideanDomain.gcd_dvd_right _ _))

/-- Characteristic or inseparability leaves exactly m copies in the gcd. -/
theorem emultiplicity_gcd_vanish_of_factor (f Q : k[X]) (m : ℕ) (hm : 1 ≤ m)
    (hf : Irreducible f) (hQ : ¬ f ∣ Q)
    (hvanish : (m : k) = 0 ∨ derivative f = 0) :
    emultiplicity f (EuclideanDomain.gcd (f ^ m * Q) (derivative (f ^ m * Q))) =
      (m : ℕ∞) := by
  apply emultiplicity_eq_of_dvd_of_not_dvd
  · exact EuclideanDomain.dvd_gcd (dvd_mul_right _ _)
      ((pow_dvd_derivative_iff f Q m hm hf hQ).2 hvanish)
  · intro hd
    exact next_pow_not_dvd_factor f Q m hf hQ (hd.trans (EuclideanDomain.gcd_dvd_left _ _))

/-- At a factor actually dividing F, the radical contains exactly one copy. -/
theorem emultiplicity_radical_one {f F : k[X]} (hf : Irreducible f)
    (hF : F ≠ 0) (hdiv : f ∣ F) :
    emultiplicity f (UniqueFactorizationMonoid.radical F) = 1 := by
  apply emultiplicity_eq_of_dvd_of_not_dvd
  · simpa using (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hf hF).2 hdiv
  · intro hpow
    have hunit := UniqueFactorizationMonoid.squarefree_radical f (by simpa [pow_two] using hpow)
    exact hf.not_isUnit hunit

/-- Removing the radical removes exactly one copy of each present irreducible factor. -/
theorem emultiplicity_divRadical_of_dvd {f F : k[X]} (hf : Irreducible f)
    (hF : F ≠ 0) (hdiv : f ∣ F) :
    emultiplicity f (EuclideanDomain.divRadical F) =
      ((multiplicity f F - 1 : ℕ) : ℕ∞) := by
  have hfin : FiniteMultiplicity f F := FiniteMultiplicity.of_not_isUnit hf.not_isUnit hF
  have hm : 1 ≤ multiplicity f F := multiplicity_pos_of_dvd hdiv hfin
  have hrad := emultiplicity_radical_one hf hF hdiv
  have hprod := emultiplicity_mul (irreducible_iff_prime.mp hf)
    (a := UniqueFactorizationMonoid.radical F) (b := EuclideanDomain.divRadical F)
  rw [EuclideanDomain.radical_mul_divRadical, hfin.emultiplicity_eq_multiplicity, hrad] at hprod
  have hm' : 1 + (multiplicity f F - 1) = multiplicity f F := by omega
  have hcast : (1 : ℕ∞) + ((multiplicity f F - 1 : ℕ) : ℕ∞) =
      (multiplicity f F : ℕ∞) := by
    rw [← Nat.cast_one, ← Nat.cast_add, hm']
  apply WithTop.add_left_cancel (show (1 : ℕ∞) ≠ ⊤ by simp)
  exact hprod.symm.trans hcast.symm

/-- In characteristic zero the gcd and the radical quotient differ only by a unit. -/
theorem gcd_derivative_associated_divRadical [CharZero k] {F : k[X]} (hF : F ≠ 0) :
    Associated (EuclideanDomain.gcd F (derivative F)) (EuclideanDomain.divRadical F) := by
  apply associated_of_dvd_dvd
  · have hgcd : EuclideanDomain.gcd F (derivative F) ≠ 0 := by
      intro hz
      exact hF (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
    apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hgcd).2
    intro f hfprime
    have hf := hfprime.irreducible
    by_cases hdiv : f ∣ F
    · have hfin := FiniteMultiplicity.of_not_isUnit hf.not_isUnit hF
      have hm : 1 ≤ multiplicity f F := multiplicity_pos_of_dvd hdiv hfin
      have hder := emultiplicity_derivative_charZero hf hF hm
      have hle := emultiplicity_le_emultiplicity_of_dvd_right
        (EuclideanDomain.gcd_dvd_right F (derivative F)) (a := f)
      rw [hder] at hle
      rw [emultiplicity_divRadical_of_dvd hf hF hdiv]
      exact hle
    · have hnot : ¬ f ∣ EuclideanDomain.gcd F (derivative F) := by
        intro hd
        exact hdiv (hd.trans (EuclideanDomain.gcd_dvd_left _ _))
      rw [emultiplicity_eq_zero.mpr hnot]
      exact bot_le
  · exact divRadical_dvd_gcd_derivative F

end GCD
end DkMath.ABC.PolynomialMultiplicityDerivative
