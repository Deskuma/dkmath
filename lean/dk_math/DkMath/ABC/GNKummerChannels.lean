/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.GNExceptionalSplit
import DkMath.ABC.GNPrimeSupportOrder
import DkMath.ABC.SquareTailGapIdentity
import DkMath.NumberTheory.GcdNextResearch
import Mathlib.Data.Nat.Choose.Factorization
import DkMath.ABC.GNOddPrimeExceptionalExcess
import DkMath.Lib.Cosmic.GTailCongruence

/- Hensel lifting background (simple roots and invertible derivative):
   https://math.mit.edu/classes/18.785/2016fa/LectureNotes9.pdf
   This reference motivates the remaining general lift; it supplies no Lean proof here. -/
namespace DkMath.ABC

open DkMath.CosmicFormulaBinom

/-- The degree-one GN value is one, including at zero inputs. -/
theorem GN_one_nat (a b : ℕ) : GN 1 a b = 1 := by
  simp

/-- The exceptional prime at an odd prime exponent occurs exactly on the boundary,
and then has valuation one. -/
theorem Triple.oddPrime_exponent_channel (T : Triple) {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) :
    (p ∣ GN p T.a T.b ↔ p ∣ T.a) ∧
      (p ∣ GN p T.a T.b → padicValNat p (GN p T.a T.b) = 1) := by
  constructor
  · exact DkMath.CosmicFormula.prime_dvd_GN_iff_dvd_gap hp
  · exact padicValNat_GN_prime_eq_one_of_dvd hp hodd T.hcop

/-- For an odd boundary prime, LTE assigns precisely the exponent valuation
 to the GN factor. The exponent-two lower bound is inherited from the existing
 valuation split. -/
theorem Triple.padic_GN_eq_exponent_of_odd_boundary
    (T : Triple) {d q : ℕ} (hd : 2 ≤ d) (ha : 0 < T.a) (hb : 0 < T.b)
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hqa : q ∣ T.a) :
    padicValNat q (GN d T.a T.b) = padicValNat q d := by
  have hlt : T.b < T.c := by rw [← T.hsum]; omega
  have hcop : Nat.Coprime T.c T.b := T.coprime_b_c.symm
  have hsub : T.c - T.b = T.a := by rw [← T.hsum]; omega
  have hLTE := DkMath.NumberTheory.GcdNext.padicValNat_pow_sub_pow_of_odd_boundary_prime
    hq hq2 hlt hcop (by omega : d ≠ 0) (by simpa [hsub] using hqa)
  have hsplit := T.padic_powerDiff_eq_boundary_add_GN hd ha hb hq
  rw [hsub] at hLTE
  omega

/-- The odd boundary formula also covers the degree-one unit value. -/
theorem Triple.padic_GN_eq_exponent_of_odd_boundary_pos
    (T : Triple) {d q : ℕ} (hd : 1 ≤ d) (ha : 0 < T.a) (hb : 0 < T.b)
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hqa : q ∣ T.a) :
    padicValNat q (GN d T.a T.b) = padicValNat q d := by
  by_cases h : d = 1
  · subst d
    simp
  · exact T.padic_GN_eq_exponent_of_odd_boundary (by omega) ha hb hq hq2 hqa

/-- The coefficient valuation counts carries; it does not calculate the valuation of the sum. -/
theorem GN_choose_carry_count {q d i bound : ℕ} (hq : q.Prime)
    (hi : i ≤ d) (hbound : Nat.log q d < bound) :
    (Nat.choose d i).factorization q =
      ((Finset.Ico 1 bound).filter (fun j => q ^ j ≤ i % q ^ j + (d - i) % q ^ j)).card :=
  Nat.factorization_choose hq hi hbound

/-- A concrete cancellation creates a prime factor although none of the three terms has one. -/
theorem cubic_sum_cancellation_seven :
    ¬ 7 ∣ 1 ∧ ¬ 7 ∣ 3 ∧ ¬ 7 ∣ 3 ∧ 7 ∣ (1 + 3 + 3 : ℕ) := by decide

/-- Factoring a common prime power from a finite family is exact. -/
theorem sum_eq_primePower_mul_quotients {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (q m : ℕ) (hdiv : ∀ i ∈ s, q ^ m ∣ f i) :
    (∑ i ∈ s, f i) = q ^ m * ∑ i ∈ s, f i / q ^ m := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simpa [Nat.mul_comm] using (Nat.div_mul_cancel (hdiv i hi)).symm

/-- The normalized sum measures all valuation beyond the common extracted power. -/
theorem padic_sum_eq_common_add_quotients {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {q m : ℕ} (hq : q.Prime) (hdiv : ∀ i ∈ s, q ^ m ∣ f i)
    (hsum : (∑ i ∈ s, f i) ≠ 0) :
    padicValNat q (∑ i ∈ s, f i) = m + padicValNat q (∑ i ∈ s, f i / q ^ m) := by
  let : Fact q.Prime := ⟨hq⟩
  have hqpow : q ^ m ≠ 0 := pow_ne_zero _ hq.ne_zero
  have heq := sum_eq_primePower_mul_quotients s f q m hdiv
  have hquot : (∑ i ∈ s, f i / q ^ m) ≠ 0 := by
    intro hz
    apply hsum
    rw [heq, hz, Nat.mul_zero]
  rw [heq, padicValNat.mul hqpow hquot, padicValNat.pow, padicValNat_self]
  simp

/-- A positive binomial term has the sum of coefficient and boundary valuations. -/
theorem padic_binomial_GN_term {q d i a b : ℕ} (hq : q.Prime)
    (hi : i ≤ d) (ha : 0 < a) (hb : 0 < b) :
    padicValNat q (Nat.choose d i * a ^ (i - 1) * b ^ (d - i)) =
      padicValNat q (Nat.choose d i) + (i - 1) * padicValNat q a +
        (d - i) * padicValNat q b := by
  let : Fact q.Prime := ⟨hq⟩
  have hc : Nat.choose d i ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hi)
  have hA : a ^ (i - 1) ≠ 0 := pow_ne_zero _ (Nat.ne_of_gt ha)
  have hB : b ^ (d - i) ≠ 0 := pow_ne_zero _ (Nat.ne_of_gt hb)
  rw [padicValNat.mul (mul_ne_zero hc hA) hB, padicValNat.mul hc hA,
    padicValNat.pow, padicValNat.pow]

/-- Kummer's carry count directly describes the coefficient's q-adic valuation. -/
theorem GN_choose_padic_carry_count {q d i bound : ℕ} (hq : q.Prime)
    (hi : i ≤ d) (hbound : Nat.log q d < bound) :
    padicValNat q (Nat.choose d i) =
      ((Finset.Ico 1 bound).filter (fun j => q ^ j ≤ i % q ^ j + (d - i) % q ^ j)).card := by
  let : Fact q.Prime := ⟨hq⟩
  exact padicValNat_choose hi hbound

/-- An individual term combines its carry contribution with both input valuations. -/
theorem padic_binomial_GN_term_carries {q d i bound a b : ℕ} (hq : q.Prime)
    (hi : i ≤ d) (hbound : Nat.log q d < bound) (ha : 0 < a) (hb : 0 < b) :
    padicValNat q (Nat.choose d i * a ^ (i - 1) * b ^ (d - i)) =
      ((Finset.Ico 1 bound).filter (fun j => q ^ j ≤ i % q ^ j + (d - i) % q ^ j)).card +
        (i - 1) * padicValNat q a + (d - i) * padicValNat q b := by
  rw [padic_binomial_GN_term hq hi ha hb, GN_choose_padic_carry_count hq hi hbound]

/-- A non-exceptional prime dividing GN is fresh in all three input coordinates. -/
theorem Triple.prime_fresh_of_dvd_GN (T : Triple) {d q : ℕ}
    (hd : 2 ≤ d) (ha : 0 < T.a) (hb : 0 < T.b) (hq : q.Prime)
    (hqexp : ¬ q ∣ d) (hqGN : q ∣ GN d T.a T.b) :
    ¬ q ∣ T.a * T.b * T.c := by
  have hGN : GN d T.a T.b ≠ 0 := GN_ne_zero_nat_of_two_le hd ha hb
  have hmem : q ∈ GNNonExceptionalSupport d T.a T.b := by
    apply Finset.mem_filter.mpr
    exact ⟨mem_support_factorization_iff.mpr ⟨hGN, hq, hqGN⟩, hqexp⟩
  exact (T.nonExceptionalSupport_fresh (by omega) ha hmem).2.2.2.2.2

/-- Degree one has no prime support; higher degrees use the fresh-support theorem. -/
theorem Triple.prime_fresh_of_dvd_GN_pos (T : Triple) {d q : ℕ}
    (hd : 1 ≤ d) (ha : 0 < T.a) (hb : 0 < T.b) (hq : q.Prime)
    (hqexp : ¬ q ∣ d) (hqGN : q ∣ GN d T.a T.b) :
    ¬ q ∣ T.a * T.b * T.c := by
  by_cases h : d = 1
  · subst d
    have hq1 : q = 1 := Nat.dvd_one.mp (by simpa only [GN_one_nat] using hqGN)
    exact (hq.ne_one hq1).elim
  · exact T.prime_fresh_of_dvd_GN (by omega) ha hb hq hqexp hqGN

end DkMath.ABC
