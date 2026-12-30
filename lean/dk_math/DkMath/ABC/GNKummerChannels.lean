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
  rw [heq]
  simp only [Nat.padicValNat_def]
  rw [Nat.multiplicity_mul hqpow hquot, Nat.multiplicity_pow, Nat.Prime.multiplicity_self]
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
  simp only [Nat.padicValNat_def]
  rw [Nat.multiplicity_mul (mul_ne_zero hc hA) hB, Nat.multiplicity_mul hc hA,
    Nat.multiplicity_pow, Nat.multiplicity_pow]

/-- Kummer's carry count directly describes the coefficient's q-adic valuation. -/
theorem GN_choose_padic_carry_count {q d i bound : ℕ} (hq : q.Prime)
    (hi : i ≤ d) (hbound : Nat.log q d < bound) :
    padicValNat q (Nat.choose d i) =
      ((Finset.Ico 1 bound).filter (fun j => q ^ j ≤ i % q ^ j + (d - i) % q ^ j)).card := by
  let : Fact q.Prime := ⟨hq⟩
  simpa only [Nat.padicValNat_def] using (multiplicity_choose hi hbound)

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

/-- A lower bound on each valuation gives an exact normalized residual. -/
theorem padic_sum_eq_of_lower_bound {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {q m : ℕ} (hq : q.Prime) (hs : s.Nonempty)
    (hn : ∀ i ∈ s, f i ≠ 0) (hm : ∀ i ∈ s, m ≤ padicValNat q (f i)) :
    padicValNat q (∑ i ∈ s, f i) =
      m + padicValNat q (∑ i ∈ s, f i / q ^ m) := by
  obtain ⟨i, hi⟩ := hs
  exact padic_sum_eq_common_add_quotients s f hq
    (fun j hj => (padicValNat_le_iff_dvd hq (hn j hj) m).mp (hm j hj))
    (Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero (hn i hi))
      (Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) hi)))

/-- A nonempty finite family attains its minimum valuation. -/
theorem exists_min_padic_term {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (q : ℕ) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, padicValNat q (f i) ≤ padicValNat q (f j) :=
  Finset.exists_min_image s (fun i => padicValNat q (f i)) hs

/-- When exactly one term attains the minimum, the normalized sum is nonzero modulo q. -/
theorem padic_sum_eq_of_unique_min {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {q : ℕ} {i : ι} (hq : q.Prime) (hi : i ∈ s)
    (hn : ∀ j ∈ s, f j ≠ 0)
    (hlt : ∀ j ∈ s, j ≠ i → padicValNat q (f i) < padicValNat q (f j)) :
    padicValNat q (∑ j ∈ s, f j) = padicValNat q (f i) := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let m := padicValNat q (f i)
  let u := fun j => f j / q ^ m
  have hm : ∀ j ∈ s, m ≤ padicValNat q (f j) := by
    intro j hj
    by_cases h : j = i
    · subst j
      exact le_rfl
    · exact (hlt j hj h).le
  have hu : ∀ j ∈ s, q ∣ u j ↔ m + 1 ≤ padicValNat q (f j) := by
    intro j hj
    have he : q ^ m * u j = f j :=
      Nat.mul_div_cancel' ((padicValNat_le_iff_dvd hq (hn j hj) m).mp (hm j hj))
    rw [(padicValNat_le_iff_dvd hq (hn j hj) (m + 1)), ← he, pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero _ hq.ne_zero)]
  have hs : q ∣ ∑ j ∈ s.erase i, u j :=
    Finset.dvd_sum fun j hj =>
      (hu j (Finset.mem_of_mem_erase hj)).mpr
        (hlt j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  have hnot : ¬ q ∣ ∑ j ∈ s, u j := by
    intro h
    rw [← Finset.sum_erase_add s u hi] at h
    have hh := Nat.dvd_sub h hs
    exact Nat.not_succ_le_self m ((hu i hi).mp (by simpa only [Nat.add_sub_cancel_left] using hh))
  change padicValNat q (∑ j ∈ s, f j) = m
  rw [padic_sum_eq_of_lower_bound s f hq ⟨i, hi⟩ hn hm]
  exact Nat.add_eq_left.mpr (by
    simpa [u, Nat.padicValNat_def] using (multiplicity_eq_zero_of_not_dvd hnot))

/-- The k-th term of the existing range-indexed GN expansion. -/
def gnBinomialTerm (d a b k : ℕ) : ℕ :=
  d.choose (k + 1) * a ^ k * b ^ (d - 1 - k)

private theorem gnBinomialTerm_ne_zero {d a b k : ℕ} (hk : k < d)
    (ha : 0 < a) (hb : 0 < b) : gnBinomialTerm d a b k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Nat.choose_pos (by omega)).ne' (pow_ne_zero _ ha.ne'))
    (pow_ne_zero _ hb.ne')

/-- Kummer carries and boundary valuations for an actual GN summand. -/
theorem padic_gnBinomialTerm_carries {q d a b k bound : ℕ} (hq : q.Prime)
    (hk : k < d) (hbound : Nat.log q d < bound) (ha : 0 < a) (hb : 0 < b) :
    padicValNat q (gnBinomialTerm d a b k) =
      ((Finset.Ico 1 bound).filter
        (fun j => q ^ j ≤ (k + 1) % q ^ j + (d - (k + 1)) % q ^ j)).card +
      k * padicValNat q a + (d - 1 - k) * padicValNat q b := by
  have he : d - (k + 1) = d - 1 - k := by omega
  simpa only [gnBinomialTerm, Nat.add_sub_cancel, he] using
    padic_binomial_GN_term_carries (i := k + 1) hq (by omega) hbound ha hb

/-- Factor a common valuation lower bound out of the GN expansion. -/
theorem padic_GN_eq_of_term_lower_bound {q d a b m : ℕ} (hq : q.Prime)
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hm : ∀ k < d, m ≤ padicValNat q (gnBinomialTerm d a b k)) :
    padicValNat q (GN d a b) =
      m + padicValNat q (∑ k ∈ Finset.range d, gnBinomialTerm d a b k / q ^ m) := by
  rw [GN_eq_sum]
  exact padic_sum_eq_of_lower_bound (Finset.range d) (gnBinomialTerm d a b) hq
    ⟨0, Finset.mem_range.mpr hd⟩
    (fun _ hk => gnBinomialTerm_ne_zero (Finset.mem_range.mp hk) ha hb)
    (fun k hk => hm k (Finset.mem_range.mp hk))

/-- A unique lowest valuation term determines the valuation of GN. -/
theorem padic_GN_eq_of_unique_min_term {q d a b i : ℕ} (hq : q.Prime)
    (hi : i < d) (ha : 0 < a) (hb : 0 < b)
    (hlt : ∀ k < d, k ≠ i →
      padicValNat q (gnBinomialTerm d a b i) < padicValNat q (gnBinomialTerm d a b k)) :
    padicValNat q (GN d a b) = padicValNat q (gnBinomialTerm d a b i) := by
  rw [GN_eq_sum]
  exact padic_sum_eq_of_unique_min (Finset.range d) (gnBinomialTerm d a b) hq
    (Finset.mem_range.mpr hi)
    (fun _ hk => gnBinomialTerm_ne_zero (Finset.mem_range.mp hk) ha hb)
    (fun k hk => hlt k (Finset.mem_range.mp hk))

end DkMath.ABC
