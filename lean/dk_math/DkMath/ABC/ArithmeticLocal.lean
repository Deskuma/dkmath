/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticDerivative

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

variable {n p : ℕ}

private theorem erase_product (hp : p ∈ n.primeFactors) :
    rad n / p = ∏ q ∈ n.primeFactors.erase p, q := by
  rw [rad,Nat.support_factorization,← Finset.mul_prod_erase _ (fun x => x) hp]
  exact Nat.mul_div_cancel_left _ (Nat.prime_of_mem_primeFactors hp).pos

private theorem other (hp : p ∈ n.primeFactors) {q : ℕ} (hq : q ∈ n.primeFactors.erase p) :
    p ∣ rad n / q := by
  rw [erase_product (Finset.mem_of_mem_erase hq)]
  exact Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1.symm,hp⟩)

private theorem cancel_rad (hp : p ∈ n.primeFactors) : p.Coprime (rad n / p) := by
  rw [erase_product hp,Nat.coprime_prod_right_iff]
  intro q hq
  obtain ⟨hne,hq'⟩ := Finset.mem_erase.mp hq
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq')).mpr hne.symm

/-- On support, the first extra factor p occurs exactly when the exponent is ramified. -/
theorem extra_prime (hp : p ∈ n.primeFactors) : p ∣ extra n ↔ p ∣ n.factorization p := by
  constructor
  · intro h
    exact (cancel_rad hp).dvd_of_dvd_mul_left (h.trans (Finset.gcd_dvd hp))
  · intro hd
    apply Finset.dvd_gcd
    intro q hq
    by_cases he : q = p
    · subst q; exact dvd_mul_of_dvd_right hd _
    exact dvd_mul_of_dvd_left (other hp (Finset.mem_erase.mpr ⟨he,hq⟩)) _

/-- Local obstruction on the degenerate subspace (Pasten §4.2,
https://arxiv.org/pdf/2106.16165). This also applies to the zero evaluation kernel. -/
theorem local_slope {t : ℤ} (hp : p ∈ n.primeFactors) (he : deriv ξ n = t * n) :
    p ∣ n.factorization p * (ξ p).natAbs := by
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  have hs : (sqTail n : ℤ) ≠ 0 := by
    have heq := nat_eq_sqTail_mul_rad n hn
    exact_mod_cast left_ne_zero_of_mul (heq ▸ hn : sqTail n * rad n ≠ 0)
  let f := fun q => ((rad n / q * n.factorization q : ℕ) : ℤ) * ξ q
  have hh : ∑ q ∈ n.primeFactors, f q = t * rad n := by
    apply mul_left_cancel₀ hs
    rw [Finset.mul_sum, mul_left_comm, ← Nat.cast_mul, ← nat_eq_sqTail_mul_rad n hn, ← he]
    exact Finset.sum_congr rfl fun q hq => by
      rw [coeff_factor hq,Nat.cast_mul,mul_assoc]
  have hr : p ∣ rad n := by rw [rad,Nat.support_factorization]; exact Finset.dvd_prod_of_mem id hp
  have hd : (p : ℤ) ∣ ∑ q ∈ n.primeFactors.erase p, f q :=
    Finset.dvd_sum fun q hq => dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left (other hp hq) _)) _
  have hp' : (p : ℤ) ∣ f p := by
    rw [← Finset.add_sum_erase _ f hp] at hh
    exact (dvd_add_left hd).mp (by
      rw [hh]
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hr) _)
  rw [Int.natCast_dvd] at hp'
  unfold f at hp'
  rw [Int.natAbs_mul,Int.natAbs_natCast,mul_assoc] at hp'
  exact (cancel_rad hp).dvd_of_dvd_mul_left hp'

end DkMath.ABC.Arithmetic
