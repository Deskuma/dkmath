/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Localization.Module

#print "file: DkMath.Lib.NumberTheory.PrimeLogIndependence"

/-!
# 素数対数の有理線形独立性

整数係数を正負の部分に分け、自然数の積の等式に戻す。各素数での
指数を読むと元の係数がすべて消える。分数体への移行で有理係数も扱える。
-/

namespace DkMath.NumberTheory

private theorem log_prime_product (s : Finset Nat.Primes) (m : Nat.Primes → ℕ) :
    Real.log (↑(∏ p ∈ s, p.val ^ m p) : ℝ) =
      ∑ p ∈ s, (m p : ℝ) * Real.log p.val := by
  rw [Nat.cast_prod, Real.log_prod]
  · simp only [Nat.cast_pow, Real.log_pow]
  · intro p _
    exact_mod_cast pow_ne_zero (m p) p.property.ne_zero

private theorem prime_product_exponent (s : Finset Nat.Primes) (m : Nat.Primes → ℕ)
    {p : Nat.Primes} (hp : p ∈ s) :
    (∏ q ∈ s, q.val ^ m q).factorization p.val = m p := by
  rw [Nat.factorization_prod_apply (fun q _ => pow_ne_zero _ q.property.ne_zero),
    Finset.sum_eq_single_of_mem p hp]
  · exact Nat.factorization_pow_self p.property
  · intro q _ h
    rw [q.property.factorization_pow, Finsupp.single_eq_of_ne]
    exact fun he => h (Subtype.ext he.symm)

/-- 全素数で添字付けた対数族。有限個の相異なる素数への制限も独立である。 -/
theorem primeLog_linearIndependent :
    LinearIndependent ℚ (fun p : Nat.Primes => Real.log p.val) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  intro s a h p hp
  let pos (q : Nat.Primes) := (a q).toNat
  let neg (q : Nat.Primes) := (-a q).toNat
  have he (q : Nat.Primes) : a q = (pos q : ℤ) - neg q := by
    unfold pos neg
    omega
  have hprod (m : Nat.Primes → ℕ) : 0 < (↑(∏ q ∈ s, q.val ^ m q) : ℝ) := by
    apply Nat.cast_pos.mpr
    exact Finset.prod_pos fun q _ => pow_pos q.property.pos (m q)
  have hlog : Real.log (↑(∏ q ∈ s, q.val ^ pos q) : ℝ) =
      Real.log (↑(∏ q ∈ s, q.val ^ neg q) : ℝ) := by
    rw [log_prime_product, log_prime_product, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro q _
    rw [zsmul_eq_mul, he q, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_mul]
  have heq : (∏ q ∈ s, q.val ^ pos q) = ∏ q ∈ s, q.val ^ neg q :=
    Nat.cast_injective (R := ℝ) (Real.log_injOn_pos (hprod pos) (hprod neg) hlog)
  have hpn : pos p = neg p := by
    rw [← prime_product_exponent s pos hp, heq, prime_product_exponent s neg hp]
  rw [he p, hpn, sub_self]

end DkMath.NumberTheory
