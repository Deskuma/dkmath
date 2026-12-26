/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.NumberTheory.PadicValNat
import Mathlib.Data.Rat.Lemmas

/-! # 素数冪による有理数の分母の比較 -/

namespace DkMath.Lib.NumberTheory

/-- 差の分母に現れる素数冪は、少なくとも一方の分母を割る。 -/
theorem den_prime_pow_dvd_or_of_sub (p n : ℕ) (hp : p.Prime) (x y : ℚ)
    (h : p ^ n ∣ (y - x).den) : p ^ n ∣ x.den ∨ p ^ n ∣ y.den := by
  have hx := padicValNat_le_iff_dvd hp x.den_ne_zero n
  have hy := padicValNat_le_iff_dvd hp y.den_ne_zero n
  have hl := padicValNat_le_iff_dvd hp
    (Nat.lcm_ne_zero x.den_ne_zero y.den_ne_zero) n
  have h' := hl.mpr (h.trans ((Rat.sub_den_dvd_lcm y x).trans
    (by rw [Nat.lcm_comm])))
  rw [← Nat.factorization_def _ hp, Nat.factorization_lcm x.den_ne_zero y.den_ne_zero,
    Finsupp.sup_apply, Nat.factorization_def _ hp, Nat.factorization_def _ hp] at h'
  exact (le_max_iff.mp h').imp hx.mp hy.mp

/-- 共通の有理数を加えても差の分母は変わらない。 -/
theorem den_prime_pow_shift_pair (p n : ℕ) (hp : p.Prime) (x y h : ℚ)
    (hd : p ^ n ∣ (y - x).den) :
    p ^ n ∣ (h + x).den ∨ p ^ n ∣ (h + y).den := by
  apply den_prime_pow_dvd_or_of_sub p n hp
  rwa [show (h + y) - (h + x) = y - x by ring]

end DkMath.Lib.NumberTheory
