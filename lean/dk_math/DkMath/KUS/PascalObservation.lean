/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.KUS.CosmicBridge
import DkMath.CosmicFormula.PascalBeam
import DkMath.Lib.Cosmic.Gap.CarryOrder

#print "file: DkMath.KUS.PascalObservation"

/-!
# KUS が保持する Pascal 係数と Euler 作用

GN の k 番は Body の k+1 番である。Body に Euler 作用素を一度かけると
この k+1 が掛かり、初区間では二項係数が失った付値をちょうど補う。
-/
namespace DkMath.KUS.CosmicBridge
open Polynomial DkMath.KUS.Bridge DkMath.CosmicFormula DkMath.NumberTheory
open DkMath.Lib.Cosmic DkMath.Lib.Cosmic.Gap

variable {p d k : ℕ}

/-- 単位基点で GN の各係数は KUS の cosmicTerm に保存された自然数そのもの。 -/
theorem gn_coeff_cosmicTerm {R : Type*} [CommRing R] (hk : k < d) :
    (GN d (X : R[X]) 1).coeff k = ((toCoeff (cosmicTerm d k) : ℕ) : R) := by
  have h := tail_coeff (1 : R) d 1 k (by omega)
  rw [hasse_gap, eval_mul, eval_C, eval_gap, map_one, one_pow, mul_one, add_comm 1 k] at h
  exact h

/-- GN の係数の還元が、その一つ前の Pascal 行の隣接和である。 -/
theorem gn_coeff_cancellation (m : ℕ) (hk : k ≤ d) :
    (GN (d + 1) (X : (ZMod m)[X]) 1).coeff k = pascalCancellationDefect d m k := by
  rw [gn_coeff_cosmicTerm (d := d + 1) (k := k) (by omega), toCoeff_cosmicTerm, pascalCancellationDefect_eq]

theorem cosmicTerm_carries (hp : p.Prime) (hk : k < d) :
    pascalCarries p d (k + 1) = padicValNat p (toCoeff (cosmicTerm d k)) :=
  pascalCarries_eq hp hk

/-- 反復 Euler 作用を受けた Body の整数係数を KUS から再構成する。 -/
theorem euler_body_coeff (hk : k < d) (t : ℕ) :
    (euler^[t] (powerCore d 1 (X : ℤ[X]))).coeff (k + 1) =
      (((k + 1) ^ t * toCoeff (cosmicTerm d k) : ℕ) : ℤ) := by
  rw [euler_iterate_coeff, powerCore_eq_gtail_one, coeff_X_mul,
    show GTail d 1 (X : ℤ[X]) 1 = GN d X 1 from rfl, gn_coeff_cosmicTerm hk,
    Nat.cast_mul, Nat.cast_pow]

/-- 初区間の全ての正次数係数が一回の Euler 作用で同じ高さに揃う。
さらに t 回作用させると列の付値の t 倍だけ増加する。 -/
theorem euler_body_height (hp : p.Prime) (hd : 0 < d)
    (hk : k + 1 ≤ p ^ padicValNat p d) (t : ℕ) :
    padicValNat p ((euler^[t + 1] (powerCore d 1 (X : ℤ[X]))).coeff (k + 1)).natAbs =
      padicValNat p d + t * padicValNat p (k + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hkd := hk.trans (Lib.NumberTheory.pow_padicValNat_le hp hd)
  simp only [Nat.padicValNat_def]
  rw [euler_body_coeff hkd, Int.natAbs_natCast, toCoeff_cosmicTerm,
    Nat.multiplicity_mul (pow_ne_zero _ (Nat.succ_ne_zero k)) (Nat.choose_ne_zero hkd),
    Nat.multiplicity_pow, Nat.add_mul, one_mul]
  have he := Lib.NumberTheory.choose_height_initial hp hd (Nat.succ_pos k) hk
  simp only [Nat.padicValNat_def] at he
  rw [← he]
  ring

theorem euler_body_prime_pow (hp : p.Prime) (n : ℕ) (hk : k < p ^ n) :
    padicValNat p ((euler (powerCore (p ^ n) 1 (X : ℤ[X]))).coeff (k + 1)).natAbs = n := by
  let : Fact p.Prime := ⟨hp⟩
  have hval : padicValNat p (p ^ n) = n := by
    rw [Nat.padicValNat_def]
    exact multiplicity_base_pow hp.one_lt n
  have h := euler_body_height (k := k) hp (pow_pos hp.pos n) (by rw [hval]; omega) 0
  have h' : multiplicity p ((euler (powerCore (p ^ n) 1 (X : ℤ[X]))).coeff (k + 1)).natAbs =
      multiplicity p (p ^ n) := by
    simpa only [Nat.padicValNat_def, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
      Function.iterate_one] using h
  rw [multiplicity_base_pow hp.one_lt n] at h'
  simpa [Nat.padicValNat_def] using h'

end DkMath.KUS.CosmicBridge
