/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

#print "file: DkMath.EulerGamma.LogCancellation"

/-! # 対数の整数線形結合が消えるための有限素数条件 -/
namespace DkMath.EulerGamma
open Real
variable {ι : Type*} (s : Finset ι) (a : ι → ℕ)

private theorem log_nat_product (ha : ∀ i ∈ s, a i ≠ 0) (b : ι → ℕ) :
    log ((∏ i ∈ s, a i ^ b i : ℕ) : ℝ) = ∑ i ∈ s, (b i : ℝ) * log (a i) := by
  rw [Nat.cast_prod, log_prod]
  · simp only [Nat.cast_pow, log_pow]
  · exact fun i hi => Nat.cast_ne_zero.mpr (pow_ne_zero _ (ha i hi))

private theorem val_product (ha : ∀ i ∈ s, a i ≠ 0) (b : ι → ℕ) (p : ℕ) :
    (∏ i ∈ s, a i ^ b i).factorization p = ∑ i ∈ s, b i * (a i).factorization p := by
  rw [Nat.factorization_prod_apply (fun i hi => pow_ne_zero _ (ha i hi))]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

theorem log_sum_zero_iff (ha : ∀ i ∈ s, a i ≠ 0) (c : ι → ℤ) :
    (∑ i ∈ s, (c i : ℝ) * log (a i)) = 0 ↔
      ∀ p : ℕ, p.Prime → (∑ i ∈ s, c i * (padicValNat p (a i) : ℤ)) = 0 := by
  let u (i : ι) := (c i).toNat
  let v (i : ι) := (-c i).toNat
  let A := ∏ i ∈ s, a i ^ u i
  let B := ∏ i ∈ s, a i ^ v i
  have hA : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (ha i hi)
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (ha i hi)
  have hc (i : ι) : (u i : ℤ) - v i = c i := by unfold u v; omega
  have hl : (∑ i ∈ s, (c i : ℝ) * log (a i)) = log A - log B := by
    unfold A B
    rw [log_nat_product s a ha u, log_nat_product s a ha v, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← sub_mul, show (u i : ℝ) - v i = c i by exact_mod_cast hc i]
  have hv (p : ℕ) (hp : p.Prime) :
      (∑ i ∈ s, c i * (padicValNat p (a i) : ℤ)) =
        (A.factorization p : ℤ) - B.factorization p := by
    unfold A B
    rw [val_product s a ha u, val_product s a ha v, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    simp only [Nat.padicValNat_def]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Nat.factorization_def _ hp, Nat.cast_mul, Nat.cast_mul, ← sub_mul, hc]
  rw [hl, sub_eq_zero]
  constructor
  · intro h p hp
    have he : A = B := Nat.cast_injective (R := ℝ) (log_injOn_pos
      (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA))) (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB))) h)
    rw [hv p hp, he, sub_self]
  · intro h
    have he : A = B := by
      apply Nat.eq_of_factorization_eq hA hB
      intro p
      by_cases hp : p.Prime
      · have h' := h p hp
        rwa [hv p hp, sub_eq_zero, Nat.cast_inj] at h'
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
    rw [he]


/-- 各底の最大値までの素数だけを検査すれば十分。 -/
theorem log_sum_zero_iff_bounded (ha : ∀ i ∈ s, a i ≠ 0) (c : ι → ℤ) :
    (∑ i ∈ s, (c i : ℝ) * log (a i)) = 0 ↔
      ∀ p ≤ s.sup a, p.Prime → (∑ i ∈ s, c i * (padicValNat p (a i) : ℤ)) = 0 := by
  rw [log_sum_zero_iff s a ha]
  refine ⟨fun h p _ => h p, fun h p hp => ?_⟩
  by_cases he : p ≤ s.sup a
  · exact h p he hp
  apply Finset.sum_eq_zero
  intro i hi
  have hd : ¬ p ∣ a i := fun hdiv =>
    he ((Nat.le_of_dvd (Nat.pos_of_ne_zero (ha i hi)) hdiv).trans (Finset.le_sup hi))
  rw [show padicValNat p (a i) = 0 by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hd, Nat.cast_zero, mul_zero]

end DkMath.EulerGamma
