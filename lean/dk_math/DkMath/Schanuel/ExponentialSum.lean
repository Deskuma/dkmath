/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib

#print "file: DkMath.Schanuel.ExponentialSum"

/-!
# 指数和が非零の整数にならないための条件

Mathlib の Lindemann–Weierstrass の解析的近似を用いる。
有限個の指数を共通の整数多項式の根に置き、同じ重みの多項式和に
一様な分母の評価があれば、十分大きい素数で整数の下界と近似誤差が矛盾する。
-/

noncomputable section
namespace DkMath.Schanuel
open Polynomial Filter Finset
open scoped Topology

variable {ι : Type*}

private theorem common_polynomial (s : Finset ι) (x : ι → ℂ)
    (h : ∀ i ∈ s, IsAlgebraic ℤ (x i) ∧ x i ≠ 0) :
    ∃ f : ℤ[X], f.eval 0 ≠ 0 ∧ ∀ i ∈ s, aeval (x i) f = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨ha, hn⟩ := h i (mem_insert_self _ _)
    obtain ⟨q, hq, he⟩ := ha.exists_nonzero_coeff_and_aeval_eq_zero
      (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
    obtain ⟨f, hf, hr⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    refine ⟨q * f, ?_, ?_⟩
    · rw [eval_mul, ← coeff_zero_eq_eval_zero]
      exact mul_ne_zero hq hf
    · intro j hj
      rw [map_mul]
      rcases mem_insert.mp hj with rfl | hj'
      · rw [he, zero_mul]
      · rw [hr j hj', mul_zero]

private theorem integer_gap {d a b n : ℤ} {p : ℕ} (hp : p.Prime)
    (ha : d * a ≠ 0) (hd : (d * a).natAbs < p) (hn : ¬ (p : ℤ) ∣ n) (N : ℕ) :
    1 ≤ ‖(d : ℂ) ^ N * n * a - (p : ℂ) * b‖ := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnd : ¬ (p : ℤ) ∣ d * a := fun h =>
    hd.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp h))
  have hne : d ^ N * n * a - p * b ≠ 0 := by
    intro h
    have hdvd : (p : ℤ) ∣ d ^ N * n * a := (sub_eq_zero.mp h).symm ▸ dvd_mul_right _ _
    rcases hprime.dvd_or_dvd hdvd with h₁ | h₂
    · rcases hprime.dvd_or_dvd h₁ with h₃ | h₄
      · exact hnd (dvd_mul_of_dvd_left (hprime.dvd_of_dvd_pow h₃) _)
      · exact hn h₄
    · exact hnd (dvd_mul_of_dvd_right h₂ _)
  have h : 1 ≤ ‖((d ^ N * n * a - p * b : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show 1 ≤ |d ^ N * n * a - p * b| from by have := abs_pos.mpr hne; omega)
  push_cast at h
  exact h

/-- 重み付き多項式和の分母を次数の指数関数で払えるなら、
同じ重みの指数和は非零の整数に等しくならない。 -/
theorem exp_sum_ne_int (s : Finset ι) (x : ι → ℂ) (w : ι → ℤ)
    (hx : ∀ i ∈ s, IsAlgebraic ℤ (x i) ∧ x i ≠ 0)
    {d : ℤ} (hd : d ≠ 0)
    (hint : ∀ (g : ℤ[X]) (N : ℕ), g.natDegree ≤ N →
      ∃ b : ℤ, (d : ℂ) ^ N * ∑ i ∈ s, (w i : ℂ) * aeval (x i) g = b)
    {a : ℤ} (ha : a ≠ 0) : ∑ i ∈ s, (w i : ℂ) * Complex.exp (x i) ≠ (a : ℂ) := by
  intro he
  obtain ⟨f, hf, hroot⟩ := common_polynomial s x hx
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf
  let A := ∑ i ∈ s, ‖(w i : ℂ)‖
  have ht := FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop A
    (‖(d : ℂ)‖ ^ f.natDegree * c) 1
  obtain ⟨m, hm⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes
    (m + (f.eval 0).natAbs + (d * a).natAbs + 1)
  obtain ⟨n, hn, g, hg, herr⟩ := hc p (by omega) hp'
  let N := p * f.natDegree
  obtain ⟨b, hb⟩ := hint g N (hg.trans (Nat.sub_le _ _))
  have hf' : f ≠ 0 := fun h => hf (by rw [h, eval_zero])
  let e := fun i => (n : ℂ) * Complex.exp (x i) - (p : ℂ) * aeval (x i) g
  have hsum : ‖∑ i ∈ s, (w i : ℂ) * e i‖ ≤ A * (c ^ p / ((p - 1).factorial : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    unfold A
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have h := herr (mem_aroots.mpr ⟨hf', hroot i hi⟩)
    rw [zsmul_eq_mul, nsmul_eq_mul] at h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have heq : (d : ℂ) ^ N * ∑ i ∈ s, (w i : ℂ) * e i =
      (d : ℂ) ^ N * n * a - (p : ℂ) * b := by
    rw [← he, ← hb]
    simp only [e, mul_sum, sum_sub_distrib, mul_sub]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hlow := integer_gap (b := b) hp' (mul_ne_zero hd ha) (by omega) hn N
  rw [← heq, norm_mul] at hlow
  apply (not_lt_of_ge (hlow.trans (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))))
  rw [norm_pow, show N = _ from Nat.mul_comm p f.natDegree, pow_mul]
  have H := hm p (by omega)
  simp only [mul_pow] at H
  convert H using 1
  ring

end DkMath.Schanuel
