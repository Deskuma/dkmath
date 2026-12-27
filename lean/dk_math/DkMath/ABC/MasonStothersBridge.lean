/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import Mathlib.NumberTheory.FLT.MasonStothers

/-! Polynomial ABC via Mathlib's Mason–Stothers theorem and radical API.
The integer ABC conjecture is not assumed or proved here. -/

open Polynomial UniqueFactorizationMonoid UniqueFactorizationDomain EuclideanDomain

namespace DkMath.ABC.PolynomialBridge

variable {k : Type*} [Field k] [DecidableEq k]

omit [DecidableEq k] in
/-- Coprimality survives replacing the second addend by the sum. -/
theorem coprime_sum_left {A B C : k[X]} (hab : IsCoprime A B) (hs : A + B = C) :
    IsCoprime A C := by
  rw [← hs]
  simpa [add_comm] using hab.add_mul_left_right 1

omit [DecidableEq k] in
/-- The second addend is also coprime to the sum. -/
theorem coprime_sum_right {A B C : k[X]} (hab : IsCoprime A B) (hs : A + B = C) :
    IsCoprime B C := by
  rw [← hs]
  simpa using hab.symm.add_mul_left_right 1

/-- Additive form, retaining the derivative-zero alternative in every characteristic. -/
theorem mason_add {A B C : k[X]} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (hab : IsCoprime A B) (hs : A + B = C) :
    (A.natDegree + 1 ≤ (radical (A * B * C)).natDegree ∧
      B.natDegree + 1 ≤ (radical (A * B * C)).natDegree ∧
      C.natDegree + 1 ≤ (radical (A * B * C)).natDegree) ∨
      derivative A = 0 ∧ derivative B = 0 ∧ derivative C = 0 := by
  have h := Polynomial.abc ha hb (neg_ne_zero.mpr hc) hab (c := -C) (by rw [hs]; simp)
  simpa only [mul_neg, radical_neg, natDegree_neg, map_neg, neg_eq_zero] using h

/-- The nonzero derivative alternative yields a bound on the maximum degree. -/
theorem mason_add_max_of_derivative {A B C : k[X]} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (hab : IsCoprime A B) (hs : A + B = C)
    (hnd : derivative A ≠ 0 ∨ derivative B ≠ 0 ∨ derivative C ≠ 0) :
    max (max A.natDegree B.natDegree) C.natDegree + 1 ≤
      (radical (A * B * C)).natDegree := by
  rcases mason_add ha hb hc hab hs with h | h
  · omega
  · rcases hnd with hnd | hnd | hnd
    · exact (hnd h.1).elim
    · exact (hnd h.2.1).elim
    · exact (hnd h.2.2).elim

/-- In characteristic zero, a nonconstant coordinate excludes the degenerate branch. -/
theorem mason_add_max_of_nonconstant [CharZero k] {A B C : k[X]}
    (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (hab : IsCoprime A B) (hs : A + B = C)
    (hnc : 0 < max (max A.natDegree B.natDegree) C.natDegree) :
    max (max A.natDegree B.natDegree) C.natDegree + 1 ≤
      (radical (A * B * C)).natDegree := by
  apply mason_add_max_of_derivative ha hb hc hab hs
  by_contra h
  push Not at h
  have hA := Polynomial.derivative_eq_zero.mp h.1
  have hB := Polynomial.derivative_eq_zero.mp h.2.1
  have hC := Polynomial.derivative_eq_zero.mp h.2.2
  simp [hA, hB, hC] at hnc

/-- Degree of the normalized squarefree support. -/
noncomputable def supportDegree (P : k[X]) : ℕ := (radical P).natDegree

/-- Degree discarded by the normalized squarefree radical. -/
noncomputable def depthDegree (P : k[X]) : ℕ := (divRadical P).natDegree

/-- A signed degree difference: no truncated natural-number subtraction. -/
noncomputable def degreeGap (A B C P : k[X]) : ℤ :=
  (P.natDegree : ℤ) - supportDegree (A * B * C)

/-- Signed gap for the largest of the three degrees. -/
noncomputable def maxDegreeGap (A B C : k[X]) : ℤ :=
  (max (max A.natDegree B.natDegree) C.natDegree : ℤ) - supportDegree (A * B * C)

/-- Degree splits into support and multiplicity depth for nonzero polynomials. -/
theorem natDegree_eq_support_add_depth {P : k[X]} (hP : P ≠ 0) :
    P.natDegree = supportDegree P + depthDegree P := by
  unfold supportDegree depthDegree
  have h := Polynomial.natDegree_mul (radical_ne_zero (a := P)) (divRadical_ne_zero hP)
  rw [radical_mul_divRadical] at h
  exact h

/-- Coprime products have additive support degrees. -/
theorem supportDegree_mul {P Q : k[X]} (hPQ : IsCoprime P Q) :
    supportDegree (P * Q) = supportDegree P + supportDegree Q := by
  unfold supportDegree
  rw [radical_mul hPQ.isRelPrime]
  exact Polynomial.natDegree_mul radical_ne_zero radical_ne_zero

/-- Coprime nonzero products have additive depth degrees. -/
theorem depthDegree_mul {P Q : k[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPQ : IsCoprime P Q) : depthDegree (P * Q) = depthDegree P + depthDegree Q := by
  unfold depthDegree
  rw [divRadical_mul hPQ]
  exact Polynomial.natDegree_mul (divRadical_ne_zero hP) (divRadical_ne_zero hQ)

/-- The radical support of an additive coprime triple splits into three terms. -/
theorem supportDegree_triple {A B C : k[X]} (hab : IsCoprime A B) (hs : A + B = C) :
    supportDegree (A * B * C) = supportDegree A + supportDegree B + supportDegree C := by
  rw [supportDegree_mul ((coprime_sum_left hab hs).mul_left (coprime_sum_right hab hs)),
    supportDegree_mul hab]

/-- Output gap equals output depth less the support of the two inputs. -/
theorem degreeGap_output {A B C : k[X]} (hc : C ≠ 0)
    (hab : IsCoprime A B) (hs : A + B = C) :
    degreeGap A B C C = (depthDegree C : ℤ) - supportDegree A - supportDegree B := by
  unfold degreeGap
  rw [supportDegree_triple hab hs, natDegree_eq_support_add_depth hc]
  push_cast
  ring

/-- Mason–Stothers gives a negative maximum signed gap. -/
theorem maxDegreeGap_le_neg_one {A B C : k[X]} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (hab : IsCoprime A B) (hs : A + B = C)
    (hnd : derivative A ≠ 0 ∨ derivative B ≠ 0 ∨ derivative C ≠ 0) :
    maxDegreeGap A B C ≤ -1 := by
  have h := mason_add_max_of_derivative ha hb hc hab hs hnd
  unfold maxDegreeGap supportDegree
  omega

/-- Every individual coordinate has a negative signed gap. -/
theorem degreeGap_le_neg_one {A B C P : k[X]} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (hab : IsCoprime A B) (hs : A + B = C)
    (hnd : derivative A ≠ 0 ∨ derivative B ≠ 0 ∨ derivative C ≠ 0)
    (hP : P = A ∨ P = B ∨ P = C) : degreeGap A B C P ≤ -1 := by
  have h := mason_add_max_of_derivative ha hb hc hab hs hnd
  unfold degreeGap supportDegree
  rcases hP with rfl | rfl | rfl <;> omega

/-- Output multiplicity depth is strictly paid for by input support. -/
theorem output_depth_budget {A B C : k[X]} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (hab : IsCoprime A B) (hs : A + B = C)
    (hnd : derivative A ≠ 0 ∨ derivative B ≠ 0 ∨ derivative C ≠ 0) :
    depthDegree C + 1 ≤ supportDegree A + supportDegree B := by
  have hg := degreeGap_le_neg_one ha hb hc hab hs hnd (P := C) (Or.inr (Or.inr rfl))
  rw [degreeGap_output hc hab hs] at hg
  omega

/-- The first input depth is bounded by the support of the other two coordinates. -/
theorem first_depth_budget {A B C : k[X]} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (hab : IsCoprime A B) (hs : A + B = C)
    (hnd : derivative A ≠ 0 ∨ derivative B ≠ 0 ∨ derivative C ≠ 0) :
    depthDegree A + 1 ≤ supportDegree B + supportDegree C := by
  have hm := mason_add_max_of_derivative ha hb hc hab hs hnd
  have hsupp := supportDegree_triple hab hs
  have hA := natDegree_eq_support_add_depth ha
  change max (max A.natDegree B.natDegree) C.natDegree + 1 ≤ supportDegree (A * B * C) at hm
  omega

/-- The second input depth is bounded by the support of the other two coordinates. -/
theorem second_depth_budget {A B C : k[X]} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (hab : IsCoprime A B) (hs : A + B = C)
    (hnd : derivative A ≠ 0 ∨ derivative B ≠ 0 ∨ derivative C ≠ 0) :
    depthDegree B + 1 ≤ supportDegree A + supportDegree C := by
  have hm := mason_add_max_of_derivative ha hb hc hab hs hnd
  have hsupp := supportDegree_triple hab hs
  have hB := natDegree_eq_support_add_depth hb
  change max (max A.natDegree B.natDegree) C.natDegree + 1 ≤ supportDegree (A * B * C) at hm
  omega

omit [DecidableEq k] in
/-- Under A+B=C the two relevant Wronskians have the same orientation. -/
theorem wronskian_sum_right {A B C : k[X]} (hs : A + B = C) :
    wronskian A C = wronskian A B := by
  rw [← hs, wronskian_add_right, wronskian_self_eq_zero, zero_add]

omit [DecidableEq k] in
/-- The cyclic Wronskian also has the same orientation. -/
theorem wronskian_sum_left {A B C : k[X]} (hs : A + B = C) :
    wronskian C B = wronskian A B := by
  rw [← hs, wronskian_add_left, wronskian_self_eq_zero, add_zero]

/-- All three multiplicity depths divide the common Wronskian. -/
theorem divRadical_triple_dvd_wronskian {A B C : k[X]}
    (hab : IsCoprime A B) (hs : A + B = C) :
    divRadical (A * B * C) ∣ wronskian A B := by
  have hac := coprime_sum_left hab hs
  have hbc := coprime_sum_right hab hs
  have hA := divRadical_dvd_wronskian_left A B
  have hB := divRadical_dvd_wronskian_right A B
  have hC := divRadical_dvd_wronskian_right A C
  rw [wronskian_sum_right hs] at hC
  rw [divRadical_mul (hac.mul_left hbc), divRadical_mul hab]
  exact (hac.divRadical.mul_left hbc.divRadical).mul_dvd
    (hab.divRadical.mul_dvd hA hB) hC

/-- The combined depth is bounded by the degree of a nonzero Wronskian. -/
theorem depth_sum_le_wronskian {A B C : k[X]} (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (hab : IsCoprime A B) (hs : A + B = C) (hw : wronskian A B ≠ 0) :
    depthDegree A + depthDegree B + depthDegree C ≤ (wronskian A B).natDegree := by
  have hd := Polynomial.natDegree_le_of_dvd (divRadical_triple_dvd_wronskian hab hs) hw
  change depthDegree (A * B * C) ≤ _ at hd
  rw [depthDegree_mul (mul_ne_zero ha hb) hc
      ((coprime_sum_left hab hs).mul_left (coprime_sum_right hab hs)),
    depthDegree_mul ha hb hab] at hd
  exact hd

omit [DecidableEq k] in
/-- The strict Wronskian degree bound must retain the nonzero hypothesis. -/
theorem wronskian_degree_lt {A B : k[X]} (hw : wronskian A B ≠ 0) :
    (wronskian A B).natDegree < A.natDegree + B.natDegree :=
  Polynomial.natDegree_wronskian_lt_add hw

/-- The output depth budget derived directly from the Wronskian degree budget. -/
theorem output_depth_budget_of_wronskian {A B C : k[X]}
    (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (hab : IsCoprime A B) (hs : A + B = C) (hw : wronskian A B ≠ 0) :
    depthDegree C + 1 ≤ supportDegree A + supportDegree B := by
  have hdepth := depth_sum_le_wronskian ha hb hc hab hs hw
  have hW := wronskian_degree_lt hw
  have hA := natDegree_eq_support_add_depth ha
  have hB := natDegree_eq_support_add_depth hb
  omega

end DkMath.ABC.PolynomialBridge
