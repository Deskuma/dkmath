/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.EulerGamma.SondowSeries

#print "file: DkMath.EulerGamma.SondowPascal"

/-! # Sondow の対数係数を整理する Pascal 行の片側和 -/
noncomputable section
namespace DkMath.EulerGamma
open Finset

/-- 原論文 Lemma 11 の上側の交代二項和。 -/
def upperChoose (n k : ℕ) : ℝ :=
  ∑ j ∈ range (n - k), (-1 : ℝ)^j * (n.choose (k + j + 1) : ℝ) / ((j : ℝ) + 1)

private theorem alternating_choose_div (n : ℕ) :
    (∑ j ∈ range (n + 1), (-1 : ℝ)^j * (n.choose j : ℝ) / ((j : ℝ) + 1)) =
      1 / ((n : ℝ) + 1) := by
  have h : ∑ j ∈ range (n + 1 + 1), signedChoose (n + 1) j = 0 := by
    simpa [zero_pow] using (signed_binomial (n + 1) 1).symm
  rw [sum_range_succ', show signedChoose (n + 1) 0 = 1 by simp [signedChoose]] at h
  have hterm (j : ℕ) :
      ((n : ℝ) + 1) * ((-1 : ℝ)^j * (n.choose j : ℝ) / ((j : ℝ) + 1)) =
        -signedChoose (n + 1) (j + 1) := by
    have he : ((n : ℝ) + 1) * (n.choose j : ℝ) =
        ((n + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n j
    rw [signedChoose, pow_succ]
    calc
      _ = (-1 : ℝ)^j * (((n : ℝ) + 1) * (n.choose j : ℝ)) / (j + 1) := by ring
      _ = _ := by rw [he]; field_simp
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm, Finset.mul_sum]
  simp_rw [hterm, sum_neg_distrib]
  linarith

private theorem upperChoose_zero_succ (n : ℕ) :
    upperChoose (n + 1) 0 = upperChoose n 0 + 1 / ((n : ℝ) + 1) := by
  simp only [upperChoose, Nat.sub_zero, zero_add, Nat.choose_succ_succ, Nat.cast_add, mul_add,
    add_div, sum_add_distrib]
  rw [alternating_choose_div, sum_range_succ]
  simp [add_comm]

private theorem upperChoose_succ_succ {n k : ℕ} (hk : k < n) :
    upperChoose (n + 1) (k + 1) = upperChoose n k + upperChoose n (k + 1) := by
  unfold upperChoose
  rw [Nat.add_sub_add_right, show n - k = (n - (k + 1)) + 1 by omega]
  have he (j : ℕ) : (n + 1).choose (k + 1 + j + 1) =
      n.choose (k + j + 1) + n.choose (k + 1 + j + 1) := by
    rw [show k + 1 + j + 1 = (k + j + 1) + 1 by omega, Nat.choose_succ_succ]
  simp_rw [he, Nat.cast_add, mul_add, add_div, sum_add_distrib]
  rw [sum_range_succ (f := fun j => (-1 : ℝ)^j * (n.choose (k + 1 + j + 1) : ℝ) / (j + 1))]
  have ht : n < k + 1 + (n - (k + 1)) + 1 := by omega
  rw [Nat.choose_eq_zero_of_lt ht]
  simp

/-- Lemma 11 の上側。調和数の差が Pascal 行の交代和を評価する。 -/
theorem upperChoose_eq (n k : ℕ) (hk : k ≤ n) :
    upperChoose n k = (n.choose k : ℝ) * ((harmonic n : ℝ) - harmonic k) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp [upperChoose]
  | succ n ih =>
    by_cases he : k = n + 1
    · subst k; simp [upperChoose]
    obtain _ | k := k
    · rw [upperChoose_zero_succ, ih 0 (Nat.zero_le _), harmonic_succ]
      push_cast
      simp [one_div]
    · have hk' : k < n := by omega
      rw [upperChoose_succ_succ hk', ih k hk'.le, ih (k + 1) (by omega),
        Nat.choose_succ_succ]
      have h := Nat.choose_succ_right_eq n k
      have hc : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
          (n.choose k : ℝ) * ((n : ℝ) - k) := by
        exact_mod_cast (show (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
          (n.choose k : ℝ) * ((n : ℝ) - k) by
            rw [← Nat.cast_sub hk'.le]
            exact_mod_cast h)
      rw [harmonic_succ n, harmonic_succ k]
      push_cast
      have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
      have hk'' : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      nlinarith [hc]

/-- Lemma 11 の下側。反射した Pascal 行で上側の恒等式を再利用する。 -/
def lowerChoose (n k : ℕ) : ℝ :=
  ∑ j ∈ range k, (-1 : ℝ)^j * (n.choose (k - (j + 1)) : ℝ) / ((j : ℝ) + 1)

theorem lowerChoose_eq (n k : ℕ) (hk : k ≤ n) :
    lowerChoose n k = (n.choose k : ℝ) * ((harmonic n : ℝ) - harmonic (n - k)) := by
  have he : lowerChoose n k = upperChoose n (n - k) := by
    rw [lowerChoose, upperChoose, show n - (n - k) = k by omega]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hc : n - (k - (j + 1)) = n - k + j + 1 := by omega
    rw [← hc, Nat.choose_symm (by omega : k - (j + 1) ≤ n)]
  rw [he, upperChoose_eq n (n - k) (Nat.sub_le _ _), Nat.choose_symm hk]

/-- 符号付き二項係数の二点間の項。i < j の領域で使う。 -/
def crossTerm (n i j : ℕ) : ℝ :=
  (-1 : ℝ)^(j - i - 1) * (n.choose i : ℝ) * n.choose j / ((j - i : ℕ) : ℝ)

theorem crossTerm_eq_signed (n i j : ℕ) (hij : i < j) :
    crossTerm n i j = -(signedChoose n i * signedChoose n j) / ((j - i : ℕ) : ℝ) := by
  unfold crossTerm signedChoose
  have hpow : (-1 : ℝ)^i * (-1 : ℝ)^j = -((-1 : ℝ)^(j - i - 1)) := by
    rw [← pow_add, show i + j = 2 * i + (j - i - 1) + 1 by omega, pow_succ,
      pow_add, pow_mul]
    norm_num
  congr 1
  calc
    _ = -(((-1 : ℝ)^i * (-1 : ℝ)^j) * n.choose i * n.choose j) := by rw [hpow]; ring
    _ = _ := by ring

def crossChoose (n k : ℕ) : ℝ :=
  ∑ i ∈ range k, ∑ j ∈ Ico k (n + 1), crossTerm n i j

private theorem cross_right (n k : ℕ) (_hk : k ≤ n) :
    (∑ j ∈ Ico (k + 1) (n + 1), crossTerm n k j) =
      (n.choose k : ℝ) * upperChoose n k := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_add_right, upperChoose, mul_sum]
  apply sum_congr rfl
  intro j _
  unfold crossTerm
  rw [show k + 1 + j - k = j + 1 by omega, Nat.add_sub_cancel,
    show k + 1 + j = k + j + 1 by omega, Nat.cast_add, Nat.cast_one]
  ring

private theorem cross_left (n k : ℕ) :
    (∑ i ∈ range k, crossTerm n i k) = (n.choose k : ℝ) * lowerChoose n k := by
  rw [← sum_range_reflect (fun i => crossTerm n i k), lowerChoose, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  unfold crossTerm
  rw [show k - (k - 1 - j) = j + 1 by omega, Nat.add_sub_cancel,
    show k - 1 - j = k - (j + 1) by omega, Nat.cast_add, Nat.cast_one]
  ring

theorem crossChoose_succ (n k : ℕ) (hk : k ≤ n) :
    crossChoose n (k + 1) - crossChoose n k =
      (n.choose k : ℝ)^2 * ((harmonic (n - k) : ℝ) - harmonic k) := by
  have hsplit (i : ℕ) :
      (∑ j ∈ Ico k (n + 1), crossTerm n i j) =
        crossTerm n i k + ∑ j ∈ Ico (k + 1) (n + 1), crossTerm n i j := by
    rw [sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hk)]
  rw [crossChoose, crossChoose, sum_range_succ]
  simp_rw [hsplit, sum_add_distrib]
  rw [cross_right n k hk, cross_left n k, upperChoose_eq n k hk, lowerChoose_eq n k hk]
  ring

/-- Proposition 10 の有限和。最初の k 個の差分で対数係数が決まる。 -/
theorem crossChoose_eq_prefix (n k : ℕ) (hk : k ≤ n + 1) :
    crossChoose n k =
      ∑ i ∈ range k, (n.choose i : ℝ)^2 * ((harmonic (n - i) : ℝ) - harmonic i) := by
  induction k with
  | zero => simp [crossChoose]
  | succ k ih =>
    rw [sum_range_succ, ← ih (by omega)]
    have h := crossChoose_succ n k (by omega)
    linarith

def rowDifference (n i : ℕ) : ℝ :=
  (n.choose i : ℝ)^2 * ((harmonic (n - i) : ℝ) - harmonic i)

theorem rowDifference_reflect (n i : ℕ) (hi : i ≤ n) :
    rowDifference n (n - i) = -rowDifference n i := by
  rw [rowDifference, rowDifference, Nat.choose_symm hi, show n - (n - i) = i by omega]
  ring

theorem rowDifference_sum_zero (n : ℕ) :
    ∑ i ∈ range (n + 1), rowDifference n i = 0 := by
  have h := sum_range_reflect (rowDifference n) (n + 1)
  have he : (∑ i ∈ range (n + 1), rowDifference n (n + 1 - 1 - i)) =
      -(∑ i ∈ range (n + 1), rowDifference n i) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    simpa only [Nat.add_sub_cancel] using rowDifference_reflect n i (by simpa using mem_range.mp hi)
  rw [he] at h
  linarith

theorem rowDifference_prefix_reflect (n k : ℕ) (hk : k ≤ n + 1) :
    (∑ i ∈ range k, rowDifference n i) =
      ∑ i ∈ range (n + 1 - k), rowDifference n i := by
  let d := n + 1 - k
  have h : k + d = n + 1 := Nat.add_sub_of_le hk
  have hsplit := sum_range_add (rowDifference n) k d
  rw [h, rowDifference_sum_zero] at hsplit
  have htail : (∑ i ∈ range d, rowDifference n (k + i)) =
      -(∑ i ∈ range d, rowDifference n i) := by
    rw [← sum_range_reflect (fun i => rowDifference n (k + i)), ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have he : k + (d - 1 - i) = n - i := by omega
    rw [he, rowDifference_reflect n i (by omega)]
  rw [htail] at hsplit
  linarith

theorem crossChoose_eq_min (n k : ℕ) (hk : k ≤ n + 1) :
    crossChoose n k = ∑ i ∈ range (min k (n + 1 - k)), rowDifference n i := by
  rw [crossChoose_eq_prefix n k hk]
  change (∑ i ∈ range k, rowDifference n i) = _
  by_cases he : k ≤ n + 1 - k
  · rw [min_eq_left he]
  · rw [min_eq_right (by omega)]
    exact rowDifference_prefix_reflect n k hk

private theorem harmonic_diff_sum (a b : ℕ) (hab : a ≤ b) :
    (∑ j ∈ Icc (a + 1) b, 1 / (j : ℝ)) = (harmonic b : ℝ) - harmonic a := by
  have h : Icc (a + 1) b = Ico (a + 1) (b + 1) := by
    ext j
    simp only [mem_Icc, mem_Ico]
    omega
  rw [h, sum_Ico_eq_sum_range, Nat.add_sub_add_right]
  have he := sum_range_add (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) a (b - a)
  rw [Nat.add_sub_of_le hab] at he
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] at *
  push_cast at he ⊢
  simp only [add_right_comm (a : ℝ) 1]
  linarith

/-- 整数積 S の対数係数を Pascal 行の横断和として読む。 -/
theorem sondowLog_eq_cross (n : ℕ) :
    Real.log (sondowProduct n) / Nat.lcmUpto (2 * n) =
      2 * ∑ k ∈ Icc 1 n, crossChoose n k * Real.log ((n : ℝ) + k) := by
  rw [log_sondowProduct, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_Icc.mp hk
  rw [crossChoose_eq_min n k (by omega),
    show min (k - 1) (n - k) + 1 = min k (n + 1 - k) by omega]
  rw [mul_comm (∑ _ ∈ _, _), Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hle : i ≤ n - i := by omega
  have h :
      (∑ j ∈ Icc (i + 1) (n - i), 2 * (n.choose i : ℝ)^2 *
        Real.log ((n : ℝ) + k) / j) =
      (2 * (n.choose i : ℝ)^2 * Real.log ((n : ℝ) + k)) *
        ((harmonic (n - i) : ℝ) - harmonic i) := by
    rw [← harmonic_diff_sum i (n - i) hle, Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [h, rowDifference]
  ring

private def crossLogTerm (n k i j : ℕ) : ℝ :=
  if i < k ∧ k ≤ j then crossTerm n i j * Real.log ((n : ℝ) + k) else 0

private theorem pairLog_eq_cross_lt (n i j : ℕ) (hij : i < j) (hj : j ≤ n) :
    -(signedChoose n i * signedChoose n j) * offDiagonalLog (n + i) (n + j) =
      ∑ k ∈ Icc 1 n, crossLogTerm n k i j := by
  have hfilter : (Icc 1 n).filter (fun k => i < k ∧ k ≤ j) = Ico (i + 1) (j + 1) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_Ico]
    omega
  have hwindow : (∑ k ∈ Ico (i + 1) (j + 1), Real.log ((n : ℝ) + k)) =
      logWindow (n + i) (j - i) := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_add_right, logWindow]
    apply sum_congr rfl
    intro k _
    push_cast
    congr 1
    ring
  unfold crossLogTerm
  rw [← sum_filter, hfilter, ← mul_sum, hwindow, crossTerm_eq_signed n i j hij]
  unfold offDiagonalLog
  simp only [show n + i ≠ n + j by omega, ite_false,
    min_eq_left (by omega : n + i ≤ n + j), max_eq_right (by omega : n + i ≤ n + j),
    Nat.add_sub_add_left]
  ring

private theorem pairLog_eq_cross (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    -(signedChoose n i * signedChoose n j) * offDiagonalLog (n + i) (n + j) =
      ∑ k ∈ Icc 1 n, (crossLogTerm n k i j + crossLogTerm n k j i) := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [sum_add_distrib, ← pairLog_eq_cross_lt n i j h hj]
    have hz : ∑ k ∈ Icc 1 n, crossLogTerm n k j i = 0 := by
      apply sum_eq_zero
      intro k _
      simp [crossLogTerm, show ¬(j < k ∧ k ≤ i) by omega]
    rw [hz, add_zero]
  · simp [offDiagonalLog, crossLogTerm, show ∀ k : ℕ, ¬(i < k ∧ k ≤ i) by omega]
  · have he : offDiagonalLog (n + i) (n + j) = offDiagonalLog (n + j) (n + i) := by
      simp [offDiagonalLog, eq_comm, min_comm, max_comm]
    rw [he, mul_comm (signedChoose n i), pairLog_eq_cross_lt n j i h hi, sum_add_distrib]
    have hz : ∑ k ∈ Icc 1 n, crossLogTerm n k i j = 0 := by
      apply sum_eq_zero
      intro k _
      simp [crossLogTerm, show ¬(i < k ∧ k ≤ j) by omega]
    rw [hz, zero_add]

private theorem crossLog_sum (n k : ℕ) (hk : k ≤ n + 1) :
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), crossLogTerm n k i j) =
      crossChoose n k * Real.log ((n : ℝ) + k) := by
  have ho : (range (n + 1)).filter (fun i => i < k) = range k := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  have hi : (range (n + 1)).filter (fun j => k ≤ j) = Ico k (n + 1) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  calc
    _ = ∑ i ∈ range (n + 1), if i < k then
        ∑ j ∈ range (n + 1), if k ≤ j then crossTerm n i j * Real.log ((n : ℝ) + k) else 0
        else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases he : i < k <;> simp [crossLogTerm, he]
    _ = ∑ i ∈ range k, ∑ j ∈ Ico k (n + 1), crossTerm n i j * Real.log ((n : ℝ) + k) := by
      rw [← sum_filter, ho]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter, hi]
    _ = _ := by simp only [crossChoose, sum_mul]

theorem alternativeLog_eq_cross (n : ℕ) :
    alternativeLog n = 2 * ∑ k ∈ Icc 1 n, crossChoose n k * Real.log ((n : ℝ) + k) := by
  calc
    _ = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      -(signedChoose n i * signedChoose n j) * offDiagonalLog (n + i) (n + j) := by
      simp only [alternativeLog, ← sum_neg_distrib, neg_mul]
    _ = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), ∑ k ∈ Icc 1 n,
        (crossLogTerm n k i j + crossLogTerm n k j i) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      exact pairLog_eq_cross n i j (by simpa using mem_range.mp hi) (by simpa using mem_range.mp hj)
    _ = ∑ k ∈ Icc 1 n, ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        (crossLogTerm n k i j + crossLogTerm n k j i) := by
      rw [sum_comm (s := Icc 1 n)]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      have hk' := mem_Icc.mp hk
      simp_rw [sum_add_distrib]
      have he : (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), crossLogTerm n k j i) =
          ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), crossLogTerm n k i j := sum_comm
      rw [he, crossLog_sum n k (by omega)]
      ring

/-- 原論文 Proposition 10 と積分評価を結び、SondowIdentity を仮定なしで証明。 -/
theorem sondowIdentity_proved (n : ℕ) (hn : 0 < n) : SondowIdentity n := by
  apply (sondowIdentity_iff_alternativeLog n hn).mpr
  rw [alternativeLog_eq_cross, sondowLog_eq_cross]

end DkMath.EulerGamma
