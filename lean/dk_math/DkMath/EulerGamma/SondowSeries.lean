/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.EulerGamma.SondowMoments
import DkMath.EulerGamma.Criterion
import Mathlib.Data.Nat.Choose.Vandermonde

#print "file: DkMath.EulerGamma.SondowSeries"

/-! # Sondow の対角・非対角の有限和と極限 -/
noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology

def logWindow (a d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range d, log ((a : ℝ) + j + 1)

private theorem sum_shift_difference (f : ℕ → ℝ) (N d : ℕ) :
    (∑ k ∈ Finset.range N, (f (k + d) - f k)) =
      ∑ j ∈ Finset.range d, (f (N + j) - f j) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have h₁ := Finset.sum_range_add f d N
  have h₂ := Finset.sum_range_add f N d
  rw [Nat.add_comm d N] at h₁
  simp only [Nat.add_comm] at h₁ h₂ ⊢
  linarith

private theorem log_shift_tendsto (a : ℕ) :
    Tendsto (fun N : ℕ => log ((N : ℝ) + a + 1) - log ((N : ℝ) + 1)) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := (tendsto_log_comp_add_sub_log (a : ℝ)).comp ht
  apply h.congr'
  exact Eventually.of_forall fun N => by dsimp [Function.comp_def]; ring_nf

theorem rationalIntegralValue_comm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rationalIntegralValue a b = rationalIntegralValue b a := by
  rw [← (rationalKernel_integral ha hb).2, ← (rationalKernel_integral hb ha).2]
  simp only [rationalKernel, mul_comm]

def pairPartial (a b N : ℕ) : ℝ :=
  (∑ k ∈ Finset.range N, rationalIntegralValue ((a : ℝ) + k + 1) ((b : ℝ) + k + 1)) -
    log ((N : ℝ) + 1)

def offDiagonalLog (a b : ℕ) : ℝ :=
  if a = b then 0 else logWindow (min a b) (max a b - min a b) / ((max a b - min a b : ℕ) : ℝ)

def pairLimit (a b : ℕ) : ℝ :=
  (if a = b then eulerMascheroniConstant - (harmonic a : ℝ) else 0) - offDiagonalLog a b

theorem pairPartial_comm (a b N : ℕ) : pairPartial a b N = pairPartial b a N := by
  unfold pairPartial
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact rationalIntegralValue_comm (by positivity) (by positivity)

theorem pairLimit_comm (a b : ℕ) : pairLimit a b = pairLimit b a := by
  by_cases h : a = b
  · subst b; rfl
  · simp [pairLimit, offDiagonalLog, h, Ne.symm h, min_comm, max_comm]

/-- 対角成分は調和数近似そのものになる。 -/
theorem pairPartial_diag_tendsto (a : ℕ) :
    Tendsto (pairPartial a a) atTop (𝓝 (eulerMascheroniConstant - harmonic a)) := by
  have ha : Tendsto (fun N : ℕ => (harmonic (N + a) : ℝ) - log ((N : ℝ) + a + 1))
      atTop (𝓝 eulerMascheroniConstant) := by
    have h := tendsto_harmonic_sub_log_add_one.comp (tendsto_add_atTop_nat a)
    simpa only [Function.comp_def, Nat.cast_add] using h
  have h := (ha.add (log_shift_tendsto a)).sub_const (harmonic a : ℝ)
  rw [add_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun N => by
    dsimp only [pairPartial, rationalIntegralValue]
    simp only [ite_true]
    have he : (∑ k ∈ Finset.range N, 1 / ((a : ℝ) + k + 1)) =
        (harmonic (a + N) : ℝ) - harmonic a := by
      rw [harmonic, harmonic, Rat.cast_sum, Rat.cast_sum, Finset.sum_range_add]
      simp only [Rat.cast_inv, add_sub_cancel_left, Nat.cast_add, Nat.cast_one]
      apply Finset.sum_congr rfl
      intro k _
      rw [one_div]
      push_cast
      rfl
    rw [he, Nat.add_comm a N]
    ring

private theorem pairPartial_lt_tendsto {a b : ℕ} (hab : a < b) :
    Tendsto (pairPartial a b) atTop (𝓝 (-logWindow a (b - a) / ((b - a : ℕ) : ℝ))) := by
  let d := b - a
  have hd : 0 < d := Nat.sub_pos_of_lt hab
  have he : b = a + d := (Nat.add_sub_of_le hab.le).symm
  have hdiv : (d : ℝ) ≠ 0 := by positivity
  have hterm (k : ℕ) :
      rationalIntegralValue ((a : ℝ) + k + 1) ((b : ℝ) + k + 1) =
      (log ((a : ℝ) + (k + d : ℕ) + 1) - log ((a : ℝ) + k + 1)) / d := by
    have hbr : (b : ℝ) = (a : ℝ) + d := by exact_mod_cast he
    rw [hbr]
    have hne : (a : ℝ) + k + 1 ≠ (a : ℝ) + d + k + 1 := by
      have : (0 : ℝ) < d := by positivity
      linarith
    rw [rationalIntegralValue]
    push_cast
    simp only [hne, ite_false]
    rw [log_div (by positivity) (by positivity)]
    congr 1 <;> ring_nf
  have hsum (N : ℕ) :
      pairPartial a b N =
        (∑ j ∈ Finset.range d, (log ((N : ℝ) + (a + j : ℕ) + 1) -
          log ((N : ℝ) + 1))) / d - logWindow a d / d := by
    simp_rw [pairPartial, hterm, ← Finset.sum_div]
    have h := sum_shift_difference (fun k => log ((a : ℝ) + k + 1)) N d
    rw [h, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const]
    simp only [logWindow, Finset.card_range, nsmul_eq_mul, Nat.cast_add]
    have heq : (∑ j ∈ Finset.range d, log ((a : ℝ) + (N + j : ℕ) + 1)) =
        ∑ j ∈ Finset.range d, log ((N : ℝ) + (a + j : ℕ) + 1) := by
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      congr 1
      ring
    push_cast at heq
    rw [heq]
    field_simp
    ring
  have ht : Tendsto (fun N : ℕ =>
      ∑ j ∈ Finset.range d, (log ((N : ℝ) + (a + j : ℕ) + 1) - log ((N : ℝ) + 1))) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range d) (fun j _ => log_shift_tendsto (a + j))
    simpa only [Finset.sum_const_zero] using h
  have hh := (ht.div_const (d : ℝ)).sub_const (logWindow a d / (d : ℝ))
  simp only [zero_div, zero_sub] at hh
  rw [neg_div]
  exact hh.congr' (Eventually.of_forall fun N => (hsum N).symm)

theorem pairPartial_tendsto (a b : ℕ) :
    Tendsto (pairPartial a b) atTop (𝓝 (pairLimit a b)) := by
  rcases lt_trichotomy a b with h | rfl | h
  · simpa only [pairLimit, offDiagonalLog, h.ne, ite_false, min_eq_left h.le, max_eq_right h.le,
      zero_sub, neg_div] using pairPartial_lt_tendsto h
  · simpa [pairLimit, offDiagonalLog] using pairPartial_diag_tendsto a
  · have he : pairPartial a b = pairPartial b a := by ext N; exact pairPartial_comm a b N
    rw [he, pairLimit_comm]
    simpa only [pairLimit, offDiagonalLog, h.ne, ite_false, min_eq_left h.le, max_eq_right h.le,
      zero_sub, neg_div] using pairPartial_lt_tendsto h

private theorem signedChoose_sum_zero {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range (n + 1), signedChoose n i = 0 := by
  simpa only [one_pow, mul_one, sub_self, zero_pow hn.ne'] using (signed_binomial n 1).symm

theorem sondow_eq_pairLimits (n : ℕ) (hn : 0 < n) :
    sondow n = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (signedChoose n i * signedChoose n j) * pairLimit (n + i) (n + j) := by
  have ht : Tendsto (fun N => ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (signedChoose n i * signedChoose n j) * pairPartial (n + i) (n + j) N)
        atTop (𝓝 (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (signedChoose n i * signedChoose n j) * pairLimit (n + i) (n + j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (pairPartial_tendsto (n + i) (n + j)).const_mul _
  have he (N : ℕ) :
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (signedChoose n i * signedChoose n j) * pairPartial (n + i) (n + j) N) =
        ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (signedChoose n i * signedChoose n j) *
            rationalIntegralValue ((n + k + i : ℕ) + 1) ((n + k + j : ℕ) + 1) := by
    simp_rw [pairPartial, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    have hz : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        signedChoose n i * signedChoose n j * log ((N : ℝ) + 1)) = 0 := by
      calc
        _ = (∑ i ∈ Finset.range (n + 1), signedChoose n i *
            ((∑ j ∈ Finset.range (n + 1), signedChoose n j) * log ((N : ℝ) + 1))) := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        _ = 0 := by simp [signedChoose_sum_zero hn]
    rw [hz, sub_zero, Finset.sum_comm (s := Finset.range N)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring_nf
  exact tendsto_nhds_unique (sondow_finite_log_sum_tendsto n hn)
    (ht.congr' (Eventually.of_forall he))

def alternativeLog (n : ℕ) : ℝ :=
  -(∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    (signedChoose n i * signedChoose n j) * offDiagonalLog (n + i) (n + j))

/-- 積分の線形形式表示。対数係数はまず符号付き二項和の形で得る。 -/
theorem sondow_eq_alternative (n : ℕ) (hn : 0 < n) :
    sondow n = n.centralBinom * eulerMascheroniConstant +
      alternativeLog n - harmonicForm n := by
  rw [sondow_eq_pairLimits n hn, alternativeLog]
  simp_rw [pairLimit, mul_sub, Finset.sum_sub_distrib]
  have hdiag :
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        signedChoose n i * signedChoose n j *
          (if n + i = n + j then eulerMascheroniConstant - (harmonic (n + i) : ℝ) else 0)) =
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ)^2 * (eulerMascheroniConstant - harmonic (n + i))) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
      have hsq : signedChoose n i * signedChoose n i = (n.choose i : ℝ)^2 := by
        unfold signedChoose
        rw [show (-1 : ℝ) ^ i * (n.choose i : ℝ) *
          ((-1 : ℝ) ^ i * (n.choose i : ℝ)) =
            ((-1 : ℝ) ^ i)^2 * (n.choose i : ℝ)^2 by ring,
          ← pow_mul, mul_comm i 2, pow_mul]
        norm_num
      rw [hsq]
    · intro j _ hj
      simp [Ne.symm hj]
    · exact fun h => (h hi).elim
  rw [hdiag]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hcentral : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)^2) = n.centralBinom := by
    exact_mod_cast Nat.sum_range_choose_sq n
  rw [hcentral]
  have hh : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)^2 * harmonic (n + i)) =
      (harmonicForm n : ℝ) := by simp [harmonicForm, Rat.cast_sum]
  rw [hh]
  ring

/-- SondowIdentity に必要な残りの入力を、有限二項係数の対数恒等式に分離する。 -/
theorem sondowIdentity_iff_alternativeLog (n : ℕ) (hn : 0 < n) :
    SondowIdentity n ↔ alternativeLog n = log (sondowProduct n) / Nat.lcmUpto (2 * n) := by
  rw [SondowIdentity, sondow_eq_alternative n hn]
  constructor <;> intro h <;> linarith

end DkMath.EulerGamma
