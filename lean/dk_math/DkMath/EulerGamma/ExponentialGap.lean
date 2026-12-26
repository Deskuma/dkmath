/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.Kernel
import DkMath.Lib.Cosmic.IntrinsicEBridge
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! # 指数の有限近似と調和残差 -/

noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology DkMath.CosmicFormula

/-- u は指数の変形パラメータ。単位換算とは別に扱う。 -/
def expApprox (u : ℝ) (n : ℕ) : ℝ := (1 + u / n) ^ n

def exponentialGap (u : ℝ) (n : ℕ) : ℝ := u / n - log (1 + u / n)

def gammaDeformation (u : ℝ) : ℝ := ∑' i : ℕ, exponentialGap u (i + 1)

theorem expApprox_tendsto (u : ℝ) : Tendsto (expApprox u) atTop (𝓝 (exp u)) :=
  Real.tendsto_one_add_div_pow_exp u

theorem expApprox_one (n : ℕ) : expApprox 1 n = cosmicExp n := rfl

theorem exponentialGap_log_ratio {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : 0 < n) :
    exponentialGap u n = (1 / (n : ℝ)) * log (exp u / expApprox u n) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 < 1 + u / (n : ℝ) := by positivity
  rw [exponentialGap, expApprox, log_div (exp_pos u).ne' (pow_pos hb _).ne', log_exp, log_pow]
  field_simp

theorem exponentialGap_one (i : ℕ) : exponentialGap 1 (i + 1) = localGap ((i : ℝ) + 1) := by
  unfold exponentialGap localGap DynamicHarmonic.logGap DynamicHarmonic.ratio
  push_cast
  rw [add_div, div_self (by positivity)]

theorem localGap_log_intrinsicE (i : ℕ) :
    localGap ((i : ℝ) + 1) = (1 / ((i : ℝ) + 1)) * log (intrinsicE / cosmicExp (i + 1)) := by
  rw [← exponentialGap_one, exponentialGap_log_ratio zero_le_one (Nat.succ_pos _),
    expApprox_one, intrinsicE_eq_exp_one, Nat.cast_succ]

theorem localGap_log_normalizedGNQ (i : ℕ) :
    localGap ((i : ℝ) + 1) = (1 / ((i : ℝ) + 1)) *
      log (intrinsicE / (↑(normalizedGNQ (i + 1)) + 1 / ((i : ℝ) + 1) ^ (i + 1))) := by
  have h := normalizedGNQ_eq_sub (i + 1)
  have h' := congrArg (fun q : ℚ => (q : ℝ)) h
  push_cast at h'
  rw [cosmicExpQ_cast] at h'
  rw [localGap_log_intrinsicE, h', sub_add_cancel]

theorem gamma_hasSum_log_intrinsicE :
    HasSum (fun i : ℕ => (1 / ((i : ℝ) + 1)) * log (intrinsicE / cosmicExp (i + 1)))
      eulerMascheroniConstant := by
  simpa only [Nat.cast_succ, ← localGap_log_intrinsicE] using localGap_hasSum

theorem exp_gamma_hasProd_intrinsicE :
    HasProd (fun i : ℕ => (intrinsicE / cosmicExp (i + 1)) ^ (1 / ((i : ℝ) + 1)))
      (exp eulerMascheroniConstant) := by
  apply gamma_hasSum_log_intrinsicE.rexp.congr
  intro s
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [Function.comp_apply]
  rw [rpow_def_of_pos (div_pos (by rw [intrinsicE_eq_exp_one]; positivity) (by unfold cosmicExp; positivity)),
    mul_comm]

theorem gammaDeformation_one : gammaDeformation 1 = eulerMascheroniConstant := by
  simpa only [gammaDeformation, exponentialGap_one, Nat.cast_succ] using localGap_hasSum.tsum_eq

@[simp] theorem gammaDeformation_zero : gammaDeformation 0 = 0 := by
  simp [gammaDeformation, exponentialGap]

private theorem sum_log_increment {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ∑ i ∈ Finset.range n, log (1 + u / ((i : ℝ) + 1)) =
      (∑ i ∈ Finset.range (n + 1), log (u + i)) - log u - log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := n + 1),
      Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    have h : 1 + u / ((n : ℝ) + 1) = (u + ((n : ℝ) + 1)) / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [h, log_div (by positivity) (by positivity), Nat.cast_succ]
    ring

theorem gammaDeformation_hasSum {u : ℝ} (hu : 0 < u) :
    HasSum (fun i : ℕ => exponentialGap u (i + 1))
      (u * eulerMascheroniConstant + log (Gamma (1 + u))) := by
  have hn i : 0 ≤ exponentialGap u (i + 1) := by
    unfold exponentialGap
    have h := log_le_sub_one_of_pos (show 0 < 1 + u / ((i + 1 : ℕ) : ℝ) by positivity)
    linarith
  apply (hasSum_iff_tendsto_nat_of_nonneg hn _).2
  have hΓ : log (Gamma (1 + u)) = log (Gamma u) + log u := by
    rw [add_comm 1 u, Gamma_add_one hu.ne', log_mul hu.ne' (Gamma_pos_of_pos hu).ne', add_comm]
  rw [hΓ, ← add_assoc]
  apply ((tendsto_harmonic_sub_log.const_mul u).add
    (BohrMollerup.tendsto_log_gamma hu)).add_const (log u) |>.congr
  intro n
  simp only [exponentialGap, Nat.cast_succ, Finset.sum_sub_distrib, sum_log_increment hu,
    BohrMollerup.logGammaSeq]
  have hh : (harmonic n : ℝ) = ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1)) := by
    simp [harmonic, Rat.cast_sum, one_div]
  rw [hh, mul_sub, Finset.mul_sum]
  simp_rw [mul_one_div]
  ring

theorem gammaDeformation_eq {u : ℝ} (hu : 0 < u) :
    gammaDeformation u = u * eulerMascheroniConstant + log (Gamma (1 + u)) :=
  (gammaDeformation_hasSum hu).tsum_eq

theorem gammaDeformation_nat (n : ℕ) :
    gammaDeformation (n : ℝ) = (n : ℝ) * eulerMascheroniConstant + log (n.factorial : ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [gammaDeformation_eq (by positivity), add_comm 1 (n.succ : ℝ), Gamma_nat_eq_factorial]

theorem gammaDeformation_succ (u : ℝ) (hu : 0 ≤ u) :
    gammaDeformation (u + 1) - gammaDeformation u =
      eulerMascheroniConstant + log (u + 1) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [gammaDeformation_one]
  rw [gammaDeformation_eq (by positivity : 0 < u + 1), gammaDeformation_eq hu,
    show 1 + (u + 1) = (1 + u) + 1 by ring, Gamma_add_one (by positivity),
    log_mul (by positivity) (Gamma_pos_of_pos (by positivity)).ne', add_comm 1 u]
  ring

theorem gammaDeformation_second_difference (u : ℝ) (hu : 0 ≤ u) :
    gammaDeformation (u + 2) - 2 * gammaDeformation (u + 1) + gammaDeformation u =
      log ((u + 2) / (u + 1)) := by
  rw [log_div (by positivity) (by positivity)]
  have h := gammaDeformation_succ u hu
  have h' := gammaDeformation_succ (u + 1) (by positivity)
  rw [show u + 1 + 1 = u + 2 by ring] at h'
  linarith

end DkMath.EulerGamma
