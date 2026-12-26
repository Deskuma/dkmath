/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.DHNT.Lattices
import DkMath.EulerGamma.Kernel
import DkMath.EulerGamma.NestedWindow

import DkMath.Lib.Cosmic.IntrinsicEBridge
import DkMath.EulerGamma.RadixReturn
import DkMath.EulerGamma.SondowTheorems
import DkMath.EulerGamma.FareyMultiplier
import DkMath.EulerGamma.ExponentialGap
import DkMath.EulerGamma.OddComponentLog
import DkMath.EulerGamma.LogThreeHalvesPade
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
/-! # DHNT: Euler gate and a common observer
Phase rotation is active. Qty.convert is passive: it preserves the quantity.
The residual belongs to two observations, not to a round trip of convert.
Only the normalized total is tested against the rational lattice. -/
noncomputable section
namespace DkMath.EulerGamma.DHNTGate
open Real Filter Topology DkMath.DHNT DkMath.CosmicFormula
abbrev Scale := DkMath.DHNT.Unit

def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem half_turn : phase Real.pi + 1 = 0 := by
  unfold phase
  rw [Complex.exp_pi_mul_I, neg_add_cancel]

theorem phase_return (t : ℝ) : phase t * phase (-t) = 1 := by
  rw [← phase_add, add_neg_cancel]
  simp [phase]

theorem phase_eq_intrinsicE_cpow (t : ℝ) :
    phase t = (intrinsicE : ℂ) ^ ((t : ℂ) * Complex.I) := by
  rw [intrinsicE_eq_exp_one, Complex.cpow_def_of_ne_zero
    (by exact_mod_cast (Real.exp_pos 1).ne'), ← Complex.ofReal_log (Real.exp_pos 1).le,
    Real.log_exp, Complex.ofReal_one, one_mul]
  rfl

/-- Coordinate of x units of u as read in w. -/
def readIn (u w : Scale) (x : ℝ) : ℝ :=
  (DkMath.DHNT.Qty.convert ⟨u,x⟩ w).x

theorem via (u h w : Scale) (x : ℝ) :
    readIn h w (readIn u h x) = readIn u w x := by
  exact congrArg DkMath.DHNT.Qty.x
    (DkMath.DHNT.Qty.convert_comp ⟨u,x⟩ h w)

theorem back (u w : Scale) (x : ℝ) : readIn w u (readIn u w x) = x := by
  rw [via]
  exact congrArg DkMath.DHNT.Qty.x (DkMath.DHNT.Qty.convert_id ⟨u,x⟩)

theorem common_add (u v h w : Scale) (x y : ℝ) :
    readIn h w (readIn u h x + readIn v h y) = readIn u w x + readIn v w y := by
  have hadd (a b : ℝ) : readIn h w (a+b) = readIn h w a + readIn h w b :=
    add_mul a b (DkMath.DHNT.Unit.ratio h w)
  rw [hadd, via, via]

def observed (u w : Scale) (i : ℕ) := readIn u w (localGap ((i : ℝ)+1))

theorem observed_sum (u w : Scale) :
    HasSum (observed u w) (readIn u w eulerMascheroniConstant) := by
  exact localGap_hasSum.mul_right (DkMath.DHNT.Unit.ratio u w)

def restored (u w : Scale) := readIn w u (∑' i : ℕ, observed u w i)

theorem restored_eq (u w : Scale) : restored u w = eulerMascheroniConstant := by
  rw [restored, (observed_sum u w).tsum_eq, back]

theorem restored_iff_window (u w : Scale) :
    Irrational (restored u w) ↔ ∀ b : ℕ, 0 < b → ∃ n : ℕ, b ≤ n ∧
      scaledWidth b n < Int.fract (scaledUpper b n) := by
  rw [restored_eq, gamma_irrational_iff_fract_window]

/-- 基準単位 u の γ を、実体値で表したもの。 -/
def gammaValue (u : Scale) : ℝ := Qty.absVal ⟨u, eulerMascheroniConstant⟩

def eValue (u : Scale) : ℝ := Qty.absVal ⟨u, intrinsicE⟩

theorem observed_absVal (u w : Scale) :
    readIn u w eulerMascheroniConstant * w.val = gammaValue u :=
  Qty.absVal_convert ⟨u, eulerMascheroniConstant⟩ w

theorem gammaValue_irrationalAt (u : Scale) :
    IrrationalAt u (gammaValue u) ↔ Irrational eulerMascheroniConstant :=
  irrationalAt_scale u _

theorem gammaValue_irrationalAt_window (u : Scale) :
    IrrationalAt u (gammaValue u) ↔ ∀ b : ℕ, 0 < b → ∃ n : ℕ, b ≤ n ∧
      scaledWidth b n < Int.fract (scaledUpper b n) :=
  (gammaValue_irrationalAt u).trans gamma_irrational_iff_fract_window

theorem gammaValue_irrationalAt_ninth (u : Scale) :
    IrrationalAt u (gammaValue u) ↔
      ∀ b : ℕ, 0 < b → ∃ᶠ m in atTop, 1 / 9 ≤ ternaryPhase b m :=
  (gammaValue_irrationalAt u).trans gamma_irrational_iff_ninth

theorem gammaValue_irrationalAt_integer_gap (u : Scale) (v : ℕ → Scale) :
    IrrationalAt u (gammaValue u) ↔ ∃ P Q : ℕ → ℤ,
      (∀ n, (Q n : ℝ) * (eulerMascheroniConstant * (v n).val) - P n * (v n).val ≠ 0) ∧
      Tendsto (fun n =>
        ((Q n : ℝ) * (eulerMascheroniConstant * (v n).val) - P n * (v n).val) / (v n).val)
        atTop (𝓝 0) :=
  (gammaValue_irrationalAt u).trans (irrational_iff_relative_integer_gap _ v)

theorem eValue_normalized (u : Scale) : eValue u / u.val = Real.exp 1 := by
  rw [eValue, Qty.absVal, mul_div_cancel_right₀ _ u.val_ne_zero, intrinsicE_eq_exp_one]

theorem gammaValue_normalized (u : Scale) :
    gammaValue u / u.val = eulerMascheroniConstant :=
  mul_div_cancel_right₀ _ u.val_ne_zero

theorem tendsto_readIn_normalizedGN (u w : Scale) :
    Tendsto (fun n => readIn u w (normalizedGN n u.val)) atTop (𝓝 (readIn u w intrinsicE)) :=
  (tendsto_normalizedGN_intrinsicE u.val_ne_zero).mul_const _

theorem readIn_strictMono (u w : Scale) : StrictMono (readIn u w) := by
  intro x y hxy
  exact mul_lt_mul_of_pos_right hxy (div_pos u.pos w.pos)

theorem readIn_window (u w : Scale) (n : ℕ) :
    readIn u w (lowerWindow n) < readIn u w eulerMascheroniConstant ∧
      readIn u w eulerMascheroniConstant < readIn u w (upperWindow n) :=
  ⟨readIn_strictMono u w (window_contains n).1, readIn_strictMono u w (window_contains n).2⟩

theorem observed_sum_log_intrinsicE (u w : Scale) :
    HasSum (fun i : ℕ => readIn u w ((1 / ((i : ℝ) + 1)) *
      log (intrinsicE / cosmicExp (i + 1)))) (readIn u w eulerMascheroniConstant) := by
  simp_rw [← localGap_log_intrinsicE]
  exact observed_sum u w

theorem oddComponent_deformation_bridge (j : ℕ) :
    oddComponent j 0 = 1 / ((j : ℝ) + 1) -
      (gammaDeformation ((j : ℝ) + 2) - 2 * gammaDeformation ((j : ℝ) + 1) + gammaDeformation j) := by
  rw [oddComponent_zero_harmonicGap, gammaDeformation_second_difference _ (by positivity)]
  unfold localGap DynamicHarmonic.logGap DynamicHarmonic.ratio
  rw [show (j : ℝ) + 1 + 1 = j + 2 by ring]

theorem harmonic_world_gap (u : Scale) (i : ℕ) :
    u.val / ((i : ℝ) + 1) -
      u.val * log ((u.val + u.val / ((i : ℝ) + 1)) / u.val) =
      localGap ((i : ℝ) + 1) * u.val := by
  have he : (u.val + u.val / ((i : ℝ) + 1)) / u.val = 1 + 1 / ((i : ℝ) + 1) := by
    field_simp [u.val_ne_zero]
  rw [he, ← exponentialGap_one, exponentialGap, Nat.cast_succ]
  ring

theorem gammaValue_hasSum (u : Scale) :
    HasSum (fun i : ℕ => localGap ((i : ℝ) + 1) * u.val) (gammaValue u) := by
  simpa only [gammaValue, Qty.absVal, Nat.cast_succ] using localGap_hasSum.mul_right u.val

theorem gammaValue_irrationalAt_sondow (u : Scale) :
    IrrationalAt u (gammaValue u) ↔ ∀ b : ℕ, 0 < b →
      Int.fract (reducedLog (257 * b - 1)) ≠ reducedScaled (257 * b - 1) :=
  (gammaValue_irrationalAt u).trans gamma_irrational_iff_denominator_diagonal

theorem gammaValue_irrationalAt_farey (u : Scale) :
    IrrationalAt u (gammaValue u) ↔ ∃ᶠ j : ℕ in atTop, ∃ n : ℕ,
      ¬ gammaMediantDen n ∣ reducedMultiplier (j.factorial - 1) :=
  (gammaValue_irrationalAt u).trans gamma_irrational_iff_factorial_escape

/-- Padé の線形形式を同じ単位で読み、正規化すると従来の積分に戻る。 -/
theorem readIn_pade_bridge (u w : Scale) (m n : ℕ) :
    ∃ a b : ℤ, (a : ℝ) *
        (readIn u w ((fiveLeadQ m : ℝ) + fiveLogPartialQ m) -
          readIn u w (oddComponent 1 m)) +
        readIn u w ((b : ℝ) / (Nat.lcmUpto n : ℝ)) =
      readIn u w (logThreeHalvesPadeIntegral n) := by
  obtain ⟨a, b, h⟩ := fiveComponent_pade_bridge m n
  refine ⟨a, b, ?_⟩
  change _ * ((_ : ℝ) * Unit.ratio u w - _ * Unit.ratio u w) + _ * Unit.ratio u w =
    _ * Unit.ratio u w
  rw [← h]
  ring

end DkMath.EulerGamma.DHNTGate
