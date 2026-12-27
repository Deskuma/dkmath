/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticGap
import DkMath.ABC.ArithmeticGNLift
import DkMath.ABC.ArithmeticSlope
import DkMath.ABC.ArithmeticLocal
import DkMath.ABC.ArithmeticSeparation
import DkMath.ABC.ArithmeticLog
import Lean.Util.CollectAxioms

open DkMath.ABC DkMath.ABC.Arithmetic
namespace ArithmeticRegression

private def t2 : Triple := ⟨1,1,2,rfl,by decide⟩
private def t5 : Triple := ⟨2,3,5,rfl,by decide⟩
private def t9 : Triple := ⟨4,5,9,rfl,by decide⟩
private def left (n : ℕ) : Triple := ⟨1,n,n+1,Nat.add_comm ..,by simp⟩

private def weights (x y z w : ℤ) : ℕ → ℤ
  | 2 => x
  | 3 => y
  | 5 => z
  | 7 => w
  | _ => 0

example (ξ : ℕ → ℤ) : deriv ξ 0 = 0 ∧ deriv ξ 1 = 0 ∧ W t2 ξ = 0 := by
  simp [W,t2]

example : delta t2 = 0 ∧ L t2 = 1 ∧ block 1 = 0 := by decide +kernel
example : height t5 (fun _ => 0) = 0 := by decide +kernel
example : delta t5 = 1 ∧ J t5 = 1 := by decide +kernel
example : Slope t5 (weights 2 3 5 0) 1 ∧ W t5 (weights 2 3 5 0) = 0 := by
  unfold Slope
  decide +kernel

example : defect t5 (weights 0 1 1 0) = 0 ∧ W t5 (weights 0 1 1 0) = 2 ∧
    height t5 (weights 0 1 1 0) = 1 := by decide +kernel
example : defect t5 (weights (-1) (-1) (-2) 0) = 0 ∧
    W t5 (weights (-1) (-1) (-2) 0) = 1 ∧ height t5 (weights (-1) (-1) (-2) 0) = 2 := by
  decide +kernel
example {ξ : ℕ → ℤ} (h : defect t5 ξ = 0) (hw : (W t5 ξ).natAbs = 1) :
    2 ≤ height t5 ξ := by
  have := odd_cost (T := t5) rfl (by decide) h (by rw [hw]; decide)
  change 5 ≤ _ at this
  omega

example : defect t9 (weights 3 2 0 0) = 0 ∧ W t9 (weights 3 2 0 0) = -60 ∧
    U t9 (weights 3 2 0 0) = 72 ∧ loss t9 3 = 12 ∧ forced t9 (weights 3 2 0 0) = 12 := by
  decide +kernel
example : defect t9 (weights (-3) (-2) 0 0) = 0 ∧ W t9 (weights (-3) (-2) 0 0) = 60 := by
  decide +kernel
example : (gaps (T := t9) (ξ := weights 3 2 0 0) (by decide) (by decide +kernel)
    (by decide +kernel)).component 2 = 12 := by decide +kernel

private def at109 (x y z : ℤ) (p : ℕ) : ℤ :=
  if p = 2 then x else if p = 3 then y else if p = 109 then z else 0

example : defect (left 108) (at109 1 (-1) 0) = 0 ∧
    W (left 108) (at109 1 (-1) 0) = 0 ∧ height (left 108) (at109 1 (-1) 0) = 1 := by
  decide +kernel
example : defect (left 108) (at109 1 0 108) = 0 ∧ W (left 108) (at109 1 0 108) = 108 ∧
    height (left 108) (at109 1 0 108) = 108 ∧ delta (left 108) = 108 := by decide +kernel

example : defect (left 80) (weights 3 4 (-3) 0) = 0 ∧ W (left 80) (weights 3 4 (-3) 0) = 432 ∧
    height (left 80) (weights 3 4 (-3) 0) = 4 ∧ delta (left 80) = 432 := by decide +kernel

example : defect (left 2400) (weights (-1) 19 19 20) = 0 ∧
    W (left 2400) (weights (-1) 19 19 20) = 27440 ∧
    height (left 2400) (weights (-1) 19 19 20) = 20 ∧ delta (left 2400) = 27440 := by
  decide +kernel

private theorem left_cost {n : ℕ} {ξ : ℕ → ℤ} (h : defect (left n) ξ = 0)
    (hw : W (left n) ξ ≠ 0) :
    delta (left n) ≤ height (left n) ξ * mass (left n).c := by
  have hn : 1 < (left n).c := by
    by_cases he : n = 0
    · simp [he,left,W] at hw
    simp [left]; omega
  have hl := (chain_le hn h hw).2.1
  have he : W (left n) ξ = deriv ξ (left n).c := by
    rw [defect,sub_eq_zero] at h
    rw [W,← h]
    simp [left]
  rw [he] at hl
  exact hl.trans (eval_bounds (left n) ξ).2.2

example {ξ : ℕ → ℤ} (h : defect (left 108) ξ = 0) (hw : W (left 108) ξ ≠ 0) :
    108 ≤ height (left 108) ξ := by
  have he := left_cost h hw
  rw [show delta (left 108) = 108 by decide +kernel,
      show mass (left 108).c = 1 by decide +kernel,mul_one] at he
  exact he

example {ξ : ℕ → ℤ} (h : defect (left 80) ξ = 0) (hw : W (left 80) ξ ≠ 0) :
    4 ≤ height (left 80) ξ := by
  have he := left_cost h hw
  rw [show delta (left 80) = 432 by decide +kernel,
      show mass (left 80).c = 108 by decide +kernel] at he
  omega

example {ξ : ℕ → ℤ} (h : defect (left 2400) ξ = 0) (hw : W (left 2400) ξ ≠ 0) :
    20 ≤ height (left 2400) ξ := by
  have he := left_cost h hw
  rw [show delta (left 2400) = 27440 by decide +kernel,
      show mass (left 2400).c = 1372 by decide +kernel] at he
  omega

end ArithmeticRegression

open Lean Elab Command
run_cmd do
  let roots := #[
    ``Arithmetic.mass, ``Arithmetic.S, ``Arithmetic.pair,
    ``Arithmetic.envelope, ``Arithmetic.sigma, ``Arithmetic.U,
    ``Arithmetic.S_sum, ``Arithmetic.S_mul, ``Arithmetic.sigma_eq,
    ``Arithmetic.abs_deriv_le, ``Arithmetic.eval_bounds, ``Arithmetic.W_le_U,
    ``Arithmetic.L_le_W, ``Arithmetic.c_bound, ``Arithmetic.coeff,
    ``Arithmetic.deriv, ``Arithmetic.block, ``Arithmetic.channels,
    ``Arithmetic.Supported, ``Arithmetic.height, ``Arithmetic.defect,
    ``Arithmetic.W, ``Arithmetic.L, ``Arithmetic.deriv_zero,
    ``Arithmetic.deriv_one, ``Arithmetic.block_one, ``Arithmetic.deriv_prime,
    ``Arithmetic.coeff_mul_prime, ``Arithmetic.deriv_mul, ``Arithmetic.deriv_pow,
    ``Arithmetic.W_forms, ``Arithmetic.tail_dvd, ``Arithmetic.coeff_factor,
    ``Arithmetic.extra, ``Arithmetic.block_factor, ``Arithmetic.block_dvd,
    ``Arithmetic.tail_deriv, ``Arithmetic.block_pos, ``Arithmetic.block_image,
    ``Arithmetic.block_lift, ``Arithmetic.lift_W, ``Arithmetic.lift_tail,
    ``Arithmetic.joint_height, ``Arithmetic.nu, ``Arithmetic.level,
    ``Arithmetic.lattice_steps, ``Arithmetic.chain_le, ``Arithmetic.chain,
    ``Arithmetic.gaps, ``Arithmetic.gaps_comp, ``Arithmetic.forced,
    ``Arithmetic.improved, ``Arithmetic.log_gaps, ``Arithmetic.log_calibration,
    ``Arithmetic.L_rad, ``Arithmetic.L_pos, ``Arithmetic.relaxed_dvd,
    ``Arithmetic.L_dvd_W, ``Arithmetic.relaxed_image, ``Arithmetic.gcd3,
    ``Arithmetic.minors, ``Arithmetic.delta, ``Arithmetic.exact_image,
    ``Arithmetic.delta_dvd_W, ``Arithmetic.L_dvd_delta, ``Arithmetic.delta_pos,
    ``Arithmetic.extra_prime, ``Arithmetic.local_slope, ``Arithmetic.S_log,
    ``Arithmetic.c_log_bound, ``Arithmetic.residue, ``Arithmetic.loss,
    ``Arithmetic.residue_bound, ``Arithmetic.prime_height, ``Arithmetic.forbidden_strip,
    ``Arithmetic.block_prime, ``Arithmetic.odd_cost, ``Arithmetic.unbounded_separation,
    ``Arithmetic.Slope, ``Arithmetic.step, ``Arithmetic.J,
    ``Arithmetic.common_slope, ``Arithmetic.unit_slope, ``Arithmetic.step_iff,
    ``Arithmetic.slopes, ``Arithmetic.nondegenerate]
  for root in roots do
    let axs ← liftCoreM <| Lean.collectAxioms root
    logInfo m!"{root}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {root}: {ax}"
  logInfo m!"PASS: NOTE-011 {roots.size} arithmetic roots"
