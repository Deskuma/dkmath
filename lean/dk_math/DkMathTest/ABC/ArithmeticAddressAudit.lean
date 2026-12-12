/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticRadicalHeight
import DkMath.ABC.ArithmeticCubicCost
import Lean.Util.CollectAxioms

open DkMath.ABC DkMath.ABC.Arithmetic
namespace AddressRegression

private def t5 : Triple := ⟨2,3,5,rfl,by decide⟩
private def t9 : Triple := ⟨1,8,9,rfl,by decide⟩
private def t32 : Triple := ⟨5,27,32,rfl,by decide⟩
private def t81 : Triple := ⟨1,80,81,rfl,by decide⟩
private def t109 : Triple := ⟨1,108,109,rfl,by decide⟩
private def t128 : Triple := ⟨3,125,128,rfl,by decide⟩
private def t2401 : Triple := ⟨1,2400,2401,rfl,by decide⟩
private def t6250 : Triple := ⟨9,6241,6250,rfl,by decide⟩

private def vec (x y z : ℤ) (p : ℕ) : ℤ :=
  if p = 2 then x else if p = 3 then y else if p = 5 then z else 0

example : defect t9 (vec 1 2 0) = 0 ∧ address t9 (vec 1 2 0) = 1 ∧
    address t9 (vec (-1) (-2) 0) = -1 ∧ L t9 = 12 := by decide +kernel
example : defect t109 (vec 1 (-1) 0) = 0 ∧ address t109 (vec 1 (-1) 0) = 0 ∧
    height t109 (vec 1 (-1) 0) = 1 := by decide +kernel

example : defect t32 (vec 1 3 (-1)) = 0 ∧ address t32 (vec 1 3 (-1)) = 3 ∧
    modulus t32 3 = 1 ∧ modulus t32 5 = 5 ∧ modulus t32 2 = 2 ∧
    nu t32 = 3 ∧ blind t32 = 3 := by decide +kernel

example : defect t128 (vec 1 (-2) 6) = 0 ∧ address t128 (vec 1 (-2) 6) = 1 ∧
    height t128 (vec 1 (-2) 6) = 6 := by decide +kernel

-- An unramified prime forced by the other two blocks, already inside R < c.
example : rad (t6250.a*t6250.b*t6250.c) = 2370 ∧ exponentAt t6250 2 = 1 ∧
    modulus t6250 2 = 2 ∧ nu t6250 = 10 := by
  rw [t6250.rad_abc_eq_rad_ab_mul_rad_c,rad_mul_coprime t6250.hcop]
  decide +kernel

example : ¬ Fibre t32 1 100 := by
  rintro ⟨ξ,hs,hd,hw,_⟩
  have := (attainable (T := t32) (by decide) (by decide) 1).mpr ⟨ξ,hs,hd,hw⟩
  exact (by decide +kernel : ¬ (nu t32 : ℤ) ∣ 1) this

example : Fibre t32 9 9 := by
  refine ⟨vec 3 9 (-3),?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  intro p hp
  have h2 : 2 ∈ channels t32 := by decide +kernel
  have h3 : 3 ∈ channels t32 := by decide +kernel
  have h5 : 5 ∈ channels t32 := by decide +kernel
  unfold vec
  split_ifs <;> grind

-- The three convex hulls of the shift sets intersect at -2, but that
-- shift is missing from the c block. Check impossibility for all weights.
example : ¬ Fibre t32 9 8 := by
  rintro ⟨ξ,_,hd,hw,hh⟩
  have h3 : (ξ 3).natAbs ≤ 8 :=
    (Finset.le_sup (f := fun p => (ξ p).natAbs) (by decide +kernel : 3 ∈ channels t32)).trans hh
  have h5 : (ξ 5).natAbs ≤ 8 :=
    (Finset.le_sup (f := fun p => (ξ p).natAbs) (by decide +kernel : 5 ∈ channels t32)).trans hh
  have ha : deriv ξ t32.a = ξ 5 := deriv_prime _ (by decide : Nat.Prime 5)
  have hb : deriv ξ t32.b = 27 * ξ 3 := by
    change deriv ξ (3^3) = _
    rw [deriv_pow,deriv_prime _ Nat.prime_three]
    norm_num
  have hc : deriv ξ t32.c = 80 * ξ 2 := by
    change deriv ξ (2^5) = _
    rw [deriv_pow,deriv_prime _ Nat.prime_two]
    norm_num
  rw [defect,ha,hb,hc] at hd
  rw [W,ha,hb,show L t32 = 144 by decide +kernel] at hw
  norm_num [t32] at hw
  omega

example : Short t2401 57 := by
  apply rectangle (by decide) (by decide) (w := clip t2401 3 7 57)
  · refine ⟨⟨0,?_⟩,⟨3,?_⟩,⟨7,?_⟩,.inl (.inr (.inr rfl))⟩ <;> decide +kernel
  · intro p _
    unfold clip
    split <;> omega
  · decide +kernel

example : Short t128 22 := by
  apply rectangle (by decide) (by decide) (w := fun _ => 22)
  · refine ⟨⟨3,?_⟩,⟨5,?_⟩,⟨2,?_⟩,.inl (.inr (.inl ?_))⟩ <;> decide +kernel
  · exact fun _ _ => le_rfl
  · decide +kernel

example : Short t128 281 := by
  apply radical_height (i := 3) (j := 2) (by decide) (by decide)
  · exact .inr (.inl (by decide +kernel))
  · exact fun _ hp => (channel_prime hp).two_le
  all_goals decide +kernel

example : ¬ Extends t5 (vec 1 (-1) 0) := by
  rw [extension_iff (by decide) (by decide +kernel)]
  decide +kernel
example : Extends t5 (fun p => vec 1 (-1) 0 p * (14 : ℕ)) := by
  rw [extension_scale (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

private def t4 : Triple := ⟨3,1,4,rfl,by decide⟩
example : inherited t4 (vec 1 4 0) = 28 ∧ freshBlock t4 = 3 ∧
    residual t4 (vec 1 4 0) = 8 := by decide +kernel
example : ¬ Extends t4 (vec 1 4 0) := by
  rw [extension_iff (by decide) (by decide +kernel)]
  decide +kernel

example : Extends t81 (vec 3 4 (-3)) := by
  rw [extension_iff (by decide) (by decide +kernel)]
  decide +kernel
example (ξ : ℕ → ℤ) (h : defect t81 ξ = 0) (hw : W t81 ξ ≠ 0)
    (hl : defect (t81.gnPowerLift 3) ξ = 0) :
    208656 ≤ height (t81.gnPowerLift 3) ξ := by
  have hg : (cubic t81).Prime := by
    rw [show cubic t81 = 19441 by decide +kernel]
    norm_num
  have he := cubic_prime_cost (T := t81) rfl (by decide) hg h hw hl
  rw [show delta t81 = 432 by decide +kernel] at he
  exact he

end AddressRegression

open Lean Elab Command
run_cmd do
  let roots := #[
    ``Arithmetic.coefficient_bezout, ``Arithmetic.reduced, ``Arithmetic.deriv_reduced,
    ``Arithmetic.reduced_address, ``Arithmetic.reduced_dvd, ``Arithmetic.address,
    ``Arithmetic.W_address, ``Arithmetic.address_forms, ``Arithmetic.exponentAt,
    ``Arithmetic.modulus, ``Arithmetic.prime_address, ``Arithmetic.channel_prime,
    ``Arithmetic.address_dvd, ``Arithmetic.address_abs, ``Arithmetic.address_gcd,
    ``Arithmetic.forced_prime, ``Arithmetic.deriv_sub, ``Arithmetic.defect_sub,
    ``Arithmetic.W_sub, ``Arithmetic.address_diff, ``Arithmetic.Fibre,
    ``Arithmetic.attainable, ``Arithmetic.correction, ``Arithmetic.fibre_iff,
    ``Arithmetic.cost, ``Arithmetic.spanCost, ``Arithmetic.stride,
    ``Arithmetic.onePivot, ``Arithmetic.pinned, ``Arithmetic.separated,
    ``Arithmetic.Short, ``Arithmetic.eval_cost, ``Arithmetic.separated_zero,
    ``Arithmetic.rectangle, ``Arithmetic.Apart, ``Arithmetic.clip,
    ``Arithmetic.remaining, ``Arithmetic.totalMass, ``Arithmetic.two_pivot_height,
    ``Arithmetic.blind, ``Arithmetic.multiplicities, ``Arithmetic.budget,
    ``Arithmetic.blind_mul, ``Arithmetic.radical_height, ``Arithmetic.cubic,
    ``Arithmetic.target, ``Arithmetic.fresh, ``Arithmetic.freshBlock,
    ``Arithmetic.inherited, ``Arithmetic.residual, ``Arithmetic.Extends,
    ``Arithmetic.cubic_balance, ``Arithmetic.inherited_prime, ``Arithmetic.inherited_three,
    ``Arithmetic.extension_iff, ``Arithmetic.extension_scale, ``Arithmetic.cubic_prime_cost]
  for root in roots do
    let axs ← liftCoreM <| Lean.collectAxioms root
    logInfo m!"{root}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {root}: {ax}"
  logInfo m!"PASS: NOTE-012 {roots.size} arithmetic roots"
