/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.FLT.Seven.SevenBaseTerminalPrimePowerFiniteScaleReduction

#print "file: DkMath.FLT.Seven.SevenBaseTerminalCubicRootLoadModulus"

namespace DkMath.FLT.Seven

namespace AwayNonSevenPrimeDepthPacket

/-- The exact exponent of a non-seven original routing cell is also the exact
adic exponent of its prime in the complete cubic-root load. -/
theorem exponent_eq_padicValNat_cubicRootLoad
    {x y z : ℕ} {r : AwayCubicRoutingPacket x y z}
    (depth : AwayNonSevenPrimeDepthPacket r) :
    depth.exponent =
      padicValNat depth.q (awaySevenBaseTerminalCubicRootLoad r) := by
  sorry
end AwayNonSevenPrimeDepthPacket

/-- The complete original-cell exponent attached to a terminal prime equals
its adic exponent in the full terminal cubic-root load. -/
theorem AwaySevenBaseTerminalOriginalPrimeDepthPacket.exponent_eq_padicValNat_cubicRootLoad
    {x y z : ℕ} {source : CounterexamplePack x y z}
    {r : AwayCubicRoutingPacket x y z} {p : AwaySevenPivotDepthPacket r}
    {packet : AwaySevenBaseTerminalRoutingPacket (source := source) p}
    {q : ℕ} (depthPacket :
      AwaySevenBaseTerminalOriginalPrimeDepthPacket packet q) :
    depthPacket.depth.exponent =
      padicValNat q (awaySevenBaseTerminalCubicRootLoad r) := by
  exact depthPacket.depth.exponent_eq_padicValNat_cubicRootLoad.trans
    (congrArg
      (fun prime =>
        padicValNat prime (awaySevenBaseTerminalCubicRootLoad r))
      depthPacket.depth_q_eq)

/-- Family-level exponent transport from the selected original routing cell to
the complete terminal cubic-root load. -/
theorem AwaySevenBaseTerminalPrimeScaleFamily.localExponent_eq_padicValNat_cubicRootLoad
    {x y z : ℕ} {source : CounterexamplePack x y z}
    {r : AwayCubicRoutingPacket x y z} {p : AwaySevenPivotDepthPacket r}
    {packet : AwaySevenBaseTerminalRoutingPacket (source := source) p}
    (family : AwaySevenBaseTerminalPrimeScaleFamily packet)
    (q : AwaySevenBaseTerminalPrimeIndex r) :
    (family.localDepth q).exponent =
      padicValNat q.1 (awaySevenBaseTerminalCubicRootLoad r) :=
  AwaySevenBaseTerminalOriginalPrimeDepthPacket.exponent_eq_padicValNat_cubicRootLoad
    (family.localPacket q).orbitPacket.depthPacket

/-- Consequently each local modulus is the full prime-power contribution of
its terminal prime to the cubic-root load. -/
theorem AwaySevenBaseTerminalPrimeScaleFamily.localModulus_eq_primePower_cubicRootLoad
    {x y z : ℕ} {source : CounterexamplePack x y z}
    {r : AwayCubicRoutingPacket x y z} {p : AwaySevenPivotDepthPacket r}
    {packet : AwaySevenBaseTerminalRoutingPacket (source := source) p}
    (family : AwaySevenBaseTerminalPrimeScaleFamily packet)
    (q : AwaySevenBaseTerminalPrimeIndex r) :
    family.localModulus q =
      q.1 ^ padicValNat q.1 (awaySevenBaseTerminalCubicRootLoad r) := by
  calc
    family.localModulus q =
        (family.localDepth q).q ^ (family.localDepth q).exponent := rfl
    _ = q.1 ^ (family.localDepth q).exponent := by
      exact congrArg
        (fun prime => prime ^ (family.localDepth q).exponent)
        (family.localPacket q).orbitPacket.depthPacket.depth_q_eq
    _ = q.1 ^ padicValNat q.1 (awaySevenBaseTerminalCubicRootLoad r) := by
      rw [family.localExponent_eq_padicValNat_cubicRootLoad q]

/-- The product of all complete terminal local moduli reconstructs the entire
terminal cubic-root load exactly. -/
theorem AwaySevenBaseTerminalPrimeScaleFamily.combinedModulus_eq_cubicRootLoad
    {x y z : ℕ} {source : CounterexamplePack x y z}
    {r : AwayCubicRoutingPacket x y z} {p : AwaySevenPivotDepthPacket r}
    {packet : AwaySevenBaseTerminalRoutingPacket (source := source) p}
    (family : AwaySevenBaseTerminalPrimeScaleFamily packet) :
    family.combinedModulus = awaySevenBaseTerminalCubicRootLoad r := by
  rw [combinedModulus]
  simp_rw [family.localModulus_eq_primePower_cubicRootLoad]
  change
    (∏ q : (awaySevenBaseTerminalCubicRootLoad r).primeFactors,
      q.1 ^ padicValNat q.1 (awaySevenBaseTerminalCubicRootLoad r)) =
        awaySevenBaseTerminalCubicRootLoad r
  calc
    _ = ∏ q : (awaySevenBaseTerminalCubicRootLoad r).primeFactors,
        q.1 ^ (awaySevenBaseTerminalCubicRootLoad r).factorization q.1 := by
      apply Fintype.prod_congr
      intro q
      rw [Nat.factorization_def _
        (Nat.prime_of_mem_primeFactors q.2)]
      rw [Nat.padicValNat_def]
    _ = awaySevenBaseTerminalCubicRootLoad r :=
      (Nat.prod_primeFactors_coe_pow_factorization
        (awaySevenBaseTerminalCubicRootLoad_ne_zero r)).symm

end DkMath.FLT.Seven
