/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.ABC.Main
import DkMath.ABC.GNKummerChannels
import DkMath.ABC.GNGeneralHenselLift
import DkMath.ABC.MasonStothersBridge
import DkMath.ABC.PolynomialGN
import DkMath.ABC.PolynomialMultiplicityDerivative
import DkMath.ABC.IntegerPolynomialTaylor
import DkMath.ABC.PolynomialGNReducedDivisibility
import DkMath.ABC.ABCFiniteException
import DkMath.ABC.GNExceptionalExcessOddPrime
import DkMath.ABC.GNDepthPressure
import DkMath.ABC.GNPrimeSupportOrder
import DkMath.ABC.GNLegacyTailCountingBridge
import DkMath.ABC.GNDepthMassBadSet
import DkMath.ABC.GNJointDepthExponential
import DkMath.ABC.GNExcessActiveProfiles
import DkMath.ABC.GNExcessEulerMajorant
import DkMath.ABC.GNJointContractEquivalence
import DkMath.ABC.GNCubicOrientedContract
import DkMath.ABC.GNCubicOrientation
import DkMath.ABC.GNCubicBoundaryWeight
import DkMath.ABC.GNCubicPairedDepth
import DkMath.ABC.GNExcessProfileOvercount
import DkMath.ABC.GNExcessRealizableProfiles
import DkMath.ABC.GNExcessRealizedFibers
import DkMath.ABC.GNExcessRealizedMoment
import DkMath.ABC.GNExcessCubicRealizedBoundary
import DkMath.ABC.GNExcessCubicRealizedModuli
import DkMath.ABC.GNExcessCubicComplement
import DkMath.ABC.GNExcessCubicComplementPell
import DkMath.ABC.GNExcessCubicIncidenceObstruction
import DkMath.ABC.GNExcessCubicRealizedDyadic
import DkMath.ABC.GNExcessCubicRealizedIncidence
import DkMath.ABC.GNExcessCubicComplementIncidence
import DkMath.ABC.GNExcessCubicSquarefulPell
import DkMath.ABC.GNExcessCubicPellParameterIncidence
import DkMath.ABC.GNExcessCubicPrimitivePell
import DkMath.ABC.GNExcessCubicShellFiberUniqueness
import DkMath.ABC.GNExcessCubicShellParameterBounds
import DkMath.ABC.GNExcessCubicMordellTransport
import DkMath.ABC.GNExcessCubicMordellIncidence
import DkMath.ABC.GNExcessCubicEisensteinCoordinates
import DkMath.ABC.GNExcessCubicEisensteinFactorConsequences
import DkMath.ABC.GNExcessCubicEisensteinSquareFactorProvider
import DkMath.ABC.GNExcessCubicThreeSector
import DkMath.ABC.GNExcessCubicThreeSectorIncidence
import DkMath.ABC.GNExcessCubicPairedOrientation
import DkMath.ABC.GNExcessCubicPairedSquareful
import DkMath.ABC.GNExcessCubicSevenDepth
import DkMath.ABC.GNExcessCubicSevenDepthIncidence
import DkMath.ABC.GNExcessCubicResearchFrontier
import DkMath.ABC.ABCEpsilonJointPressureBridge
import DkMath.ABC.ABCEpsilonSlopeBridge
import DkMath.ABC.GNBalanceCalibration
import DkMath.ABC.ABCBalanceCalibrationBridge
import DkMath.ABC.ABCCalibrationSourceDecomposition
import DkMath.ABC.GNBalanceDepthLayers
import DkMath.ABC.GNCalibrationDepthFrontier
import DkMath.ABC.GNCalibrationExactCutoff
import DkMath.ABC.ABCHeightDensity
import DkMath.ABC.GNCubicShellMoment
import DkMath.ABC.GNCubicDeterminant
import DkMath.ABC.GNCubicSpacingGap
import DkMath.ABC.GNBalanceDepthTransport
import DkMath.ABC.GNBalanceTwoChannelBridge
import DkMath.ABC.GNBalanceCubicShell
import DkMath.ABC.ArithmeticGap
import DkMath.ABC.ArithmeticGNLift
import DkMath.ABC.ArithmeticSlope
import DkMath.ABC.ArithmeticLocal
import DkMath.ABC.ArithmeticSeparation
import DkMath.ABC.ArithmeticLog
import DkMath.ABC.ArithmeticRadicalHeight
import DkMath.ABC.ArithmeticCubicCost
import DkMath.ABC.ArithmeticModularHoles

#print "file: DkMath.ABC"

set_option linter.style.longLine false

/-! == a+b=c =======================
    **       abc conjecture       **
    ========== c=sqTail(c)*rad(c) == -/

/-!
  ABC: a mathlib-style skeleton (Lean 4)

  Overview:
  - Top-level goal: provide foundations for constructive existence of K_ε
  - Included modules: gcd / rad / squarefree / squarefull / cosmic formula / no-exception / Janson–Suen bridge

  Notes:
  - This theorem uses only the implication bridge proved as a theorem, not the equivalence axiom.

Author: D. and Wise Wolf
Version: 2026/03/03 18:45 3rd public preview

**
Unproven, unorganized, unoptimized
Full-scratch prototype
**
-/
