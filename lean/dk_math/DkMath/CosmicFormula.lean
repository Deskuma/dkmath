/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib
import DkMath.CosmicFormula.Basic  -- Cosmic Formula Basics
import DkMath.CosmicFormula.CosmicFormulaPythagoras  -- Pythagorean Theorem as Cosmic Formula
import DkMath.CosmicFormula.CosmicFormulaPythagorasExamples  -- Examples
import DkMath.CosmicFormula.PowerGapBeam  -- Power Gap/Beam for higher degrees
import DkMath.CosmicFormula.PowerGapBeamGcd  -- GCD control for Power Gap/Beam
import DkMath.CosmicFormula.PowerGapBeamGN  -- Bridge from Power Beam to GN
import DkMath.CosmicFormula.PowerGapBeamPrimitive  -- Primitive Power Beam bridge
import DkMath.CosmicFormula.SquareGnomon  -- Degree-two square Gnomon algebra
import DkMath.CosmicFormula.QuadraticCenteredBridge
import DkMath.CosmicFormula.QuadraticEnvelope
import DkMath.CosmicFormula.Multilinear
import DkMath.CosmicFormula.GapAccumulation
import DkMath.CosmicFormula.PascalBeam
import DkMath.CosmicFormula.ExponentialDifferential
import DkMath.CosmicFormula.Mass  -- Cosmic mass and Body/Gap split layer
import DkMath.CosmicFormula.ThreeElement.Basic  -- Core/interaction-Beam/Gap exact decomposition
import DkMath.CosmicFormula.ThreeElement.MagicCore  -- Static nonnegative-Big realizations
import DkMath.CosmicFormula.ThreeElement.Assimilation  -- Dynamic same-target assimilation limits
import DkMath.CosmicFormula.ThreeElement.Collision  -- Same-object nonzero-target obstruction
import DkMath.CosmicFormula.Rotation  -- Cosmic Formula rotation layer

#print "file: DkMath.CosmicFormula"

-- ----------------------------------------------------------------------------
-- Note: This file serves as the main module file for DkMath.CosmicFormula,
-- aggregating various submodules related to the Cosmic Formula.
-- ----------------------------------------------------------------------------
-- Note#1: The imports below bring in definitions, theorems, and proofs
-- from different aspects of the Cosmic Formula, including dimensions,
-- geometry, linearity, and connections to trominoes.
-- ----------------------------------------------------------------------------
-- Note#2: Theorems previously written here have been moved to
-- `CosmicFormulaBasic.lean` for better organization.
-- ----------------------------------------------------------------------------
-- The public surface also includes the generic degree-two Square Gnomon
-- algebra.
-- ----------------------------------------------------------------------------
