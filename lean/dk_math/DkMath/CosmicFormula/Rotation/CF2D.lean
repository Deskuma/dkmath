/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Rotation.CF2D.Basic
import DkMath.CosmicFormula.Rotation.CF2D.ThreeElementBridge
import DkMath.CosmicFormula.Rotation.CF2D.KernelPower
import DkMath.CosmicFormula.Rotation.CF2D.CycleDivision
import DkMath.CosmicFormula.Rotation.CF2D.RegularOrbit
import DkMath.CosmicFormula.Rotation.CF2D.EuclideanRegularOrbit
import DkMath.CosmicFormula.Rotation.CF2D.Failure
import DkMath.CosmicFormula.Rotation.CF2D.Trig
import DkMath.CosmicFormula.Rotation.CF2D.CFSinCos
import DkMath.CosmicFormula.Rotation.CF2D.Real
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicBounds
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicRegularPolygon
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPolygonMeasure
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPolygonCircumscribed
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicOriginTriangleLinear
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicStandardTriangleMeasure
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPolygonAntipodal
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPolygonAdjacent
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPolygonFan
import DkMath.CosmicFormula.Rotation.CF2D.HalfKernelOrder
import DkMath.CosmicFormula.Rotation.CF2D.HalfKernelRefinement
import DkMath.CosmicFormula.Rotation.CF2D.HalfKernelRefinementGeometry
import DkMath.CosmicFormula.Rotation.CF2D.DyadicPhase
import DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseAlgebra
import DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseBounds
import DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseCompletion
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelFamily
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelPeriod
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelSurjective
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicArgument
import DkMath.CosmicFormula.Rotation.CF2D.RealSquareMass
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPolar
import DkMath.CosmicFormula.Rotation.CF2D.DyadicCone
import DkMath.CosmicFormula.Rotation.CF2D.DyadicConeSupport
import DkMath.CosmicFormula.Rotation.CF2D.DirectPolygon
import DkMath.CosmicFormula.Rotation.CF2D.DirectPolygonMeasure
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicDirectOrbitBridge
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPolygonSquare
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPolygonRefinement
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPolygonSupport
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicRefinementCapMeasure
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPiBridge

#print "file: DkMath.CosmicFormula.Rotation.CF2D"

/-!
# CF2D rotation layer for Cosmic Formula

This module aggregates the algebraic two-dimensional rotation kernel.
-/
