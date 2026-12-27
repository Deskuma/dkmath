/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Basic  -- Basic Definitions and Utilities
import DkMath.NumberTheory.TraceOneResidueType
import DkMath.NumberTheory.CyclotomicQRProvenanceLift
import DkMath.Lib  -- Reusable library components
import DkMath.Algebra.MetallicRatioCore  -- Signed-unit square and metallic-ratio framework
import DkMath.Verification  -- Reusable verification certificate layer
import DkMath.Samples  -- Sample Theorems and Examples
-- ABC: abc Conjecture Module
import DkMath.ABC  -- ABC Conjecture Module
import DkMath.ABC.PadicValNat  -- ABC: p-adic Valuation on Natural Numbers
import DkMath.ABC.CountPowersDividing2n1  -- ABC: Counting Powers Dividing 2n+1
-- Collatz Module (2026 Cartography Research)
import DkMath.Collatz.Collatz2K26  -- Collatz2K26: Accelerated Collatz Dynamics
-- Cosmic Formula Module
import DkMath.CosmicFormula  -- Cosmic Formula Basics
import DkMath.EuclideanGeometry  -- CF2D regular orbits and arithmetic construction boundary
import DkMath.Zsigmondy  -- Zsigmondy bridge layer
-- PowerSwap Module
import DkMath.PowerSwap  -- PowerSwap: Power Swapping Relations
-- NumberTheory Module
import DkMath.NumberTheory.PowerSums  -- NumberTheory.PowerSums: Power Sum Fillability
import DkMath.NumberTheory.BinomialPrime  -- NumberTheory.BinomialPrime: prime rows in Pascal's triangle
import DkMath.NumberTheory.BinomialPrimePower  -- NumberTheory.BinomialPrimePower: prime-power rows in Pascal's triangle
import DkMath.NumberTheory.PascalPrimeDial  -- NumberTheory.PascalPrimeDial: prime-dial heights on Pascal rows
import DkMath.NumberTheory.Gauge  -- NumberTheory.Gauge: exponent-side Pascal gauge facade
import DkMath.NumberTheory.PascalPrimeCoordinateDecoder
import DkMath.NumberTheory.PascalPrebirthBoundary
import DkMath.NumberTheory.PascalPrebirthBirth
import DkMath.NumberTheory.Primitive
import DkMath.Completion
import DkMath.NumberTheory.PrimorialUniverse
import DkMath.NumberTheory.Legendre
import DkMath.NumberTheory.AKSBridge  -- NumberTheory.AKSBridge: AKS-facing binomial/Frobenius bridge
import DkMath.NumberTheory.PrimeCyclicGlue
import DkMath.NumberTheory.PrimeShellHensel
import DkMath.NumberTheory.WeightedBinomial  -- NumberTheory.WeightedBinomial: weighted binomial divisibility
import DkMath.NumberTheory.WeightedGNBridge  -- NumberTheory.WeightedGNBridge: weighted Beam bridge to GN
import DkMath.NumberTheory.GNPrime  -- NumberTheory.GNPrime: GN prime closure, prime representations, cubic shell, and finite Hensel-depth API
import DkMath.NumberTheory.GapFocusing  -- Unique formal-gap quotient, cyclotomic phases, degree rigidity, and unit normalization
import DkMath.NumberTheory.Goldbach  -- Fixed-center GN fibers and conditional finite-capacity closure
import DkMath.Pascal  -- Pascal bridge modules
import DkMath.Petal  -- Petal: relative polygon and GN bridge surface
import DkMath.BookOfMagic  -- Book of Magic: generic dependent Core-Gap API
-- Hackathon finite-prime escape → GN5 clean-channel demo
import DkMath.Hackathon.FinitePrimeEscapeGN5
-- Hackathon Jacobian counterexample formal certificate
import DkMath.Hackathon.JacobianCounterexample3
-- Polyomino Module
import DkMath.Polyomino  -- Polyomino Basics
import DkMath.PolyominoPrototype  -- Polyomino Prototype
import DkMath.Tromino  -- Tromino package facade
-- Silver Ratio Module
import DkMath.SilverRatio  -- Silver Ratio Unit
-- Silver Ratio Module Tests
import DkMath.UniqueRepSimple  -- Unique Representation in ℚ(√2)
import DkMath.UniqueRepresentation  -- Silver Ratio Unique Representation
-- DHNT: Dynamic Harmonic Number Theory
import DkMath.DHNT  -- DHNT: Units and Quantities (Dynamic Harmonic Number Theory)
import DkMath.KUS  -- KUS: coefficient-unit-blueprint kernel
import DkMath.Sequence  -- Sequence generators and recurrence principles
import DkMath.Kernel  -- Capacity-kernel normalization layer
import DkMath.Analysis  -- Gap, correction-kernel, and real-analysis bridge layer
-- RH: Riemann Hypothesis Module
import DkMath.BSD  -- Elliptic curve L-series and equivalent rank criteria
import DkMath.EulerGamma
import DkMath.Schanuel  -- Exponential differentials and algebraic independence
import DkMath.RH  -- RH: Riemann Hypothesis Module
-- Unit Cycle Module
import DkMath.UnitCycle  -- Unit Cycle Basics
-- FLT: Fermat's Last Theorem Module
import DkMath.FLT  -- FLT: Fermat's Last Theorem Module
-- CFBRC: Cosmic Formula Binomial Real Complex -/
import DkMath.CFBRC  -- CFBRC: Cosmic Formula Binomial Real Complex

#print "file: DkMath"

set_option linter.style.longLine false

/- build check marker:
```sh
lake build -v --no-ansi --log-level=info | grep -B1 "file: "
```
To search for Lean files that do not have the `#print` statement for build check markers implemented,
 use the following regular expression to find them.:

regex: `^import .*$\n\n[^#]`
include: `*.lean`
exclude: `DkMathlib/**/*.lean`  -- Since DkMathlib is a public API, debug markers will not be inserted.
-/

-- >|---|-----------|------------------|-------------------|-------------------|----------|---------

/-!

# DkMath Library

This is the main module file for the DkMath library, which encompasses various mathematical
concepts and theories. The library is organized into several submodules, each focusing on
specific areas of mathematics, including the ABC conjecture, Cosmic Formula, Polyominoes,
Silver Ratio, Dynamic Harmonic Number Theory (DHNT), and the Riemann Hypothesis (RH).

## Modules Included:

- Basic Definitions and Utilities
- ABC Conjecture Module
- Cosmic Formula Module
- Polyomino Module
- Silver Ratio Module
- DHNT: Dynamic Harmonic Number Theory
- RH: Riemann Hypothesis Module

Each submodule contains definitions, theorems, and proofs relevant to its area of study.
-/

namespace DkMath

-- None

end DkMath

/- # Develop Note

## print axioms statements are used for checking the dependencies of theorems and definitions.

ビルド最適化のために axioms を使用している場合、`DkMathTest/**/*.lean` に移行することを検討してください。
`DkMath/**/*.lean` に `#print axioms <定理補題名>` が含まれている場合は、`DkMathTest/**/*.lean` に移行すること。

例:

  ```lean
  #print axioms DkMath
  ```

検索方法

  regex: `^#print axioms`
  replace: `-- TODO: [DkMathTest]: #print axioms`
  include `*.lean`
  exclude `DkMathTest/**/*.lean`

`TODO: [DkMathTest]` タグを付けた行は、DkMathTestに移行する際の目印となります。

-/
