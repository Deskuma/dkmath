/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Algebra.DifferentialCriterion

#print "file: DkMath.Schanuel.DifferentialCriterion"

-- 旧 import と定理名を保持するための再公開。
namespace DkMath.Schanuel
export DkMath.Lib.Algebra (
  differential_independent
  exists_derivation_of_differential_independent
  derivation_zero_of_isAlgebraic
  independent_of_derivations
  algebraicIndependent_iff_differential)
end DkMath.Schanuel
