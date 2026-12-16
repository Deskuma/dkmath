/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Schanuel.DifferentialCriterion
import DkMath.Lib.Algebra.DifferentialRank

#print "file: DkMath.Schanuel.DifferentialRank"

-- 旧 import と定理名を保持するための再公開。
namespace DkMath.Schanuel
export DkMath.Lib.Algebra (
  differential_mem_span_of_isAlgebraic
  differential_eq_zero_iff
  differential_mem_span_of_mem_adjoin
  differential_mem_span_of_basis
  rank_differential_eq_trdeg)
end DkMath.Schanuel
