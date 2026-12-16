/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Schanuel.Criteria
import DkMath.Schanuel.EulerExtraction
import DkMath.Schanuel.PhaseBridge
import DkMath.Schanuel.ScaleExchange

import DkMath.Schanuel.ExponentialQuotient

import DkMath.Schanuel.ExponentialSum
import DkMath.Schanuel.Transcendence

import DkMath.Schanuel.HalfTurnTranscendence

import DkMath.Schanuel.EulerGate

import DkMath.Schanuel.DirectGN

#print "file: DkMath.Schanuel"

/-!
# シャヌエル予想と指数差分

* `DkMath.Schanuel.SchanuelConjecture` は有限集合による予想の定式化。
* `DkMath.Schanuel.schanuel_iff_independent_families` は有限独立族による表示との同値。
* `DkMath.Schanuel.unitHalfTurn_bound_iff` は二点における下界と e, π の独立性の同値。
* `DkMath.Schanuel.tendsto_complexGN_intrinsicKernel` は複素 GN と内在位相を結ぶ。

予想から導く定理は引数として仮説を受け取る。
-/
