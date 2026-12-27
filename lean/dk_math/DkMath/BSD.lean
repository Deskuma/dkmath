/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.Gap
import DkMath.BSD.BinaryPointCount
import DkMath.BSD.GapObservation
import DkMath.BSD.Intersection
import DkMath.BSD.Observation
import DkMath.BSD.PascalTrace
import DkMath.BSD.TraceLimit
import DkMath.BSD.PrimeSum
import DkMath.BSD.LocalWindow
import DkMath.KUS.PascalObservation
import DkMath.DynamicHarmonic.Projection

#print "file: DkMath.BSD"

/-!
# Birch and Swinnerton-Dyer 予想と局所消失次数

`DkMath.BSD.RankConjecture` は ℚ 上の階数版の命題。
`rankConjecture_iff` は必要な存在条件を保持して二つの含意に分解する。
`rankFormula_iff_limit` は各曲線の階数等式を対数微分の極限で特徴付ける。
`rankFormula_iff_primeSum` には素数冪和の誤差評価が必要となる。
`localTrace_lift` は良い還元の局所係数を GN と Beam の整除性に接続する。
`tendsto_localTrace` でその p 進極限を Teichmüller 代表と同定する。
`Binary.trace_eq_count` は y² + y = x³ の奇数次と二次の拡大体で点数を確認する。
`localWindow_eq` は良い還元の範囲で、曲線の局所係数から有限素数冪和を再構成する。

実装と仮定の対応は `docs/dev/BSD-conjecture-261221-v0/README.md` に記載。
-/
