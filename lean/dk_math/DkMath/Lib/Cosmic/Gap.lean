/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.Gap.Analytic
import DkMath.Lib.Cosmic.Gap.Closure
import DkMath.Lib.Cosmic.Gap.CarryOrder
import DkMath.Lib.Cosmic.Gap.Hasse
import DkMath.Lib.Cosmic.Gap.Moment
import DkMath.Lib.Cosmic.Gap.PascalTail
import DkMath.Lib.Cosmic.Gap.Structure

#print "file: DkMath.Lib.Cosmic.Gap"

/-!
# Gap の構造と次数の復元

* `gapState_cosmic` は再帰と行列で生成した状態から宇宙式を復元する。
* `nested_gap_conservation`、`nested_body_limit` は残余を含む有限和と極限を与える。
* `pascalWeight_tail` は単位の展開を任意の次数で切り、GTail と対応させる。
* `gap_observation` は単位評価、微分、重複度、Euler 作用を比較する。
* `gn_order`、`tail_order_eq_carryOrder` は法 p^s での次数を Pascal 行から求める。
* `remainder_order` は二項展開から定数パラメータに依存しない重複度を取り出す。
* `taylor_order`、`leading_limit`、`order_iff_logDeriv_limit` は複素解析での観測を比較する。

名前空間は `DkMath.Lib.Cosmic.Gap`。
-/
