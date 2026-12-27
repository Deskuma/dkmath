# NOTE-003 — 一様上界と有限例外

開始時 HEAD `9e3757ae0134917d631d6aef9e3014598ecd2a74`、作業木 clean。`ABC` と `Lib` の定理を探索した結果、点ごとの一様同値・有限例外の双方向は見当たらず、既存の SquareTail と epsilon の恒等式・片方向補題を再利用した。

## A: 正の三つ組における同一定数の同値

`ABCUniformEquivalence.lean` の `Triple.abc_bound_iff_squareTail_bound`、`Triple.abc_bound_iff_abcGap_le_affine`、`Triple.abc_bound_iff_valuationExcess_le`、`Triple.abc_bound_iff_abcEpsilon_le`、`Triple.abc_bound_iff_quality_le` を追加。`Triple.abcGap_le_affine_iff_abcEpsilon_le` は任意の加法定数 C に対する補助同値。いずれも `0 < T.a`, `0 < T.b` を要求し、乗法定数は正とする（1 以上は不要）。ε は任意の実数、intrinsic epsilon は符号付きである。

元の `Triple.c_div_rad_abc_eq_sqTail_div_rad_ab`、`Triple.abcGap_le_mul_radLog_add_log_of_abc_bound`、`Triple.abcEpsilon_le_add_div_of_abcGap_le_affine`、`Triple.abcGap_eq_valuationExcess_sub_log_rad_ab`、`Triple.quality_eq_one_add_abcEpsilon` 等を使う。`sqTail c = c / rad c` は最大平方約数ではない。

## B: 一様命題

`ABCSquareTailBoundAt` は K ≥ 1、`ABCGapBoundAt`・`ABCEpsilonBoundAt`・`ABCQualityBoundAt` は C ≥ 0 を、いずれも全正三つ組の量化より外側に置く。`abcBoundAt_iff_squareTail` は同じ K を使い、`abcBoundAt_iff_gap` は C = log K と K = exp C で輸送する。`abcGapBoundAt_iff_epsilon`、`abcEpsilonBoundAt_iff_quality`、`abcBoundAt_iff_epsilon`、`abcBoundAt_iff_quality` と `abcConjecture_iff_squareTail/gap/epsilon/quality` を公開した。これらは命題間の証明済み同値であり、ABCConjecture の証明ではない。

## C: 有限例外

`ABCFiniteException.lean` の `abcEpsilonExceptions δ` は正の三つ組で δ < intrinsic epsilon の集合。

- `abcBoundAt_of_finite_epsilonExceptions`: 有限集合上の gap − δ·radLog を上から抑え、最大値と 0 を使って一つの C に吸収する。空集合も含む。
- `radLog_lt_of_exception_of_abcBoundAt`、`exists_c_bound_of_abcBoundAt_of_lt`: ε < δ の指数余裕で radLog と c を一様に抑える。後者は 0 ≤ ε も要求する。
- `finite_triples_of_c_bound`: a,b ≤ c と、(a,b) が三つ組を決定することから有限性を示す。rad の有界性のみから有限性を結論しない。
- `finite_epsilonExceptions_of_abcBoundAt`: 0 ≤ ε < δ で ABCBoundAt ε から有限例外を得る。
- `abcConjecture_iff_finite_epsilonExceptions`: 順方向には ε = δ/2 を取り、逆方向は有限例外の吸収を使う。同一指数 ε の上界から Fε の有限性は主張しない。

## 回帰・監査・境界

`UniformEquivalenceAudit.lean` で (1,8,9), (1,2,3), (1,1,2) の radical / sqTail、比 3/2・1/2、gap の正負、境界の epsilon = 0 と quality = 1 を検査した。NOTE-002 の正整数条件と旧自然数版の同値は維持している。

新規公開定義と定理の推移的依存を `Lean.collectAxioms` で許容リストに照合し、NOTE-002 の 8 宣言監査も維持した。旧密度定理の独自公理依存は情報出力として残し、その依存が将来なくなることを失敗とする assertion は削除した。結果と実行コマンドは evidence を参照。独自公理を含む旧研究経路を有限性の供給源には使っていない。

整数 ABC 予想、上記と同値な一様命題、有限例外の各全称命題は研究上未証明。NOTE-004 の Mason–Stothers 比較と整数への輸送は未着手。
