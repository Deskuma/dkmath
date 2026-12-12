# ABC × GN Core 引き継ぎ

2026-12-13　NOTE-013 開始時 HEAD `09cde0f1da09da3f6de3cae64990baeb41d5cb13`

[研究ノート](ASTRA-RESEARCH-NOTE013.md) ・ [実装報告](IMPLEMENTATION-NOTE013-261213.md) ・ [検証記録](evidence/validation-note013.txt)

## NOTE-013 の入口

1. [ArithmeticDefectHoles](../../../DkMath/ABC/ArithmeticDefectHoles.lean) の `defect_image` で符号を反射し、`holeGap` と `short_of_sums` により個数を高さに戻す。旧 `rectangle` は同じ `rectangle_cover` を使う。
2. [ArithmeticModularHoles](../../../DkMath/ABC/ArithmeticModularHoles.lean) の `pivot_short` が安価な判定。上界が体積を下回らなければ `exact_pivot` で内部の穴を除ける。[回帰](../../../DkMathTest/ABC/ArithmeticHolesAudit.lean) の t64 がその例。
3. 紙上の無限族は使用二座標の共通因子と全体の gcd の差を利用する。全座標の最適化を含む比較、固定冪の一様節約、整数 ABC は未解決。

```bash
./lean-build.sh --agent --check DkMathTest.ABC.ArithmeticHolesAudit
./lean-build.sh --agent --check DkMath.ABC DkMath DkMath.FLT DkMath.Lib DkMathTest
python3 docs/dev/ABC-GN-core-261211-v0/evidence/check-note013.py
```

統合 12,574 ジョブ、エラー・警告ともに零。監査は 514+20 件。

## NOTE-012 の記録

2026-12-13　NOTE-012 開始時 HEAD `225f88c4f8e4cbe5e007fa5a5683ab82baff779f`

[研究ノート](ASTRA-RESEARCH-NOTE012.md) ・ [実装報告](IMPLEMENTATION-NOTE012-261213.md) ・ [検証記録](evidence/validation-note012.txt)

## NOTE-012 の入口

1. [ArithmeticRadicalHeight.lean](../../../DkMath/ABC/ArithmeticRadicalHeight.lean) の `radical_height` が整数版の主結果。証明は `two_pivot_height` → `rectangle` → `separated_zero` と遡れる。x が最小素数のとき係数に現れる 1/x が自由座標の損失を一つ消す。
2. [ArithmeticFibre.lean](../../../DkMath/ABC/ArithmeticFibre.lean) の `fibre_iff` と [回帰](../../../DkMathTest/ABC/ArithmeticAddressAudit.lean) の t32 を併読する。高さから得る三つの区間だけでは整数解を保証できない。
3. [ArithmeticCubicCost.lean](../../../DkMath/ABC/ArithmeticCubicCost.lean) では 3 の固定寄与を先に差し引く。拡張倍率と新しい座標の大きさを別々に追う。

次の研究候補は、小さな R で区間評価が過大になる欠損集合を、法ごとの到達可能値で数え直すこと。特に a=1 では二つの評価集合の非零の共通元を直接探せる。a,b>1 の紙上の漸近評価については、最小素数の選択と ε の定数の Lean 化が残る。

```bash
./lean-build.sh --agent --check DkMathTest.ABC.ArithmeticAddressAudit
./lean-build.sh --agent --check DkMath.ABC DkMath DkMath.FLT DkMath.Lib DkMathTest
python3 docs/dev/ABC-GN-core-261211-v0/evidence/check-note012.py
```

統合 12,571 ジョブ、エラー・警告ともに零。監査は 457+57 件。整数 ABC は未解決。

## NOTE-011 の記録

2026-12-13　NOTE-011 開始時 HEAD `250505ad0a7d5374f581738f1a579b3a905c1b45`

[研究ノート](ASTRA-RESEARCH-NOTE011.md) ・ [実装報告](IMPLEMENTATION-NOTE011-261213.md) ・ [検証記録](evidence/validation-note011.txt)

## NOTE-011 の入口

1. 分離定理のファイルは [ArithmeticSeparation.lean](../../../DkMath/ABC/ArithmeticSeparation.lean)。宣言名は `DkMath.ABC.Arithmetic.unbounded_separation`。生成元に限定する探索では非退化な最小高さを定数倍以内で近似できない。証明では法 q² の Dirichlet を用いた。
2. `ArithmeticLoss` の剰余損失を `ArithmeticGap` に渡す。U は三つの上界の最小なので、第一の対からの損失をそのまま引かず `forced` を使う。
3. `ArithmeticGNLift` の `lift_W` と `joint_height` の仮定を区別する。次は rad(abc)<c での非退化重みと k の同時評価が課題。

```bash
./lean-build.sh --agent --check DkMathTest.ABC.ArithmeticWronskianAudit
./lean-build.sh --agent --check DkMath.ABC DkMath DkMath.FLT DkMath.Lib DkMathTest
```

統合 12,564 ジョブ、エラー・警告ともに零。新規 86 件、既存 371 件の監査を確認した。整数 ABC は未解決。

## NOTE-010 までの記録

2026-12-12　`dev/ABC-GN-core-261211-v0`　実装開始時 HEAD `c301e95c12eba9204cfa07c4d849723a4d38f00d`

**レビュー可能。** NOTE-010 の必須項目、回帰、選択宣言の公理監査、指定の統合ビルドを完了した。develop 向け PR のレビュー対象は NOTE-001〜010 の形式化と部分定理である。整数 ABC の証明は未完。作業木にある新規ファイルもレビューに含める。

最初に [RESEARCH-FRONTIER.md](RESEARCH-FRONTIER.md) を参照すると、各宣言の仮定、証明済みの結論、未供給の前提を辿れる。証明の発想、失敗例と比較資料は [ASTRA-RESEARCH-NOTE010.md](ASTRA-RESEARCH-NOTE010.md)、変更内容は [実装報告](IMPLEMENTATION-NOTE010-261212.md) にある。

## 研究の流れ

| NOTE                                                                                                                      | 再利用する成果                                                                                    | その先で必要なこと                                                                                                             |
| ------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------ |
| [001](IMPLEMENTATION-NOTE001-261211.md)・[002](IMPLEMENTATION-NOTE002-261211.md)                                          | 旧 ABC 公理の撤去、`ABCConjecture` と `ABCBoundAt`、正入力と自然数版の橋                          | 旧 density・Chernoff・diagonal の独自公理から切り離して宣言単位で監査する。                                                    |
| [003](IMPLEMENTATION-NOTE003-261211.md)                                                                                   | gap、quality、square tail、有限例外の同値                                                         | 定数を各点の外で選び、ε を固定する主張と全 ε の主張を区別する。                                                                |
| [004](IMPLEMENTATION-NOTE004-261211.md)・[005](IMPLEMENTATION-NOTE005-261212.md)・[006](IMPLEMENTATION-NOTE006-261212.md) | Mason–Stothers、GTail、Frobenius、微分重複度、reduced Wronskian                                   | 非零性と標数を保持する。次数から評価値の depth への直接輸送には反例がある。                                                    |
| [007](IMPLEMENTATION-NOTE007-261212.md)                                                                                   | 整数評価、Bézout 証明書、共有 support の補正、非有界族、単純根の一意 lift、多項式上の可除性       | 整数係数 factorization certificate と bad-prime 自動生成は補助課題。                                                           |
| [008](IMPLEMENTATION-NOTE008-261212.md)                                                                                   | 奇素数 LTE、Kummer carry、和の消去、一般 GN lift、条件付き ABC                                    | 前半は部分実装時の記録。最終状態は Instructions-007 に基づく継続実装の章。一般の反復では互いに素性を各段で確認する必要がある。 |
| [009](IMPLEMENTATION-NOTE009-261212.md)                                                                                   | 固定奇素数での calibration 同値、出力制限付きの評価、三次 7 進の無界性                            | 独立な support と tail の affine 上界は未供給。                                                                                |
| [010](IMPLEMENTATION-NOTE010-261212.md)                                                                                   | 正確な浅層・尾部、高さでの失敗条件、例外出力密度 0、三次殻、指数 1/6 の線形和、二点・三点の行列式 | 例外出力の一様有界性と入力 radical の同時評価が本題に残る。                                                                    |

## 依存と検証

作業場所は `lean/dk_math`。以下は `DkMath/ABC` 内のファイル名から拡張子を省略したもの。

- `GNCalibrationDepthFrontier` → `GNCalibrationExactCutoff`。`GNBalanceDepthLayers` の局所質量を用いる。
- `ABCFiniteException` と `GNUniformCalibration` → `ABCHeightFrontier` → `ABCHeightDensity`。最後の計数には `TailSquareBridge` と `TailRadicalBasic` を使用。三次の平均評価に依存しない。
- `GNExcessCubicResearchFrontier` と `GNExcessCubicShellParameterBounds` → `GNCubicShellFrontierBridge` → `GNCubicShellCount` → `GNCubicShellMoment`。最後に `GNExcessEulerMajorant` を接続。実現済みの全重複部分に限る。
- `GNKummerChannels` と `DkMath.NumberTheory.GNThreeQuadratic` → `GNCubicDeterminant`。入力を変えた場合に再利用できる。
- 公開入口は `DkMath.ABC`、回帰入口は `DkMathTest.ABC`。`DkMathTest/ABC/ABCResearchFrontierAudit.lean` の `fresh` と `reused` に追加宣言を分けた。

```bash
./lean-build.sh --agent --check DkMathTest.ABC.ABCResearchFrontierAudit DkMath.ABC DkMath DkMath.FLT DkMath.Lib DkMathTest
git diff --check
```

[最終検証](evidence/validation-note010.txt) は 12,548 ジョブ、エラー 0、警告 0。選択した 325 件は `propext`、`Classical.choice`、`Quot.sound` のみ許容。旧 `Keystone_density_zero_fraction` の `MiddleBand_exception_bound` 依存は別枠で表示される。新しい出力密度定理でこの旧経路を使用していない。

## NOTE-010 から持ち越した研究候補

1. **例外出力での入力 radical**。整数 ABC に直結する。`abcHeightExceptionalOutputs_card_le` は \(r=\operatorname{oddPart}(c)\le\operatorname{rad}(c)\) まで使う。次は \(c=rd^2\) を固定し、全ての原始分解に対して \(\operatorname{rad}(ab)\) が小さくなり得る範囲を調べる。特に \(c=2^n\) が出力のみの議論を試す例になる。X に独立な一様上界を補題の前提に置くと `abcConjecture_iff_bounded_height_count` によって循環する。
2. **三次切片の重み付き計数**。`cubicShellFiber_bounds` は同じ r の下で u と s を別々に数える。次は \(4u^2r^3s=(2a+3)^2+3\) の同時制約を使って、上端の殻で節約できるかを調べる。\(D\) が \(X^2\) 規模なら線形 \(3/8\) モーメントには各殻で \(O(X^{1/4})\) が必要。これだけでは全殻の和の十分条件にはならない。Pell 点を捨てない。
3. **変動する b と合同格子**。`cubic_three_overlap_bound` で共通因子 m、三つの入力共有因子、行列式のサイズを同時に扱う。まず固定 m での原始点の配置を評価し、次に m が変わる場合に同一の点が何回数えられるかを調べる。大きな m を共有しない孤立点には新しい論証が必要。

三方向はそれぞれ独立して検証できる。有限モーメントが強化されても、そのまま全正 Triple の一様 calibration を与える経路は確立していない。
