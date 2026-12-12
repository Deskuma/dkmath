# NOTE-001 — ABC 公理・依存関係監査

2026-12-11。開始時 HEAD は `0b2d365576f813e11c511642d1bbc4bc6edd3e40`、指示書の基準コミットとは異なる。作業開始時の Git 作業木は clean。

## 宣言の分類

* PROVEN: `Triple.c_mul_rad_ab_eq_sqTail_mul_rad_abc`、`Triple.abcGap_eq_valuationExcess_sub_log_rad_ab`、`Triple.quality_eq_one_add_abcEpsilon`、`Triple.GNValuationExcess_gt_of_quality_gt`。Lean の `collectAxioms` でそれぞれ `propext`, `Classical.choice`, `Quot.sound` のみ。`Triple` の定義元に独自公理があることと、これらの定理がその公理に依存することは別である。
* CONDITIONAL: `eventually_quality_lt_one_add_of_abc_bound` は与えられた上界を入力とする定理。新 API `abc_main_of_conjecture` は `ABCConjecture` を入力とする。新旧境界の同値も Lean で検査した。
* AXIOM-DEPENDENT: 旧 `abc_main` は `abc_main_axiom` に直接依存していた。下記の既存経路も独自公理依存であり、今回撤去していない。
* PLACEHOLDER: 旧 `K_eps` は常に 2 を返し ABC 定数の性質を提供しない。`Janson_downward_tail_skeleton`, `Suen_upper_tail_skeleton` は命題自体が不透明な `axiom ... : Prop` であり、具体的な確率不等式ではない。
* FRONTIER: `GNExcessCubicRealizedLargeModulusShellCount` の非自明な上界（`GNExcessCubicResearchFrontier.lean`）；ABCConjecture 自体。
* FALSE-TARGET: 今回調査した範囲では具体的な反例を確認していない。未確認の命題を反例済みとして扱わない。

## ソース中の独自公理

以下は `DkMath/ABC` 配下の `axiom` 宣言のソース検索で得た一覧。実際に import されるか、証明で使われるかは別の問題である。該当ファイルを網羅的に Lean で個別コンパイルしたわけではなく、単独ビルドを保証する一覧ではない。

| ファイル                          | 宣言                                                                                                                                                         |
| --------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `ABCMainTheorem.lean`             | `abc_main_axiom`（今回撤去）                                                                                                                                 |
| `Triple.lean`                     | `Squarefull_determinism_strong`                                                                                                                              |
| `RatioBound.lean`                 | `MiddleBand_exception_bound`                                                                                                                                 |
| `AdjacentDiagonalBasic.lean`      | `Bad_diff_uniform`, `Bad_diagonal_sublinear`, `adjacent_quality_le_ae`, `Bad_diagonal_sublinear_k`, `adjacent_quality_le_ae_k`                               |
| `MiddleBandJansonSkeleton.lean`   | `middleBandBlockBound`, `MiddleBand_exception_bound'_via_dyadic`, `MiddleBand_exception_bound'`, `Janson_downward_tail_skeleton`, `Suen_upper_tail_skeleton` |
| `ChernoffSinglePrime.lean`        | `Chernoff.mgf_padic_excess_bound_uniform`                                                                                                                    |
| `JansonFiniteUniform.lean`        | `adjK_quality_density_one`, `tendsto_grid_bad_fraction_zero`                                                                                                 |
| `ABC#Research.lean`               | `quality_le_of_not_bad`                                                                                                                                      |
| `Demo/ABCSolvedProofSamples.lean` | `card_filter_le_exp_markov`, `mgf_padic_excess_bound_uniform`                                                                                                |

ソース検索で `JansonRoadmap.lean`、`ABC#Research.lean`、`Demo/ABCWorking.lean` に `sorry` / `admit` を確認した。ただし、それらの個々の宣言が今回の公開入口で elaboration されることや、この入口の宣言への推移依存は示していない。コメント中の `sorry` 記述や過去の研究文書は証明穴の実在を示すものではない。`DkMath` 配下の行頭 `axiom` 検索では ABC 以外の宣言は見つからなかったが、これは全依存パッケージの全宣言を調べた結果ではない。

## 宣言単位の監査結果

再現可能な回帰監査は `DkMathTest/ABC/ConjectureAudit.lean`。代表的な旧研究定理に対する `#print axioms` の結果は evidence に収録。

| 定理                                     | 上記の論理公理以外の依存                               |
| ---------------------------------------- | ------------------------------------------------------ |
| `Keystone_density_zero_fraction`         | `MiddleBand_exception_bound`                           |
| `tendsto_adjK_bad_fraction_zero`         | `Bad_diff_uniform`, `MiddleBand_exception_bound`       |
| `Keystone_bridge_quality_adjacent_imp`   | `Bad_diagonal_sublinear`, `adjacent_quality_le_ae`     |
| `Keystone_bridge_quality_adjacent_imp_k` | `Bad_diagonal_sublinear_k`, `adjacent_quality_le_ae_k` |
| `Chernoff.chernoff_single_prime_uniform` | `Chernoff.mgf_padic_excess_bound_uniform`              |

これは選択した宣言の推移的公理監査であり、ABC 名前空間の全定理の依存一覧ではない。既存の `Lean.collectAxioms` による監査様式を再利用した。

## 外部参照と保存

ABC 外の直接 import は `Basic/Nat`、`CosmicFormula`、`FLT`、`Collatz`、`NumberTheory`、`Petal`、`RH` の各ファイルに存在し、主に `Rad`、`PadicValNat`、`Square`、`ValuationFlowBridge` などを参照する。旧 `abc_main`、`abc_main_axiom`、`K_eps` の Lean ソース中の参照は旧定義ファイル内のみだった（文書やコメントを除く）。上記の既存公理は撤去せず、関連成果は変更していない。
