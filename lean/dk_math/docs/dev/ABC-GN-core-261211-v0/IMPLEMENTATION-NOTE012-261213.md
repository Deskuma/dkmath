# NOTE-012 実装報告　素数住所と非退化高さ

2026-12-13　`dev/ABC-GN-core-261211-v0`　開始時 HEAD `225f88c4f8e4cbe5e007fa5a5683ab82baff779f`

[研究ノート](ASTRA-RESEARCH-NOTE012.md) ・ [検証記録](evidence/validation-note012.txt) ・ [整数検算](evidence/check-note012.py)

## 何が分かったか

- **PROVED in Lean**　符号付き j=W/L で p∣j と p∣eₚξₚ は同値。固定欠損の二点の差を取る際に利用した。各ブロックに自由な座標を高々一つ残し、一ブロックの傾きを零に固定すれば、同じ欠損かつ同じ W の点の収容量は高々一つになる。差を取る前の各点に平衡を仮定しない。
- **PROVED in Lean**　各ブロックの最小素因数のうち小さい二つを自由にすると、R<c で (c(1+E)B)²≤H²R が非退化重みの十分条件となる。E は指数総和、B は p∣eₚ の素数の積。正確な素数対の仮定は `radical_height` に明記した。
- **紙上の系**　三成分がすべて 1 より大きい R<c の族で、任意の ε>0 に対し H₀≪ε c^(1+ε)/√R。B≪ε c^ε の評価と素数対の選択を研究ノート §1 に記した。固定 δ>0 で R≥c^δ のとき冪節約を得る。R が小さい側の一様評価は未解決。
- **PROVED in Lean**　5+27=32、j=9 は H≤8 で不可能、H=9 で可能。9+6241=6250 は 2∤e₂ でも 2∣ν。1+80=81 では GN の平衡拡張が可能で、同時非退化解の持ち上げ先の高さは 208656 以上。

## 実装と再利用

公開入口は [DkMath.ABC](../../../DkMath/ABC.lean)。名前空間は `DkMath.ABC.Arithmetic`。

| ファイル                                                                                                                                   | 実装した内容                                                                                                                                                    |
| ------------------------------------------------------------------------------------------------------------------------------------------ | --------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| [ArithmeticDerivative](../../../DkMath/ABC/ArithmeticDerivative.lean)・[ArithmeticLocal](../../../DkMath/ABC/ArithmeticLocal.lean)         | 既存の有限 Bézout を `coefficient_bezout` として公開。局所合同を `reduced_address` に分離し旧 `local_slope` を同じ型で再証明                                    |
| [ArithmeticAddress](../../../DkMath/ABC/ArithmeticAddress.lean)                                                                            | `address_forms`, `prime_address`, `address_gcd`, `address_diff`, `forced_prime`。GAP-001 に接続済みの `lattice_steps` から `address_abs` を導出                 |
| [ArithmeticPacking](../../../DkMath/ABC/ArithmeticPacking.lean)                                                                            | `separated_zero`, `rectangle`。直方体上の欠損を stride の倍数の平行移動に写し、Finset の鳩ノ巣原理で衝突を抽出                                                  |
| [ArithmeticHeight](../../../DkMath/ABC/ArithmeticHeight.lean)・[ArithmeticRadicalHeight](../../../DkMath/ABC/ArithmeticRadicalHeight.lean) | `two_pivot_height`, `radical_height`。局所法で辺長を切り、最小素数による係数の上界と組み合わせた                                                                |
| [ArithmeticFibre](../../../DkMath/ABC/ArithmeticFibre.lean)                                                                                | `attainable`, `fibre_iff`。実像の Bézout 解を基準点に使い、符号付き補正を三つの整数和と共通傾きで記述                                                           |
| [ArithmeticCubicCost](../../../DkMath/ABC/ArithmeticCubicCost.lean)                                                                        | `cubic_balance`, `inherited_prime`, `inherited_three`, `extension_iff`, `extension_scale`, `cubic_prime_cost`。既存 GN の三次式、素数の新旧判定、冪微分を再利用 |

`Hσ/(νk)=(c/R)U/|W|` を上から抑える仮定は使わなかった。固定点での平衡制約と、入力を変更する Hensel 持ち上げを区別した。
指示書の立方体 B_H は紙上で導出し、Lean では非一様幅で収容量を 1 に固定する別の十分条件を実装した。
数値検算は 10 組で両判定と二座標法を比較した。これは条件の鋭さの比較であり、一様性の根拠は有限定理と紙上の不等式にある。

## 検証

Lean 4.34.1、Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`。作業場所は `lean/dk_math`。

```bash
./lean-build.sh --agent --check DkMathTest.ABC.ArithmeticAddressAudit
./lean-build.sh --agent --check DkMath.ABC DkMath DkMath.FLT DkMath.Lib DkMathTest
python3 docs/dev/ABC-GN-core-261211-v0/evidence/check-note012.py
git diff --check
```

- [回帰と監査](../../../DkMathTest/ABC/ArithmeticAddressAudit.lean) に 17 個の example。符号反転、零、指数の例外、単位成分、上限の可否、穴、長方形、GN の旧素数・新素数と倍率を検査した。
- 新規公開 57 件（定義 27、定理 30）。`Lean.collectAxioms` で `propext`、`Classical.choice`、`Quot.sound` だけを許可。既存 457 件を含め計 514 監査項目。旧研究全体を監査対象とする主張はしない。
- 集中 9,064 ジョブ、16.70 秒。統合 12,571 ジョブ、31.01 秒。いずれも終了値 0、エラー 0、警告 0。ビルドキャッシュを保持した。

## 証明境界

**CONDITIONAL**　GN 同時平衡の高さ下限には元の平衡と非退化、持ち上げ先の平衡、左辺 1、補完項の素数性を使った。元の平衡重みだけに適用する下限ではない。

**OPEN**　小さい R に対する短い非退化解の一般構成、単位成分を含む一様評価、整数 ABC。既存 `ABCConjecture` と `ABCBoundAt` は変更していない。
