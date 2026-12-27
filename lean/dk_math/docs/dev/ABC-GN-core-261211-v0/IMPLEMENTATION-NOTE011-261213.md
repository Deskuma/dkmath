# NOTE-011 実装報告　算術 Wronskian と均衡

2026-12-13　`dev/ABC-GN-core-261211-v0`　開始時 HEAD `250505ad0a7d5374f581738f1a579b3a905c1b45`

[研究ノート](ASTRA-RESEARCH-NOTE011.md) ・ [証明境界](RESEARCH-FRONTIER.md) ・ [検証記録](evidence/validation-note011.txt)

## 研究上の結果

**PROVED**　`unbounded_separation` は、任意の K と下限 N に対し、c>N の同じ三つ組の上で、非退化な平衡重み ξ を構成した。|W|=Δ を実現する全ての平衡重み η に対し K H(ξ)<H(η) が成立する。
`exact_image` と `delta_pos` が比較先の存在を保証する。a=2、c 素数の族で、奇数 W に強制される 2H+|W|≥c と偶数 W の疎な構成を組み合わせた。素数の供給には固定 Mathlib の `Nat.forall_exists_prime_gt_and_modEq` を使用した。

**PROVED**　`residue_bound` は H を固定し、二つの端点からの距離の差を g(c) で還元した。符号が反対の W にも同じ損失が生じる。三対の最小を取ったとき既に消費した分を引き、`improved` で Lνk+F≤U を得た。4+5=9、H=3 で U=72、|W|=60、F=12 を両符号の回帰で確認した。任意の奇数 H≥3 での達成構成は研究ノートに紙上の証明を記した。

## Lean の構成

公開経路は [DkMath.ABC](../../../DkMath/ABC.lean)。次表の名前空間は `DkMath.ABC.Arithmetic`。

| ファイル                                                                                                             | 主な宣言と役割                                                                                               |
| -------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------ |
| [ArithmeticDerivative](../../../DkMath/ABC/ArithmeticDerivative.lean)                                                | `deriv_mul`, `deriv_pow`, `block_factor`, `block_image`, `block_lift`。積と冪の微分、有限支持の独立な評価    |
| [ArithmeticImage](../../../DkMath/ABC/ArithmeticImage.lean)                                                          | `L_rad`, `relaxed_image`, `L_dvd_W`。square tail の緩和像                                                    |
| [ArithmeticLattice](../../../DkMath/ABC/ArithmeticLattice.lean)                                                      | `exact_image`, `delta_pos`, `L_dvd_delta`。三つの小行列式を Bézout で直接持ち上げた                          |
| [ArithmeticLocal](../../../DkMath/ABC/ArithmeticLocal.lean)                                                          | `extra_prime`, `local_slope`。素因数を一つ除いた積で局所合同式を取り出した                                   |
| [ArithmeticBound](../../../DkMath/ABC/ArithmeticBound.lean)・[ArithmeticLog](../../../DkMath/ABC/ArithmeticLog.lean) | `S_sum`, `sigma_eq`, `W_le_U`, `c_bound`, `c_log_bound`。自然数の上界から有理数・実数へ移した                |
| [ArithmeticSlope](../../../DkMath/ABC/ArithmeticSlope.lean)                                                          | `common_slope`, `unit_slope`, `slopes`, `nondegenerate`。Jℤ と評価零の区別                                   |
| [ArithmeticLoss](../../../DkMath/ABC/ArithmeticLoss.lean)・[ArithmeticGap](../../../DkMath/ABC/ArithmeticGap.lean)   | `residue_bound`, `gaps_comp`, `improved`, `log_gaps`, `log_calibration`。GAP-001 と `Triple.abcGap` を再利用 |
| [ArithmeticSeparation](../../../DkMath/ABC/ArithmeticSeparation.lean)                                                | `forbidden_strip`, `odd_cost`, `unbounded_separation`。小さな W と小さな H の分離                            |
| [ArithmeticGNLift](../../../DkMath/ABC/ArithmeticGNLift.lean)                                                        | `lift_W`, `lift_tail`, `joint_height`。既存 `Triple.gnPowerLift`、平衡条件を式ごとに明示                     |

## 検証

Lean 4.34.1、Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`。作業場所は `lean/dk_math`。

```bash
./lean-build.sh --agent --check DkMathTest.ABC.ArithmeticWronskianAudit
./lean-build.sh --agent --check DkMath.ABC DkMath DkMath.FLT DkMath.Lib DkMathTest
git diff --check
```

- [回帰と監査](../../../DkMathTest/ABC/ArithmeticWronskianAudit.lean) に 18 個の example。零・空台、単位境界、三点、退化の二種、正負、像、実際の GAP 成分を検査した。1+108、1+80、1+2400 の整数探索を再計算し、H の最小値 108、4、20 を達成例と普遍下限の両側から確認した。
- 新規公開定義 29 件と定理 57 件を `Lean.collectAxioms` で検査した。許容集合は `propext`、`Classical.choice`、`Quot.sound`。既存 325 件と GAP-001 の 46 件を保ち、計 457 監査項目。依存先の旧研究全体についての無公理性を主張しない。
- 集中ビルドは 8,976 ジョブ、19.47 秒。統合ビルドは 12,564 ジョブ、24.36 秒。いずれも終了値 0、エラー 0、警告 0。キャッシュを維持した。

## 境界

**CONDITIONAL**　`joint_height` で元の W≠0 と二つの平衡式を要求した。これらの同時可解性を前提なしに使っていない。

**OPEN**　整数 ABC と、R<c での非退化重みの一様な高さ評価。最小値の分離を示す族では R≥c。今回の主眼を高さと不足の結合に置き、副次候補 E の固定 radical 計数は形式化の対象外とした。`ABCConjecture` の量化と既存の監査対象を維持した。
