# ROADMAP

branch: `dev/ABC-GN-core-261211-v0`

| NOTE | 研究テーマ                   | 状態                                                                        |
| ---- | ---------------------------- | --------------------------------------------------------------------------- |
| 001  | ABC 公理・依存監査           | 完了（旧研究の独自公理は残存）                                              |
| 002  | ABCConjecture 正規化         | 完了                                                                        |
| 003  | SquareTail・Quality・Epsilon | 完了（同値と有限例外、ABC 自体は未証明）                                    |
| 004  | Mason–Stothers Bridge        | 完了（多項式の次数分解・評価、整数への輸送は未証明）                        |
| 005  | Polynomial GN                | 完了（Frobenius・Wronskian、整数への輸送は未証明）                          |
| 006  | Multiplicity Derivative      | 完了（局所則・reduced budget・標数0 gcd bridge）                            |
| 007  | Integer–Polynomial Transport | 完了（評価 defect・一意 lift・多項式 reduced divisibility）                 |
| 008  | GN–Kummer–ABC                | 完了（境界 LTE・carry・最小付値・一般 lift・条件付き ABC 橋）               |
| 009  | Balance Calibration          | 完了（一様同値・限定族・固定 depth cap の反例・条件付き尾部評価）           |
| 010  | Research Frontier            | 完了（正確な切断・高さ例外・三次殻・整数行列式、整数 ABC は未解決）         |
| 011  | Arithmetic Wronskian         | A–D の核と独立の分離定理を証明。非退化高さの大域評価は未解決                |
| 012  | 素数住所と非退化高さ         | 長方形の鳩ノ巣原理、R<c の有限高さ評価、共通シフトの穴、GN 拡張コストを証明 |
| 013  | Defect Holes                 | 到達欠損の剰余別上界・内部の穴の正確な計数・高さ証明。無限族の比較は紙上で証明 |

## NOTE-013 到達点

- 欠損の有限像を GAP-001 で計数し、各剰余で連続部分だけを残す公式を Lean で証明した。
- 1+80 と 1+2400 で最小高さ 4 と 20 を計数から回収した。1+63 では同じピボットで内部の穴 16 個が判定を変える。
- 紙上で R<c の単位成分を含む無限族を構成した。使用座標を二つに固定したとき、旧区間判定と新判定の高さの比は非有界。整数 ABC は未解決。

[研究ノート](ASTRA-RESEARCH-NOTE013.md) ・ [実装報告](IMPLEMENTATION-NOTE013-261213.md) ・ [検証記録](evidence/validation-note013.txt)

## NOTE-012 到達点

- 素数住所の合同から同じ欠損・同じ W の収容量を 1 に抑える長方形を設計した。二つの自由座標と R による十分条件を Lean で検証した。
- 紙上の系は a,b>1 かつ R<c で H₀≪ε c^(1+ε)/√R。R≥c^δ を課せば固定指数の節約が得られる。小さい R を含む全域の一様節約と整数 ABC は未解決。
- 共通シフトの穴、指数だけでは検出できない 2 の強制、GN 拡張の最小倍率と高さ障害を記録した。既存 457 件と追加 57 件の監査、回帰、統合ビルドが完了。

[研究ノート](ASTRA-RESEARCH-NOTE012.md) ・ [実装報告](IMPLEMENTATION-NOTE012-261213.md) ・ [検証記録](evidence/validation-note012.txt)

## NOTE-011 到達点

- 緩和像 Lℤ、実像 Δℤ、退化傾き Jℤ を計算し、三成分の不足を GAP-001 と対数 calibration に接続した。
- 平衡な |W|=Δ の最小高さと W≠0 の最小高さの比は非有界。第三成分の gcd に由来する剰余損失と GN の同時平衡に必要な下限も証明した。
- 既存 371 件と追加 86 件の公理監査、回帰、統合ビルドを完了。次の課題は R<c に限った高さと倍数 k の同時制御。

[研究ノート](ASTRA-RESEARCH-NOTE011.md) ・ [実装報告](IMPLEMENTATION-NOTE011-261213.md) ・ [検証記録](evidence/validation-note011.txt)

## NOTE-010 到達点

- 全ての正の原始分解を対象に、違反する分解が一つでもある出力の個数を `2 X^(1−η/2)` 以下に抑えた。出力の自然密度は 0。各 η の一様な個数上界は ABC と同値で未証明。
- b=1 では異なる全重複部分の殻個数が `14 (X+1)^(2/3)` 以下。全入力を含む指数 1/6 の線形モーメントを証明した。指数 3/8 の線形評価は未解決。
- 二点の共通素数冪の分枝と、三点の共通約数・対応成分の gcd を含む行列式制約を証明した。
- 既存 214 件と追加 111 件の公理監査、回帰、統合ビルドが完了した。

[証明境界](RESEARCH-FRONTIER.md) ・ [研究記録](ASTRA-RESEARCH-NOTE010.md) ・ [実装報告](IMPLEMENTATION-NOTE010-261212.md) ・ [検証記録](evidence/validation-note010.txt) ・ [引き継ぎと次の候補](HANDOFF-ABC-GN-core.md)

次の独立研究候補は、三次殻の重み付き計数、変動する b を持つ原始対の配置、薄い例外出力上での入力 radical の下界。
