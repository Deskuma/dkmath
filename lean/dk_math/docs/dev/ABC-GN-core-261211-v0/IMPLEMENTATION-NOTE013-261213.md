# NOTE-013 実装報告　Defect Holes

2026-12-13　`dev/ABC-GN-core-261211-v0`　開始時 HEAD `09cde0f1da09da3f6de3cae64990baeb41d5cb13`

[研究ノート](ASTRA-RESEARCH-NOTE013.md) ・ [検証記録](evidence/validation-note013.txt) ・ [数値検算](evidence/check-note013.py)

## 研究結果

**PROVED in Lean**　欠損の全到達集合と未到達部分の個数を分離した。ピボットの補集合だけを列挙し、各剰余内で最小の和から最大の和までの幅を数えた。単一ピボットの場合は、同じ剰余で次の和に届く前に各列を切ると正確な到達数が得られる。

**高さ証明**　1+80=81 と 1+2400=2401 で高さ上界 4 と 20 を計数から回収した。NOTE-011 で証明した下限と一致する。5+27=32 と 3+125=128 の上界は 3 と 6。全て R<c であり、`pivot_short` による証明には直接構成した重みを渡していない。さらに 1+63=64 で、剰余上界 181 から内部の穴 16 を除くと、180 点に対し 165 個しか欠損値がない。`exact_pivot` と `short_of_sums` により高さ上界 5 を証明した。

**紙上の無限族**　R<c の単位成分を含む列で H₀/c≪log log log c / log log c を導いた。同じ二座標だけを使う場合に、従来の区間判定と新しい剰余判定が保証する最小高さの比は非有界。非使用座標が全体の gcd を 1 に落とす一方、使用係数は任意に大きい 2 の冪を共通に持つ。[証明と比較範囲](ASTRA-RESEARCH-NOTE013.md) を参照。一般の三つ組に対する固定冪の節約と整数 ABC は未解決。

## 実装

名前空間は `DkMath.ABC.Arithmetic`。公開入口は [DkMath.ABC](../../../DkMath/ABC.lean)。

- [ArithmeticPacking](../../../DkMath/ABC/ArithmeticPacking.lean) の `rectangle_cover` に有限被覆を渡せるようにした。`defect_slots` を公開し、旧 `rectangle` は同じ型で復元した。差を取った後の非退化性は既存の `separated_zero` に依存する。
- [ArithmeticDefectHoles](../../../DkMath/ABC/ArithmeticDefectHoles.lean) の `defect_image` で反射の両方向、`sum_endpoints` で両端と整除性を示した。`holeGap` は GAP-001 の `GapStructure` を用いる。
- [ArithmeticModularHoles](../../../DkMath/ABC/ArithmeticModularHoles.lean) の `modular_bound` は任意のピボット集合と正の共通約数に対応する。`exact_pivot` は単一ピボットを対象に、最後の許容基点に各和を割り当て、交わらない有限和として個数を計算する。

## 回帰と公理監査

[ArithmeticHolesAudit](../../../DkMathTest/ABC/ArithmeticHolesAudit.lean) に 12 個の example。幅零、補集合の和が零のみの場合、法 1、固定した 5 組の高さ証明を含む。
新規公開 20 件（既存非公開補題の公開を含む）について `Lean.collectAxioms` で `propext`、`Classical.choice`、`Quot.sound` だけを許可した。従来の 514 件を含む計 534 監査項目を確認した。旧研究の全宣言に対する監査を意味しない。

作業場所は `lean/dk_math`。Lean 4.34.1、Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`。キャッシュを保持した。

```bash
./lean-build.sh --agent --check DkMathTest.ABC.ArithmeticHolesAudit
./lean-build.sh --agent --check DkMath.ABC DkMath DkMath.FLT DkMath.Lib DkMathTest
python3 docs/dev/ABC-GN-core-261211-v0/evidence/check-note013.py
git diff --check
```

集中ビルドは 8,963 ジョブ、41.12 秒。統合ビルドは 12,574 ジョブ、37.29 秒。いずれも終了値 0、エラー 0、警告 0。
独立検算で指定 7 例と追加 1 例の幅、退化排除条件、剰余上界、正確な到達数を確認した。無限族の最初の 5 素数では巨大な c を展開せず、構成に必要な法 p^(e+1) の合同を確認した。
