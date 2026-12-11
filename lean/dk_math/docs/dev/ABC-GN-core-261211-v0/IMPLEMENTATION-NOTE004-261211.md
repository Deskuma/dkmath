# NOTE-004 — Mason–Stothers と多項式 support / depth

開始時 HEAD `cf22d2b02d709f814001caddcd20920b0bcf3cab`、作業木 clean。`lake-manifest.json` とローカル Mathlib checkout の両方で revision `d13f23b723b8a846827a245b89c10fc7d3f11612` を確認した。DkMath の ABC・Lib を探索し、同等の Mason–Stothers bridge は見つからなかった。

## A: 加法形 Mason–Stothers

`DkMath.ABC.PolynomialBridge` に公開。Field k / DecidableEq k の下で A,B,C ≠ 0、IsCoprime A B、A+B=C を使う。`coprime_sum_left/right` は A,C と B,C の互いに素を導く。

`mason_add` は Mathlib `Polynomial.abc` を (A,B,−C) に適用し、radical の符号不変性を使って ABC の積で述べる。結論は三座標それぞれ `natDegree + 1 ≤ natDegree (radical (A*B*C))`、または三つの derivative が全て 0 という選言。標数仮定なしに後者を落とさない。

`mason_add_max_of_derivative` は少なくとも一つの derivative が非零なら、M = max (max deg A deg B) deg C として `M+1 ≤ R` を示す。`mason_add_max_of_nonconstant` はさらに CharZero k を仮定し、M>0 からこれを得る。C が定数の場合も許容する。

## B: 支持・多重度と符号付き gap

```lean
supportDegree P = (radical P).natDegree
depthDegree P = (divRadical P).natDegree
degreeGap A B C P = (P.natDegree : ℤ) - supportDegree (A * B * C)
maxDegreeGap A B C = (max (max A.natDegree B.natDegree) C.natDegree : ℤ)
                         - supportDegree (A * B * C)
```

`natDegree_eq_support_add_depth` は P ≠ 0 の下で deg P = S(P)+E(P) を示す。`supportDegree_mul` と `depthDegree_mul` は IsCoprime の積について加法性を示し、後者は両因子の非零を要求する。`supportDegree_triple` は R=S(A)+S(B)+S(C)、`degreeGap_output` は G_C=E(C)−S(A)−S(B) を整数の符号付き減算で示す。

非零・互いに素・加法関係と少なくとも一つの非零微分の下で `maxDegreeGap_le_neg_one`, `degreeGap_le_neg_one` を証明した。後者は P=A ∨ P=B ∨ P=C のいずれにも適用できる。`first_depth_budget`, `second_depth_budget`, `output_depth_budget` は各座標の depth + 1 が他の二座標の support の和以下であることを示す。

## C: Wronskian depth budget

`wronskian_sum_right` / `wronskian_sum_left` は A+B=C のとき W(A,C)=W(A,B)=W(C,B) を正しい符号で示す。`divRadical_triple_dvd_wronskian` は各因子の `divRadical_dvd_wronskian_left/right`、pairwise coprime、`IsCoprime.divRadical`、`divRadical_mul` を使い、divRadical(A*B*C) ∣ W(A,B) を証明する。

`depth_sum_le_wronskian` は W≠0 の下で E(A)+E(B)+E(C) ≤ natDegree W を示す。`wronskian_degree_lt` は同じ W≠0 の下で natDegree W < deg A+deg B を Mathlib から得る。`output_depth_budget_of_wronskian` はこれと deg=S+E を組み合わせ、E(C)+1 ≤ S(A)+S(B) を Mason–Stothers 本体とは別の観測経路で導く。各因子の多重度を divRadical で抽出し、共通 Wronskian の可除性を介して次数予算に移す構造である。W=0 には natDegree の厳密評価を適用しない。

上流の主要 API は `Polynomial.abc`、`radical_mul_divRadical`、`radical_mul`、`divRadical_mul`、`divRadical_dvd_wronskian_left/right`、`Polynomial.natDegree_wronskian_lt_add`、`Polynomial.derivative_eq_zero`。非公開の Mathlib `abc_subcall` は参照していない。

## 回帰と整数への輸送境界

`DkMathTest/ABC/MasonStothersBridgeAudit.lean` で以下をカーネル検査した。

1. ℚ[X] の (1,X,X+1): M=1、R=2、W=1。M+1=R。
2. ℚ[X] の (X²,1−X²,1): 和の等式、M=2、および C が定数でも標数 0 の非定数版定理を適用できること。
3. ℚ[X] の (1,1,2): W=0、M=R=0。無条件の M+1≤R は成立しない。
4. ZMod 2[X] の (X²,1,X²+1): 三つの微分が 0、互いに素、M=R=2。X²+1=(X+1)² を利用。
5. ℚ[X] の X+1 と X−1 が互いに素であることと、同じ整数係数を ℤ[X] で 3 に評価した値 4,2 が互いに素でないこと。ℚ から ℤ への環準同型は仮定していない。

| 整数の観測量              | 多項式の観測量              |
| ------------------------- | --------------------------- |
| log n                     | natDegree P                 |
| log rad(n)                | natDegree (radical P)       |
| valuationExcess n         | natDegree (divRadical P)    |
| ABC gap                   | 符号付き degreeGap          |
| 一様定数を要する ABC 予想 | 非退化条件下の負の gap 定理 |

これは観測量の比較であり、両者の同型、評価による互いに素の保存、整数 ABC の証明を意味しない。整数版 ABC、整数への輸送、一般の多重度の微分による一段低下は未証明。

## 監査と次工程

全新規公開 25 宣言について `Lean.collectAxioms` で `propext`, `Classical.choice`, `Quot.sound` のみを許容する監査を追加した。NOTE-002/003 の 8+27 宣言監査は保持。ビルドと監査の実行結果は `evidence/validation-note004.txt` を参照。

NOTE-005 では (X+U)^d−U^d の Polynomial GN を扱う。既存の `DkMath.CosmicFormulaBinom.add_pow_gap_factor`, `GN_eq_sum`、`DkMath.Lib.Cosmic.GNProductDegree.map_GN`, `GN_mul_degree`、`DkMath.Lib.Cosmic.GNPhaseFactorization.GN_eq_nontrivial_phase_prod_range` と今回の `supportDegree_mul`, `depthDegree_mul` が候補となる。非零、互いに素、標数・根の条件と正規化を確かめる必要があり、今回の定理だけでそれらを供給したとは主張しない。
