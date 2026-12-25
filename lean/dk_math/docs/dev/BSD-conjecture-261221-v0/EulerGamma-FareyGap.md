# γ の Farey 窓と最小正単位

2026-12-25　[レビュー 002](./review-euler-gamma-002.md) の検証記録

## γ の有限証明書

[γ の境界と証明書](../../../DkMath/EulerGamma/FareyCertificate.lean) の
`gamma_farey_bounds` と `gamma_denominator_lower` で次を証明した。

$$
\frac{15}{26}<\gamma<\frac{56}{97},
\qquad q\in\mathbb N,\quad q>0,\quad q\gamma\in\mathbb Z
\quad\Longrightarrow\quad q\ge123.
$$

レビュー最後の上界 $41/71$ と下界 $15/26$ の媒介分数が $56/97$ である。
$26\cdot56-15\cdot97=1$ が成立する。従ってさらに一段進める。
分母 123 はこの開区間の内部に入る有理数の最小分母で、実際に $71/123$ が入る。
γ とこの媒介分数との大小はこの証明書の範囲外である。

計算には既存の [調和数の尾部評価](../../../DkMath/EulerGamma/HarmonicTail.lean) を使った。
$H_{63}$ をカーネルで有理数として計算し、$\log 64=6\log 2$ と Mathlib の
$0.6931471803<\log 2<0.6931471808$ を使うと、

$$
\frac{15}{26}
< H_{63}-6\log 2+\frac{1}{128}
<\gamma
< H_{63}-6\log 2+\frac{1}{126}
<\frac{56}{97}.
$$

[回帰検査](../../../DkMathTest/EulerGamma.lean) ではレビュー中の 8 窓について、行列式と γ の厳密な包含を検査した。

## 何が消えるのか

[隣接窓](../../../DkMath/Lib/NumberTheory/FareyGap.lean) は分子 $a,c\in\mathbb Z$、
正分母 $b,d$、行列式 $bc-ad=1$ を保持する。端点を $A=a/b,C=c/d$、
残差を $L=bx-a,R=c-dx$ とする。$A<x<C$ と $L,R>0$ は同値である。

$$
C-A=\frac1{bd},\qquad
dL+bR=1,\qquad
dL=\frac{x-A}{C-A},\qquad bR=\frac{C-x}{C-A}.
$$

左右の重みはともに開区間 $(0,1)$ にある。媒介分数に対する符号付き残差は
$(b+d)x-(a+c)=L-R$ となる。従って

$$
|L-R|=0\iff L=R\iff x=\frac{a+c}{b+d}.
$$

このとき $L=R=1/(b+d)$ で、重みは $d/(b+d), b/(b+d)$ となる。
消える量は次の境界までの残差であり、行列式と重みの和は 1 を保つ。
例えば $x=1/2$ は初期窓内部にあり、初手で衝突する。現在の厳密な包含だけでは次の更新を保証できない。

## 何が継続を保証するのか

[減算型の更新](../../../DkMath/Lib/NumberTheory/SternBrocot.lean) は初期窓 $(0/1,1/1)$ から始める。
$L>R$ なら左端を更新して $(L-R,R)$、$L<R$ なら右端を更新して $(L,R-L)$ とする。
等号では停止状態を保持するので、永続的な更新は `∀ n, ¬ Collision x n` で表す。

内部点 $x=p/q$ に対して $bp-aq,cq-dp$ はともに正整数なので、

$$
q=d(bp-aq)+b(cq-dp)\ge b+d.
$$

各非停止ステップで分母和は少なくとも 1 増える。初期段を 0 とすると、
$qx$ が整数なら $n+2\le q$ となる段で衝突する（`collision_by_denominator`）。
既約性を仮定する必要はない。

さらに行列式から $x=cL+aR$ と $1=dL+bR$ が従う。
従って全ての窓で生成群 $\mathbb ZL+\mathbb ZR=\mathbb Zx+\mathbb Z$ が保存される。
衝突時には共通残差がこの群の最小正元となる。無理数の場合は群が稠密となる。

$0<x<1$ の下で次の条件が同値になる。

| 条件 | Lean 定理 |
|---|---|
| どの段でも衝突しない | `irrational_iff_no_collision` |
| 任意の分母上限を超える厳密な隣接窓がある | `irrational_iff_farey_enclosure` |
| 整数生成群が稠密である | `dense_gaps_iff` |
| 整数生成群に最小正元がない | `rational_iff_least_positive` の否定 |
| 実際の軌道で正の残差を任意に小さくできる | `irrational_iff_small_gaps` |

最後の条件には定量評価がある。非停止のとき

$$
0<\min(L_n,R_n)\le\frac1{b_n+d_n}\le\frac1{n+2}.
$$

最初の上界は保存則に小さい方の残差を代入すれば従う。逆向きは最小正元が全段の左右残差の下界になることから従う。

## 有理区間と前後の残差和

[GridCount](../../../DkMath/Analysis/DkReal/GridCount.lean) は DkReal の閉区間に対し
$C(q,n)=\max(0,\lfloor qu_n\rfloor-\lceil q\ell_n\rceil+1)$ を計算する。
入れ子性から各 q でこの個数は非増加となる。
`FirstExclusion` は初めて個数が 0 となる深度を関係で表す。該当深度の存在は
$qx\notin\mathbb Z$ と同値である。有限個の分母なら各深度の最大値を取れる。

$$
\gamma\notin\mathbb Q\iff
\forall B\in\mathbb N\ \exists n\ \forall q\in[1,B]\cap\mathbb N,\ C(q,n)=0.
$$

`gamma_common_depth_122` は $B=122$ に対して共通深度の存在を証明する。
具体的な最小深度の計算は含まない。
`gamma_rational_iff_gap_sums` は前後の局所残差和に対して
$p\sum G_k^+=q\sum G_k^-$ を満たす正整数 p,q の存在を γ の有理性と同値にする。
全ての正整数対でこの等式を排除すること、または実際に衝突する段を与えることが残る。
