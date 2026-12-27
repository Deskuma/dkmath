# 共通背景を加えた基底 5 の有限和と誤差積

2026-12-26　レビュー 009 の §§2、4–8 を検証した。[レビュー 009](./review-euler-gamma-009.md) · [前回の証明](./EulerGamma-RadixReturn.md)

## 隣接する候補の分母

既約分母について $\operatorname{den}(y-x)\mid\operatorname{lcm}(\operatorname{den}x,\operatorname{den}y)$ が成立する。最小公倍数の素数指数は両者の最大値なので、差の分母を割る素数冪は少なくとも一方の分母を割る。この補題は任意の共通有理数を加えた二候補にも適用でき、候補の一方が 0 の場合を含む。[RatDenominator.lean](../../../DkMath/Lib/NumberTheory/RatDenominator.lean)

基底 5 の有限和を $W(m,\ell)$ とする。任意の $H\in\mathbb Q$ について、$H+W(m,4m)$ と $H+W(m,4m+1)$ の少なくとも一方の分母が $5^{10m+3}$ の倍数になる。差は付値 $-10m-3$ の原子 $A_{5m}$ である。三進倍率 $3\cdot9^m$ は 5 と互いに素なので、拡大後の二候補にも同じ結論が成立する。Sondow の実効倍率 $M_k$ が拡大後の両方を整数にするには $2k\ge5^{5m+2}$ が必要となる。$m=0$ で $H=-34/375$ とすると長い方が 0 になり、短い方に分母 $375$ が残る。この例は候補の固定による証明では扱えない相殺を捉えている。[FiveWindow.lean](../../../DkMath/EulerGamma/FiveWindow.lean)

## 切り捨てた先頭項による誤差積の下界

$C_5(n)$ の各項は正であり、$24n+34\ge11(2n+3)$ なので

$$
C_5(n)\ge A_n
=\frac{24n+34}{(2n+3)5^{2n+3}}
\ge\frac{11}{125\cdot25^n}.
$$

任意の共通背景 $H$ について、近似 $X=H+W(m,\ell)$ と対象 $H+C_5(m)$ の差はちょうど $C_5(m+\ell)$ である。$\ell\le4m+1$ かつ $5^{10m+3}\mid\operatorname{den}(X)$ なら

$$
\operatorname{den}(X)\bigl(H+C_5(m)-X\bigr)
\ge\frac{11}{125}\frac{5^{10m+3}}{25^{5m+1}}
=\frac{11}{25}.
$$

したがって、二候補から大きな 5 冪分母を残す方を選ぶ手順では、基底 5 の切り捨て誤差と既約分母の積が 0 に収束することはない。前回の選択列 $F_m$ にもこの下界が適用される。背景そのものを別の式で近似する場合はその誤差も加わるため、γ 全体については残余の符号と分母を併せて制御する必要がある。γ の無理性は未解決である。[FiveWindow.lean](../../../DkMath/EulerGamma/FiveWindow.lean)

## 第二係数の Pascal 表現

奇数基底 $q$ における第二係数は $-1/[q(q^2-1)] = -1/[6\binom{q+1}{3}]$ である。隣接する二項係数の関係 $3\binom{q+1}{3}=(q-1)\binom{q+1}{2}$ と、二次の二項係数の閉形式から証明した。[OddHierarchy.lean](../../../DkMath/EulerGamma/OddHierarchy.lean)
