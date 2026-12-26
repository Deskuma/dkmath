# 補正窓の素数積と log(3/2) の Padé 型整数化

2026-12-26　レビュー 011 の検証。[レビュー 011](./review-euler-gamma-011.md) · [基底 5 の幾何主項補正](./EulerGamma-FiveCorrection.md)

## 共通分母と Pascal の二項係数

$\Pi_m=\prod_{5m+1<p\le10m+1,\ p\text{ 素数}}p$ とする。前回の素数ごとの分母判定を区間内の全素数に適用し、$\Pi_m$ が補正窓の長さ $4m$ と $4m+1$ の両候補の既約分母の最大公約数を割ることを証明した。どの $p$ も $5m$ と $5m+1$ の両方より大きく、$10m+1$ 以下なので、同じ積は $\binom{10m+1}{5m}$ も割る。各 $p$ は $p^2>10m+1$ を満たすので、二項係数における指数はちょうど 1 である。[FivePrimeProduct.lean](../../../DkMath/EulerGamma/FivePrimeProduct.lean)

共通背景 $H_m$ の既約分母を $h_m$ とすると、その分母に含まれない区間素数の積は $S_m=\Pi_m/\gcd(\Pi_m,h_m)$ となる。$H_m$ を加えた両候補の既約分母が $S_m$ の倍数となる。さらに $5^{10m+3}$ を残す候補を $Z_m$ とすると、両因子の互いに素性と $D_5$ の下界から

$$
\operatorname{den}(Z_m)D_5(m+\ell)
\ \ge\ \frac{2S_m}{25(10m+5)}
\ \ge\ \frac{2\Pi_m}{25(10m+5)h_m}
$$

を得る。$\log\Pi_m=\vartheta(10m+1)-\vartheta(5m+1)$ は有限和の恒等式である。$\vartheta(x)/x\to1$ を仮定すると $\log\Pi_m/m\to5$ となり、$h_m\le\exp(cm)$ が最終的に成立する $c<5$ の範囲で誤差積は $+\infty$ に発散する。素数定理はこの発散定理の仮定として明示した。有限段階の可除性と下界はその仮定から独立である。誤差は共通背景を厳密に加えた場合の値である。[FivePrimeProduct.lean](../../../DkMath/EulerGamma/FivePrimeProduct.lean)

## Padé 型積分の整数化

$F(t)=(t-2)(3-t)/t=5-t-6/t$ として

$$
I_n=\int_2^3 F(t)^n\,\frac{dt}{t}
=\int_0^1\frac{x^n(1-x)^n}{(2+x)^{n+1}}\,dx .
$$

$t>0$ で $F(t)\le 5-2\sqrt6$ は $(t-\sqrt6)^2\ge0$ から従う。被積分関数の連続性と内点での正値性を使い、$0<I_n\le\log(3/2)(5-2\sqrt6)^n$ を得た。[LogThreeHalvesPade.lean](../../../DkMath/EulerGamma/LogThreeHalvesPade.lean)

$P_k(t)=t^k+(6/t)^k$ と置くと、$(t+6/t)P_{k+1}=P_{k+2}+6P_k$ である。$F^nP_k/t$ の積分にこの漸化式を適用する。初期項 $P_k/t$ の積分は $k>0$ で $2(3^k-2^k)/k$、$I_0$ は $\log(3/2)$ なので、$D_n=\operatorname{lcm}(1,\ldots,n)$ で整数化できる形

$$
I_n=a_n\log(3/2)+b_n/D_n,\qquad a_n,b_n\in\mathbb Z
$$

を全次数で証明した。整数係数の存在は対称な単項式の漸化式によって得た。[LogThreeHalvesPade.lean](../../../DkMath/EulerGamma/LogThreeHalvesPade.lean)

Chebyshev の $\log D_n=\psi(n)\le n\log4+2\sqrt n\log n$ を使うと、十分大きな $n$ で $D_n\le6^n$ が成立する。$6(5-2\sqrt6)<1$ なので $D_n I_n\to0$ となる。$\log(3/2)=a/b$ が有理数だとすると $bD_n I_n$ が非零整数になり、この収束に矛盾する。Lean ではこの証明と、前回の対数恒等式を介して任意の固定 $C_5(m)$ を同じ線形形式に移す定理を実装した。特に各固定 $m$ で $C_5(m)$ は無理数である。γ 全体では他の奇数成分を含む線形形式について整数化と誤差減衰を同時に示す課題が残る。[LogThreeHalvesPade.lean](../../../DkMath/EulerGamma/LogThreeHalvesPade.lean)
