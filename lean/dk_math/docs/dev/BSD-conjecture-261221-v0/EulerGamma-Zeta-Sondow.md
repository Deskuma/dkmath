# GN 積分層のゼータ値と Sondow の判定

[レビュー §4〜§8](./review-euler-gamma-001.md)（L131–L391）を検証した。[前回の γ 研究](./EulerGamma-GN-GTail.md) に続き、EGI-Z01〜Z07 と EGI-S01〜S06 の基礎定理を形式化した。

今回、以前は仮定としていた Sondow の積分評価式を無条件で証明した。実効分母を使った有理性判定も必要十分条件になった。γ の有理性は未決着である。

## 1. EGI-Z01〜Z04　隣接する GN 層の差

[ZetaLayers](../../../DkMath/EulerGamma/ZetaLayers.lean) では前回の係数

$$
C_k=\sum_{n\ge1}\int_0^1
\frac{t(t/2)^{2k}}{(n+t/2)^{2k+2}}\,dt
$$

に対し、$z=t/(2n+t)$ を用いた。$n>0$ と $t\in[0,1]$ で座標の微分は $2n/(2n+t)^2$、像は $[0,1/(2n+1)]$ に含まれる。置換積分の連続性と分母の非零性を確認し、`layer_integral_transform` で

$$
C_k=4\sum_{n\ge1}\int_0^{1/(2n+1)}\frac{z^{2k+1}}{1-z}\,dz
$$

に対応する局所等式を証明した。

隣接層の差では $z^{2k+1}(1-z^2)/(1-z)=z^{2k+1}+z^{2k+2}$ となる。`transformedLayer_sub` と `layer_integral_sub` により局所積分差が

$$
4\left(\frac{(2n+1)^{-2k-2}}{2k+2}
+\frac{(2n+1)^{-2k-3}}{2k+3}\right)
$$

になる。前回証明した各層の収束性を利用して可算和の差を取る。

`zetaNat s` は実数値の級数で、整数 $s>1$ で $\operatorname{Re}\zeta(s)$ に一致する。偶数項・奇数項を分けて奇数側の 1 を除くと `oddZeta s` は

$$
Z(s)=\sum_{n\ge1}(2n+1)^{-s}=(1-2^{-s})\zeta(s)-1
$$

になる。$B_k=C_k-C_{k+1}$ として

$$
\boxed{B_k=4\left(\frac{Z(2k+2)}{2k+2}+\frac{Z(2k+3)}{2k+3}\right)}
$$

を証明した（`layerDrop_zeta`）。

$k=0$ の場合、Mathlib の $\zeta(2)=\pi^2/6$ と前回の Wallis 積の公式を使い、

$$
B_0=\frac{\pi^2}{4}+\frac76\zeta(3)-\frac{10}{3},\qquad
\boxed{C_1=\frac{22}{3}-2\log\pi-2\gamma-\frac{\pi^2}{4}-\frac76\zeta(3)}
$$

を得た（`layerDrop_zero`、`coefficient_one`）。

## 2. EGI-Z05〜Z07　有限保存とモーメント

[ZetaMoments](../../../DkMath/EulerGamma/ZetaMoments.lean) に対応する。奇数項ゼータ級数の正値性から $B_k>0$。前回の残余評価から $0\le C_m\le9^{-m}\gamma$ となり、$C_m\to0$ と $mC_m\to0$ が成立する。

有限和の望遠和により任意の $m$ で

$$
C_0=\sum_{k<m}B_k+C_m,\qquad
\sum_{k<m}C_k=\sum_{k<m}(k+1)B_k+mC_m.
$$

残余も含めた恒等式を極限へ移すことで

$$
\boxed{\sum_{k\ge0}B_k=4-2\log\pi-2\gamma},\qquad
\boxed{\sum_{k\ge0}(k+1)B_k=\gamma}
$$

を得た。さらに二式を合成して

$$
\boxed{\sum_{k\ge0}(k+3/2)B_k=2-\log\pi}
$$

を導いた。γ と $\log\pi$ は同じ正項級数を異なる重みで観測した値から復元できる。無限和は `HasSum` で証明した。

CF2D との接続は既存の `intrinsicPi_eq_real_pi` を再利用し、`coefficient_one_intrinsicPi` と `hasSum_intrinsicPi_weight` で行った。解析的なゼータ値の評価には Mathlib の既存定理を使っている。

## 3. EGI-S01　Sondow の積分評価式

原論文の式 (5)、(7)、(10) および Appendix の組合せ恒等式を対象にした。
[J. Sondow, Criteria for Irrationality of Euler's Constant](https://arxiv.org/abs/math/0209070)

### 3.1 単項式の二重積分

[SondowMoments](../../../DkMath/EulerGamma/SondowMoments.lean) で、正の実数 $a,b$ について

$$
J(a,b)=\int_0^\infty\frac{dt}{(t+a)(t+b)}
=\begin{cases}
1/a & a=b,\\
\log(b/a)/(b-a)&a\ne b
\end{cases}
$$

を証明した。反微分と無限遠での極限から可積分性も得る。

$0<w<1$ では $\int_0^\infty w^t dt=1/(-\log w)$ である。これを $w=xy$ に適用し、積測度上の可積分性を確認して Fubini の定理を使う。$a,b\in\mathbb N$ について

$$
\int_{(0,1)^2}\frac{x^ay^b}{-\log(xy)}\,dx\,dy=J(a+1,b+1)
$$

を得た（`monomialKernel_integral`）。

### 3.2 幾何展開と極限

Sondow 積分

$$
I_n=\int_{(0,1)^2}\frac{[x(1-x)y(1-y)]^n}{(1-xy)(-\log(xy))}\,dx\,dy
$$

について $1/(1-xy)$ の幾何展開を $N$ 項で打ち切る。その積分核は元の核に $1-(xy)^N$ を掛けたものになり、元の核に支配される。$n>0$ における元の核の可積分性を再利用した。

$c_{n,i}=(-1)^i\binom ni$ とすると、有限二項展開と単項式積分により

$$
I_n=\lim_{N\to\infty}
\sum_{k<N}\sum_{0\le i,j\le n}
c_{n,i}c_{n,j}J(n+k+i+1,n+k+j+1)
$$

が成立する（`sondow_finite_log_sum_tendsto`）。

### 3.3 対角・非対角の極限

[SondowSeries](../../../DkMath/EulerGamma/SondowSeries.lean) では

$$
P_{a,b}(N)=\sum_{k<N}J(a+k+1,b+k+1)-\log(N+1)
$$

を定義した。$n>0$ で $\sum_i c_{n,i}=0$ だから、各項から $\log(N+1)$ を引いても全二項和は変わらない。

対角の極限は $\gamma-H_a$ となる。$a<b$ では対数差の有限望遠和により

$$
\lim_{N\to\infty}P_{a,b}(N)=-\frac{\sum_{k=a+1}^b\log k}{b-a}.
$$

$a>b$ は対称性で扱う。有限和と極限を交換し、Vandermonde の恒等式 $\sum_i\binom ni^2=\binom{2n}{n}$ を使うと

$$
I_n=\binom{2n}{n}\gamma-A_n^{\mathrm S}+L'_n,\qquad
A_n^{\mathrm S}=\sum_{i=0}^n\binom ni^2H_{n+i}
$$

になる。$L'_n$ は非対角の符号付き二項和である（`alternativeLog`、`sondow_eq_alternative`）。

### 3.4 Pascal 行の組合せ恒等式

[SondowPascal](../../../DkMath/EulerGamma/SondowPascal.lean) では、例えば片側の交代二項和

$$
\sum_{j=0}^{n-k-1}\frac{(-1)^j\binom n{k+j+1}}{j+1}
=\binom nk(H_n-H_k)\qquad(0\le k\le n)
$$

を Pascal の後続則と調和数の後続則で証明した（`upperChoose_eq`）。反射した行から `lowerChoose_eq` も得る。

切断位置 $k$ を横断する和

$$
T_{n,k}=\sum_{i<k\le j\le n}
\frac{(-1)^{j-i-1}\binom ni\binom nj}{j-i}
$$

の差分は

$$
T_{n,k+1}-T_{n,k}=\binom nk^2(H_{n-k}-H_k).
$$

初期値 $T_{n,0}=0$ から有限保存を取り、Pascal 行の反射での差分の反対称性を使って

$$
T_{n,k}=\sum_{i=0}^{\min(k-1,n-k)}\binom ni^2(H_{n-i}-H_i)
$$

を得た（$1\le k\le n$、`crossChoose_eq_min`）。

二つの対数線形形式を共通の横断和で表す `sondowLog_eq_cross` と `alternativeLog_eq_cross` を証明したことで、$L'_n=\log S_n/D_{2n}$ が成立する。以上により全ての正整数 $n$ に対して

$$
\boxed{I_n=\binom{2n}{n}\gamma+\frac{\log S_n}{D_{2n}}-A_n^{\mathrm S}}
$$

を無条件に証明した（`sondowIdentity_proved`、`sondow_evaluation`）。前回の積分評価式の仮定はこれで充足できる。

## 4. EGI-S02〜S06　削減因子と判定

[ReductionGrowth](../../../DkMath/EulerGamma/ReductionGrowth.lean) と [SondowTheorems](../../../DkMath/EulerGamma/SondowTheorems.lean) に対応する。

$E_n$ は既存の `reducedScale`。$F_n=D_{2n}/E_n$ に対して

$$
E_n F_n=D_{2n},\qquad
v_p(F_n)=\lfloor\log_p(2n)\rfloor-v_p(E_n)
$$

を証明した。元の評価を削減後へ移すと

$$
0<E_nI_n\le\frac{16}{F_n\sqrt{n+1}}.
$$

$F_n\ge c^n$ が成立する添字には同じ指数率で残余が縮小する（`reducedScaled_exp_bound`）。

### 4.1 有限実験

[厳密有理数演算のスクリプト](./evidence/euler_gamma_reduction.py) を `--max-n 1000` で実行した。巨大な整数積を生成せず、調和数・二項係数の平方・底の素因子付値から各対数係数を集約する。$F_n$ は厳密整数であり、対数率だけを近似表示した。

| 範囲 | $F_n>1$ の個数 | 最大の $\log(F_n)/n$ | 最大の $F_n$ |
|---|---:|---:|---:|
| 1–10 | 5 | 0.536479304（$n=3$） | 11（7） |
| 11–50 | 33 | 0.383591610（11） | 852（47） |
| 51–100 | 49 | 0.144808246（87） | 296060（87） |
| 101–200 | 96 | 0.086427510（195） | 20860428（195） |
| 201–300 | 97 | 0.053535856（239） | 360436（239） |
| 301–500 | 199 | 0.056284453（337） | 172837180（337） |
| 501–750 | 250 | 0.029026794（505） | 4379580（559） |
| 751–1000 | 248 | 0.021996368（805） | 53142892（859） |

計 977 件で削減が生じた。区間最大値は一様に減少してはいない。有限計算の範囲での観測であり、指数成長率や無限列に関する証明は残る。

### 4.2 元の Sondow 判定

`gamma_rational_iff_eventually_fract` と `gamma_rational_iff_exists_fract` により、

$$
\gamma\in\mathbb Q
\iff \exists n\ge1:\ \{\log S_n\}=D_{2n}I_n
\iff \text{十分大きな全ての }n\text{ で一致}
$$

を積分評価の追加仮定なしに証明した。小数部分が 0 に収束しないなら γ は無理数である（`gamma_irrational_of_fract_not_tendsto_zero`）。

### 4.3 実効分母による必要十分条件

$\ell_n=\texttt{reducedLog}(n)$、$M'_n=E_n\binom{2n}{n}$ とすると

$$
E_nI_n=M'_n\gamma+\ell_n-P_n,\qquad P_n\in\mathbb Z.
$$

前回は、固定の候補分母 $b$ が削減後の倍率 $M'_n$ を割る添字の確保が課題だった。Mathlib の Catalan 数の整数性から $n+1\mid\binom{2n}{n}$ が成立するため、

$$
\boxed{n+1\mid M'_n}
$$

である。削減してもこの可除性が保たれる。

どの固定分母 $b>0$ に対しても、$b\mid n+1$ を満たす添字 $n=bm-1$ は共終である。γ が既約分母 $b$ の有理数なら $n\ge256$、$b\mid n+1$ で $\{\ell_n\}=E_nI_n$ となる。一方、任意の正の $n$ で一度でも一致すれば γ は有理数となる。

$$
\boxed{
\gamma\in\mathbb Q
\iff \exists n>0:\ \{\ell_n\}=E_nI_n
\iff \text{共終な添字で }\{\ell_n\}=E_nI_n .}
$$

`gamma_rational_iff_frequently_reduced_fract`、`gamma_rational_iff_exists_reduced_fract` がこれを証明した。

特に全ての正の整数 $b$ について、$n\ge256$ で $b\mid M'_n$ かつ

$$
\{\ell_n\}>\frac{16}{F_n\sqrt{n+1}}
$$

となる $n$ が存在すれば γ は無理数になる（`gamma_irrational_of_reduced_fract_gt`）。この種の小数部分の下界と実効分母の削減因子の漸近的評価が残る研究課題である。

## 5. 検証

公開入口は [DkMath.EulerGamma](../../../DkMath/EulerGamma.lean)。
[回帰テスト・公理監査](../../../DkMathTest/EulerGamma.lean) で各定理・公理の推移的依存を検査した。許容する公理は `propext`、`Classical.choice`、`Quot.sound` の三つである。[History.md](./History.md) に検証結果を記録する。


```bash
./lean-build.sh --agent DkMathTest.EulerGamma
./lean-build.sh --agent DkMath DkMath.Lib DkMathTest
```

両方とも成功し、エラー・警告は 0 だった。実装は段階 33〜36 に記録した。
