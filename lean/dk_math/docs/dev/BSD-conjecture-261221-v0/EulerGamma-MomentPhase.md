# Euler–Mascheroni 定数の整数帰還と層残余の漸近定数

2026-12-26　[レビュー 006](./review-euler-gamma-006.md) §6–7、会話 cid `6b2ecc15-4db0-83ee-bf10-dd622918b8d3` の最初の二つの数学応答を検証した。
[前回の定理](./EulerGamma-FareyMultiplier.md) では、Farey 分母が Sondow の実効倍率を超えれば付値超過が得られた。今回は倍率より小さな分母での超過と、有限部分を消去した後の整数帰還を調べた。

**γ の無理性は未解決である。** 今回、γ の実際の生成則から無条件に得た無限列の情報は、重み付き層の残余の漸近定数 $1/3$ である。これを整数への接近速度に翻訳すると、任意の固定正整数 $b$ ごとに二つの挙動が分かれる。

## 1. 層の先頭項が決める定数

[既存の層](../../../DkMath/EulerGamma/ZetaMoments.lean) の差を $B_k=C_k-C_{k+1}$ と書く。奇数 $3,5,7,\ldots$ の逆数冪和を $Z(s)$ とすると、

$$
B_k=4\left(\frac{Z(2k+2)}{2k+2}+\frac{Z(2k+3)}{2k+3}\right),\qquad
P_m=\sum_{k<m}(k+1)B_k,\qquad R_m^*=\gamma-P_m.
$$

$R_m^*$ は元の GN 層の残余 $R_m$ と $R_m^*=R_m+mC_m$ で結ばれる。二つの残余を区別する。

[MomentAsymptotic](../../../DkMath/EulerGamma/MomentAsymptotic.lean) で二度の優収束を使った。
まず $s\ge2$ で

$$
9^k Z(2k+s)=\sum_{a=3,5,\ldots}a^{-s}(9/a^2)^k\longrightarrow 3^{-s}.
$$

可和な $a^{-s}$ で抑えられ、$a=3$ だけが残る。従って $9^k(k+1)B_k\to 8/27$ となる。この列は $2(Z(2)+Z(3))$ 以下であるから、二度目の極限交換ではこの上界に $9^{-i}$ を掛けて使える。

$$
\boxed{9^m R_m^*=\sum_{i\ge0}9^{-i}\,9^{m+i}(m+i+1)B_{m+i}
\longrightarrow \frac8{27}\cdot\frac98=\frac13.}
$$

`momentTail_limit` がこの極限を証明する。[LayerGenerating](../../../DkMath/EulerGamma/LayerGenerating.lean) の `momentTail_bounds` は全段階で使える評価も与える。

$$
\frac29\le 9^m R_m^*\le A,\qquad A=\frac94(Z(2)+Z(3)).
$$

非負の倍率列なら $Q_mR_m^*\to0\iff Q_m/9^m\to0$ である。従って $Q_m=9^m$ では整数化誤差は消えない。この方法で無理性を導くには、例えば $Q_m=o(9^m)$ を満たし $Q_mP_m$ を整数にする正整数列が必要になる。そのような列の存在は示していない。

## 2. 次の整数までの距離

$\{y\}=y-\lfloor y\rfloor$ とし、正整数 $b$ を固定する。

$$
\Phi_b(m)=9^m(1-\{bP_m\}).
$$

$P_m$ は有限個の実数値の層の和である。ここでいう距離は上側の次の整数までの距離で、整数上では 1 を取る。

* $b\gamma\in\mathbb Z$ のとき、十分大きな $m$ で $0<bR_m^*<1$ となり、$1-\{bP_m\}=bR_m^*$。従って $\Phi_b(m)\to b/3$。
* $b\gamma\notin\mathbb Z$ のとき、小数部分の連続性から $1-\{bP_m\}\to1-\{b\gamma\}>0$。従って $\Phi_b(m)\to+\infty$。

`momentPhase_limit`、`momentPhase_atTop`、`gamma_irrational_iff_momentPhase` により

$$
\boxed{\gamma\notin\mathbb Q\iff
\forall b\ge1,\ \forall N,\ \exists m\ge N,\quad \Phi_b(m)>b/2.}
$$

右辺は有限部分和だけを含む。ただし各層にはゼータ値が含まれる。全ての $b$ でこの閾値を無限回超えることを、層の算術から独立に導く課題が残る。

## 3. スケール微分と複素 ζ の正則部分

$G(t)=\sum_{k\ge0} B_k t^k$ の実変数での絶対収束域は厳密に $|t|<9$ である。
$B_k\le\gamma 9^{-k}$ が内側を保証し、$9^k B_k\ge 2/(9(k+1))$ が境界と外側での絶対収束を排除する。Lean の `Summable` はここでは絶対収束に対応する。$t=-9$ での通常の順序付き部分和の収束については結論しない。

任意の内点で導関数を $\gamma k(r/9)^k$ で局所一様に抑える。ここで $\max(1,|t|)<r<9$ とする。項別微分を正当化すると

$$
G(1)+G'(1)=\gamma,\qquad \tfrac32G(1)+G'(1)=2-\log\pi.
$$

さらに $D=\left.\frac{d}{du}(e^uG(e^u))\right|_{u=0}$ とすると、動的調和数論の誤差和と Mathlib の ζ の漸近定理を介して

$$
\sum_{n\ge1}\left(\frac1n-\log\frac{n+1}{n}\right)
=D=\lim_{s\to1}\left(\zeta(s)-\frac1{s-1}\right)
=\lim_{s\to1}\left(\frac{\zeta'(s)}{\zeta(s)}+\frac1{s-1}\right)
$$

を得た（`harmonic_error_scale_deriv`、`layerSeries_zeta_limits`）。複素極限はともに穴あき近傍で取った。ここから臨界帯の零点への含意は得ていない。

## 4. 分母が実効倍率より小さい段階の付値超過

[算術的な証明](../../../DkMath/EulerGamma/FareyEscape.lean) では任意の観測列に対し、$M\ge8$ とする。媒介分母 $S=b+d$ は行列式 1 から $\gcd(S,bd)=1$ を満たす。更新が起きると次の分母 $S'$ は $S+b$ または $S+d$ なので、$S'<2S$ かつ $\gcd(S,S')=1$ である。

$S^2>2M$ に達する観測があると仮定する。最初にこの境界を超える前後の分母を $a,b$ と書き直すと

$$
a^2\le2M<b^2,\qquad b<2a,\qquad ab>M.
$$

両方が $M$ を割れば互いに素なので積も $M$ を割り、矛盾する。従ってこの二つのうち少なくとも一方は

$$
\boxed{M/2<S_n^2<8M,\qquad S_n<M,\qquad S_n\nmid M}
$$

を満たす（`FareyState.small_nondivisor`）。

* γ については §6 の分母下限から $8\le M\le229558164$ で仮定を無条件に満たす（`gamma_small_nondivisor_corrected`）。これは $2M<21427^2$ の範囲である。
* $M=M_{j!-1}$ とした場合、この範囲制約つきの付値超過が任意に大きな $j$ で得られることと無理性が同値である（`gamma_irrational_iff_small_deficit`）。順方向では無理性から境界への到達を保証している。**平方根付近に証人を絞っても、無限に進めることは自動的には証明されない。**
* 別に、深度を順に読んで確定した第 23 手では $S_n=4073$ となる。$4073$ は素数で、$8\le k\le2036$ では $2k<4073<M_k$。実効倍率 $M_k=E_k\binom{2k}{k}$ の両因子は $\mathrm{lcm}(1,\ldots,2k)$ を割るため、この範囲では $v_{4073}(M_k)=0$ となる（`fixed_prime_deficit`）。同じ素数を使える有限範囲である。

### 付値超過だけで消えない有理数候補

旧観測区間には、第 24 窓の媒介分数 $2579/4468$ が含まれていた。
$k=1116$ では $1117=k+1$ が中央二項係数を割る。さらに基数 2 の桁上がりが少なくとも 2 回起きるため、互いに素な $4$ と $1117$ の積 $4468$ も同じ係数を割る。

従って第 23 手で $4073\nmid M_{1116}$ が成立しても、旧区間には $M_{1116}$ 倍すると整数になる候補が残る。
`old_candidate_returns` は、旧区間への所属、整数化、第二補正による $\gamma<2579/4468$ をまとめて証明した。これは $M_{1116}\gamma$ 自体の非整数性までは含意しない。

## 5. Sondow 積分残差と符号付き尾部

[整数帰還の判定](../../../DkMath/EulerGamma/TailReturn.lean) では、$k>0$、$S_n\mid M_k$ とし、媒介分数を $m_n$、倍率を掛けた尾部を $t=M_k(\gamma-m_n)$ とする。実効対数項 $L_k$ と実効積分残差 $I_k$ について

$$
\{L_k\}=\{I_k-t\}.
$$

$I_k-1<t<I_k+1$ の範囲では

$$
\{L_k\}-I_k=
\begin{cases}
-t & t\le I_k,\\
1-t & t>I_k.
\end{cases}
$$

最初の窓で $k=1$ とすると $I_1<t<1$ となり後者が実際に現れる。
一般に $0<|t|<1$ であれば整数帰還は起きない。

さらに $U_m=M_k(P_m-m_n)$ とおくと、§1 の正値残余から $0<t-U_m\le M_k A/9^m$ を得る。従って $k\ge256$ では

$$
\boxed{\{L_k\}\ne I_k\iff\exists m,\quad
\{U_m\}+M_k A/9^m<1.}
$$

右辺が成立すれば $t$ は連続する二整数の間にある。逆に $t$ が非整数なら小数部分はそこで連続であり、十分深い全ての $m$ で右辺が成立する。
`gamma_irrational_iff_momentOffset` は $k=257b-1$、$n=0$ で全ての正整数 $b$ に対する判定を与える。$M_k m_n$ が整数なので、許された切断位置を変えても $\{U_m\}=\{M_kP_m\}$ である。難所はこの小数部分を上から抑えることにある。

## 6. 同じ調和数から分母下限を更新する

[第二補正](../../../DkMath/EulerGamma/SecondCorrection.lean) では GN 核から最初の補正を取り除いた。

$$
\frac{t}{x(x+t)}-\frac{t}{x(x+1)}
=\frac{t(1-t)}{x(x+1)(x+t)}.
$$

$0\le t\le1$ で $x\le x+t\le x+1$ を使い、$t(1-t)$ の積分 $1/6$ を残す。$c(x)=1/(12x(x+1))$ の差 $c(x)-c(x+1)$ と比較して足し上げると、整数 $x\ge2$ で

$$
\frac1{12x(x+1)}
\le\gamma-(H_{x-1}-\log x)-\frac1{2x}
\le\frac1{12(x-1)x}.
$$

$x=2048$ の既存の観測深度で
$0.577215662\le\gamma\le0.577215668$ を得た。第 24 窓からさらに 6 手進み、

$$
\frac{9333}{16169}<\gamma<\frac{3035}{5258},\qquad
q>0,\ q\gamma\in\mathbb Z\ \Longrightarrow\ q\ge21427
$$

となった。次の媒介分数は観測区間内にある。分母 21427 自体の排除はこの窓からは得られない。

同じ区間と実効線形形式で $1\le k\le7$ の全ての不一致を証明した（`reduced_mismatch_through_seven`）。特に次の下限は有理数の比較で検証した。

| $k$ | $M_k$ | $\lvert\{L_k\}-I_k\rvert$ の厳密下限 |
|---:|---:|---:|
| 4 | 58800 | $1/4$ |
| 5 | 317520 | $2/5$（前回） |
| 6 | 25613280 | $1/3$ |
| 7 | 112432320 | $1/100$ |

## 7. 行列式 1 の近似列の一般定理

[UnitDetChain](../../../DkMath/Lib/NumberTheory/UnitDetChain.lean) で会話の定理 C を強化した。整数 $A_n$ と狭義単調増加する正整数 $B_n$ について、$A_{n+1}B_n-A_n B_{n+1}=1$、$A_n/B_n\to x$ とする。ここでの $B_n$ は分母列である。

$B_n+B_{n+2}$ は $B_{n+1}$ の整数倍で、増加性から倍率は少なくとも 2。従って $d_n=B_{n+1}-B_n$ は広義単調増加する。隣接差と分母逆数の差をそれぞれ足すと

$$
x-\frac{A_n}{B_n}=\sum_{i\ge n}\frac1{B_iB_{i+1}},\qquad
\frac1{B_n}=\sum_{i\ge n}\frac{d_i}{B_iB_{i+1}}.
$$

従って $0<B_nx-A_n\le1/d_n$。増分が有界なら最終的に一定となり、この不等式は等式になる。増分が発散すれば非零整数線形形式が 0 に近づく。以上から

$$
\boxed{x\notin\mathbb Q\iff d_n\to\infty}
$$

を得た。指数成長は十分条件の一つである。$A_n=n,B_n=n+1$ では $d_n=1$ で極限は 1 となる。

この定理は向きが一定の近似列を対象とする。γ の適応 Farey 列には保留と符号反転があるため、そのまま適用できない。会話で挙がった S-unit 方程式の有限性は今回の証明では使用していない。γ について無限に異なる窓が得られることを仮定すれば、その時点で有理停止を排除しているためである。
