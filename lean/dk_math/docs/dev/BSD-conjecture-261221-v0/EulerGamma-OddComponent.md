# 奇数基底の分離と三進位相の整数帰還

2026-12-26　[レビュー 007](./review-euler-gamma-007.md) §3.1・§4 の検証。[前回の漸近定数](./EulerGamma-MomentPhase.md) の次の項と、整数格子への帰還を調べた。

重み付き部分和を $P_m=\sum_{k<m}(k+1)B_k$、その残余を $R_m^*=\gamma-P_m$ とする。今回の結論は

$$
\boxed{m9^m\left(R_m^*-3^{-(2m+1)}\right)\longrightarrow-\frac1{24}}
$$

である。括弧内は $m=0,1,2$ で正、$m\ge3$ で負になる。以下ではこの符号を有限段から証明し、さらに素数 3 を判定対象から取り除ける理由を示す。γ の無理性そのものは未解決である。

## 1. 奇数ごとの寄与

[OddComponent.lean](../../../DkMath/EulerGamma/OddComponent.lean) では $a=2j+3$ とし、既存の `layerDifference` に重み $k+1$ を掛けた。奇数全体を使うため、9 や 15 もそれぞれ一成分を持つ。

$$
A_{a,k}=a^{-2k}\left(\frac2{a^2}+\frac2{a^3}-\frac2{a^3(2k+3)}\right),\qquad
C_a(m)=\sum_{k\ge m} A_{a,k}.
$$

各項は正で、層ごとに足すと既存の可和な列 $(k+1)B_k$ を得る。二重級数の可和性を証明してから順序を交換し、$R_m^*=\sum_{a=3,5,\ldots}C_a(m)$ を得た（`components_sum`）。

$L_a=2/(a(a-1))$ とすると、幾何級数の和との差は厳密に

$$
D_a(m)=L_a-a^{2m}C_a(m)
=\sum_{i\ge0}\frac{2a^{-2i}}{a^3(2m+2i+3)}>0.
$$

この式の $m$ 倍を可和な幾何級数で抑え、優収束から $mD_a(m)\to1/(a(a^2-1))$ を得る。後続の基底の寄与は $4Z(2)(a+2)^{-2m}$ 以下である。$Z(2)$ は奇数 3 以降の逆二乗和を表す。

従って $F_a(m)=C_a(m)+C_{a+2}(m)+\cdots$ について

$$
a^{2m}F_a(m)\to L_a,\qquad
m\left(L_a-a^{2m}F_a(m)\right)\to\frac1{a(a^2-1)}.
$$

`oddRest_limit` と `oddRest_defect_limit` は全ての奇数 $a\ge3$ を扱う。特に次の二つの操作は異なる漸近挙動を持つ。

| 引く量 | 残る量の漸近主項 | Lean 定理 |
|---|---|---|
| $3^{-(2m+1)}$ | $-1/(24m9^m)$ | `momentTail_second` |
| 3 の成分全体 $C_3(m)$ | $1/(10\cdot25^m)$ | `momentTail_after_three` |

## 2. 符号の転換点

[MomentSign.lean](../../../DkMath/EulerGamma/MomentSign.lean) では不足分の先頭項を $d_a=2/(a^3(2m+3))$ と置き、

$$
d_a\le D_a(m)\le d_a/(1-a^{-2})
$$

を証明した。$m\le2$ では 3 と 5 の二つの成分の下界だけで $9^m R_m^*>1/3$ が従う。

逆向きには $L_a\le 1/(a-2)-1/a$ を足し、$F_7(m)\le 49^{-m}/5$ を得た。従って

$$
9^mR_m^*-\tfrac13\le
-\frac2{27(2m+3)}+\frac1{10}(9/25)^m+\frac15(9/49)^m.
$$

右辺は $m=3$ で負である。$0\le r\le1/2$ なら $(2m+3)r^m$ は $m\ge3$ で増加しないため、負の符号は以後保たれる（`momentTail_above`、`momentTail_below`）。この比較は実数の近似計算を必要としない。

## 3. 9 倍の反復で整数帰還を判定する

[TernaryPhase.lean](../../../DkMath/EulerGamma/TernaryPhase.lean) では正整数 $b$ を固定して

$$
Q_m=b\cdot3\cdot9^m,\quad
\theta_b(m)=\{Q_mP_m\},\quad
\varepsilon_b(m)=b(1-3\cdot9^m R_m^*)
$$

と置く。小数部分を $\{x\}=x-\lfloor x\rfloor$ と書く。第 2 項から $m\varepsilon_b(m)\to b/8$、従って十分大きな $m$ で $0<\varepsilon_b(m)<1/10$ となる。整数 $z_m=\lfloor Q_mP_m\rfloor+b$ に対して

$$
Q_m\gamma-z_m=\theta_b(m)-\varepsilon_b(m).
$$

もしある段階以降ずっと $\theta_b(m)<1/10$ なら、$|Q_m\gamma-z_m|<1/10$ である。$Q_{m+1}=9Q_m$ なので整数 $z_{m+1}-9z_m$ の絶対値が $1/10+9/10=1$ 未満になる。よって整数列も毎回 9 倍になり、誤差も毎回 9 倍になる。有界に保てるのは誤差が 0 の場合だけである。`integer_orbit_rigid` はこの原理を任意の整数倍率 $r>1$ と閾値 $1/(r+1)$ で証明する。

逆にある $N$ で $Q_N\gamma$ が整数なら、以後も整数である。十分大きな $m$ で $\theta_b(m)=\varepsilon_b(m)$ が成り立つ。従って

$$
\boxed{\exists N,\ Q_N\gamma\in\mathbb Z
\iff \theta_b(m)<1/10\ \text{が最終的に常に成立}
\iff m\theta_b(m)\to b/8.}
$$

これは `ternaryPhase_lock` と `ternaryPhase_rate` である。$Q_N$ は 3 の冪を含むので、固定した $b$ での帰還から $b\gamma$ が整数とは限らない。

## 4. 3 を除いた Kummer の判定

[TernaryCarries.lean](../../../DkMath/EulerGamma/TernaryCarries.lean) の鍵は、Farey 媒介分母 $S_n$ に対する量化順序である。

$$
(\exists n_0,\ \forall n\ge n_0,\ \exists m,\ S_n\mid Q_m)
\iff \exists N,\ Q_N\gamma\in\mathbb Z.
$$

右から左は固定倍率での既存の安定化定理を使う。左から右は、停止した場合に媒介分数が γ に一致することを使う。停止しない場合は $S_n\to\infty$ なので、やがて $S_n>b$ となる。すると $S_n\mid Q_m$ には $3\mid S_n$ が必要になる。しかし更新前後の異なる分母は互いに素である。以後全ての分母が 3 を共有すると更新できず、発散と矛盾する。保留があっても成立する（`ternary_clear_uniform`）。

$b=M_k=E_k\binom{2k}{k}$ とし、$K_p(k)$ を基数 $p$ での $k+k$ の桁上がり数とする。3 の指数は $m$ を増やして補えるため、任意の固定 $k$ で

$$
\boxed{
\begin{aligned}
&\theta_{M_k}(m)\ge1/10\quad\text{が無限回成立}\\
&\iff \text{任意に大きな }n\text{ で、ある素数 }p\ne3\text{ が存在し、}\\
&\qquad v_p(S_n)>v_p(E_k)+K_p(k).
\end{aligned}}
$$

素数は $n$ ごとに変わってよい。$k+1\mid M_k$ により、右辺が全 $k$ で成り立つことと γ の無理性が同値になる（`gamma_irrational_iff_nonternary_deficit`）。

## 5. 残る問い

`gamma_irrational_iff_ternaryPhase` によれば、各正整数 $b$ について、任意に大きな $m$ で $\{3^{2m+1}bP_m\}\ge1/10$ を示せば十分である。閾値を固定できた一方、$P_m$ の各層には実数のゼータ値が含まれる。層の符号と収束速度だけでこの小数部分の下限を保証する議論は得られていない。今回の算術的な進展は、残余の支配成分を与える素数 3 を付値超過の証人から外しても判定が成立する点にある。
