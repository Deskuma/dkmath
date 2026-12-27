# 奇数基底の Pascal 係数、帰還の端点と基底 5 の分母

2026-12-26　[レビュー 008](./review-euler-gamma-008.md) と [前回の検証](./EulerGamma-OddComponent.md) の続き。

## 1　どの奇数層にも同じ補正が現れる

[OddHierarchy](../../../DkMath/EulerGamma/OddHierarchy.lean) では、既存の奇数残余の二つの極限を使い、$j\ge0$ に対し

$$
q=2j+3,\qquad H=\binom q2,\qquad U_{j,m}=P_m+\sum_{i<j}C_{2i+3}(m)
$$

と置いた。$P_m$ はモーメント部分和、$C_q(m)$ は基底 $q$ の全成分である。和の基底数は有限でも各 $C_q$ は無限和である。

主係数は $1/H$、第二係数は $-1/[q(q^2-1)]$ となる。$q^2-1=(q-1)(q+1)$ から、主項を 1 にそろえた後の誤差は次の極限を持つ（`pascalError_limit`）。

$$
m\left(1-Hq^{2m}(\gamma-U_{j,m})\right)\longrightarrow\frac1{2(q+1)}.
$$

| $q$ | 主係数 | 第二係数 | 正規化後の誤差係数 |
|---|---|---|---|
| 3 | 1/3 | −1/24 | 1/8 |
| 5 | 1/10 | −1/120 | 1/12 |
| 7 | 1/21 | −1/336 | 1/16 |
| 9 | 1/36 | −1/720 | 1/20 |
| 11 | 1/55 | −1/1320 | 1/24 |

## 2　端点で繰り上がりが起きない理由

[RadixReturn](../../../DkMath/EulerGamma/RadixReturn.lean) の `radix_return` は整数 $r\ge2$、$ne_n\to L>0$、$0<c\le1/r$ について

$$
\{r^ny+e_n\}<c\ \text{が十分大きな全ての }n\text{ で成立}
\iff y\in\mathbb Z[1/r]
$$

を与える。右辺はある $a\in\mathbb Z$ と $s\in\mathbb N$ で $y=a/r^s$ と書けることをいう。

鍵は $e_{n+1}\le r e_n$ が最終的に成立する点である。実際 $2L/3<ne_n<4L/3$ を隣接する二項に適用すればよい。$z_n=\lfloor r^ny+e_n\rfloor$、$u_n=r^ny-z_n$ とすると、$-e_n\le u_n<1/r-e_n$ より

$$
-1< z_{n+1}-rz_n=ru_n-u_{n+1}<1-r e_n+e_{n+1}\le1.
$$

左端では $0\le e_n<1/(2r)$ を使った。中央の整数は 0 なので、有界な $u_n$ が毎回 $r$ 倍されるには既に 0 である必要がある。逆向きは $r^ny$ が最終的に整数となり、$e_n$ が正の側から 0 に収束することによる。

`peeled_localization` では $r=q^2$、$y=bH\gamma$、$e_m=b(1-Hq^{2m}(\gamma-U_{j,m}))$ とする。整数 $b>0$ の分だけずれるため小数部分は一致し、$0<c\le1/q^2$ で

$$
\{q^{2m}bH U_{j,m}\}<c\ \text{が最終的に成立}
\iff bH\gamma\in\mathbb Z[1/q].
$$

$q=3$ なら $H=3$ を消せる。$q=5$ では $H=10$ の因子 2 を一般には消せない。三進位相について `gamma_irrational_iff_ninth` が得られた。

$$
\gamma\notin\mathbb Q\iff
\forall b\in\mathbb N_{>0},\quad
\{3\cdot9^m b P_m\}\ge1/9\ \text{となる }m\text{ が無限にある}.
$$

## 3　基底 5 の実際の層で分母を追う

[FiveWindow](../../../DkMath/EulerGamma/FiveWindow.lean) では有理数上で

$$
A_k=\frac{24k+34}{(2k+3)5^{2k+3}},\quad
W(m,\ell)=\sum_{i<\ell}A_{m+i}
$$

とした。実数に埋め込むと $C_5(m)-W(m,\ell)=C_5(m+\ell)$ が成り立つ。

隣り合う二つの打ち切りの差 $W(m,4m+1)-W(m,4m)=A_{5m}$ に注目する。$120m+34$ と $10m+3$ は共に 5 の倍数ではない。差の付値が $-10m-3$ なので、両方の和がそれより大きな付値を持つことはできない。`fiveLength` は先の和で条件を満たせば長さ $4m$、それ以外では $4m+1$ を選ぶ。$m=0$ では後者となる。

選んだ和を $F_m$、$T_m=3\cdot9^mF_m$ とする。同じ列について次が成立する。

$$
0<C_5(m)-F_m<\frac1{10\cdot25^{5m}},\qquad
25^mF_m\to1/10,\qquad T_m\to0\quad(\mathbb R).
$$
$$
v_5(T_m)\le-10m-3,\qquad 5^{10m+3}\mid\operatorname{den}(T_m).
$$

## 4　実効倍率で分母を払うための必要条件

Sondow の実効倍率 $M_k=E_k\binom{2k}k$ の各因子は $\operatorname{lcm}(1,\ldots,2k)$ を割る。従って任意の素数 $p$ で $v_p(M_k)\le2\lfloor\log_p(2k)\rfloor$（$k>0$）。`fiveApprox_clearing_cost` により、$\operatorname{den}(T_m)\mid M_k$ なら、中央二項係数の 5 進繰り上がり数 $K_5(k)$ について

$$
10m+3\le v_5(E_k)+K_5(k)\le2\lfloor\log_5(2k)\rfloor,
\qquad 2k\ge5^{5m+2}.
$$

例えば $m=1$ では $k\ge39063$ が必要となる。これは選んだ有限和を単独で整数化する場合の下限である。

**残る問題**　実数での近似誤差の小ささから、他の層と足した後の分母は決まらない。例えば $T_m$ と $-T_m$ は共に実数で 0 に近づき、同じ分母を持ち、和では分母が完全に消える。帰還を阻止するには、実際の残余を含む有限式で相殺が起きないことと、その有限式の不整除が位相の下限に移ることを示す必要がある。無限和 $C_5(m)$ 自体に有理数の付値を割り当てていない。γ の無理性は未解決である。
