# Farey 級数の復元と Sondow の位相差

2026-12-26　[レビュー 005](./review-euler-gamma-005.md) §4・§5 を起点とする検証

## 1. 同じ添字では反例がある

前回の [無限展開](./EulerGamma-FareySeries.md) では、Farey の非零項が無限に現れることと階乗添字上の Sondow 不一致が無限に現れることを、γ の無理性を介して結んだ。今回は二つの観測を直接比較した。

深度 n を順に使う γ の項を $a_n$、Sondow の実効倍率を $M_k$、実効分母を $E_k$、対数項と積分項をそれぞれ $L_k=\mathrm{reducedLog}(k)$、$I_k=\mathrm{reducedScaled}(k)$ と書く。
[実装](../../../DkMath/EulerGamma/FareyMultiplier.lean) の `factorial_pointwise_counterexample` と `factorial_pointwise_gap` は

$$
a_2=0,\quad \{L_{2!-1}\}\ne I_{2!-1},\qquad
a_3=0,\quad |\{L_{3!-1}\}-I_{3!-1}|>\frac25
$$

を証明する。従って $a_n\ne0\iff\{L_{n!-1}\}\ne I_{n!-1}$ は全 n には成立しない。

後者の下限は有限の有理評価から得た。$M_5=317520$ で、[2048 の観測区間](../../../DkMath/EulerGamma/FareyRefinement.lean) を掛けると

$$
183277+\frac25 < M_5\gamma < 183278-\frac25.
$$

Sondow 線形形式から $\{L_k\}-I_k$ は整数と $M_k\gamma$ の差である。従って上の区間の両端からの距離が位相差の下限になる。この議論は `reduced_gap_lower` で一般化した。これらの小さい添字の反例は、十分大きい添字だけを対象にした主張の判定までは与えない。

## 2. 部分和を消去する条件

$S_n=b_n+d_n$、$m_n=1/2+\sum_{i<n}a_i$、$T_n=\sum_{i\ge n}a_i$ と置く。部分和 $m_n$ は媒介分数そのものであり、$\gamma=m_n+T_n$ となる。

隣接条件 $bc-ad=1$ は $b(a+c)-a(b+d)=1$ とも書ける。
従って $Mm_n$ が整数であることと $S_n\mid M$ は同値である。
[媒介分数の整数化](../../../DkMath/Lib/NumberTheory/FareyGap.lean) と
[既存の実効線形形式](../../../DkMath/EulerGamma/EffectiveScale.lean) を使い、任意の正添字 k で

$$
\{I_k-L_k\}=\{M_k\gamma\},\qquad
\boxed{S_n\mid M_k\ \Longrightarrow\ \{I_k-L_k\}=\{M_kT_n\}}
$$

を得た（`reduced_phase_eq_farey_tail`）。この式では添字 k と切断位置 n を独立に選べる。可除性が有限部分和を消去し、残りの級数が位相差を決める。

## 3. 固定した Sondow 添字と有限証明書

$k\ge256$ を固定する。この範囲では $0<I_k<1$ を既存評価から使える。従って

$$
\{L_k\}=I_k\iff M_k\gamma\in\mathbb Z.
$$

さらに十分大きな全ての n で

$$
\boxed{\{L_k\}=I_k\iff S_n\mid M_k}
$$

が成り立つ（`eventual_farey_sondow`）。一般の $0<x<1$ に対する
[固定倍率の定理](../../../DkMath/Analysis/DkReal/FareySeries.lean) では、有理数の場合は媒介分数が最終的に x に一致する。無理数の場合は正倍率で $Mx$ が非整数なので、収束する $Mm_n$ は最終的に整数を避ける。

この安定化が始まる深度を知らなくても、個別の非一致を有限計算で証明できる。
$|m_n-\gamma|\le e_n$ を満たす下記の有理誤差を用い、正整数 M について
`fareyExcludes M n` は次を判定する。

$$
C(M,n):\quad M<S_n\quad\lor\quad
(S_n\nmid M\ \land\ MS_ne_n<1).
$$

第 1 条件は Farey 分母下限による。第 2 条件で $M\gamma=z\in\mathbb Z$ と仮定すると、
$S_n(Mm_n-z)$ は非零整数であるのに絶対値が 1 未満となる。
逆に $M\gamma\notin\mathbb Z$ なら十分大きな全ての n で $S_n\nmid M$ であり、$S_n\le M$ の場合も $MS_ne_n\le M^2 e_n\to0$ により第 2 条件が使える。

$$
\boxed{\{L_k\}\ne I_k\iff\exists n,\ C(M_k,n)}
$$

`reduced_mismatch_iff_fareyExcludes` は両方向を証明する。成功時は有限の証明書が得られ、一致時は探索が終了しない。回帰例では $M=3,n=6$ に対し $S_n=2$ で第 2 条件が成立する。

## 4. Pascal の桁上がりに翻訳する

$K_p(k)$ を基数 p で $k+k$ を計算するときの桁上がり数とする。
$M_k=E_k\binom{2k}{k}$ と既存の付値公式から

$$
S_n\nmid M_k\iff
\exists p\text{ prime},\quad v_p(S_n)>v_p(E_k)+K_p(k).
$$

`eventual_mismatch_iff_carry_deficit` はこれを固定した $k\ge256$ の位相不一致に接続する。
さらに、階乗添字を動かす場合には次が成り立つ。

$$
\boxed{\gamma\notin\mathbb Q\iff
\exists^{\mathrm{freq}} j\ \exists n\ \exists p\text{ prime},\quad
v_p(S_n)>v_p(E_{j!-1})+K_p(j!-1)}
$$

ここで $\exists^{\mathrm{freq}}$ は任意に大きな添字での成立を意味する。
無理なら $S_n\to\infty$ なので各固定倍率を超えられる。逆に $q\gamma\in\mathbb Z$ なら**全観測**で $S_n\le q$ である。従って $j\ge q$ なら全 n について $S_n\mid j!\mid M_{j!-1}$ となる。
この一様性により、各 j に対して不整除の証人 n は一つで足りる。個別の j だけで位相不一致を結論する場合は §3 の追加条件が必要である。

`factorial_escape_lower` により証人には $S_n>j$ が必要となる。
残る算術的課題は、γ の生成規則からこの付値超過を任意に大きな j について独立に導くことにある。現時点の同値証明では無理性を仮定して分母和の発散を使っている。

## 5. DkReal から Farey 級数を経て DkReal へ戻す

[復元コード](../../../DkMath/Analysis/DkReal/FareyReconstruction.lean) は任意の $0<x<1$ と無限大へ向かう観測深度列を扱う。
[隣接窓](../../../DkMath/Lib/NumberTheory/FareyGap.lean) の更新成功時には

$$
|m_{n+1}-m_n|=\frac1{S_nS_{n+1}}\le\frac1{S_n}-\frac1{S_{n+1}}.
$$

等式は行列式から、不等式は $S_{n+1}\ge S_n+1$ から従う。
`child_distance` と `reciprocal_drop` に分けた。このため `tailInterval` が表す
$[m_n-1/S_n,m_n+1/S_n]$ は保留時を含めて入れ子になる。

対象が有理数なら、衝突後に $S_n$ が固定される。そこで入力観測区間の幅 $w_n$ を使い、

$$
e_n=\begin{cases}
\min(1/S_n,w_n)&\text{保留時},\\
1/S_n&\text{更新時}
\end{cases}
$$

とする。保留時には対象と媒介分数の双方が観測区間に入る。
有理数では最終的に保留が続くので $w_n\to0$ が使え、無理数では $S_n\to\infty$ が使える。
実行時には有理性の判定を要しない。

`FareyExpansion` の復号は項列と有理誤差列を読み、$[m_i-e_i,m_i+e_i]$ の第 n 段までの共通部分を取る。幅は $2e_n$ 以下となる。
`decode_encodeFarey` は元の DkReal と復号結果の `Equiv` を証明する。γ に対しても `gammaExpansion_value` が意味値の一致を保証する。
有限の停止位置が判明している場合には `finiteExpansion` に有限列を渡せば、その長さ以降の幅は厳密に 0 となる。
`finite_capture_iff` はこの方法で正確に復元できる接頭列の存在と有理性の同値である。
一般の観測で一時的に零項が出ただけでは停止を認定できない。
