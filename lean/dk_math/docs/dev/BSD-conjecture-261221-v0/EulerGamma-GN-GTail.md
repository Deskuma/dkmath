# Euler–Mascheroni 定数 γ と GN・GTail の可除性

**続報** [GN 積分層のゼータ値と Sondow の判定](./EulerGamma-Zeta-Sondow.md) にて、隣接層のゼータ値、SondowIdentity の無条件証明、実効分母による有理性判定を追加した。以下は段階 23〜32 の研究記録である。

[研究メモ](<./定数 γ は有理数か、無理数か？.md>) の EGI-001〜011 を検証した。定数は Mathlib の `Real.eulerMascheroniConstant` を使用する。公開入口は [DkMath.EulerGamma](../../../DkMath/EulerGamma.lean) である。

γ の有理性は未決着である。今回の成果は、GN による正の指数型残余の構成、整数化に失敗する具体的な近似の同定、Sondow 型線形形式の可除性と実効分母の計算である。

## 1. 形式化の対応

| 研究項目 | Lean での成果 | モジュール |
|---|---|---|
| EGI-001・010 | 整数線形形式による無理数性の必要十分条件と幾何的速度の十分条件 | [IntegerGap](../../../DkMath/Lib/NumberTheory/IntegerGap.lean) |
| EGI-002・003 | 局所 Gap の積分表示、厳密な上下界、GN₂ による分母 | [Kernel](../../../DkMath/EulerGamma/Kernel.lean) |
| EGI-004〜006 | 有限幾何展開、正の残余、全体の和と指数収束 | [Expansion](../../../DkMath/EulerGamma/Expansion.lean) |
| EGI-006・追加 | Wallis 積による第 0 層の同定 | [Wallis](../../../DkMath/EulerGamma/Wallis.lean) |
| EGI-008・追加 | 対数消去を有限個の素数付値で判定 | [LogCancellation](../../../DkMath/EulerGamma/LogCancellation.lean) |
| EGI-009・追加 | 調和数の既約分母、対数消去後の近似の発散障害 | [HarmonicTail](../../../DkMath/EulerGamma/HarmonicTail.lean)、[Denominator](../../../DkMath/EulerGamma/Denominator.lean) |
| EGI-009 | Pascal 係数による最小公倍数の増分と約分の付値 | [Pascal](../../../DkMath/EulerGamma/Pascal.lean) |
| EGI-007 | 二重積分の可積分性、正値性、整数化後の零収束 | [Sondow](../../../DkMath/EulerGamma/Sondow.lean) |
| EGI-007・009 | Sondow の評価式を仮定した小数部分による判定、実効分母 | [Criterion](../../../DkMath/EulerGamma/Criterion.lean)、[EffectiveScale](../../../DkMath/EulerGamma/EffectiveScale.lean) |
| EGI-011 | 未解決 | 無条件の `Irrational Real.eulerMascheroniConstant` は得られていない |

## 2. 零に近づく整数線形形式

有理数 $x=a/b$（$b>0$、既約）では、整数 $P,Q$ について

$$
Qx-P\ne0\ \Longrightarrow\ |Qx-P|\ge 1/b.
$$

`rational_gap_lower` がこの離散的な下界を与える。一方、Dirichlet 近似は無理数について $Qx-P$ を非零のまま任意に小さくできることを保証する。`irrational_iff_integer_gap` ではこの両方向を証明した。

さらに有理近似 $A_m$ の誤差が $C\rho^m$ 以下で、非零の整数倍率 $Q_m$ が $|Q_m|\le D\lambda^m$ を満たし、$Q_mA_m$ が整数かつ $A_m\ne x$ ならば、$0\le\lambda\rho<1$ のとき $x$ は無理数となる（`irrational_of_geometric_gap`）。

## 3. GN₂ による局所分解と全体の指数型残余

$n>0$ に対し

$$
g(n)=\frac1n-\log\frac{n+1}{n}
=\int_0^1\frac{t}{n(n+t)}\,dt.
$$

既存の GN の後続則から $GN_2(n,t/2)=n+t$。二次の宇宙式により $n(n+t)=(n+t/2)^2-(t/2)^2$ となる（`kernel_gtail`、`kernel_square`）。

$B=(n+t/2)^2$、$G=(t/2)^2$ と置くと、任意の有限次数 $m$ で

$$
\frac{1}{B-G}=\sum_{k=0}^{m-1}\frac{G^k}{B^{k+1}}+
\frac{(G/B)^m}{B-G}.
$$

$n\ge1$、$0\le t\le1$ で $0\le G/B\le1/9$。`localRest_bounds` は積分の残余が厳密に正で、元の $g(n)$ の $9^{-m}$ 倍以下になることを示す。元の調和誤差級数との正項比較を用いて全 $n$ について足せる。

$$
C_k=\sum_{n\ge1}\int_0^1\frac{t(t/2)^{2k}}{(n+t/2)^{2k+2}}\,dt,
\qquad
\boxed{\gamma=\sum_{k<m} C_k+\mathcal R_m,\quad 0<\mathcal R_m\le\gamma/9^m.}
$$

`gamma_decomposition`、`remainder_bounds`、`hasSum_coefficient` で、有限等式、残余の厳密性、無限級数の和を確認した。`irrational_of_clearing` は整数化倍率の増大率が 9 未満なら無理数性が従うことを示す。ここで近似部分の有理性と倍率の存在が必要になる。

### 第 0 層は Wallis 積とつながる

積分の原始関数を直接微分すると

$$
\int_0^1\frac{t}{(n+t/2)^2}\,dt
=4\left(\log\frac{2n+1}{2n}-\frac{1}{2n+1}\right).
$$

$W_N=\prod_{n=1}^N(2n)^2/((2n-1)(2n+1))$ と置き、最初の $N$ 項を足すと

$$
\sum_{n=1}^{N}\int_0^1\frac{t}{(n+t/2)^2}\,dt
=4+2\log(2N+1)-2\log W_N-4H_{2N+1}+2H_N.
$$

`firstSum_wallis` が有限式を証明する。既存の [Wallis 積の極限](../../../DkMath/Pascal/WallisLimitBridge.lean) と調和数の極限（Mathlib）から

$$
\boxed{C_0=4-2\log\pi-2\gamma}
$$

を得る（`coefficient_zero`）。残余の上界と合わせると

$$
\frac{4-2\log\pi}{3}<\gamma\le\frac{9}{26}(4-2\log\pi)
$$

である。初層から既に γ と π の対数が現れることは、整数化に必要な評価の難しさを具体的に示す。

## 4. 可除性で調和残余の障害を確定する

$S_N=H_N-\log(N+1)$、$R_N=\gamma-S_N$ とする。局所積分の厳密な上下界

$$
\frac{1}{2n(n+1)}<g(n)<\frac{1}{2n^2}
$$

を望遠和で比較して

$$
\frac1{2(N+1)}<R_N,\qquad R_{N+1}<\frac1{2(N+1)},\qquad
NR_N\longrightarrow\frac12
$$

を得た。$D_N=\mathrm{lcm}(1,\ldots,N)$ は調和数の既約分母を割り切る。$N(N-1)\mid D_N$（$N\ge2$）であるため、素数定理を用いずに $D_NR_N>(N-1)/4\to\infty$ が従う。

さらに、二つの観測点で対数を厳密に消す有理近似

$$
A_n=2H_{n-1}-H_{n^2-1}
$$

を構成した。$\log(n^2)=2\log(n)$ だから $\gamma-A_n=2R_{n-1}-R_{n^2-1}>1/(2n)$ となる。$A_n$ の極限は γ である。

算術側では Mathlib の $v_2(H_m)=-\lfloor\log_2m\rfloor$ を使用する。二つの調和項の付値が異なるため、引き算には最小の付値がそのまま残る。$q_n=\operatorname{den}(A_n)$、$p_n=\operatorname{num}(A_n)$ とすると $n\ge2$ に対して

$$
\boxed{v_2(q_n)=\lfloor\log_2(n^2-1)\rfloor},\qquad n^2\le2q_n.
$$

よって

$$
\boxed{q_n\gamma-p_n>n/4\longrightarrow+\infty}.
$$

これは既約分母での発散である。対数消去と有理近似の成立に加え、整数化後の誤差を調べる必要があることを示す具体的な定理となった。

## 5. Pascal 行の桁上がりから最小公倍数を評価する

任意の素数 $p$ と $k\le d$ では、既存の `pascalCarries_eq` から

$$
v_p\binom dk=\operatorname{pascalCarries}(p,d,k).
$$

$D_d$ が $\binom dk$ の倍数であることから、単位基点での GTail の係数を $D_d$ で割った場合の必要かつ十分な整数化倍率は $D_d/\binom dk$ の倍数である（`effective_clears_iff`）。この商の付値は

$$
\lfloor\log_p d\rfloor-\operatorname{pascalCarries}(p,d,k)
$$

である。実際 $d=8,k=4$ では $840/70=12$、2 進付値は 2 となる。

次に $k\le d-k$ なら $D_d\mid D_{d-k}\binom dk$ が成立する（`lcm_split`）。$d-k$ より大きく $d$ 以下の素数冪があれば、その桁で必ず繰り上がることを使う。この整除性を帰納的に使うと $D_d\le4^d$。中央二項係数 $b_n=\binom{2n}{n}$ の後続則から $(n+1)b_n^2\le16^n$ を証明し、合わせて

$$
(n+1)D_{2n}^2\le16^{2n}
$$

を得た。

## 6. Sondow 型の二重積分と残余

Jonathan Sondow の論文（式 (2)〜(6)）で扱われる積分を、開単位正方形の Lebesgue 積分として定義した。

$$
I_n=\int_{(0,1)^2}\frac{[x(1-x)y(1-y)]^n}
{(1-xy)(-\log(xy))}\,dx\,dy .
$$

[原論文](https://arxiv.org/abs/math/0209070)

$x(1-x)=1/4-(x-1/2)^2$ は二次の差冪である。第一冪の分子を分母で抑え、残りの冪には $1/16$ の上界を適用する。$n\ge1$ で $0<I_n\le16^{1-n}$ を得る。前節と合わせると

$$
\boxed{0<D_{2n}I_n\le\frac{16}{\sqrt{n+1}}\longrightarrow0}.
$$

`integrable_sondow`、`sondow_iterated`、`scaled_bounds`、`scaled_tendsto` が無条件の定理である。

### 小数部分による判定

原論文に従い、整数積 $S_n$ と調和形式 $A_n^{\mathrm{S}}=\sum_{i=0}^{n}\binom ni^2H_{n+i}$ を定義した。積の対数の有限和への展開と調和形式の整数化を証明した。

積分評価式

$$
I_n=b_n\gamma+\frac{\log S_n}{D_{2n}}-A_n^{\mathrm{S}}
$$

は `SondowIdentity n` として明示している。この段階では等式の形式証明が未完了だった。続報で無条件に証明した。これを仮定して、十分大きい全ての $n$ で $\{\log S_n\}=D_{2n}I_n$ が成立することと γ の有理性が同値であることを証明した（`rational_iff_eventually_fract`）。特に候補既約分母 $b$ を持つ有理数を γ と仮定し、$n\ge256$ とすれば、一致の条件は

$$
\forall p\mathrm{\ prime},\quad v_p(b)\le\lfloor\log_p(2n)\rfloor+\operatorname{pascalCarries}(p,2n,n)
$$

である。`fract_eq_iff_carries` がこの同値を与える。原論文の指数型十分条件については、今回得た $16/\sqrt{n+1}$ の評価からは同じ閾値 $2^{-n}$ を導いていない。

## 7. 対数係数を素数まで集約した実効分母

複数の観測点の対数については `log_sum_zero_iff_bounded` が、すべての底が正の整数であるとき、

$$
\sum_i c_i\log a_i=0
\quad\Longleftrightarrow\quad
\forall p\le\max_i a_i\mathrm{\ prime},\quad\sum_i c_iv_p(a_i)=0
$$

を証明した。ここで $c_i$ は整数でよい。対数を集約するときに GN・GTail の可除性と同じ素数別の観測を使える。

Sondow の整数積にもこの考え方を適用した。$e_{n,p}=v_p(S_n)$ である。巨大な $S_n$ を生成せずに、積の各指数と底の付値の積を足す `primeExponent n p` を定義した。`factorization_sondowProduct` が実際の付値との一致を保証する。$p>2n$ では指数が零である。

$$
\frac{\log S_n}{D_{2n}}=\sum_{p\le2n}\frac{e_{n,p}}{D_{2n}}\log p.
$$

分子・分母の約分を有理数の標準表現で行い、線形形式の共通分母を

$$
E_n=\operatorname{lcm}\left(
\operatorname{den}(A_n^{\mathrm{S}}),\{\operatorname{den}(e_{n,p}/D_{2n}):p\le2n\}\right)
$$

と定義した。$E_n>0$、$E_n\mid D_{2n}$ であり、指定した調和形式と各対数係数のすべてを整数化する最小の正整数である。

各素数 $r$ の付値はこれら個別分母の付値の最大値となる（`reducedScale_valuation`）。Kummer の定理と合わせると、γ の係数に掛かる新しい倍率 $M'_n=E_n b_n$ の付値は

$$
v_r(M'_n)=v_r(E_n)+\operatorname{pascalCarries}(r,2n,n).
$$

実際の計算で次の削減を確認した。

| $n$ | $D_{2n}$ | $E_n$ | 削減倍率 |
|---:|---:|---:|---:|
| 3 | 60 | 12 | 5 |
| 5 | 2520 | 1260 | 2 |

$n=3$ の γ の倍率は 1200 から 240 に減る。$E_3 I_3<1$ も Lean で確認した。

`reducedLog_spec` は $L'_n=\sum_p E_ne_{n,p}\log(p)/D_{2n}$ の各係数が自然数であることを使い、元の対数との一致を示す。$0<E_n I_n\le D_{2n}I_n\to0$ は無条件であり、`reduced_fract_iff_carries` により SondowIdentity と γ の候補有理数表示を仮定したとき、$\{L'_n\}=E_nI_n$ の同値な可除性条件が得られる。

任意の固定分母が十分大きい全ての $E_nb_n$ を割るかどうかは別の条件となる。続報では $n+1$ が中央二項係数を割ることから、固定分母を含む共終な部分列の存在を証明した。これにより実効分母による有理性判定も必要十分条件として得られている。

## 8. 段階 32 時点の研究課題

解析的残余の縮小は EGI-006 と EGI-007 の範囲で完成した。算術的には次の三つが残る。

- Sondow の二重積分の評価式を Lean で無条件に証明する。この項目は続報の段階 35 で完了した。
- $E_n$ の素数別の挙動を調べ、小数部分の不一致を無限に得るための算術条件を探す。
- 指数型の GN 展開の近似部分そのものを有理化できる条件を調べる。第 0 層については Wallis 接続により γ と $\log\pi$ の線形形式が現れることが確定している。

## 参考文献

- Jonathan Sondow, *Criteria for Irrationality of Euler's Constant*, [arXiv:math/0209070](https://arxiv.org/abs/math/0209070).
- Marc Prévost, *A family of criteria for irrationality of Euler's constant*, [arXiv:math/0507231](https://arxiv.org/abs/math/0507231). 有理近似を用いる判定の関連研究として記録する。

## 検証

[回帰テストと公理監査](../../../DkMathTest/EulerGamma.lean) が公開入口を読み込み、対象の全定理・公理の推移的依存を `Lean.collectAxioms` で検査する。認める公理は `propext`、`Classical.choice`、`Quot.sound` の三つである。

```bash
./lean-build.sh --agent DkMathTest.EulerGamma
./lean-build.sh --agent DkMath DkMath.Lib DkMathTest
```

両方のビルドが成功した。エラー 0、警告 0。実装履歴は [History.md](./History.md) の段階 23〜32 に記録した。
