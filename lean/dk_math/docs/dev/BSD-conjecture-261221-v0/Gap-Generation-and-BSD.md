# BSD と Gap の生成・保存をどう結ぶか

会話ソースは [cid 6b28d93b-a53c-83ec-bacf-97847a08bc82](./__ChatGPT-clog-6b28d93b-a53c-83ec-bacf-97847a08bc82.json)。
[前回の Pascal・Core ノート](./Pascal-Core-GN-GTail.md) に続き、会話の冒頭で提案された BSD-001〜005 と、終盤の生成・保存則を照合した。
Lean の公開入口は [DkMath.BSD](../../../DkMath/BSD.lean)。以下の定理名は各節のリンク先で確認できる。

## 1　階数版のどこを検証するか

有理数体上の楕円曲線 $E$ に対し、階数版の主張は

$$
r_{\mathrm{alg}}=\operatorname{rank}_{\mathbb Z}E(\mathbb Q)
=\operatorname{ord}_{s=1}L(E,s)=r_{\mathrm{an}}.
$$

DkMath では独立な有理点の個数と、中心の Taylor 係数が初めて非零になる添字を比較する。
たとえば中心値が 0 という一つの観測からは、一次の零点と三次の零点を区別できない。
ここで区別に使うのが次数を保持した Gap である。

| 会話の段階 | 今回 Lean で示したこと | 適用範囲 |
|---|---|---|
| BSD-001・002 | 局所係数の $p$ 進極限、固定点による一意性、有限段の精度 | $p$ は素数、$p\mid q$、開始添字 $n>0$ |
| BSD-003 | 基礎体と拡大体の実測点数を Newton 列と照合 | $y^2+y=x^3$、$\mathbb F_2$ の奇数次拡大と二次拡大 |
| BSD-004 | 曲線の局所対数微分から有限素数冪和を再構成 | 除外した素数以外で良い還元。極限には別途誤差評価が必要 |
| BSD-005 | 中心次数を再帰、KUS、Hasse 微分、対数微分で表現。階数等式の同値条件を導出 | 解析接続を入力し、算術階数には有限生成性も要求 |

**一般の BSD 階数等式は未証明**。局所列の $p$ 進極限、実数パラメータを動かす素数冪和の極限、複素変数を中心に近づける極限は、それぞれ収束する空間と仮定が異なる。

## 2　Pascal の整除性を局所係数の極限まで運ぶ

[PascalTrace](../../../DkMath/BSD/PascalTrace.lean) の整数列は
$A_0=2,\ A_1=a,\ A_{j+2}=aA_{j+1}-qA_j$ である。良い還元で $q$ を剰余体の濃度、$a=q+1-\#E_{\rm red}(\mathbb F_q)$ と取る。
局所因子 $P(T)=1-aT+qT^2$ の $-TP'(T)/P(T)$ の正次数係数が $A_j$。
定数項は 0 で、$A_0$ とは異なる。

[TraceLimit](../../../DkMath/BSD/TraceLimit.lean) の出発点は二つの既存の整数合同である。

$$
p^{t+1}\mid x^{p^{t+1}}-x^{p^t},\qquad
p^t q^n\mid A_n^{p^t}-A_{np^t}.
$$

1. `exists_fixed_limit` は第一式から $\mathbb Z_p$ で隣接差のノルムを幾何列で抑え、完全性で極限 $w$ を得る。添字を一段ずらすと $w^p=w$。剰余は $x\bmod p$ のままである。
2. `fixed_unique` は同じ剰余を持つ固定点 $z,w$ に $z-w=(z-w)GN_p(z-w,w)$ を適用する。$p\mid z-w$ なら Pascal 行の整除性により $p\mid GN_p$。差が非零なら約分して $GN_p=1$ となり矛盾する。これで零剰余も含めた `teichLift` が一意に決まる。
3. `teichLift_precision` は同じ差冪分解を反復する。第二式から $p^{t+1}$ の精度を取り出して合わせると、`tracePower_precision` が得られる。

$$
A_{np^t}\equiv [A_n\bmod p]\pmod {p^{t+1}},\qquad
\lim_{t\to\infty}A_{np^t}=[A_n\bmod p]\in\mathbb Z_p .
$$

右辺の角括弧は Teichmüller 代表。`tendsto_localTrace` は有限剰余体、標数 $p$、良い還元の仮定で Mathlib の局所逆級数から読んだ係数にこの極限を移す。

## 3　拡大体の点数を直接数える

[BinaryPointCount](../../../DkMath/BSD/BinaryPointCount.lean) では $E:y^2+y=x^3$ を選んだ。
標数 2 で判別式 $-27=1$ だから楕円曲線である。`card_curve` は Mathlib の点型から、方程式の解の組と無限遠点に移る。

* 奇数次 $n=2m+1$ では $q=2^n\equiv2\bmod3$。$k=(2q-1)/3$ と置くと $3k=2(q-1)+1$ である。したがって $y$ から $x=(y^2+y)^k$ が一意に戻る。零元も含むこの全単射 `solutionsEquiv` により点数は $q+1$。
* $\mathbb F_4$ では $x^3$ は 0 または 1 となる。$z=y^2+y$ に対して $z(z-1)=y^4-y=0$。$z=0$ の解は $0,-1$ の二つ、残り二つが $z=1$ を与える。従って $4\cdot2+1=9$ 点。

基礎体で 3 点なので $a=2+1-3=0$。Newton 列は奇数添字が全て 0 で、$A_2=-4$ となる。
`trace_eq_count` は基礎体の曲線を `baseChange` した実際の点型に対し、上の範囲で
$A_n=2^n+1-\#E(\mathbb F_{2^n})$ を証明した。`point_count_lift` では $A_1^2-A_2=4$ に最初の Beam 合同を適用する。
この方法での未解決範囲には同じ曲線の 4 次以上の偶数次拡大と一般の曲線がある。

## 4　曲線から有限素数冪和を組み立てる

[LocalWindow](../../../DkMath/BSD/LocalWindow.lean) は [PrimeSum](../../../DkMath/BSD/PrimeSum.lean) が受け取っていた $a(p)$ の出所を固定する。
`Rat.HeightOneSpectrum.primesEquiv` により素数 $p$ を $\mathcal O_{\mathbb Q}$ の場所に移す。
`card_local_residue` は完備化の整数環と $\mathbb Z_p$ の同型を剰余体に移し、その濃度が $p$ であることを示す。
この場所での `WeierstrassCurve.LFunction` と同じ基底変換と局所因子を用い、`rationalTrace E p j` を得る。

`GoodOutside E N` は $p\nmid N$ の全ての素数で良い還元を要求する。$c_{p,j}$ を上の係数として
`rationalTrace_eq` は $j>0$ で $c_{p,j}=A_j(p,c_{p,1})$ を与える。
`tendsto_rationalTrace` により各場所で第 2 節の極限も成り立つ。
さらに `localWindow_eq` で

$$
-\frac{2}{L^2}
\sum_{\substack{p\nmid N,\ j\ge1\\ p^j<e^L}}
\operatorname{triangle}(L,j\log p)
\frac{c_{p,j}\log p}{p^j}
=\operatorname{primeSum}(N,p\mapsto c_{p,1},L)
$$

を有限和の各項で示した。ここで $p$ は素数である。
$N$ は除外範囲の入力であり、導手の計算は含まない。
`rankFormula_iff_localWindow` は $O(1/L)$ の誤差評価 `PrimeEstimate` を仮定して階数等式をこの和の収束先で特徴付ける。
大域明示公式の導出と誤差評価の証明は残る。

## 5　生成則と有限保存

[Generation](../../../DkMath/Lib/Cosmic/Gap/Generation.lean) は半環で次の状態を作る。

$$
S_0=\binom{0}{1},\quad
S_{d+1}=\begin{pmatrix}x+u&1\\0&u\end{pmatrix}S_d,\quad
S_d=\binom{g_d}{h_d}.
$$

`gapState_eq_matrix_pow` は遷移行列の冪との一致を示す。$h_d=u^d$ は半環で成立する。
可換半環では [既存の GN 後続則](../../../DkMath/Lib/Cosmic/GNSuccessor.lean) により $g_d=GTail(d,1,x,u)$、従って $xg_d+h_d=(x+u)^d$ となる。
次数の合成は `gapState_add`、基点をずらす二段の移動は既存の [mul_gtail_one_split](../../../DkMath/Lib/Cosmic/CoreNested.lean) が担う。

`closure_preserved` は総量と既に取り出した部分を固定して一段分解を進める。
$b_i=a_i+b_{i+1}$ を繰り返すと `nested_gap_conservation` が得られる。

$$
\sum_{i<N}a_i GN_d(a_i,b_{i+1})+b_N^d=b_0^d.
$$

[Closure](../../../DkMath/Lib/Cosmic/Gap/Closure.lean) では、実数で $b_N\to\ell$ なら左辺の和が $b_0^d-\ell^d$ に収束する。さらに $a_i,b_i\ge0$ なら `HasSum` が成立する。
$d=1,\ b_i=2^{-i}$ では各段の残余は $2^{-N}$。一方 $d=0$ なら $\ell=0$ でも残余は常に 1 である。
有限段で総量が保存されることと、極限で残余が消えることには別々の条件がある。

## 6　単位の評価で失われる情報

[Structure](../../../DkMath/Lib/Cosmic/Gap/Structure.lean) の `steps_eval` は、一種類の印の列に対し、空列を 1、一歩を左からの $u$ 倍と指定すれば、任意の履歴の評価が $u^{\mathrm{length}}$ に決まることを示す。
自然数、リスト、モノイドは前提として使った。会話では数学的構造を原始 Gap から生成するという基礎論上の提案があった。ここで検証した範囲は上記の生成規則である。

`radixSpace a d` は `Fin d → Fin a`。桁数 0 の場合、$a=0$ でも空の関数は一つある。
$0^0=1$ は自然数冪の空積の規約であり、二変数の極限や $0/0$ の解釈には用いない。
$2^8=16^2$ は全単射の存在を保証する。桁の分け方を保存する条件は含まない。
[Observation](../../../DkMath/BSD/Observation.lean) の `observe_radix` はこの濃度、再帰の第二成分、KUS の多項式評価を照合する。
`observe_one_separates` では $1^d=1^e$ でも $d\ne e$ なら保存された多項式を含む構造が異なる。

単位を $a+b=1$ と分けるとき、$P_{d,k}=\binom dk a^{d-k}b^k$ の総和は 1 である。非負性には $a,b\ge0$ を用いる。
`pascalWeight_tail` は任意の可換半環で、正規化を仮定せずに

$$
\sum_{k=r}^{d}P_{d,k}=b^r\,GTail(d,r,b,a)
$$

を示す。$r=1$ が GN である。例えば $a=b=1/2,\ d=8$ なら中央項は $70/256$、第 0 項を除く和は $255/256$ となる。

## 7　同じ 1 を底と指数で測る

[Relative](../../../DkMath/DynamicHarmonic/Relative.lean) では群の $a^{-1}b$ が中間点を消去して合成される。
正の実数について $L(A,B)=\log(B/A)$ と書くと、`observer_invariant` は $L(p,B)-L(p,A)=L(A,B)$ を与える。
`scaled_observer_invariant` は非零尺度で割った観測値の差に、同じ尺度を掛け戻す場合を扱う。

[Projection](../../../DkMath/DynamicHarmonic/Projection.lean) の `bodyRatio_eq` は $x+u\ne0$ で
$C/B=x GN_d(x,u)/(x+u)^d=1-r^d,\ r=u/(x+u)$ を示す。
`scale_invariant` により $(x,u)$ の共通の非零倍は $C/B$ と $r^d$ を保つ。
$x>0,\ u\ge0,\ a>1,\ d>0$ では $C/B>0$ となるため、`projectedGap_width` により
$-\log(1-r^d)/\log a$ は $L(C/B,1)$ を $\log a$ で測った値になる。

$r=1/a$ とすると、容量 $N=a^d$ からちょうど 1 を引く操作が得られる。

| 座標 | 幅 | Lean での検算 |
|---|---|---|
| 底 | $\varepsilon=a-(a^d-1)^{1/d}$ | `baseGap_pow`、`baseGap_gn` で $(a-\varepsilon)^d=N-1$、$\varepsilon GN_d(\varepsilon,a-\varepsilon)=1$ |
| 指数 | $\delta=d-\log(N-1)/\log a$ | `exponentGap_pow` で $a^{d-\delta}=N-1$ |
| 自然対数 | $\delta\log a=\log(N/(N-1))$ | `exponentGap_invariant` により等容量なら同じ値 |

$d=0$ では $N-1=0$ となる。上表の対数に関する主張からは除外した。
`exponentGap_hasSum` は $\delta=(\log a)^{-1}\sum_{k\ge1}a^{-dk}/k$ を与える。
正の次数で $\delta$ は正かつ狭義減少であり、`exponentGap_bounds` と `exponentGap_asymptotic` から

$$
\frac1N\le\delta\log a\le\frac1{N-1},\qquad
\lim_{d\to\infty}a^d\delta\log a=1.
$$

整数基数の場合、`exponentGap_radix` はこの幅を最後の隣接区間 $w_{N-1}$ と同定する。
$w_n=\log((n+1)/n)$ とすると、$1\le m\le M$ で
$\sum_{n=m}^{M-1} w_n=\log(M/m)$。さらに $1/(n+1)\le w_n\le 1/n$ と $nw_n\to1$ が成立する。
ここから会話を一歩進めた `harmonic_error_hasSum` は

$$
\sum_{n=1}^{\infty}\left(\frac1n-w_n\right)=\gamma
$$

を証明する。有限段での差は $H_M-\log(M+1)$ であり、Mathlib の Euler–Mascheroni 定数の近似列に一致する。

## 8　中心へ戻すと何が残るか

[Rank](../../../DkMath/BSD/Rank.lean) の `analyticRank F` は、[Continuation](../../../DkMath/BSD/Continuation.lean) の解析接続データから中心次数の有限性を確認して自然数に戻した値 $r$ である。
`analyticRank_shifted` と `analyticRank_logDeriv` は算術階数の仮定を使わずに

$$
L(E,1+u)=u^r H(u),\qquad
H(0)=c_r\ne0,\qquad
\lim_{u\to0,\ u\ne0}u\,\frac{L'(E,1+u)}{L(E,1+u)}=r
$$

を与える。等式は 0 の近傍で成立し、$c_r$ は中心 Taylor 係数である。

[GapObservation](../../../DkMath/BSD/GapObservation.lean) で $H$ を除いた残りは、任意の $x$ で生成した状態 $S_r(x,u)$ の第二成分となる。
`analyticRank_nested` は $b_0=u$ とした第 5 節の有限分割を $u^r$ に代入しても $L(E,1+u)$ が復元できることを示す。

`central_hasse_iff` は KUS に保存した整数多項式 $X^r$ に対し

$$
D^{[k]} X^r(0)=1
\iff c_k\ne0\ \land\ \forall i<k,\ c_i=0
$$

を示す。左辺の多項式を作る時点で解析次数を使用する。従ってこの観測は、有限個の点数から未知の $r$ を計算する算法を与えない。
`rankFormula_iff_hasse` は $k=r_{\rm alg}$ での検査が階数等式と同値であることを示す。
有理点の独立性から必要な係数消失を導くことと、消失から独立な有理点を構成することが算術側の課題として残る。

## 検証

[回帰テストと公理監査](../../../DkMathTest/BSD.lean) は公開入口を読み込み、対象モジュールの各定理・公理について `Lean.collectAxioms` を実行する。許容した依存は `propext`、`Classical.choice`、`Quot.sound`。検査対象にはこのノートで追加した全モジュールを含めた。

`lean/dk_math` から次の二つのビルドを実行し、両方ともエラー 0、警告 0 だった。

```bash
./lean-build.sh --agent DkMathTest.BSD
./lean-build.sh --agent DkMath DkMath.Lib DkMathTest
```

[実装履歴](./History.md) の段階 14〜21 に対応する。
