# GN のどの項が残るか — Pascal 行、Core、BSD 局所係数の接続

2026-12-21　[BSD 会話の形式化](./README.md) からの考察ノート。会話 cid `6b274865-4eac-83ec-9b9a-9bb40f116a9f`。調査の起点は `f6277fae9`。

**主結果**　Pascal 行の正の列を法 $p^s$ で読み、最初に残る位置を $B$ とする。
単元を基点とすると、差冪の原点重複度は $B$、GN の重複度は $B-1$ になる。
さらに BSD の良い還元で使った局所冪和の差は、同じ宇宙式の内項 Beam そのものである。
Beam の共通因子と GN の差冪分解を順に使うと、整数の局所係数の間に精度付きの合同が得られる。

このノートの数式は、特記した考察と有限検算を除き、以下の Lean 定理またはその直接の特殊化に対応する。「追加」はこのブランチでの追加を意味する。数学史上の新規性は評価していない。

## 1　Core の二つの用法を一つの式で比較する

[2026-07-23 の研究日誌](../../../../../Journal/260723-2031-cosmic-formula-as-a-conservation-decomposition.md)、
[Big・Body・Beam・Core・Gap の整理](../../../DkMath/CosmicFormula/docs/big_body_beam_gap_summary.md)、
[CoreBeamGap](../../../DkMath/CosmicFormula/CoreBeamGap.lean) と
[CoreNested](../../../DkMath/Lib/Cosmic/CoreNested.lean) の引数順と定義を照合した。
以下、$d>0$、$u$ は基点、$X$ は増分とする。

$$
\begin{aligned}
\mathrm{Big}&=(X+u)^d, &\mathrm{Gap}&=u^d, &\mathrm{Core}&=X^d,\\
\mathrm{Beam}&=\sum_{i=1}^{d-1}\binom di X^i u^{d-i},\\
\mathrm{Body}&=\mathrm{powerCore}(d,u,X)
 =\mathrm{Big}-\mathrm{Gap}
 =\mathrm{Core}+\mathrm{Beam}
 =X\,\mathrm{GN}_d(X,u).
\end{aligned}
$$

最後の行の接続が [`powerCore_eq_core_add_beam`](../../../DkMath/CosmicFormula/PascalBeam.lean) である。
`CoreBeamGap.Core` は左端の純冪、`Lib.Cosmic.powerCore` は基点からの差冪である。
$d=0$ のときは差冪は 0、純冪は 1 になるので、正次数の仮定を省けない。

### 一つの Pascal 行を四通りに読む

[GTail](../../../DkMath/Lib/Cosmic/GTail.lean) は第 $r$ 列以降を残し、$X^r$ を取り出す。
[Defs](../../../DkMath/CosmicFormula/Defs.lean) の GN はその $r=1$ である。

$$
[X^k]\,\mathrm{GTail}(d,r,X,u)
= \binom{d}{r+k}u^{d-r-k}
= (D^{[r+k]}T^d)(u),\qquad r+k\le d .
$$

$D^{[i]}$ は Hasse 微分である。右辺の $T$ は微分する変数、$X$ は展開後の増分を表す。

| 観測 | 同じ第 $i=k+1$ 列の読み方 | 実装 |
|---|---|---|
| GN の係数 | $[X^k]\mathrm{GN}_d(X,1)=\binom di$ | `gn_coeff_cosmicTerm` |
| Pascal の隣接和 | 前行の第 $k,k+1$ 列の和を法 $m$ で読む | `gn_coeff_cancellation` |
| KUS | `toCoeff (cosmicTerm d k)` は上の自然数、保存された unit は $d$ | [CosmicBridge](../../../DkMath/KUS/CosmicBridge.lean) |
| 付値 | $k+1$ と $d-k-1$ の $p$ 進加算の桁上がり回数 | `cosmicTerm_carries` |

前回の [Hasse 展開](../../../DkMath/Lib/Cosmic/Gap/Hasse.lean) を
[`tail_coeff`](../../../DkMath/Lib/Cosmic/Gap/PascalTail.lean) で一係数ずつ読み出せるようにした。
[KUS 側の追加定理](../../../DkMath/KUS/PascalObservation.lean) はこの同じ値を追跡する。
基点が一般の単元の場合には $u^{d-i}$ が掛かる。これは可逆な因子なので零判定は変わらない。

## 2　任意の行に現れる素数冪の初区間

$p$ を素数、$e=v_p(d)$、$P=p^e$ とする。既存の
[BinomialPrimePower](../../../DkMath/Lib/NumberTheory/BinomialPrimePower.lean) は
$d=p^n$ の行全体を扱う。今回の [PascalInitial](../../../DkMath/Lib/NumberTheory/PascalInitial.lean) では
一般の正の $d$ について次を証明した。

$$
\boxed{1\le i\le P\quad\Longrightarrow\quad
v_p\binom di+v_p(i)=e.}
$$

**証明の要点**　全範囲 $1\le i\le d$ で
$i\binom di=d\binom{d-1}{i-1}$ が成り立つ。従って

$$
v_p\binom di+v_p(i)=e+v_p\binom{d-1}{i-1}.
$$

1. $0<i<P$ なら $v_p(i)<e$。よって $p\mid\binom di$。
2. Pascal の加法則より、前行で隣接する二係数の和が法 $p$ で 0 になる。第 0 列は 1 なので、第 $P-1$ 列まで非零性を順に運べる。
3. 上の補正項がこの区間では消える。端の $i=P$ も含まれ、ここで初めて係数が法 $p$ で残る。

定理名は順に `choose_height_balance`、`dvd_choose_before`、`not_dvd_choose_pred_initial`、`choose_height_initial`。
この証明は [PascalPrebirthBirth](../../../DkMath/NumberTheory/PascalPrebirthBirth.lean) の「直前行の隣接相殺」を行の途中まで使う。
素数の最初の出現と、同じ素数が後の行で再び全内項を割る現象の区別もそのまま保てる。

### Euler 作用は何を補うか

$F(X)=\mathrm{powerCore}(d,1,X)$、$\mathcal E=X\partial_X$ とする。
$\mathcal E$ は第 $i$ 列に $i$ を掛ける。[Euler](../../../DkMath/Lib/Cosmic/Gap/Euler.lean) と上の付値公式から

$$
\boxed{v_p\!\left(\left|[X^i]\mathcal E^{t+1}F\right|\right)
=e+t\,v_p(i)\qquad(1\le i\le P,\ t\ge0).}
$$

[`euler_body_height` と `euler_body_prime_pow`](../../../DkMath/KUS/PascalObservation.lean) がこの形を証明する。
最初の一回で、列番号に移っていた付値が係数に戻る。$d=p^n$ なら全ての正次数係数の付値が $n$ に揃う。
二回目以降は列番号の付値が再び差を作る。**作用先は Body** である。GN へ直接作用すると掛かる値は $i-1$ になる。

| $d=9,p=3$ | 第1列 | 第2列 | 第3列 | 第4列 | 第5列 | 第6列 | 第7列 | 第8列 | 第9列 |
|---|---|---|---|---|---|---|---|---|---|
| $\binom9i$ | 9 | 36 | 84 | 126 | 126 | 84 | 36 | 9 | 1 |
| $v_3\binom9i$ | 2 | 2 | 1 | 2 | 2 | 1 | 2 | 2 | 0 |
| $v_3(i)$ | 0 | 0 | 1 | 0 | 0 | 1 | 0 | 0 | 2 |
| 一回作用後 | 2 | 2 | 2 | 2 | 2 | 2 | 2 | 2 | 2 |

初区間の制限は本質的である。$d=12,p=2$ では $P=4$。第 5 列は $\binom{12}5=792=8\cdot99$ なので左辺は 3 となり、$e=2$ を超える。
この余分な 1 は $v_2\binom{11}4=v_2(330)$ に一致する。

## 3　法の精度を変えると消失次数が動く

係数環を $\mathbb Z/p^s\mathbb Z$、$s\ge1$ とし、基点 $u$ を単元とする。
最初の区間では [`choose_visible_iff`](../../../DkMath/Lib/NumberTheory/PascalInitial.lean) により

$$
B=p^{\max(e+1-s,0)},\qquad
\binom di\not\equiv0\pmod{p^s}\iff B\mid i
\quad (1\le i\le P).
$$

$1\le r\le P$ で切れば、次に残る列 $j=B\lceil r/B\rceil$ は $P$ 以下にある。
[GTail_split_at](../../../DkMath/Lib/Cosmic/GTailPascal.lean) でこの列までの零項をまとめると

$$
\mathrm{GTail}(d,r,X,u)=X^{j-r}\mathrm{GTail}(d,j,X,u).
$$

右端の GTail は定数項が非零なので、次の三式が得られる。

| [PascalTail.lean](../../../DkMath/Lib/Cosmic/Gap/PascalTail.lean) | 原点での重複度 |
|---|---|
| `tail_order_initial` | $\operatorname{ord}_0\mathrm{GTail}(d,r,X,u)=B\lceil r/B\rceil-r$ |
| `gn_order` | $\operatorname{ord}_0\mathrm{GN}_d(X,u)=B-1$ |
| `powerCore_order` | $\operatorname{ord}_0((u+X)^d-u^d)=B$ |

特に $d=p^n$ では `tail_order_prime_pow` が全ての正の切断に使える。
$s>1$ の係数環は零因子を持つ。証明では一般の積に対する付値の加法性を使わず、モニックな $X$ の冪と非零定数項を組み合わせた。ここでいう次数は多項式の `rootMultiplicity` である。整数を代入した値の $p$ 進付値は別途 [GTailPadic](../../../DkMath/Lib/Cosmic/GTailPadic.lean) が扱う。

### 同じ 18 行目を異なる精度で観測する

$p=3$、$d=18$、$e=2$、$u=1$。表の正の列全体は [有限検算](./evidence/pascal_core.py) による。閉じた式が保証する等間隔性は第 9 列までである。

| 法 | 残る正の列 | $B$ | GN の原点重複度 | 差冪の原点重複度 |
|---|---|---:|---:|---:|
| 3 | 9, 18 | 9 | 8 | 9 |
| 9 | 3, 6, 9, 12, 15, 18 | 3 | 2 | 3 |
| 27 | 1 から 18 まで | 1 | 0 | 1 |

法 3 でも第 9 列が内項として残る。最初の 8 項が消えたことから、全ての内項が消えたとは結論できない。

### 初区間の外を読む計算コード

任意の $0\le r\le d$ では、最初に残る列を
$j=\min\{i\ge r\mid i\le d,\ v_p\binom di<s\}$ とする。
末項は 1 なので空集合にはならない。`tail_order_iff_first` の一般形は任意の法 $m>1$ で成立する。
素数冪の法では Kummer の桁上がり定理を使い、二項係数を生成せずに $j-r$ を計算できる。

[CarryOrder.lean](../../../DkMath/Lib/Cosmic/Gap/CarryOrder.lean) の `carryOrder` は有限区間を走査する。
`tail_order_eq_carryOrder` は計算結果が多項式の原点重複度に等しいことを証明する。
次は [回帰テスト](../../../DkMathTest/BSD.lean) でカーネルが確かめる例である。

```lean
import DkMath.BSD
open DkMath.Lib.Cosmic.Gap

example : carryOrder Nat.prime_two (show 3 ≤ 10 by decide) (show 0 < 1 by decide) = 5 :=
  by decide +kernel
```

$d=10,p=2,s=1$ では正の生存列は $2,8,10$。第 3 列で切ると次は第 8 列で、重複度は 5 となる。初区間 $1,2$ の間隔を外側にも適用すると、第 4 列と予測してしまう。

### Beam 全体が消える条件

[GTailFactor](../../../DkMath/Lib/Cosmic/GTailFactor.lean) の `coeffGCD` を内項集合 $\{1,\dots,d-1\}$ に適用し、その値を $c_d$ と書く。
$d>1$ で Mathlib の `Choose.gcd_choose_eq_minFac_of_isPrimePow` と
`Choose.gcd_choose_eq_one_of_not_isPrimePow` を組み合わせると、$d=\ell^a$（$\ell$ は素数、$a\ge1$）で $c_d=\ell$、それ以外で $c_d=1$ になる。

[PascalBeam.lean](../../../DkMath/CosmicFormula/PascalBeam.lean) は $m>1$、$u\in(\mathbb Z/m\mathbb Z)^\times$ の下で次を結ぶ。

$$
\begin{aligned}
\mathrm{Beam}_d(X,u)=0
&\iff \mathrm{GN}_d(X,u)=X^{d-1}\\
&\iff m\mid c_d\\
&\iff d\text{ は素数冪で }m=\operatorname{minFac}(d).
\end{aligned}
$$

例えば $d=9$ の Beam は法 3 で消え、法 9 では残る。基点の単元条件を外すと、$u=0$ で全ての正次数の Beam が消える。また、一点評価 $X=0$ も常に Beam を消す。従ってこれは単元基点での**多項式恒等式**の分類である。

## 4　BSD の局所 Euler 因子に現れる Beam

前回の [Local.lean](../../../DkMath/BSD/Local.lean) は良い還元の局所多項式
$P(T)=1-aT+qT^2$ と、その対数微分の正次数係数 $A_j$ を接続した。

$$
-\frac{TP'(T)}{P(T)}=\sum_{j\ge1} A_j T^j,\qquad
A_0=2,\quad A_1=a,\quad A_{j+2}=aA_{j+1}-qA_j.
$$

$A_0=2$ は漸化式の初期値であり、対数微分の定数項は 0 である。
ここで $q$ は有限剰余体の大きさ、$a=q+1-\#\widetilde E(\mathbb F_q)$ は符号付き点数差である。

### 冪和の差を内項に戻す

[PascalTrace.lean](../../../DkMath/BSD/PascalTrace.lean) では $q,a$ を任意の整数として出発する。
$\alpha+\beta=a$、$\alpha\beta=q$ となる二元があれば、漸化式より $A_n=\alpha^n+\beta^n$。
従って任意の $d>0$ で

$$
\boxed{A_n^d-A_{nd}=\mathrm{Beam}_d(\alpha^n,\beta^n).}
$$

左辺の二項のうち、$A_n^d$ は Big、$A_{nd}$ は Core と Gap の和である。
この形なら二根が一致してもよい。整数上の二次代数
$\mathbb Z[\omega]/(\omega^2-a\omega+q)$ で $\alpha=\omega,\beta=a-\omega$ を取る。
各内項には $c_d\alpha^n\beta^n=c_dq^n$ が共通に含まれる。
等式の基底 1 の成分を取り出すと、整数の範囲で

$$
c_dq^n\mid A_n^d-A_{nd}.
$$

これが `tracePower_content_dvd` である。特に $d=p$ が素数なら $pq^n$ が割る。この一段には $p\mid q$ は不要である。

### GN が追加する精度

$p\mid q$、$n>0$ とし、$b=p^t q^n$ とおく。$b\mid x-y$ なら

$$
x^p-y^p=(x-y)\mathrm{GN}_p(x-y,y).
$$

右辺の GN は先頭が $py^{p-1}$、残りの項は全て $x-y$ を含む。従って $p\mid b$ なら差は $pb$ で割れる。
`gn_lift` はこの一段を表す。添字の移動では次の二項を分ける。

$$
\begin{aligned}
A_n^{p^{t+1}}-A_{np^{t+1}}
={}&(A_n^{p^t})^p-A_{np^t}^p\\
 &+ A_{np^t}^p-A_{np^{t+1}} .
\end{aligned}
$$

一行目に GN の持ち上げ、二行目に Beam の可除性を使う。$t+n\le np^t$ により $p^t q^n\mid q^{np^t}$ なので、両方に同じ精度が得られる。

$$
\boxed{p^t q^n\mid A_n^{p^t}-A_{np^t}.}
$$

`tracePower_lift` のこの結論を、`localTrace_lift` で実際の Mathlib の局所逆級数と Euler 微分に適用した。
有限剰余体の標数が $p$ なら $p\mid q$ は体の濃度の公式から従う。
さらに $q=p$、$n=1$ の場合に `localTrace_prime_field` は

$$
A_{p^t}\equiv a^{p^t}\pmod{p^{t+1}}
$$

を与える。Fermat の合同と GN を組み合わせた `tracePower_successive` からは
$A_{np^{t+1}}\equiv A_{np^t}\pmod{p^{t+1}}$ も得られる。

**精度の確認**　漸化式データ $q=3,a=2$ の場合、$A_3=-10$、$A_9=-190$。
$2^9-A_9=702=27\cdot26$ は 81 の倍数ではない。全ての場合にもう一段強めることはできない。
一方 $q=2,a=1$ では $1^4-A_4=0$。公式が保証するのは可除性である。
これらは整数漸化式のテストであり、特定の楕円曲線の点数を計算した例ではない。

## 5　ワークスペースでの位置付け

Git 管理下の Lean・Markdown・Python ファイルを対象に、GN・GTail、Pascal・choose、付値・Kummer・Frobenius、Core・Beam の四群で横断検索した。下表は定義または定理を照合した主な経路である。各分野の全証明の再監査は行っていない。

| 既存の研究 | 接続点と適用範囲 |
|---|---|
| [GTail の分割](../../../DkMath/Lib/Cosmic/GTailPascal.lean)・[項選択](../../../DkMath/Lib/Cosmic/GTailSelection.lean) | 分割した区間の全係数が消えたとき、後方の GTail に移る。任意の疎な選択の gcd と、全内項の gcd は区別する。 |
| [WeightedBinomial](../../../DkMath/NumberTheory/WeightedBinomial.lean)・[PascalPrimeDial](../../../DkMath/NumberTheory/PascalPrimeDial.lean) | 個々の項に与えた可除性を、`tail_coeff_zero_iff_height` で法の精度ごとの係数消失に翻訳した。 |
| [PascalPrebirthBirth](../../../DkMath/NumberTheory/PascalPrebirthBirth.lean)・[KUS](../../../DkMath/KUS/CosmicBridge.lean) | 前行の隣接相殺と次行の GN 係数を同定した。法の精度を落としても KUS 内の自然数係数と行番号から再観測できる。 |
| [ABC の Kummer 経路](../../../DkMath/ABC/GNKummerChannels.lean) | `GN_choose_padic_carry_count` と同じ Mathlib の桁上がり定理を使用。数値和の付値には最小付値の重複と相殺が関与する。多項式の各列を分離して読む今回は、その相殺を受けない。 |
| [ABC の多項式 GN](../../../DkMath/ABC/PolynomialGN.lean) | `GTail_frobenius` は標数 $p$ の体上で $d=p^em$ の GN から $X^{p^e-1}$ を分離する。今回の結果は $s=1$ で整合し、さらに法 $p^s$ の零因子を許す。 |
| [Petal](../../../DkMath/Petal/GNBridge.lean)・[次数 7](../../../DkMath/Lib/Cosmic/GTailSevenValuation.lean) | 具体的な次数の評価値へ戻る経路。3 次で $S_0$ を GN に移す際の差の条件、7 次の端点条件などは維持する。 |
| [位相積](../../../DkMath/Lib/Cosmic/GNPhaseFactorization.lean)・[円分ノルム](../../../DkMath/Lib/NumberTheory/CosmicCyclotomicNorm.lean) | 原始根があるとき GN は非自明位相因子の積となる。素数次数では所定の円分体でノルムに一致する。今回の二次代数での冪和計算から一般の GTail のノルム表示や FLT の降下は導いていない。 |
| [三要素の二次式](../../../DkMath/CosmicFormula/ThreeElement/Basic.lean)・[Wallis](../../../DkMath/Pascal/WallisCosmicPetalBridge.lean) | $d=2$ の Beam は $2Xu$、局所係数の差は $A_n^2-A_{2n}=2q^n$。Wallis 積の中央比は同じ二次恒等式の有理数評価に接続する。 |
| [GN の実数近似](../../../DkMath/Lib/Cosmic/ExpAccumulation.lean)・[Schanuel](../../../DkMath/Schanuel/DirectGN.lean) | 正規化した GN の極限を実数・複素数で扱う。今回の合同は法を変えて精度を上げる操作であり、絶対値収束とは別の評価が必要となる。 |
| [RH の対数微分](../../../DkMath/RH/CFBRC/PascalCenteredXiCompletedZetaLogDerivBridge.lean)・[BSD の解析接続](../../../DkMath/BSD/Continuation.lean) | 対数微分で情報を抽出する考え方は共通する。局所多項式の変数 $T$ と解析接続の変数 $s$ は区別する。 |

### 局所の合同から何が言えるか

今回得たのは **各局所因子の内部での添字方向の制約** である。
局所の $T=0$、GTail の $X=0$、大域関数 $L(E,s)$ の $s=1$ は、それぞれ別の中心である。
特に $P(0)=1$ であり、局所の対数微分から抽出した係数の合同だけでは、大域関数の中心での消失は決まらない。

次の研究課題として、[PrimeSum](../../../DkMath/BSD/PrimeSum.lean) の $A_j(p,a_p)$ を
$p\nmid n$ となる $j=np^t$ ごとにまとめ、今回の整数合同で保持できる情報を調べる余地がある。
この分け方は指数 $j$ を分類する。素数冪 $p^j$ の底と、局所漸化式で動かす添字を混同してはならない。
実数の重み付き和の誤差評価、解析接続の構成、有理点群の階数との一致はいずれも未証明のままである。

## 6　再検証

- [Lean 回帰テスト](../../../DkMathTest/BSD.lean) が対象六モジュールを既存の公理検査に加える。許容公理は `propext`、`Classical.choice`、`Quot.sound`。検証の経過は [History](./History.md) の 08〜12 に記録した。
- [整数検算スクリプト](./evidence/pascal_core.py) は標準ライブラリだけで動く。二項係数を直接計算し、桁上がりによる判定、初区間の付値、Beam の gcd、局所冪和の二種類の合同と比較する。有限検算は Lean の一般証明から独立している。

`lean/dk_math` で次を実行する。

```bash
./lean-build.sh --agent DkMathTest.BSD
./lean-build.sh --agent DkMath.CosmicFormula DkMath.KUS DkMath.BSD DkMath DkMath.Lib DkMathTest
python3 docs/dev/BSD-conjecture-261221-v0/evidence/pascal_core.py
```

| 有限検算 | 範囲 | 結果 |
|---|---|---|
| 切断と精度 | $1\le d\le100$, $0\le r\le d$, $p\in\{2,3,5,7,11\}$, $1\le s\le5$ | 128,750 組一致 |
| 冪和 | $p\in\{2,3,5,7\}$, $q\in\{p,p^2\}$, $-6\le a\le6$, $1\le n\le4$, $1\le t\le3$ | 1,248 組一致 |
