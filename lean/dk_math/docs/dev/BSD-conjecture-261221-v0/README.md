# Birch and Swinnerton-Dyer conjecture

see: <https://en.wikipedia.org/wiki/Birch_and_Swinnerton-Dyer_conjecture>

続編の [GN・GTail、Pascal 行、Core と局所係数の考察](./Pascal-Core-GN-GTail.md) では、法の精度を変えたときの重複度と、局所冪和の合同を検証した。

[Gap の生成・保存と BSD への接続](./Gap-Generation-and-BSD.md) では、続く会話をもとに、局所係数の Teichmüller 極限、拡大体上の点数の具体例、曲線から作る有限素数冪和、中心次数の観測をまとめた。

[Euler–Mascheroni 定数 γ と GN・GTail の可除性](./EulerGamma-GN-GTail.md) では、調和誤差の指数型分解、Wallis 積への接続、可除性による整数化の障害および Sondow 型線形形式の実効分母を検証した。

[GN 積分層のゼータ値と Sondow の判定](./EulerGamma-Zeta-Sondow.md) では、γ のレビュー続編として隣接層のゼータ値とモーメント、Sondow の積分評価式の無条件証明、実効分母の有理性判定を実装した。

[γ の観測窓・整数格子・位相](./EulerGamma-ObserverPhase.md) では、固定倍率での位相比の二分定理、有理数の周期性、円分多項式との対応、計算可能な DkReal の区間と分母排除を扱う。

[γ の Farey 窓と最小正単位](./EulerGamma-FareyGap.md) では、減算の停止条件、分母 122 までの一括排除、DkReal の共通観測深度を検証した。

[有理区間による Farey 更新](./EulerGamma-FareyUpdate.md) では、保留と再開を検証し、γ の分母下限と前後の残差和の相殺に必要な係数和の下限を 3283 とした。

[符号付き単位分数展開](./EulerGamma-FareySeries.md) では、観測の自動細分、絶対収束と尾部評価、γ の分母下限 4468、階乗添字の Sondow 判定を扱う。

[Farey 級数の復元と Sondow の位相差](./EulerGamma-FareyMultiplier.md) では、DkReal への復元、項別同値の反例、固定倍率での有限証明書、Pascal の桁上がりによる無理性の同値条件を扱う。

[整数帰還と層残余の漸近定数](./EulerGamma-MomentPhase.md) では、重み付き残余の極限 1/3、固定素数での付値超過、Sondow 尾部の判定、第二補正による分母下限 21427 を扱う。

[奇数基底の分離と三進位相の整数帰還](./EulerGamma-OddComponent.md) では、先頭補正の符号転換、基底 3 と 5 の分離、3 以外の素数での付値超過を検証した。

[奇数基底の Pascal 係数、帰還の端点と基底 5 の分母](./EulerGamma-RadixReturn.md) では、三進位相の閾値 1/9 と、基底 5 の有限近似を整数化するための添字の下限を証明した。

[共通背景を加えた基底 5 の有限和と誤差積](./EulerGamma-ShiftedWindow.md) では、二候補の同時相殺を排除し、分母を残す候補での誤差積の下界を証明した。

[基底 5 の幾何主項補正と分母に残る素数](./EulerGamma-FiveCorrection.md) では、対数線形形式を導き、補正後の誤差積にも一様な下界が残ることを証明した。

[補正窓の素数積と log(3/2) の Padé 型整数化](./EulerGamma-PrimeProductPade.md) では、背景の分母を考慮した素数積の下界と、対数の整数線形形式による無理性証明を形式化した。

[DHNT と e・γ の接続](./EulerGamma-DHNTGate.md) に、単位換算、指数の変形、奇数基底および γ の無理性判定の再開点をまとめた。

## 検証範囲

2026-12-21　[会話データ](./__ChatGPT-clog-6b274865-4eac-83ec-9b9a-9bb40f116a9f.json)（cid `6b274865-4eac-83ec-9b9a-9bb40f116a9f`）の数学的主張を、証明できた式と追加の入力が必要な命題に分けた。各段階の記録は [History.md](./History.md) にある。

[BSD 予想の解説](https://en.wikipedia.org/wiki/Birch_and_Swinnerton-Dyer_conjecture) のうち、対象は有理数体上の階数等式

$$
\operatorname{ord}_{s=1} L(E,s)=\operatorname{rank}_{\mathbb Z}E(\mathbb Q)
$$

である。[会話が取り上げた論文の要旨](https://www.alphaxiv.org/abs/2612.birch-and-swinnerton-dyer-rank-conjecture) はこの等式の証明を主張している。今回 Lean で証明したのは、等式を特徴付ける同値条件と、それを支える局所計算である。**階数等式そのもの、論文の証明全体、先頭係数の算術的精密公式は未検証**である。

## 階数等式をどこまで分解できたか

[Rank.lean](../../../DkMath/BSD/Rank.lean) の `RankConjecture` は全ての楕円曲線 `E : WeierstrassCurve ℚ` について、有理点群が有限生成であり、階数等式を満たす解析接続が存在するという命題である。`rankConjecture_iff` はこの二つの存在条件を保持し、各解析接続について次の両方向を要求する形に書き換える。

| Lean の命題 | 任意の自然数 m に対する内容 | 同値な不等式 |
|---|---|---|
| `VanishingFromPoints F` | 整数係数で独立な有理点が m 個あれば、最初の m 個の Taylor 係数は全て 0 | $r_{\rm alg}\le r_{\rm an}$ |
| `PointsFromVanishing F` | 最初の m 個の Taylor 係数が全て 0 なら、そのような点が m 個ある | $r_{\rm an}\le r_{\rm alg}$ |

ここで $c_i=L^{(i)}(E,1)/i!$ とする。`points_iff` では `Fin m → E.toAffine.Point` と `LinearIndependent ℤ` を使う。有限生成性の下で存在する独立族の大きさを `Module.finrank ℤ` と比較できる。群にねじれがあってもよい。`vanish_iff` は $c_i$ が $i<m$ で全て消えることを、解析的消失次数が m 以上であることに変換する。この二つの補題から、それぞれの含意と不等式の同値が従う。

[Continuation.lean](../../../DkMath/BSD/Continuation.lean) は、全平面で解析的な関数 $F.L$、ある右半平面での級数の収束と `E.LSeries` との一致を入力とする。中心での級数の収束は仮定しない。二つの接続は右半平面の共通部分で一致し、恒等定理により全平面で一致する。さらに局所逆級数の定数項と Euler 積から `E.LFunction 1 = 1` が従う。これは Dirichlet 係数の第 1 項である。この事実から実軸上で $F.L(x)\to 1$（$x\to+\infty$）となり、恒等零と無限消失次数が排除される。

各曲線について $r=r_{\rm alg}$ とおくと、以下は `RankFormula F` の同値な表現である。

| 定理 | 判定 |
|---|---|
| `rankFormula_iff_directions` | 上記二方向の含意がともに成立 |
| `rankFormula_iff_first_nonzero` | $i<r$ で $c_i=0$ かつ $c_r\ne0$ |
| `rankFormula_iff_factor` | 1 の近傍で $F.L(s)=(s-1)^r g(s)$、$g$ は解析的で $g(1)\ne0$ |
| `rankFormula_iff_limit` | $\lim_{s\to1}(s-1) F.L'(s)/F.L(s)=r$（穿孔近傍） |

等式を仮定すると `rankFormula_leading_limit` から $F.L(s)/(s-1)^r\to c_r$ を得る。`rankFormula_shifted` は変数 $u=s-1$ に移して $F.L(1+u)/g(u)=u^r$ と表す。解析的な非消失因子を取り除く操作が、会話の Gap と次数の議論をつなぐ。

## GAP-001〜013 と実装の対応

[多項式と解析の入口](../../../DkMath/Lib/Cosmic/Gap.lean) は `DkMath.Lib.Cosmic.Gap`、[BSD の入口](../../../DkMath/BSD.lean) は `DkMath.BSD`。

| 会話内の番号 | ファイル | 検証した内容 |
|---|---|---|
| 001・002 | [Basic](../../../DkMath/Lib/Cosmic/Gap/Basic.lean) | $X^d$ の評価、積、合成、反復、尺度、GTail による Body の消去 |
| 003・004 | [Euler](../../../DkMath/Lib/Cosmic/Gap/Euler.lean) | $X\partial_X$ の固有値と反復の係数、単位微分、`gap_observation` |
| 005・006 | [Basic](../../../DkMath/Lib/Cosmic/Gap/Basic.lean) | 原点重複度、整域での非零多項式の積、一般の中心での非消失因子と指数の一意性 |
| 007 | [Observation](../../../DkMath/BSD/Observation.lean) | KUS の可視係数が同じでも、保存した整数係数多項式から指数を復元 |
| 008・009 | [Hasse](../../../DkMath/Lib/Cosmic/Gap/Hasse.lean) | Hasse 微分の二項係数、GTail と展開の尾部、最終剰余の重複度 |
| 010 | [Moment](../../../DkMath/Lib/Cosmic/Gap/Moment.lean) | 多項式の係数モーメント、基数代入で元の数、単位代入で桁和 |
| 011 | [Series](../../../DkMath/Lib/Cosmic/Gap/Series.lean) | 整域上の非零形式冪級数の標準分解 |
| 012 | [Analytic](../../../DkMath/Lib/Cosmic/Gap/Analytic.lean) | 全 Taylor 係数と消失次数、局所分解、対数微分と先頭係数の極限 |
| 013 | [Continuation](../../../DkMath/BSD/Continuation.lean)・[Rank](../../../DkMath/BSD/Rank.lean) | 楕円曲線の L 級数への接続と階数等式の同値条件 |

**境界条件**　次数 0 では原点評価も 1 である。微分値が自然数の次数を一意に決めるには標数零が十分であり、標数 5 の $X^5$ の通常微分は消える。第 5 Hasse 微分は 1 で、原点重複度は 5 のまま保たれる。解析関数が近傍で恒等零なら消失次数は $\top$ となるため、対数微分極限の逆向きには有限次数を課した。

## 会話前半の検算

### 交差と独立性

[Intersection.lean](../../../DkMath/BSD/Intersection.lean) では、法 $p\ne0$ で $(u,v)\mapsto(u,u+pv)$ の像が対角線となり、大きさが $p^2$ から $p$ に落ちることを示した。対数差は $\log p$ である。

双線形形式について偏極公式を確認した。水平・垂直成分との交差数を仮定すれば、正規化した交差数は $N-1-q=-(q+1-N)$ になる。幾何学的な交差理論を構成する作業は残る。また Gram 行列式の正値性は実ベクトル二本の独立性と同値だが、直線 $\mathbb R(1,\sqrt 2)$ 上の有理点は原点だけである。これが実方向から有理点を復元する推論に追加条件を要する具体例になる。

### 局所因子と素数冪

[Local.lean](../../../DkMath/BSD/Local.lean) の `good_localPolynomial` は良い還元における Mathlib の局所多項式を $P(T)=1-aT+qT^2$ と同定する。有限剰余体で $q$ は体の元の数、$a=q+1-\#E(\mathbb F_q)$ である。形式的な等式には Mathlib の `Nat.card` を用いており、無限剰余体では個数として読めない。

$A_0=2, A_1=a, A_{j+2}=aA_{j+1}-qA_j$ と定義し、$P(T)\sum_{j\ge0} A_jT^j=2-aT$ を係数比較で示した。従って

$$
-\frac{TP'(T)}{P(T)}=\sum_{j\ge1} A_j T^j.
$$

`local_logDeriv_coeff` では実際に `E.localPowerSeries R` を使う。拡大体上の点数差 $1+q^j-\#E(\mathbb F_{q^j})$ と $A_j$ の同定については、[BinaryPointCount](../../../DkMath/BSD/BinaryPointCount.lean) で $y^2+y=x^3$ の $\mathbb F_2$ 上の奇数次拡大と二次拡大を証明した。一般の場合は未証明である。[TraceLimit](../../../DkMath/BSD/TraceLimit.lean) の局所係数の $p$ 進極限は、この点数差との同定を仮定せずに成立する。

### 三角形の重みと中心の抽出

[Window.lean](../../../DkMath/BSD/Window.lean) では $I=[0,L]$、$L\ge0$ として

$$
K_L(u)=\int_{\mathbb R}\mathbf 1_I(x)\mathbf 1_I(x+u)\,dx=\max(L-|u|,0),
\qquad
\int_{\mathbb R} K_L(u)e^{-i\omega u}\,du=L^2\operatorname{sinc}^2(\omega L/2)
$$

を示した。零周波数で右辺は $L^2$ となる。分数表示をそのまま 0 に代入すると Lean の除算規約で誤った値を与えるため、$\operatorname{sinc}(0)=1$ とした。

`frequency_sum_limit` は実周波数族について、中心の添字が有限で、非零周波数の逆二乗和が収束する場合に、正規化した和の極限が中心の重複度になることを示す。$L\ge1$ では非零周波数の各項は $4/\omega^2$ 以下となる。この評価で極限と無限和を交換した。楕円曲線の零点がこの条件に従うことや、零点の和と素数冪和を結ぶ明示公式は未検証である。

[PrimeSum.lean](../../../DkMath/BSD/PrimeSum.lean) では $p$ が素数、$p\nmid N$、$j\ge1$、$p^j<e^L$ となる全組を有限集合に取り、$a(p)$ を入力して

$$
T_L=-\frac{2}{L^2}\sum_{p,j}(L-j\log p)
\frac{A_j(p,a(p))\log p}{p^j}
$$

を定義した。`mem_primePowers` が有限探索範囲の完全性、`primeSum_triangle` が重みとの一致を保証する。`PrimeEstimate F N a` は $T_L-r_{\rm an}=O(1/L)$ という**追加仮定**である。このとき $T_L\to r_{\rm an}$ となり、$T_L\to r_{\rm alg}$ は階数等式と同値になる。[LocalWindow](../../../DkMath/BSD/LocalWindow.lean) では、良い還元を仮定した範囲で曲線から係数列を生成し、この有限和と接続した。導手 N の算出と誤差評価の証明は残る。

## 再検証

`lean/dk_math` で次を実行する。

```bash
./lean-build.sh --agent DkMathTest.BSD
./lean-build.sh --agent DkMath DkMath.Lib DkMathTest
```

[回帰テストと公理検査](../../../DkMathTest/BSD.lean) は公開入口を読み込み、対象モジュールに含まれる全ての定理と公理について推移的依存を検査する。許容した公理は `propext`、`Classical.choice`、`Quot.sound` のみである。条件付き定理の仮定は定理の引数であり、検査に成功してもその仮定が成立することまでは保証しない。
