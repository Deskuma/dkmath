# 指数差分から見るシャヌエル予想と二つの定数

cid: 6b20eaf0-3858-83e8-a7d2-73be6f00fd1e

2026-12-16　[実装履歴](History.md) · [公開入口](../../../DkMath/Schanuel.lean) · [回帰テスト](../../../DkMathTest/Schanuel.lean)

```lean
import DkMath.Schanuel

open DkMath.Schanuel DkMath.CosmicFormula DkMath.CosmicFormula.Rotation.CF2D

example (h : SchanuelConjecture) :
    AlgebraicIndependent ℚ ![intrinsicE, intrinsicPi] :=
  h.e_pi
```

ここで `h` は仮説である。以下では、下界を導くのに何が必要か、二点に限るとどの条件が同値になるかを記す。

## 1　微分に移しても失わない情報

標数ゼロの体拡大 $L/K$ で普遍微分を $D$ とする。任意の添字族 $x$ と部分集合 $T$ に対して

$$
x\text{ が }K\text{ 上代数的独立}
\iff (Dx_i)_i\text{ が }L\text{ 上線形独立},
\qquad
\dim_L\langle DT\rangle=\operatorname{trdeg}_K K(T).
$$

[微分判定](../../../DkMath/Lib/Algebra/DifferentialCriterion.lean) の順方向では、多項式環を分数体へ局所化し、標数ゼロの体拡大の形式的滑らかさを使う。これで変数の微分を $L$ に移す写像の単射性が得られる。逆方向では、独立な微分に任意の値を割り当てて導分を構成する。ある変数が残りの変数から代数的に決まるなら、残りを消す導分はその変数でも消える。これは最小多項式の導関数が根で消えないためである。

[階数の証明](../../../DkMath/Lib/Algebra/DifferentialRank.lean) では、生成体の超越基底の微分が生成元の微分と同じ空間を張ることを示した。生成元が無限個でも使える。

## 2　差分のどこに予想が残るか

$S\subset\mathbb C$ を有限とし、$w(z)=Dz-\exp(z)^{-1}D\exp(z)$ と書く。
$r=\dim_{\mathbb Q}\langle S\rangle$、$g=\dim_{\mathbb C}\langle w(S)\rangle$、
$t=\operatorname{trdeg}_{\mathbb Q}\mathbb Q(S,\exp S)$ とおく。

| 結論 | 根拠 |
| --- | --- |
| $g\le r$ | 既存の `expDifferentialGap_finrank_le`。有理線形性と係数拡大 |
| $g\le t$ | `expGap_rank_le_trdeg`。差分は二つの微分の線形結合 |
| $g=r\Rightarrow r\le t$ | `schanuel_bound_of_defect_zero` |
| 各点で $Dz=0$ または $D\exp(z)=0$ なら $g=t$ | `expGap_rank_eq_of_vanishing`。消えなかった項を差分から回収できる |

`expDefect S` は $r-g$ である。自然数の引き算だが $g\le r$ が保証されている。
`SchanuelConjecture` は全有限集合での $r\le t$ を表す命題で、独立な有限族を使う表示との同値も証明した。
一般の $S$ で $g=r$ を主張する `ExpRankPreserved` は十分条件である。二つの上界だけからこれを導くことはできない。

### 商空間での必要十分条件

[指数差分の商](../../../DkMath/Schanuel/ExponentialQuotient.lean) は全微分の張る空間 V の中で差分の張る空間 W を零にする。
基数版の次元公式は任意集合で成立し、有限集合では $t=g+\dim(V/W)$ となる。
自然数値の欠損は有限集合を型で保証する `expDefectFinset` を使う。
`schanuel_iff_finset_defect_le_quotient` は全有限集合で欠損が商の次元以下となることと予想の同値を与える。旧 `expDefect` を無限集合に使って得た零値から階数保存を推論することはできない。

## 3　二点に限ると何が同値か

$S_0=\{1,i\pi\}$ では $w(1)=-e^{-1}De$、$w(i\pi)=iD\pi$ となる。
$r=2$ と $g=t$ を使うと、次の条件は全て同値になる。

1. $S_0$ でシャヌエルの下界が成立する。
2. `expDefect unitHalfTurn = 0`。
3. $e,\pi$ が有理数体上で代数的独立である。
4. 二つの有理導分 $\delta,\varepsilon$ が存在し、$\delta(e)\varepsilon(\pi)-\delta(\pi)\varepsilon(e)\ne0$。
5. 任意の次数・高さ制限に対して、次節の長方形上の一様分離が成立する。

[定数の判定](../../../DkMath/Schanuel/Constants.lean) と [欠損の分類](../../../DkMath/Schanuel/Criteria.lean) に証明がある。
欠損 2 は両者が代数的であることと同値である。少なくとも片方の超越性を仮定すれば、従属の場合は欠損 1 に限られる。
[e の証明](../../../DkMath/Schanuel/Transcendence.lean) と [π の証明](../../../DkMath/Schanuel/HalfTurnTranscendence.lean) により、今は欠損 2 を無条件で除外できる。
共通の [指数和の補題](../../../DkMath/Schanuel/ExponentialSum.lean) は Mathlib の解析的近似を使い、整数の非零性による下界と階乗で減衰する上界を比較する。e では正整数を指数とし、π では半周点の代数性を仮定して全共役の部分集合和を指数とする。後者の多項式和はガロア不変で、分母を払うと代数的整数でもあるため有理整数になる。

別の帰結として、予想を仮定すると指数値が代数的な有理線形独立族は代数的独立になる。
任意の有限部分族に適用した後、全体に戻せる。
`SchanuelConjecture.pi_primeLog` はこれを用いて、$\pi$ と全素数の実対数の同時独立性を導く。

## 4　有限長方形で排除するもの

[長方形の定義と証明](../../../DkMath/Schanuel/Rectangles.lean) では GN の次数を $m=d+1$ として正に保つ。
$G_m$ は正規化した有理 GN、$U_m$ は有理上界、$A_n,B_n$ は二分多角形の内外近似である。

$$
R_{d,n}=[G_{d+1},U_{d+1}]\times[A_n,B_n],
\qquad \bigcap_{d,n} R_{d,n}=\{(e,\pi)\}.
$$

任意の連続関数 $f$ について、$f(e,\pi)\ne0$ と、ある一つの長方形全体で $f$ が非零であることは同値である。
次数 $D$ 以下、各係数の絶対値 $H$ 以下の非零整数多項式は有限個なので、各多項式で非零性が分かっていれば、共通の $\epsilon>0$ と共通の開始段階を選べる。このとき、以降の両精度に対して全ての対象多項式と全ての $z\in R_{d,n}$ で $|P(z)|>\epsilon$ となる。整数係数で十分な理由は、多項式環の局所化で分母を払えることにある。

具体的には $U_5=(6/5)^6<3$ であり、二度の二分により
$A_2=4\sqrt{2-2\sqrt{1/2}}>3$ が得られる。従って $d\ge4,n\ge2$ なら $x<3<y$ が長方形全体で成立する。
最初の段階 $R_{4,2}$ で $X-Y$ の零点がないことを回帰テストに含めた。
一般の次数と高さから有効な分離幅を返すアルゴリズムはこの同値定理には含まれない。

一方、有限端点は全て代数的なので有理導分はそこで消える。欠損ゼロのもとで座標導分を選ぶと、一方は $e$ で 1、他方は $\pi$ で 1 になる。端点列の収束から、それぞれの点で不連続であることが従う。多項式の連続性を用いる議論と代数的な導分の議論を分ける理由がここにある。

[計算可能な証明書](../../../DkMath/Schanuel/SeparationCertificate.lean) は非負係数の多項式二つの差で整数係数多項式を表す。
`Certificate.unresolved D H d` は総次数 D、係数の絶対値 H の範囲で候補を列挙し、
GN 次数 d の上下界と $3<\pi<256/81$ から符号を決められなかった非零候補を返す。
正の d で検査に通った候補の非零性を `check_sound` で保証する。
`linear_height_one` は D = H = 1、d = 5 で未判定リストが空となることをカーネルで確認した。
証明の対象は生成されたリストで、集合 `boundedPolys` と生成リストの網羅性の同値までは扱っていない。

## 5　複素 GN と内在位相

[複素 GN](../../../DkMath/Schanuel/ComplexGN.lean) では任意の $m>0$ と $u\ne0$ で

$$
\frac{\mathrm{GN}_m(mu,zu)}{(mu)^{m-1}}
=\left(1+\frac zm\right)^m-\left(\frac zm\right)^m .
$$

入力が $z_m\to z$ と動いても、右辺末項は十分先で絶対値が $2^{-m}$ 以下となり、全体は $\exp z$ に収束する。背景単位は最終的に非零であればよい。
[直接接続](../../../DkMath/Schanuel/DirectGN.lean) では $z_m=2A_m t i$ と置く。
二分核の符号付き整数冪を弦長で評価して、一次近似誤差を $(8t)^2$ 以下に抑える。
一回の位相を $t/m$ に分割し、冪の誤差を足し合わせると極限は内在核に一致する。標準指数との比較は [別モジュール](../../../DkMath/Schanuel/PhaseBridge.lean) で扱う。

さらに、全ての $z$ で $f(\exp z)=\exp(az)$ となる関数が存在するのは $a\in\mathbb Z$ の場合に限る。
$0$ と $2\pi i$ の像を比較すれば必要性が分かり、逆向きには整数冪を使える。従って $a=i$ の回転は指数を取る前の情報を必要とする。

[Euler Gate](../../../DkMath/Schanuel/EulerGate.lean) では非零複素数上の可逆性を分類した。逆写像があれば逆尺度も整数であるため、可逆な尺度は 1 と −1 に限られる。

## 6　交換差と次数抽出

[PowerSwap](../../../DkMath/Schanuel/ScaleExchange.lean) では $k/\exp k$ が $k=1$ まで厳密増加し、それ以降は厳密減少する。
従って $p>e$ に対し $(\exp k)^p=p^{\exp k}$ の解は $\log p$ と $(0,1)$ にある一つの実数に尽きる。
$e<\pi$ の有限証明を使うと $e^\pi>\pi^e$ が従う。

また $Q(x,y)=y\log x-x\log y$ とおくと $x>0$ で

$$
\lim_{u\to0}\frac{Q(x,x+u)-u(\log x-1)}{u^2}=\frac1{2x}.
$$

$x=e$ のとき一次項が消える。指数座標の $D_p(k)=Q(\exp k,p)$ では $D_p-D_p'=p(k-1)$ である。

[次数抽出](../../../DkMath/Schanuel/EulerExtraction.lean) では係数環を任意の可換環として、$j\,\mathrm{Id}-X\partial_X$ を $j=1,\ldots,n$ の順に作用させる。次数 $k$ の係数には $\prod_{j=1}^n(j-k)$ が掛かる。従って $(X+u)^{n+1}-u^{n+1}$ から $(-1)^n n! X^{n+1}$ が得られる。正標数で階乗が零になる場合も等式は成立する。
