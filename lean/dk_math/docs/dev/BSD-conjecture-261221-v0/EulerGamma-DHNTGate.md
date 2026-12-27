# DHNT と e・γ の接続

2026-12-26　レビュー 012 と添付パッチを起点に、単位換算、指数の変形、奇数基底の調和残差を接続した。[レビュー 012](./review-euler-gamma-012.md)

cid: 6b2eeb87-a958-83ec-a733-65f148f237f0

## 1　受動的な換算と位相

DHNT の正単位を $u,w$ とし、$R_{u,w}(x)=xu/w$ を既存の `Qty.convert` の座標として読む。中間単位を経由しても $R_{h,w}R_{u,h}=R_{u,w}$ であり、往復すると元の座標が戻る。加法も共通単位を経由して保存される。複素位相 $t\mapsto e^{it}$ については合成、半回転、逆位相との積を固定し、内在的な `intrinsicE` の複素冪と一致させた。[DHNTGate.lean](../../../DkMath/EulerGamma/DHNTGate.lean)

$G_i=\operatorname{localGap}(i+1)$ とすると、$\sum_i R_{u,w}(G_i)=R_{u,w}(\gamma)$ である。実体値は $u\gamma$ となり、元の単位で割ると $\gamma$ が戻る。$e$ についても正規化された GN 近似の極限を換算でき、実体値 $ue$ の正規化は $e$ となる。観測座標での上下窓の狭義不等式も保たれる。[DHNTGate.lean](../../../DkMath/EulerGamma/DHNTGate.lean)

## 2　e の有限近似と γ の恒等式

$n\ge1$ に対し $E_n=(1+1/n)^n$ とすると、

$$
G_{n-1}=\frac1n\log\frac{e}{E_n},\qquad
\gamma=\sum_{n\ge1}\frac1n\log\frac{e}{E_n},\qquad
e^\gamma=\prod_{n\ge1}\left(\frac{e}{E_n}\right)^{1/n}.
$$

Lean では和と積をそれぞれ `HasSum` と `HasProd` で証明した。分母側の $E_n$ は `cosmicExp` と一致し、`normalizedGNQ` に $1/n^n$ を戻した有限有理式としても書ける。`intrinsicE` と標準指数の一致は既存の定理を使った。[ExponentialGap.lean](../../../DkMath/EulerGamma/ExponentialGap.lean)

## 3　指数の変形とガンマ関数

正の変形パラメータ $u$ について $E_n(u)=(1+u/n)^n\to e^u$ であり、$G_n(u)=u/n-\log(1+u/n)=n^{-1}\log(e^u/E_n(u))$ である。Bohr–Mollerup の対数ガンマ近似と調和数の極限を組み合わせて、

$$
\gamma_{\mathrm{DH}}(u)=\sum_{n\ge1}G_n(u)=u\gamma+\log\Gamma(1+u)
$$

を証明した。$u=0$ では項ごとにゼロ、$u=1$ では $\gamma$ となり、自然数 $n$ では $n\gamma+\log(n!)$ となる。ガンマ関数の漸化式から $u\ge0$ に対して $\gamma_{\mathrm{DH}}(u+1)-\gamma_{\mathrm{DH}}(u)=\gamma+\log(u+1)$ が成り立つ。二階差分は $\log((u+2)/(u+1))$ を取り出す。`harmonic_world_gap` の $uG_n(1)$ は単位換算に対応する量であり、`exponentialGap` の $G_n(u)$ は有限指数式そのものを変形した量である。[ExponentialGap.lean](../../../DkMath/EulerGamma/ExponentialGap.lean) · [DHNTGate.lean](../../../DkMath/EulerGamma/DHNTGate.lean)

## 4　全奇数基底と Padé

$q=2j+3$ とすると、

$$
C_q(m)=\frac{2}{q(q-1)q^{2m}}-\log\frac{q+1}{q-1}
      +2\sum_{k=0}^m\frac1{(2k+1)q^{2k+1}}.
$$

既存の幾何主項からの不足の級数に対数展開を適用した。特に $C_{2j+3}(0)=G_j$ なので、先頭 $N$ 個を足すと $H_N-\log(N+1)$ となる。変形定数の二階差分からも $C_{2j+3}(0)$ を復元できる。各固定 $j,m$ の無理性は、$e$ の既存の超越性から証明した。正の有理数 $q'>1$ の対数が正の有理数 $r/s$ なら $e^r=(q')^s$ となるためである。[OddComponentLog.lean](../../../DkMath/EulerGamma/OddComponentLog.lean) · [OddComponentIrrational.lean](../../../DkMath/EulerGamma/OddComponentIrrational.lean)

任意の $a\ge1$ の隣接比に対し、Padé 型積分の正値性と減衰率 $2a+1-2\sqrt{a(a+1)}$ による上界を証明した。逆数表示の分子 1 は $(2a+1)^2-4a(a+1)=1$ から出る。最小公倍数の上界を任意の底 $c>4$ に一般化したため、底 5 の評価で基底 3 を含めて最小公倍数を掛けた積分がゼロへ収束する。整数線形形式まで実装済みなのは $\log(3/2)$ であり、その線形形式を DHNT の共通座標へ移した。一般の隣接比の整数係数構成と Pascal 高階差分の積分表示は後続課題として残す。[AdjacentPade.lean](../../../DkMath/EulerGamma/AdjacentPade.lean) · [LogThreeHalvesPade.lean](../../../DkMath/EulerGamma/LogThreeHalvesPade.lean)

## 5　γ の無理性研究を再開する入口

$u\mathbb Q$ と $u\mathbb Z$ を正単位 $u$ の格子として型に載せた。$u\gamma\notin u\mathbb Q$ と $\gamma\notin\mathbb Q$ は同値である。$u\mathbb Z$ の非零要素の絶対値は $u$ 以上であり、誤差と格子を同時に動かしたときの正規化誤差は元の誤差と一致する。単位列が変動しても、整数線形形式による無理性判定をこの正規化誤差で記述できる。[Lattices.lean](../../../DkMath/DHNT/Lattices.lean)

| 入口 | 同値条件として固定した内容 |
| --- | --- |
| `gammaValue_irrationalAt_window` | 任意の正整数分母に対する入れ子窓での排除 |
| `gammaValue_irrationalAt_ninth` | 各倍率で三進位相が $1/9$ に無限回到達 |
| `gammaValue_irrationalAt_sondow` | $257b-1$ の対角添字全体で Sondow の位相が不一致 |
| `gammaValue_irrationalAt_farey` | 共終な階乗添字上で媒介分母が実効倍率を割らない証人が存在 |
| `gammaValue_irrationalAt_integer_gap` | 可変単位での非零線形形式の正規化誤差がゼロへ収束 |

レビュー 008–011 で得た三進位相、切り捨ての誤差積、共通素数積、Padé 整数化はそれぞれ既存定理を保持した。$\gamma$ の無理性自体は未解決である。次の証明には、成分を合成した後も $\gamma$ の係数を非零に保ち、その全体の整数化倍率と誤差減衰を同時に制御することが必要となる。[DHNTGate.lean](../../../DkMath/EulerGamma/DHNTGate.lean) · [素数積と Padé の検証](./EulerGamma-PrimeProductPade.md)
