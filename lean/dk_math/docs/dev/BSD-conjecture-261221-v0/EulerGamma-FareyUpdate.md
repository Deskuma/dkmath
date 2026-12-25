# 有理区間による Farey 更新と γ の分母下限

2026-12-25　[レビュー 003](./review-euler-gamma-003.md) §4・§5 の検証

## 保留から再開する実例

[γ の証明書](../../../DkMath/EulerGamma/FareyUpdate.lean) で、初期窓 $(0/1,1/1)$ から有理演算だけで経路を選択した。表の小数はすべて有理数の厳密値である。

| 閉区間 | 確定手数 | 到達した開区間 | 保留した媒介分数 |
|---|---:|---|---|
| [0.57721534, 0.57721727] | 16 | $(228/395,527/913)$ | $755/1308$ |
| [0.57721534, 0.577216066] | 21 | $(228/395,1667/2888)$ | $1895/3283$ |

最初の区間の上端だけを下げて 16 手目の窓から再開すると、5 手で第 21 窓に到達する。
`observation1024_resume` と `observation1024_path` は再開と初期状態からの計算をそれぞれカーネルで検証した。
第 22 手はこの精度では保留となる。

端点の根拠は、[既存の尾部評価](../../../DkMath/EulerGamma/HarmonicTail.lean) から得る次の不等式である。

$$
H_{N-1}-k\log2+\frac1{2N}<\gamma<
H_{N-1}-k\log2+\frac1{2(N-1)},\qquad N=2^k>1.
$$

最初は $N=512$、次は上側に $N=1024$ を使った。調和数の有理評価は
`decide +kernel` で確認し、対数は Mathlib の `log_two_gt_d9`、`log_two_lt_d9` を適用した。
これらの有限証明書は既存の `gammaInterval n` と別に構成している。
`gamma_eventually_follow21` により既存の DkReal 表現でも十分深い全観測で同じ 21 手が再現される。

## 整数格子と前後の Gap

最終窓の行列式は $395\cdot1667-228\cdot2888=1$ である。
[分母下限](../../../DkMath/Lib/NumberTheory/FareyGap.lean) を適用すると

$$
q>0,\quad q\gamma\in\mathbb Z\quad\Longrightarrow\quad q\ge395+2888=3283.
$$

`gamma_common_depth_3282` は 1 から 3282 までを一括排除する DkReal の共通観測深度の存在を保証する。
この深度の具体値は求めていない。

前方和を $P=\sum_{k\ge1}G_k^+=\gamma$、後方和を $M=\sum_{k\ge2}G_k^-=1-\gamma$ とする。
媒介分子 $A=a+c$、媒介分母 $B=b+d$ に対し、全深度で保留する条件は
$(B-A)P=AM$ である。従って初回の第 17 手が永久保留となる条件は $553P=755M$ となる。

一方、自然数 $p>0,q\ge0$ について $pP=qM$ なら $(p+q)\gamma=q$ である。
`gap_balance_lower` は $p+q\ge3283$ を与える。$553+755=1308$ なので第 17 手の永久保留は排除される。
`gamma_follow17_resolved` はこの議論から既存の有理区間列で第 17 手を確定できることを示す。
第 22 手に対応する $1388P=1895M$ はこの下限と両立する。

## 一般の DkReal に対する保証

[有理区間による判定](../../../DkMath/Analysis/DkReal/FareyUpdate.lean) の `selectStep` は、
媒介分数 $m$ と閉区間 $[l,u]$ を比較する。

| 条件 | 結果 |
|---|---|
| $u<m$ | 右端を m に更新 |
| $m<l$ | 左端を m に更新 |
| $l\le m\le u$ | 保留（`none`） |

レビュー表の $u\le m$ は $u=m$ で保留条件と重なる。例えば $[1/2,1/2]$ で初期窓を更新すると対象が端点になる。厳密な内部性を保つため、両側で厳密不等号を採用した。

- `selectStep_sound` と `follow_sound` は、成功した更新と経路が区間内のどの実数に対しても実数版に一致し、途中に衝突がないことを保証する。
- `always_pending_iff` は全観測深度で保留することと $x=m$ の同値を示す。`eventually_step` は $x\ne m$ の場合に十分深い全観測で更新が確定することを示す。
- `eventually_follow_iff` は最初の k 手に衝突がないことと、十分深い全観測で同一の k 手が成功することを結ぶ。
- `irrational_iff_follow` は $0<x<1$ の下で、任意の有限経路長 k に対し計算可能な成功証明書が存在することを無理性と同定する。

## Sondow 判定からの分岐

`gamma_eventually_step_of_mismatch` は、$k\ge256$、$B\mid\mathrm{reducedMultiplier}(k)$、
$\{\mathrm{reducedLog}(k)\}\ne\mathrm{reducedScaled}(k)$ から、十分深い観測での分岐確定を導く。
もし $\gamma=A/B$ なら既約分母が B を割り、実効倍率も割るため、
[既存の分母排除定理](../../../DkMath/EulerGamma/SondowTheorems.lean) と矛盾する。
全媒介分母に対してこの不一致を供給する原理は未証明である。
