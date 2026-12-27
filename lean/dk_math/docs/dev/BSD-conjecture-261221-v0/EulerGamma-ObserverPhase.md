# Euler–Mascheroni 定数の観測窓・整数格子・位相

2026-12-24
会話ソース追跡タグ cid: 6b2bba8b-edbc-83ec-b631-3ce5e6714691

## 1. 会話の検証範囲

現在の会話分岐を親ポインタに沿って抽出し、ユーザーとアシスタントの可視テキスト 21 メッセージを対象とした。前半の Sondow 分母対角判定は [既存実装](../../../DkMath/EulerGamma/SondowTheorems.lean) と [研究記録](./EulerGamma-Denominator-Diagonal.md) に照合した。後半は固定倍率での整数格子、整数基数の再帰、観測原点の移動、円環位相、γ の前方・後方残差と入れ子観測窓を扱う。

最終メッセージ（bd5a5038-2d67-4d7b-bbb0-c44d393f6dc0）の §14 に掲げられた実装目標を中心に、一般の実数にも適用できる定理を Lib へ置いた。

会話前半の整数化した Gap による無理性の一般判定は、既存の [IntegerGap](../../../DkMath/Lib/NumberTheory/IntegerGap.lean) の `irrational_iff_integer_gap` と `irrational_of_geometric_gap` に対応する。代数的数・超越数の分類には Mathlib の `IsAlgebraic` と `Transcendental` を使う。有理数・無理数の稠密性もそれぞれ Mathlib の `Rat.denseRange_cast` と `dense_irrational` で既に提供されており、位相を表す区間を有理・無理で分離することはできない。

## 2. 前方と後方の Gap

既存の `localGap` と新しい `backwardGap` を用いる。実数 n > 1 に対し

$$
p_n=\frac1n-\log\left(1+\frac1n\right),\qquad
m_n=-\log\left(1-\frac1n\right)-\frac1n.
$$

それぞれ正である。既存の前方和と新しい後方和は

$$
\sum_{n=1}^\infty p_n=\gamma,\qquad
\sum_{n=2}^\infty m_n=1-\gamma.
$$

さらに n > 1 では、平方の宇宙式に対応する積 $n^2=(n-1)(n+1)+1$ を対数で観測すると

$$
p_n+m_n=\log\left(\frac{n^2}{n^2-1}\right)
$$

を得る。N 個の項を足すと $\log(2(N+1)/(N+2))$ となり、無限和は $\log2$ となる。境界 n=1 の前方項を含めれば全残差は 1 に保存される。

Lean では [ObserverGap](../../../DkMath/EulerGamma/ObserverGap.lean) の `backwardGap_pos`、`backwardGap_partial`、`backwardGap_hasSum`、`paired_gap_square`、`paired_gap_partial`、`paired_gap_hasSum` が対応する。

## 3. 観測窓の縮小と整数格子

N ≥ 1 で $L_N=H_N-\log(N+1)$、$U_N=H_N-\log N$ とおく。Mathlib の既存の上下近似列を再利用し、N=0 も定義済みの値を採用した。正次数では幅 $W_N=U_N-L_N=\log(1+1/N)$ となる。

[NestedWindow](../../../DkMath/EulerGamma/NestedWindow.lean) では

$$
L_N<\gamma<U_N,\qquad [L_{N+1},U_{N+1}]\subseteq[L_N,U_N],
\qquad \bigcap_N [L_N,U_N]=\{\gamma\}
$$

と、次の極限を証明した。

$$
NW_N\longrightarrow1,\qquad N(U_N-\gamma)\longrightarrow\frac12,
\qquad\frac{U_N-\gamma}{W_N}\longrightarrow\frac12.
$$

既存の `tail_asymptotic` と `adjacent_asymptotic` で、下界からの誤差と区間幅の一次漸近を取得し、差から上界の誤差を評価した。

[IntegerWindow](../../../DkMath/Lib/NumberTheory/IntegerWindow.lean) は一般閉区間 [l,u] を扱う。

$$
[l,u]\cap\mathbb Z=\varnothing
\iff \lfloor u\rfloor<\lceil l\rceil
\iff u-l<\{u\}.
$$

幅が 1 未満なら整数候補は高々一つ。二つの端点が非整数点に収束する場合は、最終的に整数が排除される。この一般定理を b 倍の区間へ適用した。b は正整数で、N ≥ b なら $bW_N<1$。

$$
\gamma\text{ が無理数}\iff
\forall b\ge1\ \exists N\ge b,\quad
\lfloor bU_N\rfloor<\lceil bL_N\rceil.
$$

## 4. 固定倍率の位相比の二分定理

[PhaseLock](../../../DkMath/EulerGamma/PhaseLock.lean) で $R_b(N)=\{bU_N\}/(bW_N)$ と定義した。b ≥ 1 を固定する。

$$
\boxed{R_b(N)\longrightarrow
\begin{cases}
1/2 & b\gamma\in\mathbb Z,\\
+\infty & b\gamma\notin\mathbb Z.
\end{cases}}
$$

整数の場合は上界がその整数へ上から収束するので、十分大きい N で床関数がその整数に一致する。したがって比は上界からの相対位置に等しい。非整数の場合は小数部分の連続性を使い、分子が正値へ収束し、分母が正の側から 0 に収束する。

`phaseRatio_half_iff` と `phaseRatio_atTop_iff` は二つの極限の逆向きも証明する。

$$
\gamma\text{ が無理数}\iff\forall b\ge1,\quad R_b(N)\to+\infty.
$$

`sondowPhaseRatio` は既存の実効分母による `reducedLog` と `reducedScaled` の比を作り、

$$
\gamma\text{ が有理数}\iff\exists n\ge1,\quad
\frac{\{\mathrm{reducedLog}(n)\}}{\mathrm{reducedScaled}(n)}=1
$$

を証明した。こちらは n とともに倍率が変わる厳密な等式判定である。固定 b の極限定理から変動倍率の極限を推論することはできない。

## 5. 有理数の観測再帰と円環

[IntegerWindow](../../../DkMath/Lib/NumberTheory/IntegerWindow.lean) には全正分母の代わりに階乗倍率 n! を使った判定も設けた。任意の正整数 b が b! を割るため、この観測列で全有理分母を捕捉できる。

[RationalGrid](../../../DkMath/Lib/NumberTheory/RationalGrid.lean) は基数 B に対し位相 $q_n=\{B^nx\}$、上側補正 $c_n=\lceil B^nx\rceil-B^nx$ を定義する。

- $q_{n+1}=\{Bq_n\}$、$0\le c_n<1$。
- x=a/b（a は自然数、b は正整数）なら $r=(B^na)\bmod b$ とおいて $q_n=r/b$、$c_n=((b-r)\bmod b)/b$。剰余が 0 の場合も補正は 0 となる。
- B > 1 なら、x が有理数であることと位相の最終的な周期性は同値。有限剰余類での再訪と再帰則から周期性を得る。無理数では位相列が単射となる。
- B > 0 で x が無理数なら上側補正も無理数。

[ObserverCoordinates](../../../DkMath/Lib/NumberTheory/ObserverCoordinates.lean) に、観測単位 u による有理直線 $u\mathbb Q$、一周を 1 とする複素位相 $C(x)=\exp(2\pi i x)$、有理パラメータによる円周点を実装した。非零 u,v の比が有理数なら有理直線は一致し、比が無理数なら交わりは原点だけになる。

$$
x\text{ が無理数}
\iff (\forall b\ge1,\ C(x)^b\ne1)
\iff (\forall n\ge1,\ \Phi_n(C(x))\ne0).
$$

円分多項式への接続には Mathlib の原始根の特徴付けを再利用した。γ に代入した定理も公開する。位相の加法則・絶対値 1・反転 $C(1-x)=\overline{C(x)}$ も成立する。

観測原点を u にずらした相対位相 $\{a-u\}$ について、a が代数的で u が超越的なら相対位相は超越的であることを証明した。既存の Schanuel 研究の `transcendental_intrinsicPi`、`transcendental_intrinsicE` とそれぞれの標準定数への橋渡しを適用できる。

π を使う円環の指数表示は既存解析理論による。円周点の構成 $((x^2-u^2)/(x^2+u^2),2xu/(x^2+u^2))$ は平方と四則演算だけで、分母非零のとき二乗和が 1 となり、非零の共通尺度変換で不変である。CF2D の保存量との比較に利用できる。

## 6. γ の計算可能な DkReal 表現

調和数と既存の対数消去近似から

$$
s_m=2H_{m-1}-H_{m^2-1},\qquad
s_{n+2}<\gamma<s_{n+2}+\frac1{n+1}
$$

を得る。各 n までの下界の最大値、上界の最小値を $\ell_n,u_n$ とすると、区間は入れ子となり幅は $1/(n+1)$ 以下となる。

[RationalWindow](../../../DkMath/EulerGamma/RationalWindow.lean) の `gammaDkReal` はこの有理区間列を既存の DkReal 型に格納し、`gammaDkReal_semantic` で意味値が γ に等しいことを証明した。端点を得る計算は有限調和和・有理四則演算・max/min からなる。

[IntegerGrid](../../../DkMath/Analysis/DkReal/IntegerGrid.lean) は任意の DkReal に対する整数格子判定である。γ の場合には、次の完全に有理演算で記述された分母排除条件になる。

$$
\boxed{\gamma\text{ が無理数}\iff
\forall b\ge1\ \exists n\ge0,\quad
\lfloor bu_n\rfloor<\lceil b\ell_n\rceil.}
$$

各 b,n の判定は決定可能である。`gamma_not_integerMultiple_iff_rational_window` は固定倍率 b に対し有限の排除証明書を取り出せる入口である。全 b に対する有限証明書の存在は未解決であり、ここで得た同値条件から新たな算術的評価を探す余地がある。有限個の分母で判定が成功しても、全分母への一般化には追加の証明が必要である。回帰例として b=1,n=1 と b=3,n=3 の有理証明書をカーネルで検証し、それぞれ $b\gamma\notin\mathbb Z$ を得た。

## 7. 抽出手順

[extract-chatgpt-conversation.py](../../../scripts/extract-chatgpt-conversation.py) は JSON の `mapping` から `current_node` に至る枝を取り出す。会話 ID、各発言の ID、発言者、テキストを Markdown に出力する。別の枝は `--node`、発言者の限定は `--role` で指定できる。標準ライブラリのみで動作する。

```bash
python3 scripts/extract-chatgpt-conversation.py PATH_TO_EXPORT.json -o /tmp/conversation.md
```

実際の会話ソースは上記 cid で追跡する。

## 8. 検証

公開入口は `DkMath.EulerGamma`、`DkMath.Lib`、`DkMath.Analysis.DkReal`。
[DkMathTest.EulerGamma](../../../DkMathTest/EulerGamma.lean) の推移的公理検査に追加モジュールを登録した。

- `./lean-build.sh --agent DkMathTest.EulerGamma` 成功（エラー 0、警告 0）。有理数の補正位相、γ の最初の有理下端点、分母 1 と 3 の排除証明書、および公理検査を通過した。
- `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` 成功（エラー 0、警告 0）。
- 対象の定理と公理の推移的依存は `propext`、`Classical.choice`、`Quot.sound` の許容集合内にある。
- 追加 Lean コードの未証明宣言・禁止構文の確認、差分検査、研究ノートのローカルリンク検査を通過した。

| 段階 | コミット |
|---|---|
| 会話抽出ツール | `baaae5c9d` |
| 観測位相・有理区間・回帰検証 | `bec3d274e` |
