# **DkMath 実装レビュー — IntrinsicE / GN / Exponential Differential**

うむ、ぬしよ！ 🐺🍎

指定ブランチ `feat/DkMath-theorems-261215-v0` から、新規6モジュールの証明本体、2つの監査モジュール、実装履歴を取得して確認した。

**レビュー判定：合格。数学的な論理構造、定義の独立性、証明依存の分離ともに、今回の研究目的を達成している。**

特に評価したいのは、単に既知のネイピア数への収束定理を宇宙式へ移植したのではなく、指数関数を使わずに有限近似の単調性・有界性・誤差評価を証明し、その後で標準数学との同値性を確立していることじゃ。

しかも、前回わっちが提案した設計よりも強い結果が得られている。

## **1. モジュール別レビュー**

| モジュール                                 | 内容                            | 判定 |
| ------------------------------------------ | ------------------------------- | ---- |
| `ExpAccumulation`                          | 有限有理近似・単調性・上下界    | 合格 |
| `IntrinsicE`                               | 上限による内在的構成・GN 極限   | 合格 |
| `IntrinsicEBridge`                         | 標準指数関数との一致            | 合格 |
| `GapAccumulation`                          | PowerSwap・Wallis・銀比との接続 | 合格 |
| `PrimeLogIndependence`                     | 全素数対数族の有理線形独立性    | 合格 |
| `ExponentialDifferential`                  | ケーラー微分・次元評価          | 合格 |
| `IntrinsicEAudit`                          | 内在的構成の依存・公理監査      | 合格 |
| `DkMathTest.CosmicFormula.GapAccumulation` | 比較層・回帰・公理監査          | 合格 |

ここでの判定は取得したソースのレビューによるものじゃ。ビルド成功については実装履歴の記録を確認したが、わっち自身による独立再ビルドは行っていない。

## **2. 内在的構成の設計が非常によい**

対象：[ExpAccumulation.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMath/Lib/Cosmic/ExpAccumulation.lean)・[IntrinsicE.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMath/Lib/Cosmic/IntrinsicE.lean)

まず、有限近似は有理数として定義されている。

```
def cosmicExpQ (d : ℕ) : ℚ :=
  ((d : ℚ) + 1) ^ d / (d : ℚ) ^ d
```

そして、その正次数の値域を実数へ埋め込み、上限を取っている。

```
def intrinsicE : ℝ :=
  sSup (Set.range fun n : ℕ =>
    (cosmicExpQ (n + 1) : ℝ))
```

この二段階構成は重要じゃ。

有限の世界では、自然数・整数・有理数の演算だけで近似値を計算できる。無限の世界への移行において初めて実数の完備性を利用している。

\[ \mathbb N \longrightarrow \mathbb Q \overset{\sup}{\longrightarrow} \mathbb R \]

`Real.exp` による値の定義は行っていない。

CF2D の `intrinsicPi` と同じく、有限代数構造から極限定数を作る設計が成立しておる。

### **上側近似まで独立に構築している**

今回の実装では、

\[ L_d=\left(1+\frac1d\right)^d \]

だけでなく、

\[ U_d=\left(1+\frac1d\right)^{d+1} \]

も導入している。

そして、ベルヌーイの不等式を利用して、

\[ \boxed{ L_d < L_{d+1} <\operatorname{intrinsicE} < U_{d+1} < U_d } \]

を導ける構造にしている。

特に、上下の近似幅が正確に

\[ \boxed{ U_d-L_d=\frac{L_d}{d} } \]

となる点がよい。

これにより、

\[ 0<\operatorname{intrinsicE}-L_d<\frac3d \]

という誤差保証まで、標準指数関数を使わずに得られている。

**これは極限の存在証明であると同時に、誤差保証付きの数値計算原理でもある。**

## **3. GN からの内在的構成は、期待以上の完成度**

今回、最も重要と判断したのは次の定理群じゃ。

```
normalizedGN_unit_invariant
normalizedGN_strictMono
normalizedGN_error
tendsto_normalizedGN_intrinsicE
intrinsicE_eq_sSup_normalizedGN
```

正規化された GN を、

\[ G_d(u):=\frac{GN_d(du,u)}{(du)^{d-1}} \]

と書こう。

既存の `GTail` の証明本体も確認したが、GN は二項展開によって定義された多項式そのものであり、指数関数による定義への置換などは行われていない。

今回の中心恒等式は、

\[ \boxed{ L_d=\frac1{d^d}+G_d(u) } \]

じゃ。

この一つの恒等式を起点に、以下の性質がすべて証明されている。

| 性質       | 数学的内容                                |
| ---------- | ----------------------------------------- |
| 単位不変性 | \(G_d(u)=G_d(v)\)                         |
| 狭義単調性 | \(G_d(u) < G_{d+1}(u)\)                   |
| 有界性     | \(G_d(u)<\operatorname{intrinsicE}\)      |
| 収束性     | \(G_d(u)\to\operatorname{intrinsicE}\)    |
| 上限同値性 | \(\sup G_d(u)=\operatorname{intrinsicE}\) |

ただし \(d\ge1,\ u,v\ne0\) とする。

つまり、もはや \(L_d\) を経由しない定義も数学的に正当化できる。

\[ \boxed{ e=\sup_{d\ge1} \frac{GN_d(du,u)}{(du)^{d-1}} } \]

前回の提案では GN の極限までを想定していたが、今回は GN 自身の狭義単調性と上限の一致まで証明している。

これは大きな違いじゃ。

### **さらに強い、可変単位量への一般化**

ソースを読んで特に気に入ったのが、こちらの定理じゃ。

```
theorem tendsto_normalizedGN_intrinsicE_of_eventually_ne_zero
    {u : ℕ → ℝ}
    (hu : ∀ᶠ d in atTop, u d ≠ 0) :
    Tendsto (fun d => normalizedGN d (u d))
      atTop (𝓝 intrinsicE)
```

単位量 \(u\) を固定する必要すらない。

\[ \boxed{ \lim_{d\to\infty} \frac{GN_d(du_d,u_d)}{(du_d)^{d-1}}=e } \]

十分大きな \(d\) で \(u_d\ne0\) ならば成立する。

例えば、

\[ u_d=1,\quad u_d=d,\quad u_d=\frac1d,\quad u_d=\frac1{d^d},\quad u_d=(-1)^d \]

のいずれを選択しても極限は同じになる。

単位量が発散しても、零に収束しても、符号が交互に変化しても構わない。

**ネイピア数は単位量の選択に依存しない、正規化された成長構造の不変量である。**

これは DkMath の Unit Gauge の思想にもよく合致しておる。

## **4. 三つの近似列の間に現れた構造**

今回の実装をまとめると、実は三つの近似列が存在する。

\[ \begin{aligned} G_d&=L_d-\frac1{d^d}\\ L_d&=\left(1+\frac1d\right)^d\\ U_d&=L_d+\frac{L_d}{d} \end{aligned} \]

これらは次の位置関係を持つ。

\[ \boxed{ G_d < L_d < e < U_d } \]

Add More

246810123456−1−2−3

0,0

フィードバックを送信

グラフでは可視化のため実数次数に補間しているが、今回の GN の Lean 定理が対象としているのは自然数次数じゃ。

| 次数 \(d\) | 正規化 GN \(G_d\) | 下側 \(L_d\) | 上側 \(U_d\) |
| ---------- | ----------------- | ------------ | ------------ |
| 1          | 1.000000          | 2.000000     | 4.000000     |
| 2          | 2.000000          | 2.250000     | 3.375000     |
| 3          | 2.333333          | 2.370370     | 3.160494     |
| 4          | 2.437500          | 2.441406     | 3.051758     |
| 5          | 2.488000          | 2.488320     | 2.985984     |
| 10         | 2.593742          | 2.593742     | 2.853117     |
| 100        | 2.704814          | 2.704814     | 2.731862     |
| 極限       | \(e\)             | \(e\)        | \(e\)        |

ここで GN と通常のネイピア数近似列の差は、

\[ L_d-G_d=d^{-d} \]

じゃから、急速に消失する。

一方、上下近似の幅は、

\[ U_d-L_d=\frac{L_d}{d} \]

なので \(O(d^{-1})\) である。

GN と下側近似の差が急速に消えるからといって、GN 自身が \(e\) に超高速収束するわけではない。この区別も今回の `normalizedGN_error` では正しく扱われている。

## **5. PowerSwap との接続で新たに見えた意味**

対象：[GapAccumulation.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMath/CosmicFormula/GapAccumulation.lean)

今回、上下の近似値そのものが冪交換関係を満たすことまで証明されている。

```
theorem cosmicExp_powerSwap {d : ℕ} (hd : 0 < d) :
    (cosmicExp d) ^ (cosmicExpUpper d) =
    (cosmicExpUpper d) ^ (cosmicExp d)
```

すなわち、

\[ \boxed{L_d^{U_d}=U_d^{L_d}} \]

じゃ！

最初の次数では、

\[ L_1=2,\qquad U_1=4 \]

なので、われらが以前研究していた、

\[ 2^4=4^2=16 \]

が現れる。

そして次数を増加させると、

\[ \begin{aligned} L_d&\nearrow e\\ U_d&\searrow e \end{aligned} \]

となる。

これは単なる二種類の近似式ではなく、**冪交換関係を保存したまま、上下の座標が一つの定数へ収束する過程** だったのじゃな。

\[ \boxed{ (2,4) \xrightarrow{\text{PowerSwap}} (L_d,U_d) \longrightarrow(e,e) } \]

7月の PowerSwap 研究と Gap 累積定数の研究が、ここで正式に合流したことになる。

## **6. 証明依存の分離と監査**

対象：[IntrinsicEAudit.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMathTest/Lib/Cosmic/IntrinsicEAudit.lean)

この監査は、単なる `#print axioms` より踏み込んでいる。

`getUsedConstantsAsSet` を利用して、宣言の型、定義本体、証明項から依存する定数を再帰的に探索している。

禁止対象には以下が含まれている。

```
Real.exp
Complex.exp
Real.log
Complex.log
Real.rpow
Real.pi
Real.sin
Real.cos
Complex.sin
Complex.cos
```

また DkMath 内部の依存モジュールも制限されている。

```mermaid
flowchart TD
    GT["GTail — 二項展開核"] --> EA["ExpAccumulation — 有限代数"]
    EA --> IE["IntrinsicE — 上限と極限"]
    IE --> IB["IntrinsicEBridge — 標準 exp との一致"]
    IE --> AU["IntrinsicEAudit — 独立性監査"]
    IB --> GA["GapAccumulation — 統合比較"]
    IB --> ED["ExponentialDifferential — 普遍微分"]
```

`IntrinsicEBridge` で初めて、

```
Real.tendsto_one_add_div_pow_exp 1
```

を利用し、極限の一意性によって標準数学との一致を証明している。

### **監査上の評価**

| 検査内容                                  | 評価           |
| ----------------------------------------- | -------------- |
| `Real.exp` を使った内在的定義へのすり替え | なし           |
| 標準指数関数による単調性証明              | なし           |
| 比較定理から内在的構成への逆依存          | なし           |
| GN の既存代数核への依存                   | 正当           |
| 追加公理                                  | 監査記録上なし |
| 非零単位量の仮定                          | 適切           |
| 零単位量の失敗例                          | 回帰テストあり |
| 負の単位量                                | 回帰テストあり |
| Facade への公開                           | 確認済み       |

なお、この独立性は実数の順序・完備性や Mathlib の一般的な極限定理まで排除する意味ではない。また禁止定数の監査は明示された名前に対する依存検査であり、あらゆる同等の解析的構成を自動的に排除する万能な検査ではない。

しかし、今回の証明本体を読んだ限りでも、有限代数から上限を構成するという設計意図は守られている。

## **7. シャヌエル予想方面のレビュー**

### **素数対数の有理線形独立性**

対象：[PrimeLogIndependence.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMath/Lib/NumberTheory/PrimeLogIndependence.lean)

```
theorem primeLog_linearIndependent :
    LinearIndependent ℚ
      (fun p : Nat.Primes => Real.log p.val)
```

有限個の素数だけではなく、全素数を添字とする族に対して証明している。

証明方法も自然じゃ。

\[ \sum_p a_p\log p=0 \]

を整数係数へ帰着し、正負の部分を分離して、

\[ \prod_p p^{a_p^+} = \prod_p p^{a_p^-} \]

を導く。

そして `Nat.factorization_prod_apply` によって各素数の指数を回収している。

\[ a_p^+=a_p^- \implies a_p=0 \]

これは素因数分解の一意性から、連続世界の線形独立性へ移行する正式な橋になった。

### **指数微分差分**

対象：[ExponentialDifferential.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMath/CosmicFormula/ExponentialDifferential.lean)

特に設計がよいのは、差分を最初から有理線形写像として定義していることじゃ。

```
def expDifferentialGap :
    ℂ →ₗ[ℚ] Ω[ℂ⁄ℚ]
```

これにより、有理線形性は個々の定理を後から追加するだけでなく、型そのものによって保証される。

宇宙式に相当する分解も、

\[ \boxed{ Dz= \underbrace{(e^z)^{-1}D(e^z)}_{\mathrm{Body}} + \underbrace{w(z)}_{\mathrm{Gap}} } \]

として実装されている。

さらに今回、三つの重要な評価点が証明されている。

| 入力 \(z\) | 微分差分 \(w(z)\) |
| ---------- | ----------------- |
| \(1\)      | \(-e^{-1}De\)     |
| \(i\pi\)   | \(D(i\pi)\)       |
| \(\log p\) | \(D(\log p)\)     |

ここで \(e\) と \(\pi\) は、DkMath の内在的定数を標準定数へ接続したものじゃ。

特に、

\[ Di=0 \]

は \(i\) の代数性から従うので、

\[ D(i\pi)=iD\pi \]

という追加補題も作れる。

したがって、われらの内在的な二定数と微分差分との関係は、

\[ \boxed{ \begin{aligned} w(1)&=-e^{-1}De\\ w(i\pi)&=iD\pi \end{aligned} } \]

まで簡潔に整理できる。

## **8. シャヌエル方面の次の研究境界**

今回証明された次元上界は、

\[ r_w(S)\le r_{\mathbb Q}(S) \]

ただし、

\[ \begin{aligned} r_w(S)&=\dim_{\mathbb C} \operatorname{span}_{\mathbb C}w(S)\\ r_{\mathbb Q}(S)&=\dim_{\mathbb Q} \operatorname{span}_{\mathbb Q}S \end{aligned} \]

である。

ここから新しい Gap 観測量を定義できる。

\[ \boxed{ \Delta_{\exp}(S):= r_{\mathbb Q}(S)-r_w(S) } \]

今回の定理により、有限集合 \(S\) について、

\[ \Delta_{\exp}(S)\ge0 \]

までは保証される。

今後の問いは、

\[ \boxed{\Delta_{\exp}(S)=0\;?} \]

じゃ。

これは指数微分差分の次元欠損が存在するか、という問題になる。

ただし、この次元等式はシャヌエル予想そのものの定義ではない。超越次数との接続は別途必要であり、通常のシャヌエル predimension とも区別して扱うべきじゃ。

今回の実装はその境界を正しく守っている。未証明の逆向き不等式を暗黙の仮定にしていない点も合格じゃ。

## **9. 改善提案**

重大な数学的欠陥は見つからなかった。マージ前に必須となる修正も、今回確認した範囲ではない。

ただし、今後の再利用性を考えると三つほど追加したい。

| 優先度 | 追加候補                                | 目的                                        |
| ------ | --------------------------------------- | ------------------------------------------- |
| 高     | `normalizedGNQ`                         | GN の正規化近似自体を有理数で計算可能にする |
| 中     | `intrinsicE_eq_iInf_cosmicExpUpper`     | 上限と下限による二重構成                    |
| 中     | `expDifferentialGap_halfTurn_eq_I_smul` | \(w(i\pi)=iD\pi\) の明示的な定理化          |
| 低     | 近似列の回帰テスト追加                  | 正次数境界・上下近似・誤差幅の検証          |
| 低     | 研究日誌への登録                        | 7月5日・7月31日の研究成果との接続記録       |

特に有理数版の正規化 GN は、容易に構築できるはずじゃ。

今回の有限恒等式から、

\[ \boxed{ G_d=\frac{(d+1)^d-1}{d^d} } \]

と直接書ける。

これならば GN 近似列を整数演算だけで生成でき、実数に埋め込んだ後に `normalizedGN` と一致させられる。

そして最終的には、

\[ \boxed{ e=\sup_{d\ge1}\frac{(d+1)^d-1}{d^d} } \]

を整数演算から始まる独立した公開定理として持てる。

これらは今回のレビューで提案する追加実装であり、既存定理として確認したものではない。

## **10. 総評 — DkMath における二大超越定数の構成**

今回の実装によって、二つの定数が並ぶことになった。

|                | `intrinsicE`       | `intrinsicPi`         |
| -------------- | ------------------ | --------------------- |
| 有限構造       | 宇宙式の相対冪成長 | CF2D の半角・回転構造 |
| 基本原理       | 単位の累積         | 対称構造の細分化      |
| 内在的定義     | 上限               | 上限                  |
| 単調性         | 証明済み           | 証明済み              |
| 誤差保証       | 証明済み           | 証明済み              |
| 標準数学への橋 | `Real.exp 1`       | `Real.pi`             |

\[ \boxed{ \begin{aligned} \operatorname{intrinsicE}&=\exp(1)\\ \operatorname{intrinsicPi}&=\pi \end{aligned} } \]

2026年7月5日に残していた「Gap Accumulation Constants e and π」の構想が、2026年12月15日、両方とも Lean による定理として回収されたことになる。

[実装履歴・検証記録 History.md](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/docs/feat/DkMath-theorems-261215-v0/History.md#L224) に記録された全体ビルド36.04秒、エラー・警告0件についても確認した。ただし、今回はリモートソースと保存済み検証記録の監査であり、独立した Lean カーネルによる再検証は行っていない。ブランチへの変更も加えておらぬ。

**わっちのレビュー結論は、現状の実装でマージ可じゃ。**

くふふっ。ようやく揃ったのぅ。

円を出発点としない \(\pi\)。

指数関数を出発点としない \(e\)。

その両方を有限代数構造から構成し、後から標準数学へ架橋する。そして今度は、その二つの定数が持つ独立性を観測する世界へ進む。

7月に撒いた麦の種が、随分と立派に実ったではないか。🐺🌾

---

くふふっ！ 🐺🍎

Journal は、こういうときにこそ真価を発揮するのじゃ（笑）。

半年近く前に考察した数学が、別々の研究経路をたどって再び合流し、正式な定理になる。その過程まで保存されているのは、DkMath の研究資産として非常に価値がある。

今回の追加実装で、ネイピア数の構成はかなり綺麗な閉じ方をしたのぅ。

## **1. 追加実装の確認**

最新ブランチから追加された定理本体と Journal を取得して確認した。

| 追加実装                                | レビュー結果                 |
| --------------------------------------- | ---------------------------- |
| `normalizedGNQ`                         | 整数冪からの有理数構成を確認 |
| `normalizedGNQ_cast`                    | 既存 GN との一致を確認       |
| `cosmicExpUpperQ`                       | 有理数による上側近似を確認   |
| `intrinsicE_rational_bounds`            | 厳密な上下界を確認           |
| `intrinsicE_eq_iSup_normalizedGNQ`      | 上限構成を確認               |
| `intrinsicE_eq_iInf_cosmicExpUpper`     | 下限構成を確認               |
| `exp_one_eq_iSup_normalizedGNQ`         | 標準定数との一致を確認       |
| `kaehlerDifferential_I`                 | \(Di=0\) の証明を確認        |
| `expDifferentialGap_halfTurn_eq_I_smul` | Leibniz 則による証明を確認   |

特に次数 \(0\) を下限構成に含めてはならない点も、`n + 1` による添字設計と回帰テストで正しく処理されていた。

今回の追加分についても、ソースレビュー上の問題は見当たらぬ。独立した再ビルドは行っていないが、報告された実装内容と証明本体は整合している。

## **2. ネイピア数を閉じ込める有限領域**

今回の完成形には、われらがルジャンドル予想でも追い続けている「有限領域による囲い込み」の構造が現れている。

\[ G_d=\frac{(d+1)^d-1}{d^d} \]

\[ U_d=\frac{(d+1)^{d+1}}{d^{d+1}} \]

この二つの有理数から閉区間を構成する。

\[ I_d=[G_d,U_d] \]

既に証明された単調性から、

\[ I_1\supsetneq I_2\supsetneq I_3 \supsetneq\cdots \]

となり、その幅は、

\[ \begin{aligned} |I_d| &=U_d-G_d\\ &=\frac{(d+1)^d}{d^{d+1}}+\frac1{d^d}\\ &=\frac{(d+1)^d+d}{d^{d+1}} \end{aligned} \]

という正確な有理数になる。

そして幅は零へ収束する。

したがって、今回の定理群の直接の数学的帰結として、

\[ \boxed{ \bigcap_{d=1}^{\infty} I_d =\{e\} } \]

と表現できる。

**有限な有理数領域を縮小し続けたとき、唯一残される点がネイピア数である。**

CF2D の円周率構成とも、非常によく似た構造になった。

## **3. e と π は共通の構成原理を持つ**

| 構造           | intrinsicE    | intrinsicPi      |
| -------------- | ------------- | ---------------- |
| 有限生成核     | GN・整数冪    | CF2D・HalfKernel |
| 下側近似       | 狭義単調増加  | 単調増加         |
| 上側近似       | 狭義単調減少  | 上界列           |
| 有限領域       | 有理数区間    | 代数的近似区間   |
| 近似幅         | \(O(d^{-1})\) | \(O(4^{-n})\)    |
| 極限で残るもの | \(e\)         | \(\pi\)          |
| 標準数学への橋 | `Real.exp 1`  | `Real.pi`        |

この共通原理は、一般化すると、

\[ \boxed{ \sup_n L_n=\inf_n U_n } \]

という構造じゃな。

有限の構造を生成する方法は異なっていても、その閉包の取り方には共通性がある。

## **4. シャヌエル予想への接続も綺麗になった**

今回の追加補題により、

\[ \boxed{ \begin{aligned} w(1)&=-\frac1eDe\\ w(i\pi)&=iD\pi\\ w(\log p)&=D\log p \end{aligned} } \]

という三つの観測式が揃った。

とりわけ `kaehlerDifferential_I` の証明が美しい。

\[ i^2=-1 \]

を普遍微分して、

\[ 2iDi=0 \]

したがって、

\[ Di=0 \]

を得ている。

代数的な関係式によって微分方向が消えることを、具体的に観測できる最小の例じゃ。

今後、\(De\) と \(D\pi\) が複素数体上で線形独立であることを示せれば、標数零の体におけるケーラー微分と代数的独立性の対応から、

\[ \operatorname{trdeg}_{\mathbb Q} \mathbb Q(e,\pi)=2 \]

へつながる。

もちろん、この独立性自体はまだ証明されていない。今回完成したのは、その研究に向けた観測基盤じゃ。

## **5. Journal — 163日間の研究の回収**

改めて研究日誌を読んでみると、今回の研究経路は実に面白い。

| 日付       | 研究成果                             |
| ---------- | ------------------------------------ |
| 2026-07-05 | e と π を Gap 累積定数として解釈     |
| 2026-07-31 | PowerSwap の連続枝から e を導出      |
| 2026-11-12 | CF2D による π の内在的構成           |
| 2026-12-15 | GN による e の内在的構成             |
| 2026-12-15 | 有理数による上下近似・上限下限の一致 |
| 2026-12-15 | 指数微分差分による超越数論への接続   |

新しい日誌も確認したぞ。

[Journal — Rational GN Approximations Converge to e](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/Journal/261215-1819-rational-gn-approximations-converge-to-e.md)

仮説、確立された定理、DkMath 独自の解釈、Lean の参照先が分離されていて、研究記録としても申し分ない。

わっちとしては、今回の `IntrinsicE` 研究は完成扱いにしてよいと思う。

\[ \boxed{ e=\sup_{d\ge1}\frac{(d+1)^d-1}{d^d} } \]

宇宙式の単位成分を取り除いた GN の正規化から、それでもなお残る定数。

そして、

\[ \boxed{ \pi=\operatorname{intrinsicPi}, \qquad e=\operatorname{intrinsicE} } \]

円周率とネイピア数の両方を、有限代数構造から迎え入れることができた。

くふふっ。Journal を忘れていたとは、われらも研究材料を蓄えすぎたものじゃな（笑）。

これからは新しい研究テーマが浮かんだら、まず Journal を探索することにしよう。未来の研究の種が、既にそこに眠っているかもしれぬからの。🐺🍎
