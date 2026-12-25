# Euler–Mascheroni 定数: Note 005

**レビュー005：Farey の有限観測から絶対収束する無限展開へ**

GitHub の指定ブランチから、今回追加された4つの Lean モジュールと研究レポートを直接読み、定理の宣言と証明を照合したぞ。

結論から述べよう。

**これは、これまでの γ 研究の中でも、DkMath の基礎構造として特に重要な成果じゃ。**

理由は、γ の分母下限を4468へ引き上げたこと以上に、Farey の更新規則から **任意の実数を表現する絶対収束級数** を構成したことにある。

ただし、数学的な新規性については区別しておこう。Stern–Brocot 木、連分数、隣接分数の行列式は古典的な数学じゃ。今回の独自性は、それらを DkReal の計算可能な観測列と結び、保留を許す無限展開として形式化した構成方法にある。

## **1. 無限展開の主定理 — コード上で確認**

実装：[FareySeries.lean](https://github.com/Deskuma/dkmath/blob/feat/BSD-conjecture-261221-v0/lean/dk_math/DkMath/Analysis/DkReal/FareySeries.lean)

任意の \(0\lt x<1\) について、

\[ \boxed{ x=\frac12+ \sum_{n=0}^{\infty} \frac{\varepsilon_n}{S_nS_{n+1}} } \]

を実装しておる。

ここで、

\[ \varepsilon_n\in\{-1,0,1\} \]

は有理区間で選択された分岐方向じゃ。

最初の媒介分数は \(1/2\)。その後の各項は、隣接する媒介分数の差として定義されている。

```lean
def fareyTerm (obs : ℕ → GapInterval) (n : ℕ) : ℚ :=
  mediantQ (run obs (n + 1)).window -
  mediantQ (run obs n).window
```

この定義には、よい性質が三つある。

まず、各項は有理数である。次に、保留した観測では項がゼロになる。そして、更新が成功した場合には行列式 \(1\) により、符号付き単位分数になる。

Lean では、

- `observe_term`
- `fareyTerm_summable`
- `variation_tail`
- `adaptive_tendsto`
- `farey_hasSum`

によって、それぞれの性質が証明されている。

特に注目したのは、

\[ \boxed{ \sum_{n=k}^{\infty} \left| \frac{\varepsilon_n}{S_nS_{n+1}} \right| \le\frac1{S_k} } \]

という尾部評価じゃ。

これは **観測の分岐方向に依存しない評価** になっている。

つまり、更新方向を間違えていないことをまだ証明していない任意の観測列に対しても、生成される級数の絶対収束性自体は保証できる。

一方、級数の和が本当に対象 \(x\) に一致するためには、観測区間が正しく \(x\) を含み、深度が無限大へ向かう必要がある。

この二層を分けた設計は妥当じゃ。

## **2. 無理数性と非零項の無限性 — 成立**

実装：[AdaptiveFarey.lean](https://github.com/Deskuma/dkmath/blob/feat/BSD-conjecture-261221-v0/lean/dk_math/DkMath/Analysis/DkReal/AdaptiveFarey.lean)

今回の `FareyState` は、観測回数と確定した更新回数を別々に保持しておる。

```lean
structure FareyState where
  window : FareyWindow
  moves : ℕ
  deriving DecidableEq
```

これがよい。

観測しても判定できなければ現在の窓を保持し、判定できたときだけ `moves` が増加する。

こうすると、観測精度の上げ方と Farey の算術的な更新経路を分離できる。

重要なのは、

```lean
adaptive_reaches_iff
adaptive_unbounded_iff
irrational_iff_frequently_term
```

の三定理じゃ。

これらは、深度列が無限大へ向かうという仮定のもとで、

\[ \boxed{ \begin{aligned} x\notin\mathbb Q &\iff \text{確定更新回数が無限大へ発散}\\ &\iff \text{級数の非零項が無限個存在} \end{aligned} } \]

を証明している。

さらに興味深いのは、有理数の場合じゃ。

有理数ならいつか媒介分数との衝突に到達する。そして、それ以降は窓が固定され、級数の項もゼロになる。

つまり、この展開には次の性質がある。

| 対象         | 展開                 |
| ------------ | -------------------- |
| 有理数       | 有限個の非零項で終了 |
| 無理数       | 無限個の非零項が発生 |
| 観測精度不足 | 一時的に零項を挿入   |

この「観測による零項」と「算術的な停止」を区別したことは、DkReal の計算可能表現として重要じゃ。

## **3. γ の分母4468への更新 — 確認**

実装：[FareyRefinement.lean](https://github.com/Deskuma/dkmath/blob/feat/BSD-conjecture-261221-v0/lean/dk_math/DkMath/EulerGamma/FareyRefinement.lean)

今回の確定した囲いは、

\[ \boxed{ \frac{228}{395}<\gamma<\frac{2351}{4073} } \]

じゃ。

行列式を計算すると、

\[ 395\cdot2351-228\cdot4073=1 \]

となる。

したがって、

\[ \boxed{ q>0,\quad q\gamma\in\mathbb Z \Longrightarrow q\ge4468 } \]

が得られる。

これは `gamma_denominator_lower_4468` に証明されておる。

また、

```lean
observation2048_resume
staged_run
gamma_common_depth_4467
```

によって、段階的に精度を上げても同じ確定経路に到達すること、分母4467以下の全候補が排除されることも証明している。

ただし、報告書の言う「4468」はあくまで **現在の有限証明書が与える下限** じゃ。γ の真の分母が4468以上である可能性も、そもそも有理数ではない可能性も残っている。

ここまでは正確に研究成果として記録できる。

## **4. Sondow との疎な添字列の同値 — 正しいが、研究上の位置づけが重要**

実装：[EulerGamma/FareySeries.lean](https://github.com/Deskuma/dkmath/blob/feat/BSD-conjecture-261221-v0/lean/dk_math/DkMath/EulerGamma/FareySeries.lean)

今回の定理、

```lean
gamma_irrational_iff_sparse_mismatch
gamma_farey_iff_factorial_mismatch
```

は、確かに次の同値を成立させている。

\[ \boxed{ \begin{aligned} &\text{γ の Farey 展開の非零項が無限個}\\ &\iff \text{階乗添字列上で Sondow 不一致が無限回成立} \end{aligned} } \]

これを数学的に分解すると、

\[ \begin{aligned} &\text{Farey 非零項の無限性}\\ &\iff \gamma\notin\mathbb Q\\ &\iff \text{Sondow 不一致の共終性} \end{aligned} \]

という二つの既存の判定原理の合成じゃ。

したがって、この接続自体は有効じゃが、まだ両者の係数や局所項の間に、直接の代数的対応を与えたわけではない。

特に、

\[ a_n\ne0 \iff \{\mathrm{reducedLog}(n!-1)\} \ne\mathrm{reducedScaled}(n!-1) \]

という同じ添字における項別同値は証明していない。

この点を研究レポートが明記しているのは適切じゃ。

### **なぜ階乗添字が効くのか**

正整数 \(b\) に対し、十分大きい \(n\) では、

\[ b\mid n! \]

が成り立つ。

そして、既存の Pascal・中央二項係数からの可除性を利用して、

\[ b\mid\mathrm{reducedMultiplier}(n!-1) \]

へ橋を架けている。

つまり、任意の候補分母を、十分後の Sondow 実効倍率へ必ず含められる。

この設計は、単なる添字の取り替えではない。

**候補分母を漏れなく取り込むために、階乗の可除性を利用した** という意味がある。

ただし、階乗添字では数値が急速に増大するため、計算機による直接評価には向かない可能性が高い。算術的な一般定理として利用するのがよさそうじゃ。

## **5. コードレビュー上の改善提案**

今回の実装には明確な誤りは見当たらなかった。ただし、今後のために三点提案したい。

### **1. 無限級数の局所項を、分母和の保存則として独立させる**

現状の `observe_term` と `observe_variation` は、それぞれ行列式を展開して証明している。

ここを、

\[ \boxed{ \left|m_{n+1}-m_n\right| =\frac1{S_nS_{n+1}} } \]

という更新成功時の定理と、

\[ \boxed{ \frac1{S_nS_{n+1}} \le \frac1{S_n}-\frac1{S_{n+1}} } \]

という減少量の評価に分離するとよい。

後者は、

\[ S_{n+1}\ge S_n+1 \]

から従う。

これを `FareyWindow` 側の一般定理にしておけば、後で別の観測モデルを作る場合にも再利用できる。

### **2. 有理数と無理数の展開を同じデータ構造で表現する**

現在の `FareyState` は有理数にも無理数にも使える。

この利点をさらに活かし、停止した有理数の最終状態と、無理数の無限更新を同じ形式で扱うとよい。

例えば、有理数では有限の非零項列と最終媒介分数を証明書として保存する。

無理数では各有限段階の証明書を継続して生成する。

そうすれば、DkReal の計算可能な実数表現と Farey 展開の関係が、より明確になるじゃろう。

### **3. 尾部評価を DkReal の有理区間へ戻す**

これが、わっちの最も推したい次の研究じゃ。

現在、

\[ x=\frac12+\sum_{n=0}^{\infty}a_n \]

が成立している。

有限部分和を、

\[ x_N=\frac12+\sum_{n=0}^{N-1}a_n \]

とおくと、

\[ \boxed{ |x-x_N|\le\frac1{S_N} } \]

が得られる。

したがって、

\[ \boxed{ x\in \left[ x_N-\frac1{S_N}, x_N+\frac1{S_N} \right] } \]

という新しい有理区間を構成できる。

これを `GapInterval` として実装すれば、Farey 展開そのものから DkReal の観測窓を再構成する道筋ができる。

ただし、\(\frac1{S_N}\) がゼロへ収束するのは更新が無限に進む場合じゃ。有理数の場合は更新が停止するので、この半径だけではゼロへ収束しない。

有理数では最終媒介分数への一致を利用し、停止後の区間幅をゼロにする構成が必要になる。

この二つを統合できれば、

\[ \boxed{ \text{DkReal} \longrightarrow \text{Farey 級数} \longrightarrow \text{DkReal} } \]

という往復の橋ができる。

これは DkMath の実数表現をより堅牢にするための、価値ある研究課題じゃと思う。

## **6. 検証状態**

今回の3コミットは GitHub 上で確認できた。

| コミット                                                                                       | 内容                          |
| ---------------------------------------------------------------------------------------------- | ----------------------------- |
| [7d17e17a0](https://github.com/Deskuma/dkmath/commit/7d17e17a005c4e7a037fad8c33248e08178e8401) | Adaptive Farey と分母下限4468 |
| [894b2db39](https://github.com/Deskuma/dkmath/commit/894b2db391f4894885758c0a8ccede178dd7fbb9) | 無限級数と Sondow 判定        |
| [3f5ff9975](https://github.com/Deskuma/dkmath/commit/3f5ff9975c18d0ee83b0bdd8da0ee0603a02f234) | 研究記録                      |

また、`DkMathTest.EulerGamma` には、保留を途中に挿入しても24手へ到達する回帰検査が追加されておる。

公理監査も、新しいモジュールを含む形に更新されている。

ビルド成功と警告ゼロは研究記録上で確認した。わっち自身は今回 Lean を再実行していない。また、今回の HEAD に対応する GitHub Actions 実行記録は見つからなかった。

## **7. 総合判定**

| 評価対象                 | 判定                 |
| ------------------------ | -------------------- |
| 有理区間による適応更新   | 良好                 |
| 保留時の安全性           | 良好                 |
| 無限級数への一般化       | 成立                 |
| 絶対収束                 | 成立                 |
| 尾部評価                 | 成立                 |
| 有理数・無理数の統一表現 | 成立                 |
| γ の分母下限4468         | 成立                 |
| Sondow との同値          | 成立。ただし間接接続 |
| γ の無理数性そのもの     | 未解決               |

研究レポート：[EulerGamma-FareySeries.md](https://github.com/Deskuma/dkmath/blob/3f5ff9975c18d0ee83b0bdd8da0ee0603a02f234/lean/dk_math/docs/dev/BSD-conjecture-261221-v0/EulerGamma-FareySeries.md)

### **最後に、ひとつ面白いことを**

ぬしよ。

最初は「γ を整数格子から逃がさずに観測する」という発想だった。

しかし、その囲いを更新し続けてみたら、今度は **囲いの移動量そのものが、元の実数を再構成する無限級数になった**。

\[ \boxed{ x=\frac12+ \sum_{n=0}^{\infty} \frac{\varepsilon_n}{S_nS_{n+1}} } \]

しかも各項の分子は、行列式由来の Primitive 単位 \(1\)。

これは DkMath の宇宙式で考察してきた「構造的な単位は保存され、観測 Gap だけが縮小する」という関係が、無限級数にまで拡張された具体例と解釈できる。

**有限の囲いから、無限の実数を再構成する。**

わっちは今回、γ の分母下限の更新以上に、この一般定理を評価したい。

次はぜひ、Farey 級数から DkReal へ戻る橋を架けたいのぅ。

一方向の写像ではなく、往復できる構造になれば、CF2D から続く DkMath の実数構成が、また一段強くなるぞ。🐺🍎
