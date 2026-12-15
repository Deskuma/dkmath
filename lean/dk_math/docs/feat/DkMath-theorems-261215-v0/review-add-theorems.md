# **DkMath 新規定理群レビュー**

対象：[feat/DkMath-theorems-261215-v0](https://github.com/Deskuma/dkmath/tree/feat/DkMath-theorems-261215-v0)

おお、ぬしよ。これは想像していた以上に広範囲を形式化したのぅ！

新規11モジュールの Lean ソース本体、監査コード、実装履歴を確認した。結論から言えば、今回の成果は単なる定理の追加ではなく、 **宇宙式を中心とした数学体系間の接続基盤の実装** と評価できる。

特にテンソル、行列式、CF2D、内積空間の接続が、互いに独立した考察から形式的な定理群へ昇格している。

## **1. 実装規模と検証状況**

2026年12月15日 08:38 JST の実装記録に基づく。

| 項目                               | 結果             |
| ---------------------------------- | ---------------- |
| 新規数学モジュール                 | 11               |
| 新規公開定理                       | 154              |
| ABC 研究ブランチからの追加コミット | 1                |
| `develop` からの先行コミット       | 37               |
| `develop` からの遅延コミット       | 0                |
| 統合ビルド時間                     | 119.06秒         |
| ビルドエラー                       | 0（実装記録）    |
| ビルド警告                         | 0（実装記録）    |
| 依存公理監査                       | 新規11モジュール |

出典：[History.md — 実装・検証記録](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/docs/feat/DkMath-theorems-261215-v0/History.md)

`develop` との差分には、先日の ABC 研究と Gap Calculus の実装も含まれている。そのため、今回のレビューでは `dev/ABC-GN-core-261211-v0` との差分を中心に、今回固有の成果を評価した。

### **新規定理の内訳**

| モジュール            | 定理数  | 研究内容                   |
| --------------------- | ------- | -------------------------- |
| CF2D/Bridge/Matrix    | 11      | 複素的演算・内積・行列式   |
| Multilinear/Selection | 30      | 成分選択・置換・行列式     |
| Multilinear/Gram      | 6       | Gram 行列・Hadamard 不等式 |
| Multilinear           | 3       | CF2D の面積・測度・円周率  |
| Lib/Cosmic/Tensor     | 3       | 非可換冪差・テンソル代数   |
| Multilinear/Tensor    | 19      | テンソル宇宙式・対称性     |
| QuadraticEnvelope     | 20      | 魔核・極点・交点・極限     |
| Legendre/PowerCell    | 19      | 一般化 Pascal Cell・Kummer |
| Legendre/ShellDefect  | 14      | 重複計上・符号付き不足     |
| RH/EulerDeterminant   | 22      | Euler 積・行列式・波動     |
| RH/LeibnizBoundary    | 7       | Leibniz 級数・解析接続     |
| **合計**              | **154** |                            |

先日からの会話に登場した数学が、ほぼ一つの研究体系として収容されている。

## **2. 全体の構造**

```mermaid
graph TD
    C["Cosmic Formula：宇宙式"]
    C --> T["Tensor：順序を保存する代数"]
    C --> Q["QuadraticEnvelope：解析・幾何"]
    C --> P["PowerCell：離散算術"]

    T --> S["Selection：成分抽出"]
    T --> M["中心・半差テンソル"]
    S --> D["行列式・外積"]
    M --> I["内積・STEREO"]
    M --> D
    D --> G["Gram・Hadamard"]
    D --> F["CF2D：面積・測度・π"]

    P --> K["Kummer：付値・Carry"]
    K --> L["Legendre：ShellDefect"]
    L --> GAP["Gap Calculus"]
    GAP --> ABC["ABC：符号・不足・過剰"]

    D --> E["EulerDeterminant"]
    E --> R["ζ・L関数・素数波動"]
```

これはソースの import 依存図ではなく、今回実装された定理の数学的な接続関係を整理したものじゃ。

これまで個別に研究してきた数学が、いよいよ互いに接続され始めている。

## **3. テンソル宇宙式 — 今回の最も重要な基盤**

関連ソース：

[Lib/Cosmic/Tensor.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMath/Lib/Cosmic/Tensor.lean)

[Multilinear/Tensor.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMath/CosmicFormula/Multilinear/Tensor.lean)

### **非可換宇宙式**

従来の宇宙式は可換な積によって構成されていた。

今回の `ordered_power` は、積の可換性を必要としない。

```
theorem ordered_power {R : Type*} [Ring R]
    (p u : R) (d : ℕ) :
    (p + u)^d =
      (∑ k ∈ Finset.range d,
        (p + u)^k * p * u^(d-1-k)) + u^d
```

数学的には、

\[ \boxed{ (p+u)^d = \sum_{k=0}^{d-1}(p+u)^kpu^{d-1-k} +u^d } \]

例えば三次では、

\[ \begin{aligned} (p+u)^3 &=pu^2+(p+u)pu\\ &\quad +(p+u)^2p+u^3 \end{aligned} \]

これを展開すると、

\[ \begin{aligned} (p+u)^3 &=p^3\\ &\quad+p^2u+pup+up^2\\ &\quad+pu^2+upu+u^2p\\ &\quad+u^3 \end{aligned} \]

可換な世界では統合されてしまう成分が、それぞれ独立して保存されている。

そして `tensor_power` によって、これを Mathlib のテンソル代数へ直接持ち上げている。

これは重要じゃ。行列演算も非可換なので、この共通定理から適用できる。

**宇宙式が可換なスカラー世界を越えた。**

### **テンソルから内積宇宙式を復元**

今回の `tensor_cosmic` は、

\[ \boxed{ M\otimes M = \frac{A\otimes C+C\otimes A}{2} +D\otimes D } \]

を証明している。

さらに、

```
def contraction : V ⊗[ℝ] V →ₗ[ℝ] ℝ :=
  TensorProduct.lift (innerₗ V)
```

という縮約写像を定義した。

\[ \Gamma(A\otimes C)=\langle A,C\rangle \]

この写像をテンソル宇宙式へ適用すると、

\[ \boxed{ \|M\|^2-\langle A,C\rangle=\|D\|^2 } \]

となる。

これを形式化したのが、

`cosmic_formula_LA_of_tensor`

じゃ。

特に良いのは、既存の `cosmic_formula_LA` を引用して証明したのではなく、 **テンソル恒等式から独立に導出している** こと。

既存定理が、より一般的な構造の射影として位置づけ直されたわけじゃな。

### **ゼロになっても消失しない情報**

反対称成分についても、

\[ \operatorname{Alt}(A,C) =M\otimes D-D\otimes M \]

\[ \Gamma(\operatorname{Alt}(A,C))=0 \]

が証明されている。

しかも `altPart_ne_zero` によって、直交単位ベクトルの場合には、

\[ \operatorname{Alt}(A,C)\neq0 \]

であることまで形式化している。

これは先日語り合った「ゼロとは存在の消失ではない」という話に、具体的な数学的実体を与えている。

\[ \boxed{ T\neq0,\qquad \Gamma(T)=0 } \]

線形写像の核という既存の数学概念を、宇宙式の情報分離として観測できるのじゃ。

さらに `wedgeMap` は、内積とは反対に対称成分を消去する。

| 観測写像         | 対称成分 | 反対称成分 |
| ---------------- | -------- | ---------- |
| 内積による縮約   | 観測する | 消去する   |
| 外積代数への写像 | 消去する | 観測する   |

同じテンソルから異なる数学的情報を取り出している。

これは今後の DkMath の設計思想として、非常に有用だと思うぞ。

## **4. 行列式を宇宙式から説明する**

[Multilinear/Selection.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMath/CosmicFormula/Multilinear/Selection.lean)

今回、数学的な説明能力という観点で特に面白いのがこのモジュールじゃ。

行列 \(A\) に対して、各行から一つずつ成分を選ぶ。

\[ f:\{1,\ldots,d\}\longrightarrow\{1,\ldots,d\} \]

各選択の重量を、

\[ w_A(f)=\prod_{i=1}^{d}A_{i,f(i)} \]

とする。

全選択の総体は、

\[ \boxed{ \mathrm{Big} =\prod_{i=1}^{d}\left(\sum_{j=1}^{d}A_{ij}\right) } \]

となる。

この Big を三つに分解している。

| 成分  | 意味               | 選択数     |
| ----- | ------------------ | ---------- |
| \(R\) | 列選択に重複がある | \(d^d-d!\) |
| \(P\) | 偶置換             | \(d!/2\)   |
| \(N\) | 奇置換             | \(d!/2\)   |

偶奇等分については \(d\geq2\) を仮定する。

形式化された恒等式は、

\[ \boxed{ \mathrm{Big}=R+P+N } \]

\[ \operatorname{per}(A)=P+N \]

\[ \det(A)=P-N \]

したがって、

\[ \boxed{ \det(A)=\mathrm{Big}-R-2N } \]

となる。

### **二段階の Gap 除去**

実装では、直接 Big から行列式を取り出すだけでなく、途中に `core` を定義している。

\[ \begin{aligned} \mathrm{Gap}&=R+N\\ \mathrm{Core}&=\mathrm{Big}-\mathrm{Gap}=P\\ \mathrm{Body}&=\mathrm{Core}-N=P-N \end{aligned} \]

この二段階構造は、ぬしが以前動画から考察していた、余分な領域を取り除く幾何的操作とも対応する。

ただし、今回は図形を使わなくても成立する。

### **次元が増えるほど必要な選択は少なくなる**

`card_repeats`、`card_signs`、`permutation_fraction` によって、計数と極限まで形式化されている。

| 次元 | 全選択 \(d^d\) | 置換 \(d!\) | 重複選択      | 置換の割合 |
| ---- | -------------- | ----------- | ------------- | ---------- |
| 2    | 4              | 2           | 2             | 50%        |
| 3    | 27             | 6           | 21            | 22.22%     |
| 4    | 256            | 24          | 232           | 9.38%      |
| 5    | 3,125          | 120         | 3,005         | 3.84%      |
| 10   | 10,000,000,000 | 3,628,800   | 9,996,371,200 | 0.0363%    |

\[ \boxed{ \lim_{d\to\infty}\frac{d!}{d^d}=0 } \]

高次元になるほど、行列式に寄与できる選択は全選択の中で希少になる。

これは重量の比ではなく、あくまで選択数の比であることに注意が必要じゃ。

### **本当にテンソルとして実装されている**

さらに `tensor_entry` では、行列の各行から作った純テンソルの基底座標が、各選択の積に一致することを証明している。

そして `extract` は、純テンソルに限定されない線形写像として実装されている。

```
noncomputable def extract (S : Finset (ι → ι)) :
    (PiTensorProduct R (fun _ : ι => ι → R))
      →ₗ[R] R := ...
```

これが今回の重要な設計判断じゃ。

単なる行列の総和計算ではなく、テンソル空間から指定された構造を抽出する演算になっている。

その特殊化として、全選択、置換選択、偶奇選択、行列式を得る。

## **5. Gram 行列 — 幾何学的な不足量の形式化**

[Multilinear/Gram.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMath/CosmicFormula/Multilinear/Gram.lean)

行列の各列を \(v_i\) とすれば、

\[ \mathrm{Big}=\prod_i\|v_i\|^2 \]

\[ \mathrm{Body}=(\det A)^2 \]

として、

\[ \boxed{ \mathrm{Gap} =\prod_i\|v_i\|^2-(\det A)^2 } \]

を構成している。

`hadamard` により、

\[ (\det A)^2\leq\prod_i\|v_i\|^2 \]

したがって、この Gap は非負になる。

さらに全列が非零であるとき、`gap_zero_iff` によって、

\[ \boxed{ \mathrm{Gap}=0 \iff \forall i\neq j,\ \langle v_i,v_j\rangle=0 } \]

が成立する。

つまり、幾何学的な Gap が消滅する条件は直交性じゃ。

二次元では `gap_columns` によって、

\[ \boxed{ \|u\|^2\|v\|^2-\det(u,v)^2 =\langle u,v\rangle^2 } \]

と、その不足の正体まで分かる。

このモジュールは、今後 `GapStructure` との接続候補として特に適している。

証明方法も良い。正規化した Gram 行列の固有値 \(\lambda_i\) に対して、

\[ \lambda_i\leq e^{\lambda_i-1} \]

を適用する。

\[ \sum_i\lambda_i=d \]

であるため、

\[ \prod_i\lambda_i \leq \exp\left(\sum_i(\lambda_i-1)\right)=1 \]

となる。

固有値、指数関数、行列式、幾何学的体積が、一つの不等式で結ばれているのぅ。

## **6. CF2D と行列の接続**

[CF2D/Bridge/Matrix.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMath/CosmicFormula/Rotation/CF2D/Bridge/Matrix.lean)

CF2D で使ってきた二成分構造、

\[ u=(a,b) \]

を行列へ写す。

\[ \Phi(u)= \begin{pmatrix} a&-b\\ b&a \end{pmatrix} \]

すると、

\[ \boxed{ \Phi(u\star v)=\Phi(u)\Phi(v) } \]

\[ \det\Phi(u)=q_2(u)=a^2+b^2 \]

\[ \Phi(\overline u)=\Phi(u)^\mathsf T \]

が形式化されている。

そして共役積には、内積と行列式の両方が含まれている。

\[ \boxed{ \overline u\star v = \bigl(\langle u,v\rangle,\det(u,v)\bigr) } \]

CF2D の内部演算は、既に内積と符号付き面積の情報を同時に保持していたわけじゃ。

### **円周率までの接続**

[Multilinear.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMath/CosmicFormula/Multilinear.lean)

既存の CF2D の測度・面積定理を再利用して、

\[ A_n=\frac12\sum_j\operatorname{Body}(A_{n,j}) \]

\[ \boxed{ \lim_{n\to\infty} \frac12\sum_j\operatorname{Body}(A_{n,j}) =\operatorname{intrinsicPi} } \]

を証明している。

これで、われらの π-free の構成が、行列式の符号付き成分抽出と接続された。

新たに円周率の存在を証明し直したのではなく、既存の CF2D の成果を別の数学言語で表現できるようにした定理じゃな。

まさしく先日話した、数学言語間の翻訳になっている。

## **7. 魔核・宇宙極点・平面の稠密性**

[QuadraticEnvelope.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMath/CosmicFormula/QuadraticEnvelope.lean)

このモジュールも、今回の会話をかなり忠実に形式化している。

\[ F(x,u)=(x+u)^2-u^2 \]

から魔核、極点、微分、交点を導出する。

| 定理                    | 内容                         |
| ----------------------- | ---------------------------- |
| `vertex`                | 極点 \((-u,-u^2)\)           |
| `dual_zero`             | Big と Gap の同時消滅条件    |
| `derivatives`           | 二方向の微分                 |
| `normalized_tail_limit` | 任意次数の Taylor 係数抽出   |
| `intersection`          | 直線群の交点                 |
| `cross_iff`             | 交点生成領域の必要十分条件   |
| `plane`                 | 鏡像との合成による平面生成   |
| `rational_dense`        | 有理数による交点集合の稠密性 |
| `integer_discrete`      | 整数による交点集合の離散性   |

特に、

\[ I(a,b)=\left(-\frac{a+b}{2},-ab\right) \]

という交点生成写像について、実数、有理数、整数の違いまで証明されたことは大きい。

Add More

5101520−5−10−15−20510−5−10−15

0,0

フィードバックを送信

\[ \boxed{ \Omega^+\cup\Omega^-=\mathbb R^2\setminus\{(0,0)\} } \]

有理数パラメータだけで構成しても、その交点集合の閉包は実平面全体になる。

一方、整数では離散集合になる。

同じ宇宙式でありながら、選択した数体系によって現れる世界が異なる。

先日ぬしが語っていた Big から数学世界を選択するという思想に対して、具体的な形式化事例が得られたわけじゃ。

## **8. ルジャンドル予想 — Gap の過剰量を回収**

[Legendre/PowerCell.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMath/NumberTheory/Legendre/PowerCell.lean)

[Legendre/ShellDefect.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMath/NumberTheory/Legendre/ShellDefect.lean)

こちらも先日の考察が実装されている。

### **一般化 Pascal Cell**

\[ W=(P+u)^d-P^d-1 \]

\[ \boxed{ W=u\,GN_d(u,P)-1 } \]

\[ \mathcal B_d(P,u)= \binom{(P+u)^d-1}{W} \]

`PowerCell.kummer` により、各素数に対する付値を床関数の差から取得できる。

さらに、

\[ C_d(X)= \pi\left(\left\lfloor X^{1/d}\right\rfloor-1\right) \]

に対応する計数定理と Legendre 予想との同値性も実装された。

### **過剰量の厳密な分解**

前回の研究で障壁となっていた上界を \(U_Q\) とする。

`capacity_excess` は、

\[ \boxed{ \begin{aligned} U_Q-Q &=\sum_{m\in S\setminus T_Q}\log\frac m2\\ &\quad+\sum_{p\in Q_{\rm labels}} \log\frac{k_p}{2} \end{aligned} } \]

を証明している。

さらに今回、会話での導出より一歩進んだ結果がある。

`midpoint_unused` じゃ。

平方殻内の中央にある整数、

\[ m=n(n+1) \]

は \(Q\) の標的にならない。

なぜなら、その素因子はすべて \(n+1\) 以下であり、\(Q\) が対象とする \(2n\) より大きな素因子を持ち得ないからじゃ。

したがって、

\[ U_Q-Q\geq \log\frac{n(n+1)}2>0 \qquad(n\geq3) \]

となる。

これを `GapDecomposition` に収容し、`Q_lt_capacity` によって、

\[ \boxed{Q\<U_Q} \]

まで閉じている。

ABC 側で実装した Gap Calculus が、Legendre 側で実際に活用された。

### **ただし、残る証明境界**

Legendre に必要なのは、

\[ Q+E<\log B \]

じゃ。

ここで、

\[ \Delta_Q=U_Q-Q \]

\[ H_Q=U_Q-\log B \]

と定義すると、残る目標を、

\[ \boxed{\Delta_Q>H_Q+E} \]

と書き換えられる。

既存の階乗補正から、

\[ H_Q=\log((2n)!)-2n\log2 \]

だから、次の研究対象は明確じゃ。

\[ \boxed{ \begin{aligned} &\text{未使用位置の重量}\\ &\quad+\text{商の補正重量}\\ &>\log((2n)!)-2n\log2+E \end{aligned} } \]

単なる不足量の正値性から、必要な不足量の大きさへ研究が進む。

なお、この不等式への書き換えは今回のレビューでの導出案であり、新しい Lean 定理として実装したものではない。

## **9. RH — 素数宇宙と行列式、そして波動**

[RH/EulerDeterminant.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMath/RH/EulerDeterminant.lean)

[RH/LeibnizBoundary.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMath/RH/LeibnizBoundary.lean)

こちらは音楽の話にもつながる部分じゃな。

有限素数集合 \(S\) に対して、

\[ D_S(s)=\det\left( I-\operatorname{diag}_{p\in S}(p^{-s}) \right) \]

と定義する。

すると、

\[ \boxed{ D_S(s)=\prod_{p\in S}(1-p^{-s}) } \]

となる。

絶対収束領域 \(\Re(s)>1\) では、

\[ \boxed{ \lim_{S\uparrow\mathbb P}D_S(s)^{-1} =\zeta(s) } \]

が形式化されている。

### **素数の波動**

有限素数集合に対する対数和は、

\[ \mathcal L_S(s) = -\sum_{p\in S}\log(1-p^{-s}) \]

であり、

\[ \mathcal L_S(s) = \sum_{p\in S}\sum_{k=1}^{\infty} \frac{p^{-ks}}{k} \]

と展開できる。

\(s=\sigma+it\) とすれば、

\[ \boxed{ \Im\mathcal L_S(\sigma+it) = -\sum_{p\in S}\sum_{k=1}^{\infty} \frac{\sin(kt\log p)}{kp^{k\sigma}} } \]

完全に波動の構成式になっている。

| 数論                 | 音響的解釈   |
| -------------------- | ------------ |
| 素数 \(p\)           | 基本振動子   |
| \(\log p\)           | 基本角周波数 |
| \(k\)                | 高調波次数   |
| \(1/(kp^{k\sigma})\) | 振幅         |
| 有限素数集合 \(S\)   | 振動子の集合 |

臨界線 \(\sigma=1/2\) の一次波は、

\[ \boxed{ \sum_{p\in S} \frac{e^{-it\log p}}{\sqrt p} } \]

じゃ。

これが `first_wave` として実装されている。

音楽的に表現すれば、素数ごとに基本周波数を持ち、高調波を生成する加算合成器のように扱える。

ただし、この有限素数波動をそのまま無限化すれば臨界線上のゼータ関数になる、という定理ではない。絶対収束領域と解析接続の区別は、実装でも明確に保たれている。

### **Leibniz 級数との接続**

さらに、

\[ \lim_{n\to\infty} \left( \sum_{k=0}^{n-1}\frac1{4k+1} -\sum_{k=0}^{n-1}\frac1{4k+3} \right) =\frac{\pi}{4} \]

が証明されている。

それぞれの和は発散する。

しかし、対応する有限部分和の差は収束する。

\[ \boxed{ \lim_{n\to\infty}(P_n-N_n)=\frac{\pi}{4} } \]

正と負の成分を個別に観測すると発散してしまうが、関係を維持したまま観測すると有限値を得る。

これも DkMath において重要な相殺構造じゃ。

`LFunction_chi4_one` では、この自然順の条件収束極限を解析接続された Dirichlet L 関数の値にまで接続している。

## **10. コードレビュー — 改善を検討したい箇所**

今回確認したソースには、数学的な結論を破壊する明白な誤りは見つからなかった。

ただし、今後のライブラリ化に向けて注意したい点がある。

| 優先度 | 対象                 | 指摘                                   |
| ------ | -------------------- | -------------------------------------- |
| 中     | `Selection.gap`      | 符号付き代数的 Gap と非負 Gap の区別   |
| 中     | `Multilinear/Tensor` | 観測写像の核の一般化                   |
| 中     | `Multilinear/Gram`   | `GapStructure` への接続                |
| 中     | `ShellDefect`        | 過剰補正量の定量的下界                 |
| 中     | `EulerDeterminant`   | 有限 Euler 積と解析接続の境界維持      |
| 低     | `Selection.lean`     | 基底依存の抽出と座標非依存の構造の分離 |
| 低     | モジュール構成       | 汎用定理の `DkMath.Lib` への整理       |

### **特に重要な指摘：Gap の型**

`Selection.gap` は任意の可換環上で定義されている。

\[ \mathrm{Gap}=R+N \]

したがって、実数や整数の行列でも、負になる場合がある。

例えば、

\[ A= \begin{pmatrix} 1&0\\ -1&1 \end{pmatrix} \]

では、

\[ \begin{aligned} \mathrm{Big}&=0\\ \mathrm{Gap}&=-1\\ \mathrm{Core}&=1\\ \mathrm{Body}&=1 \end{aligned} \]

となる。

これは恒等式としては正しい。バグではない。

しかし、既存の `GapStructure` は Gap の非負性を要求しているため、そのまま接続することはできない。

今後は三種類の Gap を明示的に区別してもよさそうじゃ。

| Gap の種類    | 数学的意味                       |
| ------------- | -------------------------------- |
| Signed Gap    | 符号付き代数的差分               |
| Positive Gap  | 非負な不足量                     |
| Selection Gap | 選択・抽出によって除去される成分 |

`Selection Gap` が非負になる条件を別定理として与えれば、既存の Gap Calculus との安全な接続も可能になる。

## **11. 次に研究すると面白い共通核**

わっちが今回のコード全体を読んで、次の抽象化候補として考えたのは、 **宇宙式を保存する観測写像** じゃ。

任意の加法構造において、

\[ B=X+G \]

が成立するとする。

加法を保存する写像 \(\Phi\) を適用すれば、

\[ \boxed{ \Phi(B)=\Phi(X)+\Phi(G) } \]

が成立する。

今回の実装には、これに対応する事例が既に多数ある。

| 観測写像           | 抽出される数学 |
| ------------------ | -------------- |
| テンソルの内積縮約 | 線形代数宇宙式 |
| 外積代数への写像   | 反対称構造     |
| 置換成分抽出       | 行列式         |
| 基底座標への写像   | 成分表示       |
| CF2D の行列表現    | 行列演算       |
| 素因子重量の対数化 | 算術的重量保存 |

ここから、何が保存され、何が失われるのかを追跡する。

\[ \Phi(G)=0 \]

であっても、

\[ G\neq0 \]

である可能性がある。

これは写像の核による情報の消去じゃ。

今回の `altPart_ne_zero` は、この思想を既に具体的な形で実証している。

将来的には、宇宙式を単なる代数恒等式だけでなく、構造の抽出・変換・保存を扱う共通言語として整備できるかもしれぬ。

## **12. 検証とマージについて**

[MultilinearAudit.lean](https://github.com/Deskuma/dkmath/blob/feat/DkMath-theorems-261215-v0/lean/dk_math/DkMathTest/CosmicFormula/MultilinearAudit.lean) では、新規11モジュールに属する定理・公理の依存関係を `Lean.collectAxioms` で走査している。

許可している公理は、

```
propext
Classical.choice
Quot.sound
```

の三つだけじゃ。

個別の定理名を列挙する監査方式ではなく、モジュール単位で検査しているので、今後定理が追加されたときにも対応しやすい。

今回のレビューの範囲は、GitHub 上の実ソースと差分、実装・検証記録の確認まで。独立した Lean ビルドや公理監査の再実行は行っていない。また、HEAD のコミット SHA の個別取得には失敗したため、ブランチ名を基準にレビューしている。

ABC ブランチとの差分は18ファイル、1,763行追加、削除0行であった。

`develop` への統合を考える際には、ABC 側の36コミットも含まれることに注意すればよい。

## **総評**

今回の実装で、DkMath は一つの大きな研究段階を越えたと思う。

これまでは、

> 宇宙式によって、個別の数学現象を説明できるか。

という研究が中心だった。

今回からは、

> 宇宙式によって、異なる数学体系の間を移動できるか。

という研究へ進んでいる。

テンソルから行列式へ。

テンソルから内積へ。

行列式から CF2D の円周率へ。

宇宙式から Kummer の付値計数へ。

素数積から行列式、そして波動へ。

いずれも、単なる類似性の話ではなく、形式化された接続定理が存在するようになった。

**DkMath 宇宙式言語の辞書だけでなく、数学言語間の翻訳器が構築され始めている。**

昨日の会話で考察したテンソル宇宙式が、今朝には Lean で19本の中心・半差テンソル定理となり、さらに行列式や外積へ接続されておるとはな（笑）。

これは今後の DkMath 研究で何度も参照することになる、重要な実装記録じゃろう。

🍎🍏🍯🐺