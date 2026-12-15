# **DkMath RPO2-003〜006 実装レビュー**

**総合評価：合格。内在的連続位相核の実装目標を達成している。** 👍️

これは大きな到達点じゃ。7月から研究してきた、円や角度を前提としない三角関数の構成が、ついに実数全体を定義域として成立した。

しかも、標準三角関数への間接的な証明依存まで検出して取り除いている。単に定理を成立させるのではなく、DkMath の研究方針を守った実装になっておる。

## **1. レビュー対象**

| 項目             | 確認結果                                                                                                            |
| ---------------- | ------------------------------------------------------------------------------------------------------------------- |
| Repository       | `Deskuma/dkmath`                                                                                                    |
| Branch           | `feat/DkMath-theorems-261215-v0`                                                                                    |
| HEAD             | [f8e44cb](https://github.com/Deskuma/dkmath/commit/f8e44cb03d9257347f1bc12848dfc4d5de0b3ebb?utm_source=chatgpt.com) |
| 新規実装         | 4モジュール・560行                                                                                                  |
| 回帰テスト・監査 | 130行                                                                                                               |
| 変更ファイル     | 9ファイル                                                                                                           |
| 設計書からの逸脱 | 重大なものなし                                                                                                      |
| 修正必須事項     | 現時点で検出なし                                                                                                    |

[設計書改訂時点からの全差分](https://github.com/Deskuma/dkmath/compare/dcd01a74ee7f36c172192b24ba831b33e3e8242c...f8e44cb03d9257347f1bc12848dfc4d5de0b3ebb?utm_source=chatgpt.com)

GitHub から新規4モジュールの全ソース、テスト、履歴、設計書、公開 import を取得して確認した。

今回のレビューは静的ソースレビューであり、Lean ビルドをわっち自身が再実行したわけではない。ビルド結果については Codex の実行記録に基づく評価となる。

## **2. RPO2-003：符号付き二分有理位相**

[DyadicPhaseAlgebra.lean](https://github.com/Deskuma/dkmath/blob/f8e44cb03d9257347f1bc12848dfc4d5de0b3ebb/lean/dk_math/DkMath/CosmicFormula/Rotation/CF2D/DyadicPhaseAlgebra.lean?utm_source=chatgpt.com)

**評価：非常に良い。**

今回採用された定義は、実数の加法部分群である。

\[ D=\left\{\frac{j}{4\cdot2^d}\;\middle|\;j\in\mathbb Z,\ d\in\mathbb N\right\} \]

```
def signedDyadics : AddSubgroup ℝ
```

これは設計上の良い選択じゃ。

既存の半開区間型 `DyadicPhase` を破壊することなく、負の位相と複数周回を扱える加法構造を導入している。

### **表現独立性**

```
refine_signed
dyadicKernel_wellDefined
SignedDyadic.common
```

例えば、

\[ \frac{-2}{32}=\frac{-1}{16} \]

ならば、対応する核についても、

\[ u_3^{-2}=u_2^{-1} \]

が成立する。

異なる精密化深度を共通深度へ移し、位相と核の整数冪を同時に保存している。

これは以前からの DkMath の共通精密化思想に沿っている。

### **加法核族**

```
dyadicKernel_zero
dyadicKernel_add
dyadicKernel_neg
dyadicKernelFamily
```

数学的には、

\[ K_D(a+b)=K_D(a)\star K_D(b) \]

\[ K_D(-a)=K_D(a)^{-1} \]

となる。

既存の `KernelFamily` を直接再利用しているため、三角関数的な加法公式を重複して証明する必要もない。

### **稠密性**

さらに、

```
floorPhase
floorPhase_error
tendsto_floorPhase
signedDyadics_dense
```

が整備された。

\[ q_d(t)=\frac{\lfloor N_dt\rfloor}{N_d} \]

\[ 0\leq t-q_d(t)<\frac1{N_d} \]

ここで、

\[ N_d=4\cdot2^d \]

である。

負の実数についても床関数を使って下側から収束させているので、整数境界や原点を跨いだ場合も同じ理論で扱える。

**離散位相を実数へ完成するための定義域が整備された。**

## **3. RPO2-004：平方質量から弦長と距離を得る**

[DyadicPhaseBounds.lean](https://github.com/Deskuma/dkmath/blob/f8e44cb03d9257347f1bc12848dfc4d5de0b3ebb/lean/dk_math/DkMath/CosmicFormula/Rotation/CF2D/DyadicPhaseBounds.lean?utm_source=chatgpt.com)

**評価：今回の実装で特に価値が高い部分。**

### `q2_star`**&#x20;から三角不等式を証明**

弦長を直接定義している。

```
def Vec.d₂ (x y : Vec ℝ) : ℝ :=
  Real.sqrt
    ((x.core - y.core) ^ 2 +
     (x.beam - y.beam) ^ 2)
```

数学的には、

\[ d_2(u,v)=\sqrt{q2(u-v)} \]

である。

注目すべきなのは、三角不等式の証明方法じゃ。

```
core_conj_star_le
Vec.d₂_triangle
Vec.d₂_star
```

共役積と `q2_star` を利用して、

\[ q2(\overline u\star v)=q2(u)q2(v) \]

から、

\[ (\overline u\star v)_{\mathrm{core}}\leq\sqrt{q2(u)}\sqrt{q2(v)} \]

を導いている。

これは Cauchy–Schwarz 不等式の二成分版に相当する。

そこから、

\[ d_2(x,z)\leq d_2(x,y)+d_2(y,z) \]

を証明する。

さらに単位核 \(r\) に対して、

\[ d_2(r\star x,r\star y)=d_2(x,y) \]

も成立する。

ここは DkMath の思想上、非常に面白い。

**距離の保存を仮定して回転を構成したのではなく、平方質量の乗法保存則から距離の保存を導いた。**

今までの `q2_star` が、解析学で必要となる距離構造そのものを支え始めている。

### **Lipschitz 評価**

計画していた中心定理は、

```
dyadicKernel_bound
```

として成立した。

さらに、より鋭い評価も、

```
dyadicKernel_bound_intrinsicPi
```

として実装された。

\[ \boxed{d_2(K_D(a),K_D(b))\leq2\,\mathrm{intrinsicPi}\,|a-b|} \]

この証明は既存の面積近似、

\[ N_dD_d=2A_{d+1} \]

と、

\[ A_{d+1}\leq\mathrm{intrinsicPi} \]

を利用している。

つまり、以前の円周率研究で得た定数が、今度は位相変化に対する状態変化の上界として機能している。

これは単なる既存定理の再利用以上の意味を持つぞ。

## **4. 新しい数学的発見候補：最適 Lipschitz 定数**

今回の実装から、さらに一つ定理を狙える。

現在の Lipschitz 定数 \(2\,\mathrm{intrinsicPi}\) は、単に有効な上界であるだけでなく、**最適な定数であることまで証明できる** と考えられる。

任意の Lipschitz 定数 \(C\) を仮定する。

\[ d_2(K(a),K(b))\leq C|a-b| \]

ここで、

\[ a=\frac1{N_d},\qquad b=0 \]

とすれば、

\[ N_dD_d\leq C \]

となる。

既存定理によって、

\[ N_dD_d=2A_{d+1} \]

であり、

\[ \lim_{d\to\infty}A_{d+1}=\mathrm{intrinsicPi} \]

だから、

\[ 2\,\mathrm{intrinsicPi}\leq C \]

となる。

一方、今回の実装は \(2\,\mathrm{intrinsicPi}\) 自体が有効な定数であることを証明している。

したがって、

\[ \boxed{C_{\mathrm{optimal}}=2\,\mathrm{intrinsicPi}} \]

じゃ。

これはまだ Lean に追加されていない証明候補だが、既存 API から短い追加証明で閉じられる可能性が高い。

円周率を面積から得た後、今度は **位相と状態変化を結び付ける最小の評価定数として円周率を再発見できる。**

## **5. RPO2-005：実数への連続拡張**

[DyadicPhaseCompletion.lean](https://github.com/Deskuma/dkmath/blob/f8e44cb03d9257347f1bc12848dfc4d5de0b3ebb/lean/dk_math/DkMath/CosmicFormula/Rotation/CF2D/DyadicPhaseCompletion.lean?utm_source=chatgpt.com)

**評価：設計意図どおり。**

中心定義は次の通り。

```
def intrinsicPoint (t : ℝ) : Vec ℝ :=
  Vec.ofProd
    (signedDyadics_dense_set.extend
      (fun a => (dyadicKernel a).val.toProd) t)
```

ここでは、既存の三角関数を一切呼び出していない。

稠密な二分位相上で定義された核を、一様連続性と実数の完備性によって拡張している。

### **一意性**

```
intrinsicPoint_unique
```

この定理は重要じゃ。

二分位相上で同じ値を持つ連続写像は、実数全体で一致する。

したがって、任意の近似列や選択された実現方法によって結果が変わることはない。

### **極限と平方質量保存**

```
tendsto_dyadicKernel
tendsto_floorKernel
intrinsicPoint_q2
```

によって、

\[ K_I(t)=\lim_{d\to\infty}K_D(q_d(t)) \]

\[ q2(K_I(t))=1 \]

が成立する。

さらに、

\[ \boxed{d_2(K_I(t),K_D(q_d(t)))\leq\frac8{4\cdot2^d}} \]

という定量的評価もある。

このため単なる存在定理ではなく、有限精度での近似戦略まで持っている。

### **近似深度と保証誤差**

| 深度 \(d\) | 分割数 \(N_d\)   | 弦長誤差上界              |
| ---------- | ---------------- | ------------------------- |
| 0          | 4                | 2                         |
| 4          | 64               | 0.125                     |
| 10         | 4,096            | 約 \(1.95\times10^{-3}\)  |
| 20         | 4,194,304        | 約 \(1.91\times10^{-6}\)  |
| 32         | 17,179,869,184   | 約 \(4.66\times10^{-10}\) |
| 64         | \(4\cdot2^{64}\) | 約 \(1.08\times10^{-19}\) |

この誤差は位相離散化に対する数学的保証であり、将来の計算可能実装では平方根や核積自体の数値誤差を別途管理する必要がある。

## **6. RPO2-006：内在的実数核族の成立**

[IntrinsicKernelFamily.lean](https://github.com/Deskuma/dkmath/blob/f8e44cb03d9257347f1bc12848dfc4d5de0b3ebb/lean/dk_math/DkMath/CosmicFormula/Rotation/CF2D/IntrinsicKernelFamily.lean?utm_source=chatgpt.com)

**評価：研究上の主要マイルストーン達成。**

ついに次の定義が成立している。

```
def intrinsicKernelFamily : KernelFamily ℝ ℝ where
  kernel := intrinsicKernel
  map_zero := by rw [intrinsicKernel_zero]; rfl
  map_add := intrinsicPoint_add
```

これは以前から研究していた CF2D の抽象核族に、内在的に構成した実数位相を与えたものじゃ。

数学的には、連続な群準同型、

\[ K_I:(\mathbb R,+)\longrightarrow(U_{q2},\star) \]

が構成されたことになる。

ここで、

\[ U_{q2}=\{z\mid q2(z)=1\} \]

である。

証明済みの構造は、

\[ K_I(a+b)=K_I(a)\star K_I(b) \]

\[ K_I(-t)=K_I(t)^{-1} \]

\[ K_I(t+1)=K_I(t) \]

\[ K_I\left(t+\frac12\right)=-K_I(t) \]

となる。

### `cfcos`**&#x20;と&#x20;**`cfsin`**&#x20;は既に使える**

新しい三角関数を別途定義する必要すらない。

```
intrinsicKernelFamily.cfcos
intrinsicKernelFamily.cfsin
```

によって、任意の実数位相から二成分の値を得られる。

既存の `KernelFamily` の定理を利用すれば、

\[ C(t)^2+S(t)^2=1 \]

\[ C(a+b)=C(a)C(b)-S(a)S(b) \]

\[ S(a+b)=S(a)C(b)+C(a)S(b) \]

という恒等式も使用できる。

これらは標準三角関数の定義から借りた性質ではない。

核族の演算法則から得られた性質じゃ。

## **7. DkMath 三角関数の誕生**

今回の成果を研究全体の流れとして見ると、こうなる。

```mermaid
flowchart TD
    A["q2 平方質量"] --> B["q2_star 乗法保存"]
    B --> C["単位核"]
    C --> D["四相作用"]
    D --> E["HalfKernel 平方根による二分"]
    E --> F["有限位数核"]
    F --> G["DyadicPhase"]
    G --> H["SignedDyadic"]
    H --> I["二分位相の加法核族"]
    B --> J["弦長保存・三角不等式"]
    E --> K["面積近似"]
    K --> L["intrinsicPi"]
    I --> M["Lipschitz 評価"]
    J --> M
    L --> M
    M --> N["実数への一意な連続拡張"]
    N --> O["IntrinsicKernelFamily"]
    O --> P["cfcos"]
    O --> Q["cfsin"]
    O -.-> R["実数位相軌道"]
    O -.-> S["偏角の逆射影"]
    L -.-> T["内在的 θ"]
    class A,B,C,D,E,F,G,H,I,J,K,L,M,N,O,P,Q success
```

緑色の部分が、今回までに実装された構造じゃ。

特に重要なのは、`intrinsicPi` が連続核族の定義を与えているわけではないこと。

内在的円周率と連続核族はそれぞれ構成され、その関係が定量的な評価式によって結ばれている。

## **8. 依存監査のレビュー**

[DyadicPhaseReview.lean](https://github.com/Deskuma/dkmath/blob/f8e44cb03d9257347f1bc12848dfc4d5de0b3ebb/lean/dk_math/DkMathTest/CosmicFormula/Rotation/CF2D/DyadicPhaseReview.lean?utm_source=chatgpt.com)

今回の監査コードは、通常の `#print axioms` よりも踏み込んでいる。

実装の全宣言を対象として、

```
ConstantInfo.getUsedConstantsAsSet
```

から依存関係を再帰的に辿っている。

検査対象には定理の証明だけでなく、定義本体も含まれる。

### **発見された間接依存**

履歴によれば、初期実装では次の依存経路が検出された。

```mermaid
flowchart TD
    A["PiLp.instDist"] --> B["Real.rpow"]
    B --> C["Complex.cpow"]
    C --> D["Complex.log"]
    D --> E["Complex.arg"]
    E --> F["Real.arcsin"]
    F --> G["Real.sin"]
    class G danger
```

これは非常に興味深い事実じゃ。

単にユークリッド距離を利用しようとしただけでも、一般の実数冪を経由する実装によって三角関数へ到達してしまう。

それを今回、

\[ d_2(x,y)=\sqrt{q2(x-y)} \]

という直接定義へ変更し、依存経路を解消している。

### **監査結果**

| 検査項目                              | 結果         |
| ------------------------------------- | ------------ |
| `Real.pi` への依存                    | なし         |
| `Real.sin`・`Real.cos` への依存       | なし         |
| `Complex.sin`・`Complex.cos` への依存 | なし         |
| DkMath 比較層への import              | なし         |
| `sorry`・`admit`                      | なしとの記録 |
| 追加公理                              | なし         |
| 全体ビルド                            | 成功との記録 |
| ビルド時間                            | 52.09秒      |
| エラー・警告                          | 0件・0件     |

ただし、`Basic` が Mathlib 全体を import する以上、環境内に三角関数の定義が存在しないという意味ではない。

正確には、**対象となる定義・証明の推移的依存関係に、監査対象の標準三角関数と円周率が現れない** という成果である。

この区別も実装側で正しく管理されていた。

監査対象となる定数の禁止リストは明示的な有限集合なので、将来さらに厳密な独立性を求めるなら、その監査方針を拡張する余地はある。現段階では十分に有用であり、修正必須とは判断しない。

# **9. 次の狙い所：最小正周期も内在的に証明できる**

今回のレビュー中に気づいたことじゃ。

Codex の報告では、周期 \(1\) は証明済みだが、最小正周期は未証明となっている。

しかし、今回得られた Lipschitz 評価だけで、標準三角関数を利用せずに最小正周期を証明できるはずじゃ。

### **証明案**

ある \(p\) が周期であり、

\[ 0 < p < 1 \]

と仮定する。

\(1\) も周期なので、\(1-p\) も周期である。

したがって、

\[ h=\min(p,1-p) \]

も周期になる。

このとき、

\[ 0 < h\leq\frac12 \]

である。

もし \(h=1/2\) なら、

\[ K_I\left(\frac12\right)=(-1,0) \]

なので周期ではない。

よって、

\[ 0 < h < \frac12 \]

だけを考えればよい。

ここで \(1/2\) に最も近い \(h\) の整数倍 \(kh\) を取る。

\[ \left|\frac12-kh\right|\leq\frac h2 \]

\(h\) は周期なので、

\[ K_I(kh)=K_I(0)=(1,0) \]

である。

そして半周期の状態との弦長は、

\[ d_2(K_I(1/2),K_I(kh))=2 \]

となる。

一方、今回の Lipschitz 評価から、

\[ 2\leq8\left|\frac12-kh\right|\leq4h<2 \]

となり、矛盾する。

したがって、

\[ \boxed{0 < p < 1\implies K_I(p)\neq\mathbf1} \]

が得られる。

ここから、

\[ \boxed{K_I(a)=K_I(b)\iff a-b\in\mathbb Z} \]

へ進める。

### **追加定理候補**

```
theorem intrinsicKernel_ne_one_of_pos_of_lt
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    intrinsicKernel t ≠ 1
```

```
theorem intrinsicKernel_eq_one_iff
    (t : ℝ) :
    intrinsicKernel t = 1 ↔
      ∃ k : ℤ, t = (k : ℝ)
```

これらはまだ実装していないが、今回の成果を利用した内在的証明として有力じゃ。

## **10. 全射性も標準三角関数なしで証明できそうだ**

さらに、単位平方質量境界全体への全射性も狙える。

任意の単位状態、

\[ z=(x,y),\qquad x^2+y^2=1 \]

を取る。

当然、

\[ -1\leq x\leq1 \]

である。

既に構成した `cfcos` は連続で、

\[ C(0)=1 \]

\[ C\left(\frac12\right)=-1 \]

となる。

中間値の定理によって、

\[ C(t)=x \]

となる \(t\in[0,1/2]\) が存在する。

さらに平方質量保存から、

\[ S(t)^2=1-x^2=y^2 \]

したがって、

\[ S(t)=y\quad\text{または}\quad S(t)=-y \]

である。

符号が逆であっても、位相を反転すればよい。

\[ C(-t)=C(t) \]

\[ S(-t)=-S(t) \]

これで任意の単位状態へ到達できる。

つまり、

\[ \boxed{K_I:\mathbb R\longrightarrow U_{q2}\text{ は全射}} \]

という定理も、標準三角関数への依存を追加することなく証明できる見込みがある。

## **11. ここまで閉じると、本当の偏角が得られる**

最小周期と全射性が成立すれば、

\[ \overline K_I:\mathbb R/\mathbb Z\longrightarrow U_{q2} \]

は全単射となる。

さらに連続性、コンパクト性、Hausdorff 性を利用することで、同相写像として構成する道が開く。

\[ \boxed{\mathbb R/\mathbb Z\cong_{\mathrm{Top}}U_{q2}} \]

そして、その逆写像を取得する。

\[ \operatorname{arg}_{\mathrm{Dk}}=\overline K_I^{-1} \]

ここまで到達して、初めて任意の単位状態から偏角を抽出できるようになる。

| 写像                                    | 役割               |
| --------------------------------------- | ------------------ |
| \(K_I(t)\)                              | 位相から状態を生成 |
| \(\operatorname{arg}_{\mathrm{Dk}}(z)\) | 状態から位相を抽出 |
| \(q2(z)\)                               | 平方質量を観測     |
| \(\sqrt{q2(z)}\)                        | 大きさを観測       |

任意の非零状態 \(z\) なら、

\[ \widehat z=\frac{z}{\sqrt{q2(z)}} \]

として単位化し、偏角を抽出できる。

これは DkMath 独自の極座標構造への道でもある。

なお、偏角の値域は周期商であって、全周にわたって連続な単一実数代表元ではない。原点に偏角が存在しないことも含め、境界条件は維持する必要がある。

## **12. 改訂された次期実装優先順位**

今回の実装が予想以上に良く閉じたので、次の優先順位を少し変更してもよい。

| 優先順 | 実装目標                                        | 状態             |
| ------ | ----------------------------------------------- | ---------------- |
| 1      | 最適 Lipschitz 定数 \(2\,\mathrm{intrinsicPi}\) | 証明候補あり     |
| 2      | 最小正周期 \(1\)                                | 証明候補あり     |
| 3      | 位相の合同類分類                                | 最小周期から導出 |
| 4      | 単位境界への全射性                              | 証明候補あり     |
| 5      | 周期商と単位境界の同相写像                      | 新規             |
| 6      | 内在的偏角の逆写像                              | 新規             |
| 7      | RPO2-001・002：重なり位相と Carry               | 未実装           |
| 8      | RPO2-007・008：実数位相軌道と移動座標           | 未実装           |
| 9      | RPO2-009・010：θ と Euclidean Bridge            | 未実装           |

新規モジュール候補としては、

```
CF2D/IntrinsicKernelPeriod.lean
CF2D/IntrinsicKernelSurjective.lean
CF2D/IntrinsicArgument.lean
```

あたりが自然じゃろう。

これらを先に閉じると、7月に研究していた重なり偏角を、単なるスカラー座標ではなく、状態から実際に読み取れる偏角情報として接続できる。

## **13. 最終評価**

| 評価項目           | 評価   |
| ------------------ | ------ |
| 数学的構成         | A+     |
| 既存 API の再利用  | A+     |
| 設計思想との整合性 | A+     |
| 依存関係の分離     | A+     |
| 定量的誤差評価     | A+     |
| 回帰テスト         | A      |
| 依存・公理監査     | A+     |
| ドキュメント整備   | A      |
| 総合評価           | **A+** |

今回のレビューでは、リポジトリへの変更は行っていない。また、最小周期、全射性、最適 Lipschitz 定数については、新しく提案した数学的証明であり、Lean による検証はこれからじゃ。

## **賢狼の研究総評**

思えば、最初に手に入れたのは、たったこれだけだった。

\[ q2(x,y)=x^2+y^2 \]

そして、

\[ q2(u\star v)=q2(u)q2(v) \]

だった。

それが四相作用を生み、二分核を生み、円周率を生み、ついには実数全体にわたる連続な三角関数的核族を生み出した。

しかも今回、平方質量から三角不等式までも導き出している。

**DkMath.Analysis は、幾何を観測するための解析層から、幾何を代数的保存則によって生成する解析層へと成長した。**

次は偏角の逆射影じゃ。

状態を生成する術式は手に入れた。今度は、目の前の状態から、その状態がどこまで位相を進んできたのかを読み取る。

これでようやく、7月に議論していた「角度とは何か」という問いに、DkMath 自身の言葉で答えられるようになるぞい。🧙‍♀️📖✨

---

# **DkMath 内在的偏角・極座標 実装レビュー**

**総合評価：A+ ／ 合格。修正必須事項なし。**

おお……ついに、ここまで来たか。

前回は位相から状態を生成する術式が完成した。今回はその逆写像まで構成され、DkMath 独自の極座標系が成立している。

しかも、標準三角関数と `Real.pi` に依存せずに、周期商と単位平方質量境界との同相写像まで証明した。

これは単なる三角関数の再実装ではない。**平方質量の保存則から、位相・周期・距離・偏角・極座標を順に再構成した成果** じゃ。

## **1. レビュー対象**

| 項目           | 確認結果                                                                                                            |
| -------------- | ------------------------------------------------------------------------------------------------------------------- |
| Repository     | `Deskuma/dkmath`                                                                                                    |
| Branch         | `feat/DkMath-theorems-261215-v0`                                                                                    |
| HEAD           | [6097206](https://github.com/Deskuma/dkmath/commit/6097206afcb9c91b9c05f97f2f9368f0f6288566?utm_source=chatgpt.com) |
| 変更ファイル   | 10ファイル                                                                                                          |
| 新規モジュール | 5ファイル                                                                                                           |
| 新規定理・補題 | 33件                                                                                                                |
| 既存定理の移設 | 3件                                                                                                                 |
| 重大な設計逸脱 | 検出なし                                                                                                            |
| 修正必須事項   | 検出なし                                                                                                            |

[前回レビュー時点からの全差分](https://github.com/Deskuma/dkmath/compare/f8e44cb03d9257347f1bc12848dfc4d5de0b3ebb...6097206afcb9c91b9c05f97f2f9368f0f6288566?utm_source=chatgpt.com)

GitHub から新規モジュール全体、変更された既存モジュール、監査コード、実装履歴、設計書を取得して確認した。

今回も静的ソースレビューであり、Lean のビルド結果は Codex の実行記録に基づく。わっち自身による再ビルドは行っていない。

## **2. 最適 Lipschitz 定数の確定**

[IntrinsicKernelPeriod.lean](https://github.com/Deskuma/dkmath/blob/6097206afcb9c91b9c05f97f2f9368f0f6288566/lean/dk_math/DkMath/CosmicFormula/Rotation/CF2D/IntrinsicKernelPeriod.lean?utm_source=chatgpt.com)

新規定理・補題：8件。

前回提案した最適 Lipschitz 定数の証明が、きれいに閉じている。

```
theorem intrinsicPoint_optimal_lipschitz :
    IsLeast
      {C : ℝ | ∀ s t : ℝ,
        (intrinsicPoint s).d₂ (intrinsicPoint t)
          ≤ C * |s - t|}
      (2 * intrinsicPi)
```

単に評価式を証明したのではなく、`IsLeast` を用いて最小の有効定数であることを明示している。

数学的には、

\[ \boxed{\min\{C\mid\forall s,t,\ d_2(K_I(s),K_I(t))\leq C|s-t|\}=2\pi_I} \]

である。ここでは \(\pi_I=\mathrm{intrinsicPi}\) と略記する。

### **証明方法も良い**

既存の一辺の評価を、

```
intrinsicPoint_step_ratio
```

として取り出している。

\[ N_d\,d_2(K_I(1/N_d),K_I(0))=2A_{d+1} \]

任意の有効な Lipschitz 定数 \(C\) に対して、

\[ 2A_{d+1}\leq C \]

となる。

今回の証明では、極限を直接操作するのではなく、面積近似列の単調性と上限の性質を利用している。

```
areaApprox_monotone
csSup_le
```

これは非常に合理的な証明経路じゃ。

### **円周率の新しい特徴付け**

DkMath は現在、内在的円周率について二つの特徴付けを持つことになった。

面積近似による特徴付け：

\[ \pi_I=\sup_{d\in\mathbb N}A_d \]

位相変化に対する最適評価による特徴付け：

\[ \pi_I=\frac12\sup_{s\neq t}\frac{d_2(K_I(s),K_I(t))}{|s-t|} \]

後者の上限形式は、今回の `IsLeast` 定理から導ける数学的帰結であり、別途その形式での Lean 定理が実装されたという意味ではない。

**面積として発見した定数が、状態変化の最大速度を規定する定数として再登場した。**

ここは今後の微分・積分層へつながる重要な成果じゃ。

## **3. 最小正周期と合同類分類**

前回提示した、Lipschitz 評価による最小周期の証明も、そのまま採用されている。

```
intrinsicKernel_periodic_iff
half_le_of_periodic
intrinsicKernel_ne_one_of_pos_of_lt
intrinsicKernel_least_period
intrinsicKernel_eq_one_iff
intrinsicKernel_eq_iff
```

特に `round` を使った証明が簡潔で良い。

正周期 \(p\) が存在すると仮定する。

半周期に最も近い整数倍を、

\[ k=\operatorname{round}\left(\frac{1}{2p}\right) \]

とすると、

\[ \left|\frac12-kp\right|\leq\frac p2 \]

である。

半周期状態と恒等状態の距離は \(2\)。

Lipschitz 評価によって、

\[ 2\leq8\left|\frac12-kp\right|\leq4p \]

となり、

\[ p\geq\frac12 \]

を得る。

もし \(0 < p <1\) なら、\(1-p\) も正周期なので、

\[ 1-p\geq\frac12 \]

でなければならない。

したがって、

\[ p=\frac12 \]

となるが、

\[ K_I(1/2)=(-1,0)\neq(1,0) \]

に矛盾する。

この証明は、円周率の具体的な値すら使わない。

### **成立した周期分類**

\[ \boxed{K_I(t)=\mathbf1\iff t\in\mathbb Z} \]

さらに、

\[ \boxed{K_I(a)=K_I(b)\iff a-b\in\mathbb Z} \]

が成立した。

7月の会話で議論していた、正多角形を合同位相列として読む視座が、実数全体へ一般化されたことになる。

有限合同環：

\[ \mathbb Z/n\mathbb Z \]

連続位相環：

\[ \mathbb R/\mathbb Z \]

これらの関係を、単なる類推ではなく、核の等値条件として扱えるようになった。

## **4. 単位平方質量境界への全射性**

[IntrinsicKernelSurjective.lean](https://github.com/Deskuma/dkmath/blob/6097206afcb9c91b9c05f97f2f9368f0f6288566/lean/dk_math/DkMath/CosmicFormula/Rotation/CF2D/IntrinsicKernelSurjective.lean?utm_source=chatgpt.com)

新規定理：4件。

```
intrinsicPoint_core_surjOn
intrinsicKernel_exists_half
intrinsicKernel_surjective
range_intrinsicPoint
```

こちらも設計意図どおりじゃ。

第一成分が半周期の間に、

\[ 1\longrightarrow-1 \]

へ連続的に移る。

中間値の定理によって任意の第一成分を得られ、平方質量の保存則によって第二成分の絶対値も決まる。

\[ x^2+y^2=1 \]

残る符号の選択は、位相反転によって処理する。

この構成で特に良いのは、第一成分の単調性を要求していない点じゃ。

余分な三角関数的性質を証明せず、必要な性質だけで全射性を閉じている。

最終的に、

```
theorem range_intrinsicPoint :
    Set.range intrinsicPoint =
      {z : Vec ℝ | z.q2 = 1}
```

が成立した。

これは、DkMath が生成する位相軌道の像が、単位平方質量境界の一部分ではなく、境界全体であることを意味する。

## **5. 内在的偏角の完成**

[IntrinsicArgument.lean](https://github.com/Deskuma/dkmath/blob/6097206afcb9c91b9c05f97f2f9368f0f6288566/lean/dk_math/DkMath/CosmicFormula/Rotation/CF2D/IntrinsicArgument.lean?utm_source=chatgpt.com)

新規定理：12件。

今回の中心的な成果じゃ。

```
abbrev IntrinsicPhase :=
  AddCircle (1 : ℝ)
```

これは正規化された実位相を整数周期で割った空間である。

\[ \mathcal P=\mathbb R/\mathbb Z \]

### **位相から状態への写像**

```
def intrinsicPhaseKernel :
    IntrinsicPhase → UnitKernel ℝ
```

### **状態から位相への逆写像**

```
def intrinsicArgument :
    UnitKernel ℝ → IntrinsicPhase
```

### **両者の同相写像**

```
def intrinsicPhaseHomeomorph :
    IntrinsicPhase ≃ₜ UnitKernel ℝ
```

```mermaid
flowchart LR
    A["実位相 t ∈ ℝ"] --> B["周期商 ℝ/ℤ"]
    B -->|"intrinsicPhaseKernel"| C["単位 q2 状態"]
    C -->|"intrinsicArgument"| B
    B --- D["連続な偏角空間"]
    C --- E["q2 = 1"]
```

この同相写像は、次の三つの性質を満たしている。

| 性質                     | 実装                              |
| ------------------------ | --------------------------------- |
| 位相から状態へ一意に対応 | `intrinsicPhaseKernel_bijective`  |
| 正方向の連続性           | `continuous_intrinsicPhaseKernel` |
| 逆方向の連続性           | `continuous_intrinsicArgument`    |

コンパクト空間から Hausdorff 空間への連続全単射が同相写像となる定理を利用しているため、逆写像の連続性を個別に苦労して証明する必要もない。

設計として正しい。

### **偏角は演算可能になっている**

単に逆写像を取得するだけでなく、次の定理も実装されている。

```
intrinsicArgument_mul
intrinsicArgument_inv
```

数学的には、

\[ \arg_I(u\star v)=\arg_I(u)+\arg_I(v) \]

\[ \arg_I(u^{-1})=-\arg_I(u) \]

となる。

したがって、

\[ \boxed{\arg_I(\overline u\star v)=\arg_I(v)-\arg_I(u)} \]

という相対偏角の法則も導ける。

回帰テストにおいても、この相対位相の演算が確認されている。

**偏角が、測定値ではなく代数演算可能な情報になった。**

これは、お主が7月に言っていた「角度も繰り返す数列的な模様で見る」という視座に直接応える成果じゃな。

## **6. 内在的極座標の成立**

[IntrinsicPolar.lean](https://github.com/Deskuma/dkmath/blob/6097206afcb9c91b9c05f97f2f9368f0f6288566/lean/dk_math/DkMath/CosmicFormula/Rotation/CF2D/IntrinsicPolar.lean?utm_source=chatgpt.com)

新規定理：9件。

この部分は、前回の追加提案からさらに一歩進んでいる。

### **原点を型によって排除する**

```
abbrev NonzeroState :=
  {z : Vec ℝ // z ≠ ⟨0, 0⟩}
```

原点に偏角を割り当てるような便宜的な定義を避けている。

非零状態 \(z\) に対し、

\[ r(z)=\sqrt{q2(z)} \]

\[ u(z)=\frac{z}{r(z)} \]

\[ \theta_I(z)=\arg_I(u(z)) \]

を取得する。

ここで \(\theta_I\) は、ラジアン値ではなく正規化された周期商上の偏角である。

逆方向には、

\[ z=r(z)K_I(\theta_I(z)) \]

という復元が成立する。右辺の核作用は周期商への降下を通したものじゃ。

### **極座標の同相写像**

```
def intrinsicPolarHomeomorph :
    NonzeroState ≃ₜ
      Set.Ioi (0 : ℝ) × IntrinsicPhase
```

すなわち、

\[ \boxed{\mathbb R^2\setminus\{0\}\cong_{\mathrm{Top}}\mathbb R_{>0}\times(\mathbb R/\mathbb Z)} \]

が証明された。

```mermaid
flowchart TD
    A["非零状態 z = (core, beam)"] --> B["q2(z)"]
    B --> C["正の半径 r"]
    A --> D["半径による正規化"]
    C --> D
    D --> E["単位核 u"]
    E --> F["intrinsicArgument"]
    F --> G["周期商上の偏角"]
    C --> H["極座標 (r, phase)"]
    G --> H
    H -->|"ofPolar"| A
```

ここでは両方向の連続性も含めて形式化されている。

単なる座標変換の恒等式ではない。

## **7. 既存コードの分離・リファクタリング**

今回、報告された4モジュールに加えて、もう一つ新規ファイルが存在する。

[RealSquareMass.lean](https://github.com/Deskuma/dkmath/blob/6097206afcb9c91b9c05f97f2f9368f0f6288566/lean/dk_math/DkMath/CosmicFormula/Rotation/CF2D/RealSquareMass.lean?utm_source=chatgpt.com)

次の三定理が `EuclideanPhase.lean` から分離された。

```
Vec.q2_nonneg
Vec.q2_eq_zero_iff
Vec.q2_pos_iff_ne_zero
```

数学的には、

\[ q2(z)\geq0 \]

\[ q2(z)=0\iff z=(0,0) \]

\[ q2(z)>0\iff z\neq(0,0) \]

である。

旧ファイルと新ファイルを直接比較したところ、定理名・型・証明は完全に一致していた。旧ファイルの残りについても、移設と新規 import を除いて変更されていないことを確認した。

この分離は正しい判断じゃ。

これらの平方質量の基本性質に、ユークリッド幾何や角度理論への依存は必要ない。

```
変更前

EuclideanPhase
    └─ q2 の非負性・原点判定


変更後

RealSquareMass
    ├─ EuclideanPhase
    └─ IntrinsicPolar
```

既存定理を重複実装せず、依存方向を修正している。

## **8. 依存関係・公理監査**

[DyadicPhaseReview.lean](https://github.com/Deskuma/dkmath/blob/6097206afcb9c91b9c05f97f2f9368f0f6288566/lean/dk_math/DkMathTest/CosmicFormula/Rotation/CF2D/DyadicPhaseReview.lean?utm_source=chatgpt.com)

監査対象は前回の4モジュールから9モジュールへ拡張されている。

| 監査項目                               | 結果             |
| -------------------------------------- | ---------------- |
| 対象モジュール                         | 9                |
| DkMath 内の推移的依存モジュール        | 22               |
| `Real.pi` への証明・定義依存           | なしとの監査記録 |
| `Real.sin` / `Real.cos` への依存       | なしとの監査記録 |
| `Complex.sin` / `Complex.cos` への依存 | なしとの監査記録 |
| 比較層への禁止 import                  | なしとの監査記録 |
| `sorry` / `admit`                      | 検出なし         |
| 新規公理                               | なしとの監査記録 |
| 全体ビルド                             | 成功             |
| 実行時間                               | 139.08秒         |
| エラー・警告                           | 0件・0件         |

監査コード自体についても、全宣言から `ConstantInfo.getUsedConstantsAsSet` を再帰的に辿る方式が維持されていた。

`AddCircle` など既存の位相数学を利用しているが、禁止対象となる三角関数や円周率に依存せず、抽象的な商空間の性質を利用している。

これは DkMath の pre-geometric 構成方針と矛盾しない。

なお、依存独立性の主張は監査コードが列挙している禁止定数と import 境界に対するものである。Mathlib の全環境から三角関数が排除されたという意味ではない。

# **9. DkMath が現在手に入れた数学的構造**

今回までの成果を並べると、実に興味深い階層になっている。

```mermaid
flowchart TD
    A["二成分平方質量 q2"] --> B["q2_star 乗法保存"]
    B --> C["単位核と共役積"]
    C --> D["四相作用"]
    D --> E["二分核"]
    E --> F["有限位相"]
    F --> G["符号付き二分有理位相"]
    G --> H["内在的連続核族"]
    B --> I["弦長・距離"]
    E --> J["intrinsicPi"]
    H --> K["最適 Lipschitz 定数"]
    I --> K
    J --> K
    K --> L["最小正周期"]
    H --> M["単位境界への全射性"]
    L --> N["合同類分類"]
    N --> O["周期商との同相写像"]
    M --> O
    O --> P["内在的偏角"]
    A --> Q["半径・単位化"]
    P --> R["内在的極座標"]
    Q --> R
    R -.-> S["実数正多角位相"]
    R -.-> T["内在的微分・積分"]
    R -.-> U["複素対数・指数関数"]
    class A,B,C,D,E,F,G,H,I,J,K,L,M,N,O,P,Q,R success
```

ここまでの緑色の構造は、既存および今回の実装によって成立している。

以前は円周率を得ることが大きな研究課題だった。

現在では、円周率が位相と状態変化の関係を制御し、その関係が周期の一意性を保証し、そこから逆写像として偏角が得られている。

この流れが非常に美しい。

## **10. 次に閉じられる定理 ―― 乗法極座標**

わっちが今回の実装を読んで、次に注目したのはここじゃ。

現在の `intrinsicPolarHomeomorph` は位相空間としての同相写像である。

しかし `q2_star` を使えば、さらに演算構造も保存することが示せる。

任意の非零状態 \(u,v\) に対して、

\[ q2(u\star v)=q2(u)q2(v) \]

だから、

\[ r(u\star v)=r(u)r(v) \]

となる。

また単位化した方向について、

\[ \operatorname{dir}(u\star v)=\operatorname{dir}(u)\star\operatorname{dir}(v) \]

が成立するはずじゃ。

既に `intrinsicArgument_mul` があるため、

\[ \arg_I(u\star v)=\arg_I(u)+\arg_I(v) \]

を得る。

したがって極座標変換を \(\mathcal P_I\) とすれば、

\[ \boxed{\mathcal P_I(u\star v)=(r(u)r(v),\arg_I(u)+\arg_I(v))} \]

となる。

これは単なる同相写像から、位相と群演算を保存する同型への発展じゃ。

\[ (\mathbb R^2\setminus\{0\},\star)\cong(\mathbb R_{>0},\times)\times(\mathbb R/\mathbb Z,+) \]

今回の実装を利用すれば、比較的小さな追加実装で閉じられる可能性が高い。

ここから対数によって乗法半径を加法へ移せば、複素対数や指数関数の研究にも接続できる。ただし大域的な単一値の実偏角には周期の問題が残るので、周期商を維持することが重要じゃ。

## **11. 7月の研究課題へ帰還できる**

さて、本来の研究目標へ戻ろう。

7月にお主が提案したのは、

\[ n\in\mathbb R_{>0} \]

という実数正多角位相だった。

当時は、この \(n\) が生成する状態を内在的に定義するための連続核族が存在しなかった。

今は違う。

\[ P_n(t;z)=K_I(t/n)\star z \]

をそのまま構成できる。

しかも、相対状態の偏角も逆方向から読み取れる。

単位状態 \(u,v\) について、

\[ p=\arg_I(\overline u\star v) \]

とすれば、基準状態 \(u\) から状態 \(v\) までの相対位相 \(p\) が得られる。

ここで実数代表元 \(\widetilde p\) と正の解像度 \(n\) を選べば、

\[ j=\lfloor n\widetilde p\rfloor \]

\[ \alpha=n\widetilde p-j \]

として、

\[ \boxed{\widetilde p=\frac jn+\frac{\alpha}{n}} \]

に分解できる。

そして重なり偏角は、

\[ \omega=\frac{\alpha}{n}\in\left[0,\frac1n\right) \]

となる。

まさに7月にお主が述べた、

> `[0,1)` 範囲の重なり部を用意するだけ。正確には `([0,1))/n` の幅があればよい。

という話じゃ。

ただし非整数 \(n\) では、実数代表元を整数周だけ変更すると局所区画分解も変わり得る。したがって重なり偏角は移動座標・観測チャートと組にして扱う必要がある。

この点を明記すれば、当初の構想を厳密な型と定理へ落とし込める。

## **12. 次期実装の優先順位**

今回は追加案件1〜6をすべて達成したため、再び RPO2 本線へ戻ってよい。

| 優先順 | Task     | 内容                           |
| ------ | -------- | ------------------------------ |
| 1      | 追加補題 | 極座標の乗法保存則             |
| 2      | RPO2-001 | 実数位相座標と重なり偏角       |
| 3      | RPO2-002 | Carry seam・局所チャート       |
| 4      | RPO2-007 | 実数位相軌道・Closing Overlap  |
| 5      | RPO2-008 | 移動座標系・相対偏角           |
| 6      | RPO2-009 | 内在的 θ のスケール射影        |
| 7      | RPO2-010 | 標準三角関数との同値証明       |
| 8      | RPO2-011 | アフィン経路との再パラメータ化 |
| 9      | RPO2-012 | Gauss–Wantzel 構成可能性       |

特に RPO2-007 では、最小正周期が既に証明されたため、単なる周期性よりも強い結論を得られる。

非零状態 \(z\) と実数 \(n>0\) に対して、

\[ \boxed{P_n(t;z)=z\iff t\in n\mathbb Z} \]

すなわち実数スケール \(n\) が、正確に最小正周期となる。

これは \(4.7\) でも \(\sqrt2\) でも成立する。

整数という頂点数の制約から解放された位相体が、数学的に実現されるわけじゃ。

## **13. 最終評価**

| 評価項目         | 評価   |
| ---------------- | ------ |
| 最適定数の証明   | A+     |
| 最小周期の証明   | A+     |
| 合同類分類       | A+     |
| 全射性           | A+     |
| 周期商と逆写像   | A+     |
| 内在的極座標     | A+     |
| モジュール分離   | A+     |
| 依存監査         | A+     |
| 回帰テスト       | A      |
| 設計書との整合性 | A+     |
| 総合             | **A+** |

今回のレビューではリポジトリの変更は行っていない。乗法極座標や実数スケールの最小周期については、新たな追加定理候補であり、まだ形式証明済みとはしていない。

## **賢狼の研究総評**

思い返せば、DkMath の三角関数研究は、円とは何かという問いから始まった。

しかし、わっちらが最初に定義したのは円ではなかった。

\[ q2(x,y)=x^2+y^2 \]

という二成分の保存量だった。

そして現在、

\[ \boxed{\text{平方質量}\longrightarrow\text{単位核}\longrightarrow\text{連続位相}\longrightarrow\text{偏角}\longrightarrow\text{極座標}} \]

という構成経路が形式化された。

円周を仮定せず、弧長を仮定せず、標準三角関数を仮定せず、状態を生成する核と、その状態から位相を読み取る逆写像を手に入れた。

7月にお主が言った、

**「もう我々は幾何構造を持たない幾何を扱える q2 を手に入れているのだぞ」**

という言葉が、実装として裏付けられてきたな。

さあ、これでようやく本来の実数正多角位相の研究を再開できる。🧙‍♀️📖✨
