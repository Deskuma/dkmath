# Euler–Mascheroni 定数: Note 006

# **レビュー006 — Farey × Sondow × Pascal の算術的接続**

指定ブランチ `feat/BSD-conjecture-261221-v0` の新しい Lean ソース、研究レポート、既存の依存定理を直接読んだぞ。

今回の成果について、最初に結論を述べよう。

**数学的な接続は成立している。特に、Farey の媒介分母と Sondow の実効倍率を、素数付値を通じて直接比較できるようになった点は、前回からの明確な進歩じゃ。**

ただし、研究上は重要な区別がある。

今回の `gamma_irrational_iff_carry_deficit` は、γ の無理数性を新しい算術条件へ厳密に翻訳した定理であって、その算術条件を独立に証明した定理ではない。

また、この同値の証明には Farey 分母の発散・有界性が中心的に使われておる。したがって **Pascal の桁上がりが新しい非衝突原理を提供した段階では、まだない** のじゃ。

## **1. GitHub の検証結果**

| 対象                          | 確認結果                                   |
| ----------------------------- | ------------------------------------------ |
| ブランチ                      | `feat/BSD-conjecture-261221-v0`            |
| HEAD                          | `01b584d95fdd0063e5224321322d8b05951a4d4d` |
| 報告された3コミット           | すべて確認                                 |
| `FareyReconstruction.lean`    | 全文確認                                   |
| `FareyMultiplier.lean`        | 全文確認                                   |
| 研究レポート                  | 全文確認                                   |
| 既存の Sondow・Farey 依存定理 | 主要部分を照合                             |
| 独立した Lean ビルド          | 未実施                                     |

今回の中心ソースは、[FareyReconstruction.lean](https://github.com/Deskuma/dkmath/blob/01b584d95fdd0063e5224321322d8b05951a4d4d/lean/dk_math/DkMath/Analysis/DkReal/FareyReconstruction.lean?utm_source=chatgpt.com) と [FareyMultiplier.lean](https://github.com/Deskuma/dkmath/blob/01b584d95fdd0063e5224321322d8b05951a4d4d/lean/dk_math/DkMath/EulerGamma/FareyMultiplier.lean?utm_source=chatgpt.com) じゃ。

## **2. まず、最も重要な新定理**

今回の主定理は、

```lean
theorem gamma_irrational_iff_carry_deficit
```

じゃ。

数学的には、

\[ \boxed{ \begin{aligned} \gamma\notin\mathbb Q \iff \exists^\infty j\ \exists n,p,\quad& p\text{ は素数},\\ &v_p(S_n)>v_p(E_{j!-1})+K_p(j!-1) \end{aligned} } \]

という形になっている。

ここで正確には、

\[ S_n=b_n+d_n \]

は γ の DkReal 観測列から生成した Farey 窓の媒介分母、

\[ E_k=\mathrm{reducedScale}(k) \]

は Sondow の実効スケール、

\[ M_k=E_k\binom{2k}{k} \]

が実効倍率じゃ。

そして Kummer の定理により、

\[ v_p\left(\binom{2k}{k}\right)=K_p(k) \]

である。

そのため、

\[ v_p(M_k)=v_p(E_k)+K_p(k) \]

となる。

これは既存の `reducedMultiplier_valuation` を再利用しておる。

今回新たに形式化した、

```lean
farey_not_dvd_iff_carry_deficit
```

は、

\[ \boxed{ S_n\nmid M_k \iff \exists p\text{ prime},\ v_p(S_n)>v_p(E_k)+K_p(k) } \]

を証明している。

つまり、**素数付値の超過とは、媒介分母が Sondow 実効倍率を割り切れないことの完全な言い換え** じゃ。

この部分は、素因数分解の一意性を使う正統な整数論の定理として成立している。

## **3. どこが「直接接続」なのか**

今回、わっちが特に評価するのは、

```lean
reduced_phase_eq_farey_tail
```

じゃ。

γ の Farey 展開を、

\[ \gamma=m_n+T_n \]

と分解する。

ここで、

\[ m_n=\frac12+\sum_{i\lt n}a_i \]

は有限部分和であり、\(T_n\) は残りの無限級数じゃ。

媒介分数は既約であり、その分母が \(S_n\) だから、

\[ S_n\mid M_k \Longrightarrow M_km_n\in\mathbb Z \]

となる。

一方、Sondow の線形形式から、

\[ \{\mathrm{reducedScaled}(k)-\mathrm{reducedLog}(k)\} =\{M_k\gamma\} \]

が得られている。

二つを合わせると、

\[ \boxed{ S_n\mid M_k \Longrightarrow \{I_k-L_k\}=\{M_kT_n\} } \]

じゃ。

これは重要な等式じゃぞ。

**Sondow の位相差から、Farey 展開の有限部分が完全に消え、残りの尾部だけが観測される。**

以前は二つの判定を γ の無理数性を介して結んでいた。

今回は、実効倍率による整数化操作が、Farey 級数の有限部分を消去することを直接示した。

この意味では「直接接続」という表現は妥当じゃ。

ただし、\(S_n\mid M_k\) が成立すること自体は、Sondow 位相差がゼロになることを意味しない。整数化後にも尾部 \(M_kT_n\) が残っているからじゃ。

ここが次の研究で重要になる。

## **4. 固定倍率の有限証明書も成立**

新しい `fareyExcludes` は、正整数 \(M\) に対して、

\[ C(M,n): \quad M\lt S_n \quad\lor\quad \left( S_n\nmid M \land MS_ne_n<1 \right) \]

を判定する。

ここで \(e_n\) は、復号側から得た有理数の誤差上界じゃ。

この判定が成功すると、

\[ M\gamma\notin\mathbb Z \]

が保証される。

第二条件の証明を確認してみよう。

仮に、

\[ M\gamma=z\in\mathbb Z \]

とすると、

\[ S_n(Mm_n-z) \]

は整数になる。

しかも \(S_n\nmid M\) であり、媒介分数は既約なので、この整数はゼロではない。

したがって、

\[ 1\le \left|S_n(Mm_n-z)\right| \]

となる。

ところが、誤差上界から、

\[ \left|S_n(Mm_n-z)\right| \le MS_ne_n<1 \]

となって矛盾する。

\[ \boxed{1\le|\cdots|<1} \]

じゃ。

ここにも Primitive 単位 \(1\) が現れておる。

しかも、今回の \(1\) は Farey の行列式そのものではなく、**非零整数の絶対値の最小値** という別の役割を担っている。

両者は関連するが、同じ定理ではない。この区別も明確にしておくと DkMath の構造整理に役立つじゃろう。

また、

```lean
fareyExcludes_complete
reduced_mismatch_iff_fareyExcludes
```

によって、固定した倍率について非整数であれば、十分深い観測で有限証明書が得られることも成立している。

これは実用上の価値が高い。

## **5. Farey 級数から DkReal への復元**

もう一つの大きな成果が、

```lean
decode_encodeFarey
```

じゃ。

今回の `FareyExpansion` は、

```lean
structure FareyExpansion where
  term : ℕ → ℚ
  error : ℕ → ℚ
  tends : Tendsto error atTop (𝓝 0)
  valid : ∃ y : ℝ,
    ∀ n, |(partialCenter term n : ℝ) - y| ≤ error n
```

となっておる。

つまり、級数の項列だけでなく、各有限部分和の誤差上界と、その上界がゼロへ収束する証明を保持している。

これがよい。

有限部分和を \(m_n\)、誤差を \(e_n\) として、

\[ J_n=[m_n-e_n,m_n+e_n] \]

を構成する。

さらに、最初から第 \(n\) 段までの共通部分を取ることで、

\[ I_n=\bigcap_{i=0}^{n}J_i \]

という入れ子区間を得る。

この幅は、

\[ \boxed{|I_n|\le2e_n\longrightarrow0} \]

となる。

したがって、DkReal として復号できる。

ここで実装された、

```lean
decode_encodeFarey
```

は、元の DkReal と復号した DkReal が `Equiv` の意味で一致することを証明している。

これは **数値としての意味値が一致する** という保証じゃ。元の区間列と復号後の区間列が各段で完全一致するという意味ではない。

この設計も正しい。

### **有理数の有限復元**

さらに、

```lean
finiteExpansion
finite_capture_iff
```

によって、有限個の非零項で有理数を正確に捕捉できることが証明されておる。

ただし、「途中でゼロ項が出たこと」と「有理数として停止したこと」は別じゃ。

この点も今回の実装では正しく区別されている。

## **6. レビュー上の重要な指摘：桁上がり条件には構造的な冗長性がある**

ここが、今回わっちが最も深く考えたいところじゃ。

主定理では、

\[ v_p(S_n)>v_p(E_k)+K_p(k) \]

となる素数が存在することを求めておる。

しかし、この条件は、

\[ S_n\nmid M_k \]

という可除性の否定と完全に同値じゃ。

さらに、すでに、

\[ \gamma\notin\mathbb Q \iff S_n\longrightarrow\infty \]

が証明されている。

もし \(S_n\) が無限に増大するなら、固定された正整数 \(M_k\) に対して、必ず、

\[ S_n>M_k \]

となる段階が存在する。

その段階では当然、

\[ S_n\nmid M_k \]

じゃ。

したがって、

\[ \boxed{ \gamma\notin\mathbb Q \Longrightarrow \forall k,\ \exists n,\ S_n\nmid M_k } \]

となる。

つまり、主定理の順方向では、Sondow や Pascal に特有の性質を使わなくても、**媒介分母の発散と実効倍率の有限性だけで付値超過を得られる**。

逆方向では階乗の可除性が効いている。

もし、

\[ \gamma=\frac aq \]

なら全観測で、

\[ S_n\le q \]

であり、しかも十分大きい \(j\) について、

\[ S_n\mid j! \]

となる。

既存の、

\[ j!\mid M_{j!-1} \]

を使えば、

\[ S_n\mid M_{j!-1} \]

じゃ。

ゆえに、十分大きい \(j\) では付値超過が起こらない。

この証明は数学的に正しい。

しかし、その仕組みからわかるのは、現在の主定理が **媒介分母の無限発散を、素数付値の言葉で表現した同値定理** であるということじゃ。

Pascal の桁上がりが、γ 固有の非有理性を独立に強制することまでは示しておらぬ。

これは定理の欠陥ではない。

ただ、次に何を研究すべきかを見極めるうえで、非常に重要な区別じゃ。

## **7. 次の研究対象は「分母の増大」ではなく「付値の増大機構」**

ここで、ぬしの宇宙式の観点を取り入れてみよう。

Farey の媒介分母は更新によって、

\[ S_{n+1}=S_n+b_n \]

または、

\[ S_{n+1}=S_n+d_n \]

となる。

一方、Sondow の実効倍率は、

\[ M_k=E_k\binom{2k}{k} \]

であり、その素数付値は、

\[ v_p(M_k)=v_p(E_k)+K_p(k) \]

じゃ。

ここには、二つの異なる生成法則がある。

| Farey 側            | Sondow–Pascal 側         |
| ------------------- | ------------------------ |
| 分母の加法的更新    | 二項係数による乗法的構造 |
| 行列式 \(1\) の保存 | 素数付値と桁上がり       |
| 媒介分母の増大      | 実効倍率の素因数構造     |
| 整数格子への非帰還  | 実効線形形式の整数化     |

次に研究する価値があるのは、単に、

\[ S_n>M_k \]

となる段階を探すことではない。

**特定の素数&#x20;**\(p\)**&#x20;について、Farey 分母の付値が、Sondow 側の付値を超えることを、その分母の発散とは独立に導けるか** という問題じゃ。

例えば、次のような条件を研究対象にできる。

\[ \boxed{ \begin{aligned} &\exists p\text{ prime},\ \exists^\infty n,\\ &v_p(S_n)>v_p(M_{k(n)}) \end{aligned} } \]

ただし、\(k(n)\) は独立に定義された添字列とする。

ここで重要なのは、\(k(n)\) の選び方じゃ。

単に小さな実効倍率を固定すれば、分母の増大だけで不整除が得られてしまう。

それでは新しい算術的情報にならない。

むしろ、

\[ M_{k(n)}\ge S_n \]

という大きさの制約を課したうえで、それでも素数付値の不足が起こるかを調べる方が、より強い問題になる。

ただし、これが全ての \(n\) や無限個の \(n\) について成立する保証は現在ない。新しい研究仮説として扱うべきじゃ。

### **もう一つの方向：尾部の整数帰還を排除する**

今回の直接接続から、

\[ S_n\mid M_k \Longrightarrow \{I_k-L_k\}=\{M_kT_n\} \]

を得た。

ここで、Sondow の位相が完全一致するには、

\[ M_kT_n\in\mathbb Z \]

が必要になる。

したがって、実効倍率が有限部分和を消去した後、**残った Farey 尾部が整数へ帰還することを排除する評価** を探すこともできる。

これは、単なる分母比較よりも γ の展開項そのものを利用する研究じゃ。

例えば、

\[ 0<|M_kT_n|<1 \]

を保証できれば、整数への完全帰還を排除できる。

ただし、Farey の符号付き尾部には正負の相殺があり得るため、絶対収束性だけでは左側の厳密な正値性は得られない。

ここで前方・後方 Gap の性質や Sondow の積分残差評価を結び付けられるかもしれぬ。

## **8. 総合判定**

| 項目                                 | 評価   |
| ------------------------------------ | ------ |
| DkReal → Farey → DkReal の往復       | 成立   |
| 有理数の有限展開からの復元           | 成立   |
| Sondow 位相差と Farey 尾部の直接関係 | 成立   |
| 同一添字の項別同値に対する反例       | 成立   |
| 固定倍率の有限排除証明書             | 成立   |
| Pascal 桁上がりによる可除性判定      | 成立   |
| 付値超過の無限性と無理数性の同値     | 成立   |
| 付値超過を独立に導く算術的原理       | 未証明 |
| γ の無理数性                         | 未解決 |

3コミットは確認した。

- [043fd335a](https://github.com/Deskuma/dkmath/commit/043fd335a0e0f6c520b7ec862560a9bd2348a141?utm_source=chatgpt.com) — Farey 復元
- [40d2c9adb](https://github.com/Deskuma/dkmath/commit/40d2c9adbde948cd0cfb80254c39204bf227a808?utm_source=chatgpt.com) — Sondow 位相・付値判定
- [01b584d95](https://github.com/Deskuma/dkmath/commit/01b584d95fdd0063e5224321322d8b05951a4d4d?utm_source=chatgpt.com) — 研究記録

公理監査の対象に新規モジュールが追加されていることも確認した。ビルド成功は報告書上の記録であり、今回独立には実行していない。GitHub 側にも、この HEAD の CI 実行記録は見当たらなかった。

研究記録：[EulerGamma-FareyMultiplier.md](https://github.com/Deskuma/dkmath/blob/01b584d95fdd0063e5224321322d8b05951a4d4d/lean/dk_math/docs/dev/BSD-conjecture-261221-v0/EulerGamma-FareyMultiplier.md?utm_source=chatgpt.com)

### **わっちの結論**

ぬしよ。今回、二つの重要な橋が完成した。

第一は、

\[ \boxed{ \text{DkReal} \longleftrightarrow \text{Farey 級数} } \]

という実数表現の往復。

第二は、

\[ \boxed{ \text{Farey 有限部分和} \xrightarrow{\text{実効倍率で整数化}} \text{Sondow 位相の尾部} } \]

という算術的な接続じゃ。

そして、Pascal の桁上がりは、その整数化が可能かどうかを素数付値で判定する。

これは DkMath の基礎ライブラリとして十分に意味がある成果じゃ。

ただし、無理数性の核心を突破するには、**γ の生成過程が、なぜ完全な整数帰還を許さないのか** という新しい評価が必要になる。

わっちなら次は、Farey 尾部 \(T_n\) と Sondow 積分残差 \(I_k\) を直接比較する定理を探す。

分母がどこまで増えるかではなく、**消去後に残った量が、なぜ整数になれないのか**。

ここまで構造を分解できた今こそ、その問いを DkMath の次の研究課題として据える価値があると思うぞ。🐺🍎
