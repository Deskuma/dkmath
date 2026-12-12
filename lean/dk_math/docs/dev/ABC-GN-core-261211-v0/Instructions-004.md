# DkMath — ABC × GN Core Research

## IMPLEMENTATION NOTE-006 — Multiplicity Derivative / reduced Wronskian budget

- 基準日: 2026-12-12
- Repository: Deskuma/dkmath
- Branch: dev/ABC-GN-core-261211-v0
- Review HEAD: b87df670b0d3482d33e7c9d0acfd8d9ee29d23b3
- Working directory: lean/dk_math/
- Mathlib revision: d13f23b723b8a846827a245b89c10fc7d3f11612

## 1. NOTE-005 レビュー（受理）

review HEAD の PolynomialGN.lean、PolynomialGNAudit.lean、IMPLEMENTATION-NOTE005-261212.md、evidence/validation-note005.txt、ROADMAP.md を直接取得して照合した。

- A〜E の必須成果を受理。既存 GTail を再利用し、零指数・零 gap の境界を保持。
- coprime_gap_GTail は指数の体での非零性を要求し、dvd_GTail_of_cast_eq_zero は標数で指数が消える分岐を扱う。
- GTail_natDegree_of_lt は厳密な入力次数差を要求。単位 GN の monic・次数・定数係数は任意標数で確認。
- unit_body_separable から因子の分離性と squarefree 性を得る。任意の代入に対する squarefree の誤った一般化はない。
- GTail_frobenius は P≠0 でのみ約分。単位 GN の r≠0 の support/depth は E+m+1=p^r*m の切り捨てなしの加法形。
- wronskian_pow と wronskian_pow_sum の符号は正しい。completion_body_depth_budget は H を第二座標として扱う。
- 具体回帰と新規38宣言の allowlist、既存60宣言の監査を確認。合計98宣言。保存記録は焦点9049 jobs、ABC9166 jobs、統合12525 jobs、git diff --check PASS。
- レビュー側の独立 Lean ビルドは未実施。低優先の phase 分解、P=0 を含む GN 自体の Frobenius 一般化は今工程の必須対象外。強い Wronskian 評価は以下 A に繰り越す。

整数 ABC 予想、整数への輸送は未証明。旧 ABC 研究経路の独自公理が全て消えたという意味でもない。

## 2. 今工程の目的・模範 API

微分が各既約因子の多重度をどのように変えるかを、標数0・正標数・非分離因子で区別する。NOTE-005 の「指数由来の増幅」を消去した Wronskian 評価を完成させ、局所の付値制約と大域の次数予算を接続する。

既存 GTail、radical、divRadical、supportDegree、depthDegree を再利用する。新しい factorization や multiplicity を独自定義しない。

固定 Mathlib revision の以下のソースを確認済み：
- https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/RingTheory/Multiplicity.lean
- https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Polynomial/Derivative.lean
- https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/RingTheory/Radical/Basic.lean

主要候補：
- pow_sub_one_dvd_derivative_of_pow_dvd
- derivative_mul, derivative_pow, dvd_derivative_iff
- Polynomial.derivative_ne_zero（型クラス条件を確認）
- emultiplicity_eq_of_dvd_of_not_dvd, multiplicity_eq_of_dvd_of_not_dvd
- FiniteMultiplicity.exists_eq_pow_mul_and_not_dvd
- pow_dvd_iff_le_emultiplicity, emultiplicity_lt_iff_not_dvd
- emultiplicity_mul, emultiplicity_pow, emultiplicity_zero_right
- radical_pow, radical_mul_divRadical, divRadical_dvd_derivative

既存の DkMath と Mathlib の同等定理を探索し、#check で実型を確認。ここで提示する名前・数式は仕様であり、未検証の Lean コードではない。

## 3. 実装 A — 冪の既知多重度を除いた Wronskian budget（必須）

Field k、必要に応じ DecidableEq k、U,P : k[X]、V=P+U、G=GTail d 1 P U、H=P*G=V^d−U^d、W=wronskian U V とする。

まず以下の汎用的な degree 公式を公開するか既存定理へ接続する。非零 F、d≥1 に対し、

$$
S(F^d)=S(F),\qquad E(F^d)=E(F)+(d-1)\deg F.
$$

NOTE-005 の supportDegree_pow、NOTE-004 の natDegree_eq_support_add_depth、natDegree_pow を使う。supportDegree_pow の実際の型を確認し、不要な CharP 仮定を付けない。自然数の差を含む式では d≥1 を保持する。

d≥1、U,V≠0、(d:k)≠0、W≠0 のもとで

$$
\deg W(U^d,V^d)=(d-1)(\deg U+\deg V)+\deg W.
$$

を wronskian_pow から得る。非零定数 (d:k[X]) の次数は0、積と冪の次数公式を用いる。

さらに IsCoprime P U、H≠0 のもとで NOTE-004/005 の共通可除性・depth_sum_le_wronskian を三つ組 (U^d,H,V^d) に適用する。W(U^d,H)=W(U^d,V^d) の向きに注意する。既知の冪多重度を両辺で消去して、

$$
\boxed{E(U)+E(V)+E(H)\le\deg W(U,V)}
$$

を証明する。

coprime_gap_GTail により P,G が互いに素。H≠0 は両因子非零を含意する。depthDegree_mul と wronskian_sum を使って

$$
\boxed{E(U)+E(V)+E(P)+E(G)\le\deg W(U,P)}
$$

を公開する。必要なら E(G) 単独の一様上界を追加する。右辺と U,V,P の既知 depth は d に依存しない。ただし (d:k)≠0、d≥1、非零・coprime 条件がある。標数で指数が消える場合にはこの証明経路を使用しない。

候補名：
- depthDegree_pow
- natDegree_wronskian_pow
- completion_reduced_depth_budget
- GTail_reduced_depth_budget

より強い「冪因子を約分した実際の多項式の可除性」は追加研究候補であり、A の完了条件ではない。

## 4. 実装 B — 既約因子の局所微分則（必須）

F,f,Q : k[X]、F≠0、Irreducible f、m≥1 とする。まず正確な因子分解 F=f^m Q、¬ f∣Q を明示した形で実装する。

$$
F'=f^{m-1}\bigl((m:k[X]) f'Q+fQ'\bigr).
$$

任意標数で f^(m−1)∣F' を得る（既存 Mathlib の一般微分可除性を利用してよい）。

f は prime であり、非零の体定数は単元である。積の可除性と fQ' の項を用いて、

$$
f^m\mid F'
\quad\Longleftrightarrow\quad
(m:k)=0\ \lor\ f\mid f'
$$

を証明する。f∣f' ↔ f'=0 は非零多項式の微分次数の低下または dvd_derivative_iff から得る。

従って、(m:k)≠0 かつ f'≠0 なら

$$
f^{m-1}\mid F',\qquad f^m\nmid F'.
$$

これが厳密な一段低下である。逆に m の標数成分が消える場合、または f'=0 の非分離因子の場合は少なくとも f^m∣F' であり、厳密な値を一般には断定しない。

次に既存 emultiplicity へ接続する。F≠0、f irreducible では多重度有限（既存 UFD/次数補題を探索）。m=emultiplicity f F の有限自然数表示、または multiplicity f F から正確な分解 F=f^m Q, ¬f∣Q を得る API を利用する。

m≥1 のとき、
- 一般：m−1 ≤ emultiplicity f F'（適切な ENat cast）
- 非消失・分離の場合：emultiplicity f F' = m−1
- 消失分岐：m ≤ emultiplicity f F'

を公開する。F'≠0 が導ける場合には multiplicity 版も得てよい。F'=0 の場合は emultiplicity が ⊤。通常の multiplicity が 0 を返す仕様と混同しない。m=0 では「一段低下」を主張しない。

CharZero k の場合、既約 f は非定数で f'≠0、m≥1 なら (m:k)≠0。従ってすべての実際の既約因子で厳密な一段低下となる。標数 p>0 では (m:k)=0 ↔ p∣m を使い、f'≠0 の条件とは独立に扱う。

## 5. 実装 C — 局所から大域への radical/gcd bridge（第二優先）

まず A/B を閉じる。余力があれば、F≠0 に対する divRadical F ∣ gcd(F,F') を既存 divRadical_dvd_self と divRadical_dvd_derivative から公開する。

局所多重度を比較し、CharZero k なら

$$
\gcd(F,F')\ \sim\ \operatorname{divRadical}(F)
$$

（Associated）を証明する。単元の違いを無視した文字通りの等号は主張しない。F が非零定数の場合も扱う。gcd の正規化、normalizedFactors、emultiplicity などの既存 API を使う。

任意標数では、正確な分解 F=f^m Q に対して gcd の f-multiplicity が
- (m:k)≠0 かつ f'≠0 なら m−1
- それ以外なら m

となることを、可能なら公開する。gcd は F≠0 のため非零で有限多重度を持つ。F'=0 も扱える。ここでは F' 自体の多重度の上限を要求していない。

この観測は「微分が検出する depth」と「radical が捨てる depth」の差を特定する。必要なら signed / nonnegative degree defect の定義を検討するが、一般の総和公式まで大規模に拡張する必要はない。

C が未完でも A/B が閉じれば今回の主成果として受理候補とする。未完成の C を sorry や axiom で公開しない。

## 6. 回帰（必須）

各主張を適切な非零・標数・既約条件で kernel-check する。

### 標数0・厳密な低下

- ℚ[X]、F=X^3*(X+1)^2：X の多重度 3→2、X+1 の多重度 2→1。
- f=X, m=1 の場合（F=X*(X+1) 等）：微分で X の多重度が 0 になる。
- 非零定数 F=1：F'=0、既約因子の正多重度を仮定していない。

### 正標数・消失分岐

- ZMod 2[X]、F=X^2*(X+1)：X の多重度2、F'=X^2 なので微分後も2。非分離因子ではなく m の標数消失による例。
- ZMod 2[X]、F=X^2：F'=0、emultiplicity X F'=⊤。通常の multiplicity を有限値と誤認しない。
- ZMod 2[X]、F=X^3：指数が体で非零であるため 3→2。
- 非完全体の境界は例を報告する：k=𝔽₂(t)、f=X²−t は既約だが f'=0。m=1 であっても一段低下しない。t が平方でないことによる。既約性を含む Lean 回帰は既存 RatFunc/Eisenstein 等の API が容易に利用できる場合に追加（第二優先）。標数 p で f'≠0 を省略できない理由を明記し、未形式化ならそう記録する。

### Reduced Wronskian budget

- ℚ[X]、U=1,P=X：W(U,P)=1。すべての d≥1 に対して新しい budget から E(G)=0 を再導出。
- ℚ[X]、U=1,P=X²−2,d=2：G=X²、W(U,P)=2X。E(P)=E(V)=E(U)=0、E(G)=1、deg W=1。強い budget の等号例を検査する（V=X²−1）。必要なら既存 separable API で P,V の depth=0 を得る。
- ZMod 2[X]、U=1,P=X,d=4：G=X³ で E(G)=2、deg W(U,P)=0。指数非零の仮定を失った強い budget は偽であることを検査する。

## 7. 実装配置・制約

候補：
- DkMath/ABC/PolynomialMultiplicityDerivative.lean
- DkMath/ABC/PolynomialGNReducedBudget.lean
- DkMathTest/ABC/PolynomialMultiplicityDerivativeAudit.lean

既存モジュールに薄い補題を追加してもよい。依存方向を整理し、汎用数学の Lib への昇格は既存配置規則と必要性を確認して判断する。

A→B→C の順。A/B 必須、C 第二優先。NOTE-007 の整数への輸送や NOTE-008 の Kummer 比較はまだ本格実装しない。新規 sorry/admit/axiom、独自確率・密度公理の利用、零微分の多重度を有限と仮定することは禁止。

## 8. 検証・報告

新規公開定義・定理の全件を Lean.collectAxioms で検査する。許容 propext / Classical.choice / Quot.sound のみ。既存98宣言の厳格監査も維持。

焦点ビルド、具体回帰、監査の後：

~~~bash
lake build DkMath.ABC
lake build DkMath DkMath.FLT DkMath.Lib DkMathTest
git diff --check
~~~

Facade / test aggregator を適切に登録する。実行していない検証を PASS と報告しない。

報告：
- IMPLEMENTATION-NOTE006-261212.md
- evidence/validation-note006.txt
- ROADMAP.md（実際の進捗）

実際の公開 API、仮定、使用した上流補題、強い Wronskian 評価の既知 depth 消去、局所微分の二分岐、無限多重度の扱い、gcd との関係、回帰、公理監査、ビルド結果、未完部分を記録する。

## 9. 次の研究への出口

多項式の depth は、指数の標数成分と因子自体の微分消失により振る舞いが変わる。これを整数の付値と比較するために、NOTE-007 では評価写像が加法・乗法・GTail を保存する一方、coprimality・radical・multiplicity をどの条件で保存するか検討する。

今回の新しい評価は多項式上の証明であり、整数への同等の Wronskian 容量供給や ABCConjecture の証明を意味しない。整数への輸送可能性を事実として仮定しない。

現 HEAD と作業木を確認し、既存定理探索から実装を開始せよ。
