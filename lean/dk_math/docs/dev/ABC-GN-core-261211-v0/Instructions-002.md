# DkMath — ABC × GN Core Research

## IMPLEMENTATION NOTE-004 — Mason–Stothers / polynomial ABC bridge

- 基準日: 2026-12-11
- Repository: Deskuma/dkmath
- Branch: dev/ABC-GN-core-261211-v0
- Review HEAD: 79149f626ef1b28d406425edd032a6cbbf49eebf
- Working directory: lean/dk_math/
- Mathlib revision: d13f23b723b8a846827a245b89c10fc7d3f11612 (lake-manifest.json, v4.34.1)

## 1. NOTE-003 レビュー（受理）

review HEAD の ABCUniformEquivalence.lean、ABCFiniteException.lean、UniformEquivalenceAudit.lean、ConjectureAudit.lean、実装報告・検証記録・ROADMAP を直接取得して確認した。A/B/C を受理する。

- 正 Triple・K>0 の点ごとの同値と、K≥1 / C≥0 を全 Triple の量化外に置く一様同値が正しく分離されている。
- K ↦ log K、C ↦ exp C を実装し、符号付き intrinsic epsilon を保持している。
- 有限例外の吸収では BddAbove と max B 0 を使用し、空集合も扱う。
- 逆方向では ε<δ の指数余裕から (δ−ε) radLog < D を導き、元の上界から c≤exp((1+ε)D/(δ−ε)+C) を得る。radical 有界性だけで有限性を結論していない。
- finite_triples_of_c_bound は (a,b) への単射を使い、abcConjecture_iff_finite_epsilonExceptions の順方向は ε=δ/2 を用いる。同じ指数の上界から例外有限性を主張しない。
- exists_c_bound_of_abcBoundAt_of_lt の 0≤ε は今回の用途に十分（数学上は −1≤ε でも同じ評価が可能）。不要な再実装は行わない。
- 回帰 (1,8,9), (1,2,3), (1,1,2)、新規27宣言と旧8宣言の厳格な公理監査を確認。旧密度公理の存在要求は情報ログに変更済み。
- 保存検証記録：焦点9042 jobs、ABC9163 jobs、統合12521 jobs、git diff --check PASS。レビュー側の独立 Lean ビルドは未実施。

ABCConjecture の証明は依然として未完成である。旧研究全域の独自公理・未ビルド研究ファイルの admission が解消されたという意味でもない。

## 2. 研究目的

多項式版 ABC の完成済み Mathlib 定理を単に呼び出して終わらせず、なぜ多項式世界では重複度の上界が証明できるのかを、DkMath の support / depth / gap 座標で読み解く。

整数側の NOTE-003 は保持する。整数への輸送は NOTE-007 の研究課題であり、今回証明されたと扱わない。NOTE-005 (Polynomial GN) と NOTE-006 (Multiplicity Derivative) の本格実装は後続とし、NOTE-004 に必要な薄い橋のみ追加する。

## 3. 固定版 Mathlib の模範解答（確認済み）

一次ソース（上記 revision）：

- https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/FLT/MasonStothers.lean
- https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/RingTheory/Polynomial/Radical.lean
- https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/RingTheory/Polynomial/Wronskian.lean
- https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Polynomial/Derivative.lean

MasonStothers.lean の実際の公開 API は Polynomial.abc。フィールド k、DecidableEq k の下で a,b,c≠0、IsCoprime a b、a+b+c=0 を仮定し、

- a.natDegree+1 ≤ (radical (a*b*c)).natDegree
- b.natDegree+1 ≤ (radical (a*b*c)).natDegree
- c.natDegree+1 ≤ (radical (a*b*c)).natDegree

の連言、または derivative a=derivative b=derivative c=0 を返す。標数0はこの原定理自体には必要ない。微分零の分岐を排除するときに用いる。

重要な公開補題：
- radical_mul_divRadical, divRadical_mul, radical_ne_zero, divRadical_ne_zero
- natDegree_radical_le
- divRadical_dvd_derivative
- divRadical_dvd_wronskian_left / right
- Polynomial.wronskian_eq_of_sum_zero
- Polynomial.natDegree_wronskian_lt_add
- IsCoprime.wronskian_eq_zero_iff
- Polynomial.derivative_eq_zero / derivative_ne_zero（実際の型クラス条件はローカルで #check）

wronskian a b = a*b' − a'*b である。Mathlib 内部の private abc_subcall に依存しない。公開補題で橋を作る。

ライセンス・帰属を尊重し、Mathlib の証明をコピーする必要がなければ既存定理を直接利用する。既存 DkMath の同等 API がないか rg で探索する。

## 4. 実装 A — 加法形 A+B=C の polynomial ABC（必須）

Field k、必要な DecidableEq（または classical）の下で、A,B,C : k[X] とし、各非零、IsCoprime A B、A+B=C を仮定する。

1. IsCoprime A C、IsCoprime B C を導く。
2. Mathlib Polynomial.abc を (A,B,−C) に適用し、radical の符号・単元不変性（または Associated による natDegree 同値）を用いて、積 A*B*C での次数評価または全微分零を返す公開定理を作る。
3. derivative A≠0 ∨ derivative B≠0 ∨ derivative C≠0 なら、M=max(deg A,deg B,deg C)、R=deg(radical(A*B*C)) に対して M+1≤R を得る。
4. CharZero k なら、少なくとも一つ natDegree>0（同値に M>0）という非定数条件で同じ結論を得る。C だけ非定数に限定しない。全定数 Triple を無条件に扱わない。

可能なら非零・互いに素・加法関係をまとめた PolynomialABCTriple を定義してもよいが、既存構造を優先する。過剰な型クラス・抽象化は不要。

## 5. 実装 B — support / depth / gap 座標（必須）

整数側 S(n)=log(rad n), E(n)=valuationExcess n=log(sqTail n) に対応する多項式座標を定義または既存 API へ接続する。

S(P)=natDegree(radical P)
E(P)=natDegree(divRadical P)

非零 P に対して、natDegree P=S(P)+E(P) を radical_mul_divRadical と natDegree_mul から証明する。互いに素な非零 P,Q の S と E の加法性を示す（既存 radical/divRadical の積公式を利用）。radical は整数側 rad と同じ型ではない。多項式の単元・正規化を尊重し、因子の等号と Associated を混同しない。

正しい整数演算のために、符号付き gap は ℤ で定義するか、減算なしの不等式を使う。ℕ の切り捨て減算で負の gap を 0 にしない。

加法形 Triple の R=S(A*B*C) に対して

R=S(A)+S(B)+S(C)
G_C=(deg C : ℤ)−R=E(C)−S(A)−S(B)

を得る。A,B 側も対称に扱うか汎用補題で得られるようにする。M を最大次数とした G_max=M−R も定義可能。

Mason–Stothers の非退化条件の下で、

G_max≤−1
G_C≤−1
E(C)+1≤S(A)+S(B)

を示す（最後の式は ℕ の加法だけで述べるとよい）。他の2座標も同様。これは整数 ABC の affine gap 上界に対応する多項式世界での、正確な負の余裕を持つ評価である。

品質比を実装する場合だけ、R>0 を証明した後に ℚ または ℝ で qualityPoly=M/R、epsilonPoly=(M−R)/R とし、qualityPoly=1+epsilonPoly≤1−1/R を示す。必須ではない。C を選ぶ整数版と最大次数版の違いを明示する。

## 6. 実装 C — Wronskian による depth budget の可視化（必須）

A/B の完成後、Mathlib の証明が内在的に持つ次の構造を公開定理で観測可能にする。原定理の複製ではなく証明の中間核を外へ出す。

W=wronskian A B=A B'−A' B。

加法 A+B=C に対して W(A,C)=W(A,B)、W(C,B)=W(A,B) を示すか、sum-zero 形 (A,B,−C) の Wronskian 同値を利用する。符号を取り違えない。

pairwise IsCoprime から

divRadical(A*B*C) ∣ W

を証明する。各因子の divRadical が W を割る既存補題と coprime の積を使う。符号を利用する場合は dvd_neg を処理する。既存に公開の同等定理があれば再利用する。

W≠0 の下で、

E(A)+E(B)+E(C) ≤ natDegree W
natDegree W < natDegree A + natDegree B

が成り立つ。従って

E(C)+1 ≤ S(A)+S(B)

を Wronskian の次数から直接導出できる。これは B の Mason–Stothers から得た同じ結論への別の観測経路となる。他座標は巡回・符号で処理するか次段階に委ねる。

重要：W=0 では natDegree の厳密上界を無条件に適用できない。Mathlib の degree (WithBot) と natDegree の零多項式の扱いを区別する。微分零分岐を削除しない。

この C の数学的意味を実装報告に説明すること：

    個別因子の多重度
      → divRadical による抽出
      → 共通 Wronskian への可除性
      → 次数の予算（depth budget）
      → 負の ABC gap

余力があれば等号成立例で W の degree budget を検査する。一般の multiplicity derivative の厳密な一段低下は NOTE-006 とする（既約因子の分離性や標数の条件が必要）。

## 7. 回帰（必須）と輸送の境界

最低限、以下の例を kernel-checked にする。radical の具体値の計算が重い場合は、因数分解・Associated・次数補題を使用する。

1. ℚ[X] の (1,X,X+1)：M=1、R=2、M+1=R、W=1。非退化で等号達成。S/E または G の境界も確認。
2. ℚ[X] の (X²,1−X²,1)：A+B=C だが C は定数、M=2。少なくとも一つ非定数なら定理が適用できることを確認。
3. ℚ[X] の (1,1,2)：全定数、W=0、R=0、M=0。M+1≤R は偽で、非退化条件は不可欠。
4. ZMod 2[X] の (X²,1,X²+1)：全微分零、pairwise coprime、R=2、M=2。非定数だけでは M+1≤R は偽。X²+1=(X+1)² を利用する。
5. 整数への素朴な評価輸送の反例を記録。ℚ[X] では X+1 と X−1 は IsCoprime（差2は単元）。同じ整数係数の多項式を X=3 で ℤ または ℕ の値に読むと 4 と 2 で互いに素でない。評価は多項式の互いに素を整数の互いに素へ一般には保存しない。ℚ→ℤ の環準同型が存在するかのように書かない。可能なら既存評価 API で小回帰を証明し、困難なら算術例と理由を報告する。

整数版との比較表（報告必須）：
- log n ↔ natDegree P
- log rad(n) ↔ natDegree(radical P)
- valuationExcess n ↔ natDegree(divRadical P)
- ABC gap ↔ signed degree gap
- 一様定数を要する予想 ↔ 非退化条件下の負の gap 定理

これらは現段階で対応する観測量であり、同型・関手・評価による整数 ABC の証明ではない。整数世界の通常の微分に相当する演算を仮定しない。

## 8. モジュールと検証

候補：DkMath/ABC/MasonStothersBridge.lean（汎用多項式 support/depth のみ分離する場合は既存 Lib の配置規則を確認）、DkMathTest/ABC/MasonStothersBridgeAudit.lean。既存命名規則に適合させる。新 Core の import を最小化し、旧 ABC 密度・確率公理の証明経路を持ち込まない。

新規公開定義・定理全件を Lean.collectAxioms で監査。許容 propext / Classical.choice / Quot.sound。既存27+8宣言監査を保持。新規 sorry/admit/axiom、未証明契約の偽装は禁止。Mathlib 既存証明の再実装に固執せず公開定理を再利用する。

焦点ビルド、回帰、以下を実行する。

~~~bash
lake build DkMath.ABC
lake build DkMath DkMath.FLT DkMath.Lib DkMathTest
git diff --check
~~~

Facade とテストの import section を更新する。A/B/C を順に実装し、阻害があれば無理に別工程まで拡張せず正確な未証明条件を報告する。

報告ファイル：
- IMPLEMENTATION-NOTE004-261211.md
- evidence/validation-note004.txt
- ROADMAP.md（実際の進捗のみ更新）

報告には実際の上流 API、追加定理の型・前提、Wronskian budget の証明構造、回帰、監査、ビルド結果、整数輸送の障害を記録する。NOTE-005 への接続案として、(X+U)^d−U^d の Polynomial GN を使い、今回の S/E と接続するために必要な既存補題を列挙するが、本格実装は行わない。

## 9. 完了条件

多項式 ABC の加法形、support/depth 分解、符号付き gap の負上界、Wronskian depth budget が独自公理なしに公開されること。整数 ABC 予想は未証明のままである。

現 HEAD と作業木を確認し、既存定理探索 → A → B → C → 回帰・監査 → 統合ビルド → 報告の順に進めよ。
