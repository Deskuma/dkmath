# DkMath — ABC × GN Core Research

## IMPLEMENTATION NOTE-007 — Integer–Polynomial Transport / evaluation defect

- 基準日: 2026-12-12
- Repository: Deskuma/dkmath
- Branch: dev/ABC-GN-core-261211-v0
- Review HEAD: 7e013a0b581cb72e6bbbc65ac2b257dd1036e742
- Working directory: lean/dk_math/
- Mathlib revision: d13f23b723b8a846827a245b89c10fc7d3f11612

## 1. NOTE-006 レビュー（受理）

review HEAD の PolynomialGNReducedBudget.lean、PolynomialMultiplicityDerivative.lean、PolynomialMultiplicityDerivativeAudit.lean、IMPLEMENTATION-NOTE006-261212.md、evidence/validation-note006.txt、ROADMAP.md を取得し照合した。A/B/C を受理する。

- depthDegree_pow と natDegree_wronskian_pow による既知冪 depth の消去、completion_reduced_depth_budget と GTail_reduced_depth_budget の非零・coprime・標数・Wronskian 条件は妥当。
- 局所則 pow_dvd_derivative_iff は指数の体での消失と既約因子そのものの微分消失を正確に区別する。
- emultiplicity_derivative_exact / ge / charZero は有限な元の多重度と零微分の無限多重度を混同しない。
- gcd_derivative_associated_divRadical は CharZero、F≠0 で Associated を証明する。局所 gcd の m−1 / m の分岐も証明済み。
- ℚ、ZMod 2、reduced budget の等号・仮定を外した反例の回帰を確認。
- 非完全体 F₂(t) の X²−t の既約性は報告上の数学的説明のみ。今回は追試を必須としない。
- 保存記録：焦点9052 jobs、ABC9168 jobs、統合12528 jobs、git diff --check PASS。新規25宣言と既存98宣言、合計123宣言の厳格な公理監査を確認。
- レビュー側の独立 Lean ビルドは未実施。多項式上の実際の reduced divisibility、整数への輸送、整数 ABC は未証明。

## 2. NOTE-007 の目的

多項式と整数の間で、何が保存され、何が新たに発生するかを厳密に分離する。

宇宙式 GTail は評価環準同型で保存される。しかし多項式の squarefree 性、coprimality、次数による depth budget は、評価された整数の素因数構造にそのまま移るとは限らない。

目標は整数 ABC を証明したと主張することではなく、輸送失敗の数学的原因を特定し、次の NOTE-008 の GN–Kummer–ABC で研究すべき算術的 depth を切り出すこと。

既存資産の起点：
- DkMath/ABC/PolynomialGN.lean
- DkMath/ABC/PolynomialGNReducedBudget.lean
- DkMath/ABC/PolynomialMultiplicityDerivative.lean
- DkMath/ABC/MasonStothersBridge.lean
- DkMath/ABC/Rad.lean
- DkMath/ABC/SquareTailBasic.lean
- DkMath/ABC/ABCEpsilonIdentity.lean
- DkMath/ABC/ABCUniformEquivalence.lean
- DkMath/Lib/Cosmic/GTail.lean
- DkMath/Lib/Cosmic/GNProductDegree.lean

レビューで Rad.lean の rad_mul_general、SquareTailBasic.lean の nat_eq_sqTail_mul_rad と sqTail_eq_one_of_squarefree、および既存 map_GN を確認済み。実装前に rg / #check で正確な型と同等定理を確認する。既存整数の LTE / valuation API も探索する。

## 3. 実装 A — 評価写像と Bézout certificate（必須）

### A1. GTail の評価保存

整数係数 P,U : ℤ[X]、n : ℤ について

$$
\operatorname{eval}_n(GTail(d,1,P,U))
=GTail(d,1,P(n),U(n)).
$$

map_GN と evalRingHom を直接再利用する。PolynomialGN.eval_GTail は Field 上であるため、ℤ にそのまま適用できるか実型を確認し、必要なら半環レベルの薄い定理を作る。GN の再定義は禁止。

係数の ℤ→ℚ map と eval の可換性も確認する。ℚ→ℤ の環準同型は仮定しない。整数値を ℕ に変換する場合は natAbs または明示した非負条件を使う。負数を toNat で無断に切り捨てない。

### A2. Coprimality の有限例外素数

整数係数 F,G,A,B : ℤ[X] と非零整数 N の certificate

$$
AF+BG=C(N)
$$

から、任意の n に対して共通約数が N を割ることを証明する。例えば

$$
\gcd(|F(n)|,|G(n)|)\mid |N|
$$

を自然数 gcd で述べる。あるいは整数の共通可除性を経由してもよい。

従って素数 p が N を割らないなら、F(n),G(n) を同時に割れない。N は n の量化より外側にある。N=±1 なら評価後も coprime。

次に F,G の ℚ[X] への係数写像が IsCoprime である場合、Bézout の有理係数の分母を一つの正整数 N で払って、この certificate の存在を示す。

既存の denominator clearing / integer polynomial API を優先する。困難であればまず明示 certificate 版を閉じ、存在定理の正確な blocker を報告する。F,G の値が非零という不要な仮定を共通約数の certificate に課さない。有限なのは共通素因子の候補であり、評価点の例外集合ではない。

回帰：F=X+1,G=X−1、A=1,B=−1,N=2。n=3 では gcd(4,2)=2。全 n で gcd が 2 を割ること、奇素数の共有がないことを検査する。

## 4. 実装 B — 整数の support/depth と評価による衝突（必須）

正整数 x,y に対し、既存 rad_mul_general と分解 n=sqTail(n)*rad(n) から、除算を消した形

$$
\operatorname{rad}(xy)\operatorname{rad}(\gcd(x,y))
=\operatorname{rad}(x)\operatorname{rad}(y)
$$

および

$$
\boxed{
\operatorname{sqTail}(xy)=
\operatorname{sqTail}(x)\operatorname{sqTail}(y)
\operatorname{rad}(\gcd(x,y))
}
$$

を証明する。既存に同値な定理があれば再利用する。Nat の切り捨て除算の厳密性を確認し、非零の因子を用いて消去する。rad_mul_general の証明または素因数集合の union/intersection を使う。

対数・valuationExcess に接続する：

$$
E(xy)=E(x)+E(y)+\log\operatorname{rad}(\gcd(x,y)).
$$

ここで E は既存の整数 valuationExcess。正値条件を保持する。この第三項が評価後の素因子共有による depth の追加量である。

A の certificate を適用し、x=|F(n)|, y=|G(n)| が非零なら

$$
E(xy)\le E(x)+E(y)+\log\operatorname{rad}(|N|)
$$

を得る（rad の可除性単調性を使う。未実装なら小補題を追加）。共有素因子による追加量には固定上界がある。しかし個々の E(x),E(y) の一様有界性は得られない。

追加の分離定理（余力があれば）：F=R D が整数係数であり、D∣R^j となる明示的な factorization certificate を持つとき、評価後の非零値の radical は rad(|F(n)|)=rad(|R(n)|) となる。従って

$$
\operatorname{sqTail}(|F(n)|)
=|D(n)|\,\operatorname{sqTail}(|R(n)|).
$$

これは多項式から継承する多重度（D）と、radical 側の評価値で新たに生じる多重度の分離である。一般の ℚ[X] の正規化された radical が整数係数とは限らないため、明示的な整数係数 certificate に限る。一般の内容・単元・分母の輸送は後続課題とする。

回帰：x=12,y=18 なら sqTail(x)=2,sqTail(y)=3,rad(gcd)=6,sqTail(xy)=36。互いに素な場合の第三項は1（log では0）。

## 5. 実装 C — squarefree と reduced budget の輸送障害（必須）

具体的かつ無限族の反例を形式化する。

ℚ[X] の P=X,U=1,d=2。G₂=X+2 は monic, squarefree で E_poly(G₂)=0、W(1,X)=1、natDegree W=0。NOTE-005/006 で証明済みの API を利用する。

任意の自然数 r≥1 に対して

$$
n_r=3^r-2,\qquad g_2(n_r)=3^r.
$$

n_r は正。整数係数版の評価保存または既存 GTail の式を使い、Nat 版の GTail 2 1 n_r 1=3^r も証明する。rad_pow_eq_rad と rad 3=3 から

$$
\operatorname{rad}(3^r)=3,\qquad
\operatorname{sqTail}(3^r)=3^{r-1},\qquad
E_{\mathbb N}(3^r)=(r-1)\log3
$$

を証明する（最後の対数式では cast と r≥1 を明示）。

整数側でも gcd(n_r,1)=1、gcd(n_r,g₂(n_r))=1（差2、n_r は奇数）。つまり、この追加 depth は境界因子共有によるものではない。p=3 は d=2 を割らず、g₂'=1 であるため悪い素数の例でもない。

結論：固定多項式の depth / Wronskian 次数だけでは評価後の整数 depth を一様に抑えられない。任意の B : ℝ に対し E(3^r)>B となる r が存在することを示すか、既存の tendsto/Archimedean API で同等な非有界性を形式化する。

これは ABC 予想への反例ではない。評価点 n_r 自体が増加しており、ABC の入力 support と radical scale が変化する。整数 ABC の一様上界を否定したという解釈は禁止。

もう一つの回帰として X+2 の多項式 radical の次数が1であっても、評価値の整数 radical が3に固定されることを、具体的な式で記録する。多項式次数 ↔ log n の対応は観測座標の類似であり、値の等号ではない。

## 6. 実装 D — 良い素数での局所持ち上げ（第二優先）

A〜C を閉じた後、NOTE-008 の準備として整数多項式 F と整数評価点 n の Taylor 一次合同を証明する。

$$
F(n+h)\equiv F(n)+hF'(n)\pmod{h^2}.
$$

h=0 の合同の意味に注意し、まず h² ∣ F(n+h)−F(n)−h F'(n) という可除性で述べるとよい。既存 Polynomial Taylor / derivative / binomial expansion の公開補題を探索する。

p 素数、j≥1、p^j∣F(n)、p∤F'(n) のとき、h=t p^j を代入し、

$$
F(n+t p^j)\equiv F(n)+t p^j F'(n)\pmod{p^{j+1}}
$$

を得る。2j≥j+1 を利用する。ZMod p 上で F(n)/p^j + t F'(n)=0 が一意な解を持つため、0≤t<p の一意な代表で次の桁へ持ち上がる。整数除算は p^j∣F(n) の仮定のもとで厳密に扱う。既存 Hensel API が適切なら再利用し、無理な p-adic 完備化を導入しない。

この持ち上げは、微分が消えない良い素数でも評価値の p-進多重度が任意に深くなる機構を説明する。p∤F'(n) から p²∤F(n) を結論してはならない。

例：F=X+2、p=3、n=1。F'(1)=1、F(1)=3。n=7 では F(7)=9、n=25 では F(25)=27。良い素数での持ち上げが depth を増加させる。

F が ℚ[X] で squarefree なら F,F' の rational IsCoprime から A の certificate を作り、有限例外素数以外では mod p の根が単純であることも可能なら接続する。分母・係数の正規化を明示する。

D が未完でも、到達した合同・正確な残条件を記録すれば NOTE-007 A/B/C を主成果として受理候補とする。

## 7. 実装 E — polynomial reduced divisibility の輸送（追加候補）

余力がある場合のみ、NOTE-006 の次数評価を実際の可除性へ強化する。非零 F と d≥1 に対し divRadical(F^d)=F^(d−1)*divRadical(F) を radical_pow と radical_mul_divRadical から得る。

NOTE-006 と同じ条件で、U^d,H,V^d の共通 divRadical が power Wronskian を割ることから、非零の既知冪因子 (UV)^(d−1) を正当に約分し、非零定数 d を単元として除く。

$$
\operatorname{divRadical}(U)\operatorname{divRadical}(V)
\operatorname{divRadical}(H)\mid W(U,V).
$$

さらに coprime P,G の場合には H の quotient を P,G に分解する。これは多項式世界での強化であり、整数の sqTail への無条件輸送ではない。整数係数 certificate が得られる場合に限って、評価後の通常の可除性を述べてよい。一般の ℚ[X] の単元を整数の単元として扱わない。

A〜C を優先し、D/E のために作業を際限なく拡張しない。

## 8. 配置・監査・検証

モジュール候補：
- DkMath/ABC/IntegerPolynomialTransport.lean
- DkMath/ABC/EvaluationDepthDefect.lean
- DkMathTest/ABC/IntegerPolynomialTransportAudit.lean

既存 Lib / ABC の命名と依存方向を優先し、必要な一般補題の重複を避ける。

新規公開定義・定理を全件 Lean.collectAxioms で監査。許容 propext / Classical.choice / Quot.sound のみ。既存123宣言の厳格な監査を維持する。新規 sorry/admit/axiom、隠れた ABC 仮定、無条件の coprimality/radical/depth 保存、整数値への非正当な型変換は禁止。

焦点ビルド、具体回帰、公理監査後：

~~~bash
lake build DkMath.ABC
lake build DkMath DkMath.FLT DkMath.Lib DkMathTest
git diff --check
~~~

Facade と test aggregator を更新する。A→B→C を必須、D を第二優先、E を追加候補とする。A2 の分母払いや D/E が困難な場合は、実際に閉じた定理と不足 API を明記する。

報告：
- IMPLEMENTATION-NOTE007-261212.md
- evidence/validation-note007.txt
- ROADMAP.md

保存された構造、有限な共有素数の certificate、追加 depth の厳密な分解、無限族の反例、局所持ち上げの到達点、各仮定、回帰、公理監査、ビルドを記録する。実行していない検証は PASS としない。

## 9. 次工程 — GN–Kummer–ABC

NOTE-008 では、評価された GN の新規算術 depth を既存 p-adic valuation、LTE、Kummer carry、primitive support の研究資産へ接続する。

今回の結果により、単なる polynomial Wronskian の整数への置換では不十分であることを明示する。必要なのは、評価値における各 prime channel の多重度と、入力 support・全体の radical scale の関係である。

整数 ABC の証明は依然として研究 frontier。局所持ち上げや固定 certificate だけから全体の一様上界を推論しない。

現 HEAD と作業木を確認し、既存定理探索から開始せよ。
