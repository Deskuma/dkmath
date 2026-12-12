# DkMath — ABC × GN Core Research

## IMPLEMENTATION NOTE-005 — Polynomial GN / Frobenius / Wronskian

- 基準日: 2026-12-12
- Repository: Deskuma/dkmath
- Branch: dev/ABC-GN-core-261211-v0
- Review HEAD: cbcfd2cc709cefe6d9f16d4f7ad39d8a3812ca21
- Working directory: lean/dk_math/
- Mathlib revision: d13f23b723b8a846827a245b89c10fc7d3f11612

## 1. NOTE-004 レビュー（受理）

review HEAD の MasonStothersBridge.lean、MasonStothersBridgeAudit.lean、IMPLEMENTATION-NOTE004-261211.md、evidence/validation-note004.txt、ROADMAP.md を取得し照合した。A/B/C を受理する。

- 加法形 A+B=C で Polynomial.abc を再利用し、任意標数の全微分零分岐と標数0の非定数条件を保持。
- supportDegree / depthDegree / signed degreeGap と、各座標の depth budget を公開。
- divRadical_triple_dvd_wronskian、depth_sum_le_wronskian、wronskian_degree_lt による別経路 output_depth_budget_of_wronskian を確認。
- 全定数・正標数の微分零・整数への評価による coprimality 非保存の回帰を確認。
- 保存記録上、焦点9044 jobs、ABC9164 jobs、統合12523 jobs、git diff --check PASS。新規25宣言と既存27+8宣言の厳格な公理監査を保持。
- レビュー側による独立 Lean ビルドは未実施。整数 ABC、整数への輸送、一般の微分による多重度低下は未証明。

今回は NOTE-005 に進む。NOTE-006 の一般 multiplicity derivative、NOTE-007 の整数輸送、NOTE-008 の Kummer 比較の本格実装は後続とする。

## 2. 目的・既存資産

宇宙式を多項式世界へ移し、指数の Frobenius 成分と多項式代入が GN の support/depth に与える影響を分離する。さらに NOTE-004 の Wronskian depth budget と直接接続する。

多項式専用の新 GN 定義を作らず、既存の可換半環上の GTail d 1 P U を再利用する。読みやすさのための local notation / abbrev は可。

参照起点：
- DkMath/Lib/Cosmic/GTail.lean
- DkMath/Lib/Cosmic/GNProductDegree.lean
- DkMath/Lib/Cosmic/GNPhaseFactorization.lean
- DkMath/ABC/MasonStothersBridge.lean
- Mathlib の Polynomial / Radical / Wronskian / CharP / Frobenius の公開 API

レビューで直接確認した既存 API：
- DkMath.CosmicFormula.map_GN
- DkMath.CosmicFormula.GN_mul_degree
- DkMath.CosmicFormula.add_pow_eq_mul_GTail_one_add_gap
- DkMath.NumberTheory.GapFocusing.GN_eq_nontrivial_phase_prod_range
- DkMath.ABC.PolynomialBridge.supportDegree, depthDegree
- natDegree_eq_support_add_depth, supportDegree_mul, depthDegree_mul
- coprime_sum_left/right, divRadical_triple_dvd_wronskian
- depth_sum_le_wronskian, output_depth_budget_of_wronskian

作業前に rg / #check で既存定理を検索し、定義・補題の重複を避ける。以下は数学的仕様であり、Lean の型・名前は既存規約に合わせる。

## 3. 実装 A — Polynomial specialization（必須）

Field k（必要に応じ DecidableEq k）、P,U : k[X]、d : ℕ とする。記号を

$$
V=P+U,\qquad G_d(P,U)=\operatorname{GTail}(d,1,P,U),\qquad H_d=P G_d(P,U)
$$

と置く。次を既存の宇宙式から導く。

$$
V^d=U^d+H_d,\qquad H_d=V^d-U^d.
$$

これらの恒等式自体に P≠0 や標数0を課さない。evalRingHom / map_GN による評価との可換性、および既存 GN_mul_degree の多項式への特殊化は薄い API または回帰とする。

境界を確認する：d=0 で G=0、d=1 で G=1、d≥1 で U=0 の G=P^(d−1)、P=0 の G=(d:k[X])*U^(d−1)。後二者は実際の GTail 定義・既存補題を利用する。P での除算を GN の定義にして P=0 の意味を失わない。

## 4. 実装 B — 境界 coprimality と次数（必須）

P,U が IsCoprime なら P,V および U,V も IsCoprime。H=V^d−U^d とする。

d≥1 の下で U^d,V^d は互いに素、U^d,H および V^d,H も互いに素となる。NOTE-004 の加法形 (U^d,H,V^d) に接続する際には各非零を明示し、W≠0 または非零微分の条件を別途保持する。

GN の境界因子については、次の点を独立に扱う。
- IsCoprime U P なら IsCoprime U G、IsCoprime V G（d≥1）。H=P*G と冪の互いに素から導ける。
- G ≡ d*U^(d−1) (mod P) を、GTail の定数項・有限和または差の可除性で表現する。
- d≥1、IsCoprime P U、(d:k)≠0 なら IsCoprime P G。体の非零定数は単元であることを利用する。
- 逆に (d:k)=0 の場合は境界 coprimality を無条件に主張しない。P∣G を適切な条件または合同式から導けるか調査する。

次数について、一般 P,U の無条件な等式 deg G=(d−1)deg P は偽。例えば deg P>deg U かつ d≥1、P≠0 の十分条件で証明する（deg P>0 を確保）。より一般の次数上界が自然に得られるなら追加してよいが、最高次項の相殺・零多項式を区別する。

単位 specialization g_d=G_d(X,1) を中心とし、d≥1 なら任意標数で g_d は monic、natDegree g_d=d−1、coeff g_d 0=(d:k)、H_d=X*g_d。d=1 の単元を扱う。既存の幾何和や monic 多項式の除算補題を再利用する。

## 5. 実装 C — 単位 GN の squarefree 性（必須）

P=X、U=1、d≥1、(d:k)≠0 とする。

$$
H_d=(X+1)^d-1=Xg_d,\qquad H_d'=d(X+1)^{d-1}.
$$

H_d と X+1 は互いに素（剰余が −1）、非零定数 d は単元。従って IsCoprime H_d (derivative H_d) を得る。Mathlib の squarefree/separable API を利用し、H_d とその因子 g_d が squarefree となることを証明する。

NOTE-004 の supportDegree/depthDegree と接続し、

$$
S(g_d)=d-1,\qquad E(g_d)=0
$$

を公開する。また IsCoprime X g_d も維持する。

必要なら一般の非零 squarefree P から S(P)=deg P、E(P)=0 を導く再利用可能な薄い補題を追加する。radical と P の正規化・Associated を区別する。squarefree と separable は一般の非完全体・正標数において無条件に同値ではないので、使う方向と仮定を確認する。

primitive root を含む体では、既存 GN_eq_nontrivial_phase_prod_range を P=X,U=1 に特殊化し、非自明 phase が相異なる一次因子になる。これは追加観測経路として優先度は低め。根の存在を一般体で仮定しない。分解体への移送は本工程の必須条件ではない。

## 6. 実装 D — Frobenius による support/depth 分離（必須）

p 素数、[CharP k p]、d=p^r*m、m≥1 とする。q=p^r と記す。まず任意 P,U の差について

$$
H_{qm}(P,U)=H_m(P,U)^q
$$

を Frobenius から証明する。P≠0 なら積の消去により

$$
G_{qm}(P,U)=P^{q-1}G_m(P,U)^q.
$$

単位 P=X では直ちに適用できる。P=0 も含む一般恒等式を追加する場合は、普遍多項式での消去後の評価か、境界場合分けで証明し、零による不正な消去を行わない。r=0 を含め q≥1 とする。

次に p∤m（従って (m:k)≠0）を追加する。C から g_m が squarefree、X と互いに素、deg g_m=m−1 を再利用する。

q=1（r=0）と q>1（r≥1）を分離し、

$$
\begin{array}{c|cc}
& S(g_d)&E(g_d)\\
r=0&m-1&0\\
r\ge1&m&d-1-m
\end{array}
$$

を証明する。E の自然数減算では q>1, m≥1 から m≤d−1 を確保するか、E+m+1=d の加法形を先に示す。

根本は g_d=X^(q−1)g_m^q と radical の冪不変性、互いに素な積の support 加法性である。m=1、p=2,r=1 のような E=0 境界も含む。任意の d>0 から r=v_p(d), m=d/p^r を取り出す API は、既存補題があれば追加してよい。まず明示的な分解で完成させる。

この結果は「指数の標数部分による重複度の増幅」を表す。整数での p-adic valuation や Kummer carry と同一視しない。一般 P,U への代入では g_m の squarefree 性が失われ得るため、単位 specialization の exact support 公式を無条件に一般化しない。

## 7. 実装 E — Wronskian の冪分解（必須）

d≥1 の下で、任意標数の体上、U,V : k[X] に対して

$$
W(U^d,V^d)=(d:k[X])(UV)^{d-1}W(U,V)
$$

を Polynomial.derivative_pow / Wronskian の定義・環恒等式から証明する。V=P+U を代入して

$$
W(U^d,(P+U)^d)=(d:k[X])(U(P+U))^{d-1}W(U,P)
$$

を得る。W の向きは U V'−U' V で固定する。d=0 は別の自明な零恒等式として扱ってよい。

U,V≠0、(d:k)≠0 の場合は W(U^d,V^d)≠0 ↔ W(U,V)≠0 となる。d の標数成分が非零 W の供給を消す場合を明確に示す。

次の NOTE-004 接続を少なくとも一つ公開する：
- IsCoprime P U、U,V,H≠0、W(U^d,V^d)≠0 の下で、加法形 U^d+H=V^d を利用し、divRadical(U^d*H*V^d) ∣ W(U^d,V^d) を導く（Wronskian の符号/向きは既存 wronskian_sum_right で合わせる）。
- その非零 W から、H の depth+1 が入力側 U^d,V^d の support の和以下であることを NOTE-004 の対称な budget API から導く。H は加法形の第二座標なので output_depth_budget と取り違えない。

余力があれば、冪の既知の多重度を消去した強い観測へ進む（第二優先）。

$$
E(U^d)+E(V^d)+E(H)
\le (d-1)(\deg U+\deg V)+\deg W(U,V)
$$

と radical の冪不変性を組み合わせ、

$$
E(U)+E(V)+E(H)\le \deg W(U,V).
$$

さらに IsCoprime P G のとき E(H)=E(P)+E(G) を輸送できる。上記は d≥1、非零条件、IsCoprime P U、(d:k)≠0、W(U,V)≠0 を明示した場合の目標であり、未証明の一般上界としては扱わない。必要な次数・冪補題の実装が大きければ NOTE-006 へ持ち越す。

## 8. 回帰・反例（必須）

kernel-checked にする。

標数0（ℚ[X]）：
- g_1=1, g_2=X+2, g_3=X²+3X+3。g_3 の support=2, depth=0。
- P=X²−2,U=1,d=2 では G_2(P,U)=X²、support=1、depth=1。単位 GN の squarefree 性は任意の代入で保存されない。P と U が互いに素でも生じる。
- U=1,P=X,d=3 の Wronskian 冪分解（W(1,(X+1)^3)=3(X+1)^2）。

標数2（ZMod 2[X]）：
- d=2: g_2=X, S=1,E=0。
- d=3: g_3=X²+X+1, S=2,E=0。
- d=4: g_4=X³, S=1,E=2。
- d=6: g_6=X(X²+X+1)², S=3,E=2。
- d=8: g_8=X⁷, S=1,E=6。
- d=2 の W(1,(X+1)^2)=0 だが W(1,X+1)=1。境界 X と g_2 の coprimality も失われる。

一般境界：d=0,1 と P=0 の恒等式を確認し、非零仮定が必要な次数・depth 定理に混入させない。

## 9. モジュール・監査・検証

候補：DkMath/ABC/PolynomialGN.lean（必要なら Frobenius / Wronskian を自然な単位で分離）。汎用補題の Lib への配置は既存依存方向を確認する。新規 GN 定義の乱立や無関係なリファクタリングを避ける。

DkMathTest/ABC/PolynomialGNAudit.lean を候補とし、新規公開定義・定理の全件を Lean.collectAxioms で allowlist 照合。許容は propext / Classical.choice / Quot.sound のみ。旧60宣言（8+27+25）の厳格な監査を保持する。

新規 sorry/admit/axiom、暗黙の整数 ABC 仮定、無条件の squarefree・degree 等式、標数や零多項式の仮定の脱落は禁止。既存密度・確率公理を証明供給源にしない。

焦点ビルド、回帰、公理監査後に：

~~~bash
lake build DkMath.ABC
lake build DkMath DkMath.FLT DkMath.Lib DkMathTest
git diff --check
~~~

Facade とテスト import section を更新する。A→B→C→D→E を順に実装し、困難な補助一般化に際限なく広げず、必須項目の到達点と正確な blocker を報告する。

報告：
- IMPLEMENTATION-NOTE005-261212.md
- evidence/validation-note005.txt
- ROADMAP.md（実際の進捗）

追加定理の型、既存 API の再利用、正標数の分解、代入反例、Wronskian budget の接続、公理監査とビルド、未実装事項を記録する。

## 10. 次工程

NOTE-006 では既約因子の多重度と微分による一段低下を、標数・分離性・指数の標数による消失を明示して研究する。NOTE-007 以降では評価・整数輸送が何を保存し何を失うかを検証する。

NOTE-005 の完了は整数 ABC 予想の証明を意味しない。宇宙式を共通観測装置とし、Frobenius 由来の depth と代入由来の depth を識別できる基盤を作ることが目標である。

現 HEAD と作業木を確認し、既存定理探索から実装を開始せよ。
