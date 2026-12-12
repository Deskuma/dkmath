# DkMath — ABC × GN Core Research

## IMPLEMENTATION NOTE-008 — GN–Kummer–ABC / arithmetic depth channels

- 基準日: 2026-12-12
- Repository: Deskuma/dkmath
- Branch: dev/ABC-GN-core-261211-v0
- Review HEAD: 069d605a865312688d7b7ce336b7693ed5bb2fc4
- Working directory: lean/dk_math/
- Mathlib revision: d13f23b723b8a846827a245b89c10fc7d3f11612

## 1. NOTE-007 レビュー（受理）

review HEAD の IntegerPolynomialTransport.lean、EvaluationDepthDefect.lean、EvaluationDepthFamily.lean、IntegerPolynomialTaylor.lean、PolynomialGNReducedDivisibility.lean、IntegerPolynomialTransportAudit.lean、実装報告・検証記録・ROADMAP を直接取得して照合した。A/B/C/D/E を受理する。

- eval_GTail は可換半環で評価を保存。eval_int_map_rat は整数から有理数への係数写像を使用する。
- 有理 Bézout 係数を localization の integerNormalization で整数化し、一つの正整数 certificate を全評価点に共有する。共通素数の有限性と評価点の有限性を混同しない。
- sqTail_mul_gcd_identity と valuationExcess_mul_gcd_identity は非零条件下で共有 support の追加 depth を正確に分離する。
- point r=3^r−2 は正、GN=3^r、rad=3、E=(r−1)log3、入力との互いに素性を保持。固定多項式 Wronskian 次数から整数 depth の一様定数上界を得ることはできない。ABC の反例ではない。
- Taylor 一次合同と existsUnique_lift_digit は正の深さ j と単純根の条件を保持し、ZMod p の一意解を自然数代表へ輸送する。
- GTail_reduced_divisibility は既知の非零冪因子を約分し、体で非零の指数を単元として除く。整数の単元とは混同しない。
- 保存記録：焦点9058 jobs、ABC9173 jobs、統合12534 jobs、git diff --check PASS。新規30宣言＋既存123宣言＝153宣言の厳格な監査を確認。
- レビュー側の独立 Lean ビルドは未実施。整数係数 factorization certificate による追加分離、squarefree から bad-prime certificate の自動供給は未実装。今回は GN 固有の非退化条件で直接局所則を供給することを優先する。整数 ABC は未証明。

## 2. 目的・既存資産

NOTE-008 では整数 GN の各素数 channel を、境界由来の多重度、二項係数の Kummer carry、評価による合同式の消去と持ち上げに分ける。

記号：T=(a,b,c) は正整数 Triple、c=a+b、Nat.Coprime a b。d≥1 は指数、q は観測素数、p は特に奇素数指数を表す場合に用いる。指数と観測素数を混同しない。G_d=GN d a b、H=c^d−b^d=a*G_d。GTail d 1 a b と既存 GN の一致を実際の定義から確認し、重複した GN を作らない。

最新ソースで確認済みの既存経路：
- DkMath/ABC/GNValuationSplit.lean: Triple.powerDiff_eq_boundary_mul_GN, Triple.padic_powerDiff_eq_boundary_add_GN
- DkMath/ABC/GNExceptionalSplit.lean: Triple.gcd_boundary_GN_dvd_exp, Triple.padic_powerDiff_eq_GN_of_not_dvd_exp_of_dvd_GN
- DkMath/ABC/GNValuationExcess.lean: valuationExcess, GNValuationExcess_eq_exceptional_add_nonExceptional
- DkMath/ABC/GNExceptionalExcessOddPrime.lean: Triple.GNExceptionalValuationExcess_eq_zero_of_oddPrime
- DkMath/ABC/GNJointPressureOddPrime.lean: Triple.log_GN_eq_log_exceptional_add_log_nonExceptional_add_excess, Triple.rad_gnPowerLift_eq_rad_mul_nonExceptionalSupport_of_prime, Triple.oddPrimeJointPressure_iff_nonExceptionalChannelMass
- DkMath/ABC/GNBalanceCalibration.lean: GNChannelSupportMass, GNChannelDepthMass, GNChannelMass, GNChannelBalance, GNCalibrationResidual
- DkMath/ABC/ABCEpsilonSlopeBridge.lean: GNEpsilon_le_iff_margin, Triple.abcEpsilon_le_GNEpsilon_add_correction
- DkMath/NumberTheory/GcdNextResearch.lean: padicValNat_pow_sub_pow_of_odd_boundary_prime（旧誤った上界ではなく正確な LTE）
- DkMath/NumberTheory/GNThreeHenselDepth.lean: existsUnique_GN_three_powLift_digit_of_primitive_nonramified
- NOTE-007: IntegerPolynomialTransport.eval_GTail, IntegerPolynomialTransport.existsUnique_lift_digit, valuationExcess_mul_gcd_identity

作業前に rg で Kummer/Pascal carry、Nat.choose の factorization、GN の prime order、LTE、既存 Hensel・depth layer API を探索し、#check で正確な型を確認する。Kummer carry と cyclotomic regular-prime Kummer theorem は異なる研究対象。既存の未証明研究契約を theorem の供給源にしない。

## 3. 実装 A — 境界 channel と exponent channel（必須）

d≥1、a,b>0、coprime a b の下で、G_d>0 と H=aG_d の既存定理を使う。d=1 の G=1 を含める場合、既存 2≤d の API を不正に適用せず別扱いする。

A1. q が奇素数で q∣a のとき、既存の正確な LTE を c,b に適用して

$$
v_q(H)=v_q(a)+v_q(d),\qquad v_q(G_d)=v_q(d)
$$

を得る。padicValNat と factorization の接続を既存 API で確認する。q=2 は別公式であり、奇素数版を適用しない。必要に応じ q=2、a 偶数、b 奇数、d 偶数では v₂(G_d)=v₂(c+b)+v₂(d)−1、d 奇数では v₂(G_d)=0 を第二優先で扱う。既存 LTE を再利用し、自然数減算の正当性を確保する。

A2. q∤d かつ q∣G_d なら q∤abc を得る（既存 fresh support・gcd 定理を再利用）。特に q≠p で奇素数指数 p の場合、ZMod q の非零比 c/b が位数 p を持つことから p∣q−1 を導くか、既存 primitive order 定理へ接続する。q=2 も自動的に排除される。一般指数の場合は位数が d の 1 より大きい約数になるので、無条件に d∣q−1 を主張しない。

A3. 奇素数指数 p について p∣G_p ↔ p∣a、p∣G_p なら v_p(G_p)=1 を既存の定理からまとめる。p の exceptional valuation excess は零だが exceptional support の log mass は 0 または log p。p が実際に出現しない場合にも常に log p を足さない。

既存成果と同等なら薄い接続・監査だけでよい。新しい重複 API の大量作成は避ける。

## 4. 実装 B — Kummer carry と加法消去の分離（必須）

二項展開を GN と対応させる：

$$
G_d(a,b)=\sum_{i=1}^{d}\binom di a^{i-1}b^{d-i}.
$$

正整数入力・1≤i≤d では各項は非零。既存 GTail/GN sum API を使用する。

各項 T_i の q-進付値は

$$
v_q(T_i)=v_q\binom di+(i-1)v_q(a)+(d-i)v_q(b).
$$

Kummer の carry 数（d−i と i の q 進加算）と v_q(choose d i) を、既存 DkMath の carry API または Mathlib の Nat.factorization_choose 等により接続する。既存の carry の添字・桁の範囲・有限和の仕様に合わせる。キャリー数の定義がまだ無ければ既存補題を利用する最小限の有限表現とする。q の素性、i≤d を保持。

重要：Kummer は係数の付値であり、GN の和全体の付値をそのまま供給しない。

有限非空の項集合において m=min_i v_q(T_i) とする。各 T_i=q^m U_i の厳密な割り算から

$$
G_d=q^m\sum_i U_i,\qquad
v_q(G_d)=m+v_q\left(\sum_i U_i\right)
$$

を得る。正の自然数項と正の和で valuation の有限性を保証。汎用的な有限和の補題を既存 API に合わせて実装してよい。

- 最小付値の項が一つなら、正規化した和が mod q で非零であるため v_q(G_d)=m。
- 最小付値の項が複数なら、正規化した和が mod q で消えることにより付値が上昇し得る。常に上昇するわけではない。
- q∤a,b でも非例外 channel の depth が増える。係数 carry の個数だけでは追加 depth の上界を得られない。

最小値補題の一般化に大きな工数を要する場合は、少なくとも GN の項付値公式、共通 q^m を抽出する等式と付値加法、単純な消去回帰を閉じ、残りを正確に記録する。

回帰：
- d=3,a=b=1,q=7。G=1+3+3=7。各項 v₇=0 だが v₇(G)=1。係数の carry が無くても和で素数が出現する。
- d=2,b=1,a=3^r−2,q=3,r≥1。G=a+2=3^r、各項 v₃=0、v₃(G)=r。NOTE-007 の無限族を再利用し、係数 carry と境界衝突がない場合も追加付値が非有界と示す。
- d=3,a=3,b=1,q=3：G=9+9+3=21、v₃(G)=1。対照として a=4,b=1 では G=16+12+3=31、3∤G。
- 既存の q=3,a=4,b=1 の power difference に関する反例を引用する場合は旧ファイルの変数 a,b が完成値と base のどちらかを確認する。

## 5. 実装 C — 一般 GN の単純根・任意深さ lift（必須）

整数係数 polynomial F_{d,b}(X)=GTail d 1 X (C b) を観測用の local notation または薄い定義とする。既存 GTail を利用し、固定 b と変動する gap a を区別する。

$$
XF_{d,b}(X)=(X+b)^d-b^d.
$$

微分して

$$
F_{d,b}(X)+XF_{d,b}'(X)=d(X+b)^{d-1}
$$

を得る（ℤ[X] 上、d≥1）。係数写像・評価・derivative の自然性を利用する。

q 素数、q∤d、q∣G_d(a,b)、coprime a b の下では A の fresh support から a,b,c は q で非零。従って上の等式を ZMod q に写し、

$$
aF'_{d,b}(a)=d c^{d-1}\pmod q
$$

から q∤F'_{d,b}(a) を証明する。これは任意指数の非例外 GN root の単純性である。q が指数を割る場合には無条件に適用しない。

NOTE-007 の existsUnique_lift_digit を利用し、j≥1、q^j∣G_d(a,b) のとき

$$
\exists!t\in\{0,\ldots,q-1\},\quad
q^{j+1}\mid G_d(a+tq^j,b)
$$

を得る。ℤ の評価から ℕ の GN 可除性への cast を正当化する。既存三次版 existsUnique_GN_three_powLift_digit_of_primitive_nonramified との接続を回帰または比較で示す。

一般 lift に必要なのは q における a,b,c の非零性であり、移動後の全体 Nat.Coprime a b が保存されるとは限らない。反復 lift の際には derivative residue が変わらないこと、q-local の非零性が維持されることを使う。全体の coprime を必要とするなら別仮定または b=1 の場合に限定する。

余力があれば次を証明する（第二優先）：
- 固定 b と単純根 mod q に対し、各 j≥1 に一意の residue mod q^j が持ち上がる。有限の帰納法で十分であり p-adic 完備化は不要。
- 一つの lift digit は次段へ進み、他の q−1 個は正確な valuation j で止まる（評価値非零条件を保持）。
- q における root 数の有限上界を、mod q の polynomial degree と根の個数から得る。全評価点の有限性や全素数同時の一様評価は結論しない。

## 6. 実装 D — ABC depth / pressure への接続（必須、薄い橋）

既存 valuationExcess の定義

$$
E(n)=\sum_{q\mid n}(v_q(n)-1)\log q
$$

から depth layer の解釈を得る：

$$
v_q(n)-1=\#\{j\ge2:q^j\mid n\}.
$$

n>0、q prime、q∣n を保持し、有限範囲を factorization q または適切な上界で切る。既存 GNBalanceDepthLayers 等に同じ恒等式があれば再利用し、重複しない。GN の深さを prime channel と layer の有限和で観測する。奇素数指数 p では exceptional excess が零なので、E(G_p)=E_nonexceptional を再利用する。

既存の GNChannelMass=S_fresh+E_nonexceptional と GNCalibrationResidual に接続する。今回の局所 theorem が supply するもの（各素数ごとの単純根、lift、境界 LTE、有限和恒等式）と、まだ供給できないもの（全 q・全 T に一様な affine bound）を明記する。

NOTE-009 への出口として、例えば固定奇素数指数 p で

$$
\forall T>0,\quad
\text{GNChannelMass}(T,p)\le(p-1)(1+\varepsilon)T.radLog+C_\varepsilon
$$

という一様仮定があれば既存 slope bridge と NOTE-003 から ABCBoundAt ε へ接続できることを、既存 abc_positive_of_GNOddPrimeJointContract / abc_of_GNOddPrimeJointContract を確認して薄く再利用するか、報告で正確な型を示す。定数 C_ε は T の量化より外側。非負化が必要なら max C 0 を利用する。

今回、無条件の affine budget を証明したとは主張しない。局所 lift の一意性・各 prime の希少性・有限計数を合計して一様な ABC 上界を得るには追加の大域制御が必要。NOTE-009 の本格的な calibration は次工程。

## 7. 回帰・監査

上記 A/B/C/D の境界回帰を kernel-check する。特に：
- p=3,a=3,b=1：G=21、v₃=1、v₇=1、exceptional excess=0。
- p=3,a=b=1：G=7、非例外 root、q=7 で F'=5 mod7 非零。次の lift は a=1+7t、G(a,1)=a²+3a+3 から t=4、a=29、G=931=49*19（正確な計算を検査）。
- d=2,a=3^r−2,b=1,q=3：任意の深さ r、境界非共有・項付値0。
- q=2 の odd-prime LTE 仮定を無断で削らない。
- d=1 または m=0、零値での padicValNat/factorization の特殊仕様を混同しない。
- Kummer carry の係数付値と root lifting digit は別の演算である。

公理監査：新規公開定義・定理全件を Lean.collectAxioms で検査。許容 propext / Classical.choice / Quot.sound のみ。既存153宣言の厳格監査を維持する。旧 density・Chernoff・対角線の独自公理を使用しない。既存ソースに研究契約がある場合、明示仮定としてのみ扱う。

## 8. 実装範囲・検証・報告

候補：
- DkMath/ABC/GNKummerChannels.lean
- DkMath/ABC/GNGeneralHenselLift.lean
- DkMathTest/ABC/GNKummerChannelsAudit.lean

既存配置規約、依存方向と再利用を優先する。A/B/C/D の必須部分を順に閉じ、第二優先の一般化で際限なく拡張しない。新規 sorry/admit/axiom、誤った valuation 上界の復活、隠れた ABC 仮定は禁止。

焦点ビルドと回帰の後：

~~~bash
lake build DkMath.ABC
lake build DkMath DkMath.FLT DkMath.Lib DkMathTest
git diff --check
~~~

Facade / test aggregator を更新する。

報告：
- IMPLEMENTATION-NOTE008-261212.md
- evidence/validation-note008.txt
- ROADMAP.md（実際の進捗）

既存定理と新規定理の区別、境界 LTE・非例外 channel、Kummer carry の正確な意味、和の追加 valuation、一般 GN の一意 lift、depth layer、ABC への明示的契約、回帰、監査、ビルド、未完事項を記録する。実行していない検証は PASS としない。

## 9. 次工程

NOTE-009 Balance Calibration では fresh support と評価由来の深さの同時予算を研究する。局所理論から大域の一様契約へ何が足りないのかを、具体的な不等式として明示する。

整数 ABC は未証明。今回の目標は arithmetic depth の発生機構を形式化し、過剰な推論を排除して研究 frontier を狭めること。

現 HEAD と作業木を確認し、既存定理探索から実装を開始せよ。
