# DkMath — ABC × GN Core Research

## IMPLEMENTATION NOTE-010 — Research Frontier / exact depth cutoff and height-normalized closure

- 基準日: 2026-12-12
- Repository: Deskuma/dkmath
- Branch: dev/ABC-GN-core-261211-v0
- Review HEAD: 750431097e4afe70480d38da701c799e96dcd476
- Working directory: lean/dk_math/
- Mathlib revision: d13f23b723b8a846827a245b89c10fc7d3f11612

## 1. NOTE-009 最終レビュー（受理）

review HEAD の GNUniformCalibration.lean、GNCalibrationDepthFrontier.lean、GNUniformCalibrationAudit.lean、UniformEquivalenceAudit.lean、実装報告・検証記録・ROADMAP を取得し照合した。

- A/B: GN_eq_geom_sum₂ による一般指数 n≥1 の両側評価、return slack と exceptional log の評価、符号付き残差の誤差 bound を確認。abcBoundAt_iff_GNCalibrationBoundAt は任意の実数 ε に成立し、定数 d*C+log p と (C+log p)/d の輸送を正しく行う。abcConjecture_iff_cubicCalibration により固定指数3で一般性を失わない。
- C2: b=1 の Triple を各段で構成するため global coprime が保存される。既存一意 lift の有限帰納で任意深さを実現。固定 cap は成立しないが、radical scale に相対的な一様上界は否定していない。
- C1: output debt・bounded output・squarefree の条件を保持し、log の正値性と ε≥0 を明示。全 Triple の評価ではない。
- D: GNCalibrationDepthTail と GNChannelMass_le_cutoff_add_tail の有限和の分割は妥当。abcBoundAt_of_GN_depth_tail_budget の hs,ht は全 Triple に共通の定数を持つ明示的な仮定で、供給されていない。
- 三次の mass/slack・深さ2からの lift・指数1・squarefree・量化順の回帰を GNUniformCalibrationAudit.lean で、正/負/零の補正済み残差回帰を UniformEquivalenceAudit.lean で確認。
- NOTE-009 の24監査 roots（新規と再利用 endpoint）＋既存190件＝214件。保存記録の最終統合12540 jobs、ERRORS=0 WARNINGS=0、git diff --check PASS。レビュー側では独立 Lean ビルドを再実行していない。
- normalized residual の指数間比較、swap による slack 改善、非選択 digit の停止深さは追加候補のままでよい。

必須範囲を受理。NOTE-010 はこの研究ブランチの最終工程であり、整数 ABCConjecture の無条件証明を完了条件にしない。構造の整理だけを新たな算術的進展と誤認しないこと。無条件で得られる数学を閉じ、未解決の契約を明示し、次の独立研究ブランチへ引き渡せる状態にする。

## 2. 既存資産と記号

確認済みの起点：
- GNUniformCalibration.lean: Triple.GN_return_bounds, Triple.GNReturnSlack_bounds, Triple.GNChannelMass_error, Triple.GNCalibrationResidual_eq_gap, Triple.GNCalibrationResidual_error, GNCalibrationBoundAt, abcBoundAt_iff_GNCalibrationBoundAt, abcConjecture_iff_cubicCalibration
- GNCalibrationDepthFrontier.lean: exists_pos_cubic_GN_seven_pow_dvd, exists_cubic_seven_depth, Triple.GNCalibrationResidual_le_of_output_debt, GNCalibrationDepthTail, GNChannelMass_le_cutoff_add_tail, abcBoundAt_of_GN_depth_tail_budget
- ABCUniformEquivalence.lean / ABCFiniteException.lean: abcBoundAt_iff_gap, abcConjecture_iff_finite_epsilonExceptions, finite_triples_of_c_bound
- GNBalanceDepthLayers.lean / GNDepthPressure.lean: GNChannelMass_eq_sum_nonExceptionalLocalMass, GNChannelMass_eq_firstLayer_add_repeatedLayers, GNNonExceptionalValuationExcess_eq_sum_prime_depths, finite layer cake, deep packet
- GNExcessCubicRealizedModuli.lean: GNExcessCubicRealizedLargeModulusSpace_exists_witness, _dvd_quadratic, _interval_lt, _height_le, _prime_sq_dvd, _prime_mod_three_eq_one
- GNExcessCubicRealizedDyadic.lean: GNExcessCubicRealizedLargeModulusShellCount, _Shell_card_mul_lowerWeight_le_moment, _Shell_moment_le_card_mul_upperWeight, _Moment_eq_sum_dyadicShellMoments, _dyadicShell_biUnion_eq, _DyadicIndexSpace_endpoint_bounds
- GNExcessCubicResearchFrontier.lean: exp_GNExcessMassAt_sum_cubic_three_eighths_le_of_dyadicShellCardBounds
- GNExcessCubicComplement.lean / GNExcessCubicComplementPell.lean: repeated part/complement, coprime・squarefree complement, GNCubicComplementPell_invariant, _repeatedPart, _complement_eq_three, _strictMono, exists_large_cubic_point_complement_eq_three
- GNExcessCubicIncidenceObstruction.lean: cubicSquarefullBlock_card_mul_weight_le_realizedModulusMoment
- GNBalanceCubicShell.lean: GNChannelBalance_cubic_eq_log_complement_sub_log_twoTail 等

作業前に rg / #check で既存同等 API と実際の型を確認。旧 LUNA/BCAL の成果を作り直さない。

正 Triple T=(a,b,c)、a+b=c、Coprime a b。R=log rad(abc)>0、H=log c>0、g=H−R、p 奇素数指数、d=p−1、G=GN p a b。
S=GNChannelSupportMass、E=GNChannelDepthMass、M=GNChannelMass=S+E。
U=GNNonExceptionalSupport p a b、v_q=G.factorization q (q∈U)。
L_k=GNNonExceptionalDepthMass p a b k、Tail_K=GNCalibrationDepthTail T p K。
殻計数の整数 modulus は m または D と書き、対数質量 M と混同しない。

## 3. 実装 A — 深さ切断の exact accounting（必須）

NOTE-009 の M≤K*S+Tail_K は上界であり、浅い層の不足（すべての素数が K 層まで達するわけではない）を捨てている。ここを正確な恒等式へ進める。

K≥1 として、既存の finite layer cake を prime-first に並べ替え、

$$
\boxed{\mathrm{Tail}_K=\sum_{q\in U}(v_q-K)_+\log q}
$$

を証明する。Nat では v_q−K が切り捨て減算である。範囲 2≤k、K<k、k<G、k≤v_q と K≥1 の関係を明示する。v_q≥1、v_q<G は既存補題を利用。G=0,1 で support が空の場合も既存定義との整合を保つ。必要なら正 Triple に限定してよい。

次に exact shallow mass を有限和で定義するか既存定義を再利用：

$$
A_K=\sum_{q\in U}\min(v_q,K)\log q.
$$

$$
\boxed{M=A_K+\mathrm{Tail}_K,\qquad 0\le A_K\le KS.}
$$

さらに、shallow slack を明示し、

$$
KS-A_K=\sum_{q\in U}(K-v_q)_+\log q\ge0.
$$

を得る。従って M=KS+Tail_K−shallowSlack。K=1 では A_1=S、Tail_1=E、slack=0。深さを一段進める recurrence

$$
\mathrm{Tail}_K=\mathrm{Tail}_{K+1}+L_{K+1}
$$

も既存 API が容易なら追加する（第二優先）。非負・K に関する反単調性は薄い帰結とする。

候補名 GNCalibrationShallowMass, GNCalibrationDepthTail_eq_sum_truncated, GNChannelMass_eq_shallow_add_tail, GNCalibrationShallowSlack_eq_sum。
積表示（q の truncated exponent の積と tail exponent の積が非例外 part を再構成する）への拡張は追加候補。新規の factorization 基盤は作らない。

この exact accounting から固定 K の exact joint shallow+tail budget が GNCalibrationBoundAt と同値であることを示す。NOTE-009 の KS+tail や独立な support/tail affine budget は十分条件だが、一般の K>1 で必要条件とは断定しない。独立に取った supremum を足し合わせると相関が失われ得る。

## 4. 実装 B — 高さに正規化した frontier（必須）

固定 p=3 の calibration が ABC と同値であることは既に証明済み。残差が無界になるとき、どの量が大域的に制御できなければならないかを、R→∞ という追加仮定なしで明示する。

### B1. 高さによる有限例外

以下の命題を薄い Prop または既存 Set.Finite API で表現する：

$$
\forall \eta\in(0,1),\ \exists N\in\mathbb N,\ \forall T>0,\
N\le T.c\Rightarrow (1-\eta)H(T)\le R(T).
$$

これと ABCConjecture が同値であることを証明する。

- ABC⇒: η∈(0,1) について ε=η/2 等を選び、1−(1−η)(1+ε)>0 を示す。NOTE-003 から H≤(1+ε)R+C（固定 C≥0）。R<(1−η)H なら H が明示的定数以下になる。c=exp H の高さ上界を得て、N を十分大きく取る。δ=η/(1−η) と finite_epsilonExceptions を使う経路でもよい。
- ⇐: ε>0 に対して η=ε/(1+ε)∈(0,1) と置く。十分大きな c では H≤(1+ε)R。小さい c は有限の高さ bound H≤log(max N 1) を使い、全 Triple に共通する C≥0 を供給する。ABCGapBoundAt から ABCBoundAt。
- 必要なら「高さ条件を破る Triple の集合が有限」と同値な形も得る。finite_triples_of_c_bound と有限集合の c 上界を再利用。

H>0 により R/H≥1−η としてもよい。R/H→1 と主張しない（R/H は1を超えることがある）。必要な主張は一様な下側の asymptotic bound である。radLog が大きい族だけに議論を限定し、R が有界な族を無断で捨てることは禁止。

### B2. 失敗 witness の明確化

任意 ε>0 について

$$
\neg ABCBoundAt(\varepsilon)
\iff \forall B:\mathbb R,\ \exists T>0,\
g(T)-\varepsilon R(T)>B.
$$

を ABCGapBoundAt の否定（B を max B 0 に置換）から示す。固定 p=3 なら対応する Cal_{2(1+ε)} の非有界性とも同値。

さらに任意の B と N に対して c≥N の witness を選べることを、c<N なら g−εR≤H≤log(max N 1) という有限高さ上界で示すか、有限集合による上界から得る。必要なら countable choice により witness 列を作ってよいが、B,N ごとの存在で十分。R→∞ はこの工程の前提でも結論でも要求しない。

ABC の否定を証明するのではなく、否定した場合に必要な witness の型を明確にする。新しい公理・無条件の失敗列を導入しない。

## 5. 実装 C — 既存三次 shell frontier の監査と強度評価（必須の基礎、追加研究は限定）

既存 LUNA-022 は b=1、a∈[0,X] の realized profile に関する finite moment reduction であり、全正 Triple を対象にした NOTE-009 の一様 calibration とは量化範囲が異なる。直接輸送しない。

### C1. 現在の構造・明示的 baseline

実ソースで確認した既存 witness から、各 realized large modulus m は
- 0<a≤X の witness を持ち、m=GNNonExceptionalRepeatedPart 3 a 1。
- X+1<m≤3(X+1)^2。
- 各素因子 q は q≡1 mod3、q²∣m。

既存定理を監査する。full repeated part と arbitrary repeated divisor の違いを保持。

dyadic shell [D,2D) について baseline

$$
\#\mathrm{Shell}(X,D)\le\min(X,D)
$$

を証明するか既存同等定理へ接続する。D≥1 を仮定してよい（D=0 は空）。m の witness a を取ると、同じ a の full repeated part は一意なので、modulus→positive interval witness は単射にできる。Finset.card_image_le / card_le_card 等で示す。長さ D の整数区間の bound も利用する。この評価は強い殻疎性ではない。

各 shell の 3/8 moment が [D^(3/8), (2D)^(3/8)] と card の積で挟まれる既存結果を使い、線形 moment bound が必要とする weighted shell count

$$
\sum_{k\in I_X} \#\mathrm{Shell}(X,2^k)\,(2^k)^{3/8}
$$

の評価を正確に記述する。余力があれば、この和と realized modulus moment が係数 2^(3/8) の範囲で比較できることを証明する（同一の dyadic index space を使用）。単に各 shell が X 以下という評価は線形 moment を供給しない。

### C2. 既存 Pell 族による障害（必須）

既存 GNCubicComplementPell_invariant / _repeatedPart / exists_large_cubic_point_complement_eq_three を再利用する。任意に大きな a に対し

$$
a^2+3a+3=3z^2,\qquad
m=GNNonExceptionalRepeatedPart(3,a,1)=z^2
$$

となる族が存在する。従って m≥a²/3 となり、例えば全 a>0 に対する m=o(a²) 型の一様 bound は偽。Nat の除算を避け a²≤3m と書いてよい。

X=a≥4 の場合に X+1<m を得て、実際に realized large modulus space に属する任意大きな witness を構成する。既存 mem_GNExcessCubicRealizedLargeModulusSpace_of_fullRepeatedPart を使う。

これは shell card の下界が少なくとも1となる個々の高い shell が存在するという結果であり、線形 moment bound そのものを否定しない（単一 witness の 3/8 weight は a^(3/4) 規模）。Pell 族の sparse counting も全 points の counting とは異なる。既存 cubicSquarefullBlock_card_mul_weight_le_realizedModulusMoment の仮定は full quadratic value が repeated part に一致する場合で、complement=3 の Pell 族にそのまま適用しない。

### C3. 新しい非自明な shell count（探索、完了条件外）

既存 complement/Pell fiber、paired orientation、seven-state partition の実際の仮定と到達点を整理する。新たに証明できる非自明な算術 bound が見つかれば、適用範囲と定数を明示して追加してよい。

候補：squarefull modulus m=u²v³（v squarefree）による shell 全体の ambient count、固定 complement の Pell orbit count、複数の witness の spacing。これらのうち一つでも実質的進展が得られれば記録する。一般の shell count へ不当な合成をしない。数値実験や既存 ledger の再表現だけで OPEN を PROVED に変更しない。

### C4. finite moment と uniform frontier の間の不足

既存 capstone の型をそのまま報告し、B(k) の非自明な供給が残っていることを明記。

仮に finite moment Σ exp(α E(a))≤C(X+1)（α=3/8）が得られても、単純 Markov で得られるのは
  #{a≤X:E(a)≥h} ≤ C(X+1)exp(−αh)
であり、一般に全 Triple の点ごとの calibration bound ではない。E が prime family 上の GNExcessMassAt であれば、その実際の定義と全 excess との関係を確認してから述べる。既存の有限 Markov が独自公理に依存するなら再証明するか今回使わず、報告だけに留める。α=3/8 で h proportional log X の場合に右辺が必ず0になるわけではない。

C1/C2 は既存証明の接続または薄い新規定理で完結を目指す。C3 の未解決を NOTE-010 未完の理由にしない。

## 6. 最終 frontier の整理（必須）

NOTE-001〜009 の証明済み endpoint と NOTE-010 の成果を、次の三分類で一覧化する。

PROVED（無条件・明示した標数/非零等の数学的仮定）：
- ABC の正規化・有限例外・固定奇素数 calibration の同値。
- 多項式 Mason–Stothers、GN、Frobenius、multiplicity derivative、reduced Wronskian 可除性。
- 整数評価の保存・collision defect・非有界 depth・一般 GN 単純根 lift・Kummer carry と和の消去。
- exact depth cutoff、限定族の bound、反例と finite shell baseline。

CONDITIONAL（未証明契約を明示）：
- ABCGNOddPrimeJointContract / GNCalibrationBoundAt の供給から ABC。
- support + tail の共通 affine budget。
- realized shell count の上界を仮定した cubic finite moment。

OPEN（具体的に型・量化・対象を書く）：
- 全 ε>0 の GNCalibrationBoundAt 3 ε の無条件構成（ABC と同値）。
- 全正 Triple における正確な浅層と深層の同時評価、または高さ normalized radical bound。
- canonical b=1 の realized large shell の非自明な card bound とその moment。
- canonical slice / finite moment から全正 Triple / uniform inequality への追加の算術的機構（現状は存在を仮定しない）。
- NOTE-007 の整数係数 factorization certificate、bad-prime 自動供給等の保留項目は別の補助研究として記録。

次の研究の提案として、(i) canonical cubic の shell incidence を独立に研究、(ii) b も変動する homogeneous cubic GN=a²+3ab+3b² の primitive pair への拡張、(iii) 入力 radical と depth の同時高さ制約、を区別する。どれも未証明のままならそう記録する。

既存の旧 ABC density/Chernoff/diagonal axioms が残存することを明記。選択した監査 roots の allowlist は repository 全体の axiom-free を意味しない。新しい ABC axiom を復活させない。未証明の contract の存在を定義や structure の inhabitant として密輸しない。

## 7. 回帰・監査・検証

候補：
- DkMath/ABC/GNCalibrationExactCutoff.lean
- DkMath/ABC/ABCHeightFrontier.lean
- DkMath/ABC/GNCubicShellFrontierBridge.lean
- DkMathTest/ABC/ABCResearchFrontierAudit.lean

既存同等 API があれば薄い wrapper または監査のみ。最終 public facade と test aggregator を登録。重複を避け、依存方向を壊さない。

回帰：
- T=(1,1,2), p=3, GN=7: K=1,2 の shallow、tail=0、K=2 の slack=log7。
- T=(29,1,30), p=3, GN=931=7²*19: support=log7+log19、E=log7、K=1 tail=log7、K=2 tail=0、A_2=2log7+log19、slack=log19。既存 factorization 証明や prime support API を利用。
- K=1 の一般同値、K の自然数減算境界。
- NOTE-003 の正/負/零 gap と高さ条件の正しい向き。
- C2 の Pell 実例または一般存在を kernel-check。殻 count の小さな X,D と empty shell の境界を既存 API で検査。
- B は ε>0, 0<η<1 と固定定数の量化順を検査。

新規公開宣言の全件と新たに再利用する主要 frontier endpoint（cubic capstone, shell witness, Pell, finite-exception 等）を Lean.collectAxioms で allowlist 監査。許容 propext / Classical.choice / Quot.sound のみ。既存214件を保持。依存違反があれば該当 endpoint と公理名を明示し、切り替え可能なら修復する。旧研究全体の公理除去は今回の必須範囲外。

cwd lean/dk_math で：
~~~bash
./lean-build.sh --agent DkMath.ABC.GNCalibrationExactCutoff
./lean-build.sh --agent --check DkMathTest.ABC.ABCResearchFrontierAudit DkMath.ABC DkMath DkMath.FLT DkMath.Lib DkMathTest
git diff --check
~~~
実際のモジュール名に合わせる。エラー時 --agent --errors、BUSY は成功と数えない。終了コード、job数、errors/warnings、監査対象件数を記録。新規 sorry/admit/axiom は禁止。

## 8. 研究ブランチの完結と handoff

A/B/C1/C2、最終整理、回帰・監査・ビルドを必須。C3 と追加候補は未解決を許容する。A/B/C1/C2 で blocker があれば未完を隠さず報告する。NOTE-010 の完了は ABCConjecture の解決とは異なる。

更新・作成：
- IMPLEMENTATION-NOTE010-261212.md
- evidence/validation-note010.txt
- ROADMAP.md（実際の進捗）
- RESEARCH-FRONTIER.md（PROVED / CONDITIONAL / OPEN、正確な declaration 名・ソース・量化）
- HANDOFF-ABC-GN-core.md（NOTE-001〜010 の成果、依存と監査、次の研究候補、保留項目）

NOTE-008 の報告前半に残る「未実装」の記述は部分時点の歴史として明示されているか確認し、必要なら小さな文書修正を行う。

最終報告は研究ブランチのレビューと develop 向け PR を立てられる状態かどうかを明示。今回の指示では PR の作成・merge・branch 削除は行わない。次のレビューに委ねる。

現 HEAD と作業木を確認し、既存定理探索 → A → B → C1/C2 → 可能なら C3 → 最終 frontier 整理 → 回帰・監査・統合ビルド → handoff の順に進めよ。
