# DkMath — ABC × GN Core Research

## IMPLEMENTATION NOTE-009 — Balance Calibration / exact uniform frontier

- 基準日: 2026-12-12
- Repository: Deskuma/dkmath
- Branch: dev/ABC-GN-core-261211-v0
- Review HEAD: d4c066142a302fb5b32160ad5b4ece64e39e3674
- Working directory: lean/dk_math/
- Mathlib revision: d13f23b723b8a846827a245b89c10fc7d3f11612

## 1. NOTE-008 最終レビュー（必須範囲を受理）

GNKummerChannels.lean、GNKummerChannelsAudit.lean、GNJointPressureOddPrime.lean、実装報告・検証記録・ROADMAP を review HEAD から取得して確認した。

- B1/B2: 非空性・各項非零性を保持した有限和の lower bound extraction と unique minimum 定理が閉じた。erase により最小項と残余を分離し、正規化した和の q 非可除性を示す証明は妥当。GN_eq_sum の実際の range 添字との接続を確認。
- B3: 三次の係数・項・和の付値、derivative residue 5、digit 4、v_7(931)=2、二次の任意深さ族、有限和の複数最小項、指数1・exceptional excess の回帰を確認。
- A2/D: 既存 order packet、depth layers、exceptional excess zero、条件付き abcBoundAt_of_GNOddPrimeJointContract を再利用し、推移依存監査を追加した。契約の構成は未証明。
- 37 NOTE-008 roots（新規と再利用）＋既存153＝190監査対象。保存記録の最終統合12537 jobs、ERRORS=0 WARNINGS=0、agent test 9件、bash -n、diff check PASS を確認。レビュー側では独立 Lean ビルド・agent test 再実行はしていない。
- 実装報告前半の「未実装」「これは完成ではない」は部分実装時の記録。次の文書整理で歴史的経緯として明示し、最終状態と混同しないようにする（記録を削除する必要はない）。
- q=2 LTE、一般反復 lift、非選択 digit の停止深さは保留可。NOTE-009 では反例族に必要な反復だけを優先する。

NOTE-008 の必須範囲を完了と認める。整数 ABC は依然として未証明。NOTE-009 の目的は既存 calibration を再定義することではなく、何が ABC と同値で、何が独立した算術的入力になるかを明確にし、可能な無条件部分を閉じることである。

## 2. 既存資産・記号

最新ソースから確認した起点：
- GNBalanceCalibration.lean: GNChannelSupportMass, GNChannelDepthMass, GNChannelMass, GNChannelBalance, GNCalibrationResidual, Triple.oddPrimeJointPressure_iff_calibrationResidual_le
- ABCBalanceCalibrationBridge.lean: ABCInputSupportMass, ABCOutputDepthMass, ABCOuterBalance, Triple.ABCOuterBalance_eq_abcGap
- ABCCalibrationSourceDecomposition.lean: GNReturnSlack, GNExceptionalGaugeSlack, GNExactCalibrationCorrection, Triple.abcEpsilon_eq_GNEpsilon_add_exactCalibrationCorrection, GNPointwiseCalibrationCorrection_eq_exact_add_normalized_slack
- GNJointPressureOddPrime.lean: Triple.log_GN_eq_log_exceptional_add_log_nonExceptional_add_excess, Triple.oddPrimeJointPressure_iff_nonExceptionalChannelMass, ABCGNOddPrimeJointContract, abcBoundAt_of_GNOddPrimeJointContract
- GNQualityExcessBridge.lean: Triple.log_c_mul_pred_le_log_GN
- GNDepthPressure.lean / GNBalanceDepthLayers.lean: finite layer cake, local mass/balance, depth cap or deep packet
- ABCUniformEquivalence.lean / ABCFiniteException.lean: ABCGapBoundAt, abcBoundAt_iff_gap, finite exceptions
- GNGeneralHenselLift.lean / GNKummerChannels.lean: 一意 lift、正規化和
- GNExcessCubicResearchFrontier.lean: exp_GNExcessMassAt_sum_cubic_three_eighths_le_of_dyadicShellCardBounds（条件付き有限族評価。点ごとの一様上界と混同しない）

作業前に rg / #check で上界・幾何和・swap・既存 calibration 関連定理を探索し、同等 API を再利用する。上記は確認済みの起点であり、新規候補名の存在を仮定しない。

正 Triple T=(a,b,c)、a+b=c、Coprime a b。奇素数指数 p、d=p−1（実数への cast を明示）、G=GN p a b とする。

$$
R=T.radLog,\quad H=\log c,\quad g=T.abcGap=H-R,
$$
$$
S=GNChannelSupportMass(T,p),\quad E=GNChannelDepthMass(T,p),
\quad M=S+E,\quad Q=S-E.
$$

X=log(GNExceptionalSupportProduct p a b)、Ret=GNReturnSlack T p=log G−dH、Cal_ρ=GNCalibrationResidual T p ρ=M−ρR。既存の正確な accounting は log G=X+M。

S,E は非負、Q と g と Cal は符号付き。外側の ABCOuterBalance と内側の GNChannelBalance を同一視しない。

## 3. 実装 A — Return slack の両側評価（必須）

一般指数 n≥1、正 Triple について

$$
c^{n-1}\le GN(n,a,b)\le n c^{n-1}
$$

を証明する（下側の対数版は既存）。既存の差の冪の幾何和

$$
GN(n,a,b)=\sum_{i=0}^{n-1}c^{n-1-i}b^i
$$

を探索し、各項 ≤c^(n−1) と有限和の項数を利用する。存在しない場合は a*GN=c^n−b^n と幾何和の積恒等式から、a>0 で正当に約分して得る。Nat の減算を使う際は b≤c を維持。n=1 を扱う。

対数へ移して

$$
0\le GNReturnSlack(T,n)\le\log n.
$$

奇素数指数 p について exceptional support product が 1 または p、従って 0≤X≤log p を既存 exceptional support と prime_dvd_GN_iff_dvd_gap から得る。可能なら X=if p∣a then log p else 0 の正確な形も公開する。

既存 accounting から

$$
M=dH+Ret-X,\qquad
-\log p\le M-dH\le\log p.
$$

を得る。さらに全実数 ρ について

$$
Cal_\rho=d g+(d-\rho)R+Ret-X.
$$

特に ρ=d(1+ε) では

$$
\boxed{Cal_{d(1+\varepsilon)}=d(g-\varepsilon R)+Ret-X.}
$$

これは大域制約を証明するのではなく、残差の中にある ABC 本体と有界な誤差を正確に分離する。絶対値形式 |Cal−d(g−εR)|≤log p を得る。既存 GNExactCalibrationCorrection との整合も確認する。

候補名：GN_le_exp_mul_completion_pow_pred, GNReturnSlack_le_log_exp, GNChannelMass_eq_height_add_slack_sub_exceptional, GNCalibrationResidual_eq_scaled_gap_add_slack, GNCalibrationResidual_error_le_log_prime。命名は既存規約へ合わせる。

## 4. 実装 B — 固定奇素数指数での一様 calibration と ABC の同値（必須）

固定 p に対する proposition を既存 API で表現するか、薄い定義を置く：

$$
CalBoundAt(p,\varepsilon):\iff
\exists C\ge0,\ \forall T\ (a,b>0),\
GNCalibrationResidual(T,p,d(1+\varepsilon))\le C.
$$

p は T の量化より外側。ε も固定。新しい契約は axiom ではなく Prop として定義する。ABCGapBoundAt と A の両側評価を利用し、固定奇素数 p について

$$
\boxed{ABCBoundAt(\varepsilon)\iff CalBoundAt(p,\varepsilon).}
$$

を証明する。数学上は ε が任意実数でも同値が成立するので、既存 API の条件を見て必要なら ε>0 に限定する。余分な仮定は可能な範囲で避ける。

定数輸送は明示：
- ABCGapBoundAt の C_g≥0 から C_cal=d C_g+log p。
- calibration の C_cal≥0 から C_g=(C_cal+log p)/d。
- 既存 ABCBoundAt ↔ ABCGapBoundAt と K=exp C_g を利用。

これにより ε>0 の全域で、例えば固定 p=3 の residual 一様上界が ABCConjecture と同値となる。指数を ε に応じて選択する旧 contract は十分条件だが、ABC が成り立つなら任意の固定奇素数 p で構成できる。必要なら Nonempty (ABCGNOddPrimeJointContract ε) との同値も証明する（Type の契約を Prop と混同しない）。

重要：新しい残差命題は ABC の同値変形であり、それを仮定した証明は無条件解決ではない。balance がゼロに近いこと、局所の lift、数値 fit のいずれも単独では M の一様上界を供給しない。S−E と S+E を区別する。

### B2. 固定 slope の正確な共通量（第二優先）

normalized residual

$$
Z_p(T,\varepsilon)=Cal_{d(1+\varepsilon)}/d
$$

は

$$
|Z_p-(g-\varepsilon R)|\le \frac{\log p}{p-1}
$$

を満たす。二つの奇素数 p,r で normalized residual の差が log p/(p−1)+log r/(r−1) 以下になることを示す。これにより指数選択だけで無界な ABC gap を消せないことが分かる。p→∞ で誤差が0へ向かうという解析的補題は既存 API が容易な場合のみ（素数列の存在とフィルターの条件を明示）。

## 5. 実装 C — 無条件の限定評価と破綻する強すぎる仮定（必須）

### C1. 制御できる領域

正 Triple について

$$
g=E_{\mathbb N}(c)-\log\operatorname{rad}(ab)
$$

は NOTE-003 の既存定理である。従って以下の限定族では明示上界を証明できる：

- c が squarefree の場合は E_N(c)=0、g≤0。ε≥0 なら Cal≤log p。
- ある固定 B≥1 に対して sqTail(c)≤B の族では g≤log B、Cal≤d log B+log p。
- より一般に sqTail(c)≤B rad(ab) の族でも同じ上界（既存 squareTail debt identity を使う）。

少なくとも squarefree と bounded output debt の二つを実装し、前提が実質的に必要な算術評価そのものになっている場合は、その旨を明記する。全 Triple への一般化を主張しない。a↔b の交換で外側 gap/R が不変であることも既存 API があれば確認。

### C2. 奇素数指数でも局所 depth の固定 cap は偽

NOTE-007 の無限族は指数2だった。奇素数指数 p=3 についても NOTE-008 の一意 lift を使い、任意 j≥1 に対して正整数 a で

$$
7^j\mid GN(3,a,1)
$$

を実現することを形式化する。初期 a=1、q=7、GN=7。各段で T=(a,1,a+1) を構成できるので大域 coprime は常に成立し、Triple.existsUnique_GN_lift_digit を反復できる。a'=a+t7^j≥a>0。選択公理で不要な無限分枝を導入せず、j ごとの存在を帰納法で示す。

既存 prime freshness、GN 非零、padicValNat_le_iff_dvd / factorization を使って

$$
\forall K,\ \exists T>0,\quad
7\in GNNonExceptionalSupport(3,T.a,T.b),\
K+1\le v_7(GN(3,T.a,T.b))
$$

を得る。余力があれば非選択 digit を選び正確な深さ j を実現する定理も追加。これにより全 Triple での固定 K による depth cap が偽であることを kernel-check する。non-exceptional excess の非有界性を (j−1)log7 から導くのも有用（第二優先）。

この反例は normalized calibration や ABC への反例ではない。R も変化する。入力の高さや support を無視した固定 depth cap のみを否定する。

### C3. 交換による return slack の改善（追加候補）

a≥b なら c≤2a。GN=(c^p−b^p)/a ≤2c^(p−1)。よって Ret≤log 2。逆向き triple を作れば必ず大きい方を gap に選べる。既存 Triple swap を探索する。

交換後の GN 自体の support/depth は異なるが R と g は不変。もし formalization が容易なら min(M(T),M(swap T))≤dH+log2 を公開し、誤差の改善に留まることを明記する。

## 6. 実装 D — 本当に不足する算術入力の明示（必須）

既存 depth layer の構造を使って

$$
M=S+\sum_{k\ge2}L_k
$$

と書く（各 L_k は有限の GNNonExceptionalDepthMass）。非負・単調減少と finite support は既存定理を探索し、必要な薄い補題のみ追加。

固定 K≥1 で浅い層 k≤K と深い層 k>K を分ける。有限和を厳密に切断し、浅い層の mass ≤ K*S を証明するか既存結果を使う。深い層の tail を明示して

$$
M\le K S+\mathrm{Tail}_{>K}.
$$

ただし C2 により Tail を全 Triple で常に0とはできない。例えば独立に証明された仮定

$$
S\le\sigma R+C_s,\qquad
\mathrm{Tail}_{>K}\le\tau R+C_t,\qquad
K\sigma+\tau\le d(1+\varepsilon)
$$

が全 Triple に対して同じ K,σ,τ,C_s,C_t で成立すれば、既存 calibration と B により ABCBoundAt ε が得られる。条件付き bridge の型と定数を明示し、既存 budget API と重複しないようにする。単に M≤目標を仮定するのではなく、具体的な切断とその残量を特定することが目的。

既存の cubic dyadic shell / average / density の結果は仮定と量化範囲を調べ、実際に使える場合だけ接続する。有限族の平均、例外密度0、局所根の個数、各素数の一意 lift から点ごとの全 Triple 一様評価を推論してはならない。数値実験を行う場合も slope の証明とは区別する。

A/B/C2 を最優先、C1/D を必須とする。B2/C3 や大規模な旧研究経路の再実装は任意。D に必要な有限層切断が既存にあれば再利用し、困難な場合は正確な blocker を報告する。

## 7. 回帰・監査・実装配置

候補：
- DkMath/ABC/GNUniformCalibration.lean
- DkMath/ABC/GNCalibrationDepthFrontier.lean
- DkMathTest/ABC/GNUniformCalibrationAudit.lean

既存モジュールへの薄い追加でもよい。Facade と test aggregator を更新する。

回帰：
- T=(1,1,2), p=3: GN=7, X=0, M=log7, Ret=log(7/4)、g=0。
- T=(3,1,4), p=3: GN=21, X=log3, M=log7, Ret=log(21/16)。exceptional depth=0。
- T=(1,8,9), (1,2,3), (1,1,2) の符号付き g と exact residual identity の接続。実数の大小は正当な log 補題を使い、浮動小数近似を証明にしない。
- 固定 p=3、q=7 の j=1,2 の lift および一般任意深さ。既存 digit 4 と GN(3,29,1)=931 を維持。
- 任意 p の return slack 上界（n=1 を含む）、限定族、量化順序を検査する。

新規公開定義・定理全件および新たに利用する主要な既存 calibration endpoint を Lean.collectAxioms で allowlist 監査。許容 propext / Classical.choice / Quot.sound のみ。既存190件を減らさない。新規 sorry/admit/axiom、隠れた ABC 仮定、未証明の算術契約の供給、数値 fit による theorem 化は禁止。

検証は新しい Agent モードを利用する（cwd lean/dk_math）：
~~~bash
./lean-build.sh --agent DkMath.ABC.GNUniformCalibration
./lean-build.sh --agent --check DkMathTest.ABC.GNUniformCalibrationAudit DkMath.ABC DkMath DkMath.FLT DkMath.Lib DkMathTest
git diff --check
~~~
実際のモジュール名に合わせて調整する。失敗時は --agent --errors で詳細を取得し、BUSY の場合は既存ビルドとの競合を解消してから検証する。BUSY を成功と数えない。終了コード、job数、errors/warnings、公理監査件数を記録する。ビルドツールの無関係な改修は不要。

報告：
- IMPLEMENTATION-NOTE009-261212.md
- evidence/validation-note009.txt
- ROADMAP.md

NOTE-008 報告の旧「未完」記述は歴史的状態として明示。NOTE-009 は実際に閉じた範囲に応じて更新する。

## 8. NOTE-010 への出口

A/B が成立すれば、固定奇素数の calibration residual の一様有界性は ABC と同値である。従って単に calibration 座標を作り直すことは算術的突破口ではない。C は成立する限定族と偽の固定 cap を区別し、D は独立な大域評価の不足部分を明示する。

NOTE-010 ではこの不足を研究 frontier として整理し、既存 cubic shell counting の仮定、support と height の相関、評価由来の深さの総量を検討する。まだ供給されていない一様不等式は未証明と記録する。

整数 ABCConjecture の無条件証明を今回の完了条件にしない。現 HEAD と作業木を確認し、既存定理探索 → A → B → C2 → C1 → D → 回帰・監査・統合ビルド → 報告の順に進めよ。
