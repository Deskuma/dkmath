# DkMath — ABC × GN Core Research

## IMPLEMENTATION NOTE-008 continuation — unique minimal valuation / regression closure

- 基準日: 2026-12-12
- Repository: Deskuma/dkmath
- Branch: dev/ABC-GN-core-261211-v0
- Review HEAD: b44b41e6966de26b8ccd5d1157c2dcd9bfee3906
- Working directory: lean/dk_math/
- Mathlib revision: d13f23b723b8a846827a245b89c10fc7d3f11612

## 1. レビュー（部分成果を受理、NOTE-008 全体は未完）

review HEAD の GNKummerChannels.lean、GNGeneralHenselLift.lean、GNKummerChannelsAudit.lean、実装報告、検証記録、ROADMAP を直接取得して照合した。

- A: 奇素数境界 LTE、指数1、fresh support、奇素数指数の exceptional channel を受理。
- B: Nat.factorization_choose / padicValNat_choose による係数 carry、二項項付値、共通 q^m の抽出、正規化和の付値加法を受理。唯一の最小付値項からの一般帰結と明示的 GN 有限和への接続が残る。
- C: gnPolynomial_eval / derivative_identity / Triple.gnPolynomial_derivative_not_dvd / Triple.existsUnique_GN_lift_digit を受理。移動後の全体 coprime や無限 p-adic 分枝を主張していない。三次専用版との具体回帰を確認。
- D: GNBalanceDepthLayers.lean の GNChannelMass_eq_firstLayer_add_repeatedLayers / GNChannelMass_eq_sum_nonExceptionalLocalMass、GNJointPressureOddPrime.lean の ABCGNOddPrimeJointContract と abc_positive_of_GNOddPrimeJointContract の実型を確認。既存の order packet も GNPrimeSupportOrder.lean で確認。これらの推移的公理依存を今回の明示監査へ加える。
- 保存記録：初回焦点9040 jobs、最新焦点＋ABC公開入口9179 jobs、最新統合12537 jobs、diff check PASS。新規18宣言の厳格な allowlist を確認。既存153宣言と合わせて171宣言の監査対象。
- 独立した Lean ビルドはレビュー側では未実施。NOTE-008 の全指定が完了したとはしない。

前指示書 Instructions-006.md の必須範囲を、この continuation で完結させる。NOTE-009 の Balance Calibration 本体へはまだ進まない。

## 2. 最優先 B1 — 有限和の最小付値と正規化和

既存 GNKummerChannels.lean の sum_eq_primePower_mul_quotients, padic_sum_eq_common_add_quotients を再利用する。q : ℕ が素数、s : Finset ι が非空、f : ι → ℕ、全 i∈s で f i ≠ 0 とする。

m : ℕ が全項の付値の下界であるとき、既存 padicValNat_le_iff_dvd を使い

    ∀ i∈s, m ≤ padicValNat q (f i)

から q^m∣f i を供給する。全項が非零、s.Nonempty から sum≠0 を示す。既存の exact extraction に接続し

$$
v_q\left(\sum_{i\in s} f_i\right)
=m+v_q\left(\sum_{i\in s} f_i/q^m\right).
$$

を下界の仮定だけから利用できる薄い wrapper を公開する。

次に minimum の存在を得る。Finset.exists_min_image / min' / 既存 API を探索し、例えば

    ∃ i₀ ∈ s, ∀ i ∈ s, v_q(f i₀) ≤ v_q(f i)

を使用する。minimum の定義を新設する必要はない。明示 witness 形式を優先してよい。

必須の一般定理：i₀∈s、m=v_q(f i₀)、他のすべての i∈s で m<v_q(f i) なら

$$
\boxed{v_q(\sum_i f_i)=m.}
$$

実装経路：
1. q^m∣f i、U_i=f i/q^m、f i=q^m U_i を得る。
2. q∤U_i₀。もし q∣U_i₀ なら q^(m+1)∣f i₀ となり、m の定義に反する。
3. i≠i₀ では q^(m+1)∣f i から q∣U_i を得る。正の q^m で正当に約分する。
4. s.erase i₀ と Finset.sum_erase_add 等で分離するか、ZMod q へ cast して sum のうち唯一の非零項を残す。
5. q∤∑U_i、∑U_i≠0 より残差 valuation=0。
6. 既存 exact extraction と接続する。

候補名 padic_sum_eq_of_unique_min / padic_sum_eq_min_of_unique_min。名前は既存規約に合わせる。Mathlib に十分な一般定理があれば薄い wrapper でよい。

可能なら、次のより情報量が多い同値も得る（追加候補）：

$$
v_q(\sum_i f_i)>m\iff q\mid\sum_i U_i
$$

および mod q において正規化和は最小付値項の residue の和に等しい。minimum が複数でも上昇するとは限らないことを回帰で示す。唯一の最小項を示すだけで必須成果は満たす。零項を許す一般化や emultiplicity への拡張は今回は不要。

## 3. B2 — GN 有限和への正式接続

固定された GTail_one_eq_sum は以下の形を持つ：

    GTail d 1 a b =
      ∑ k ∈ Finset.range d,
        (Nat.choose d (k+1) : ℕ) * a^k * b^(d-1-k)

GN d a b と GTail d 1 a b の既存一致を使う。k<d の下で i=k+1、i-1=k、d-i=d-1-k。すでに padic_binomial_GN_term_carries があるので再証明しない。

d≥1、a,b>0 の下で term 非零、range d の非空性、term valuation 公式を接続する。GN の有限和表示は既存定理を直接再利用、または薄い名前付き wrapper にする。

以下を実際の GN に適用できる形で公開する（少数の定理でよい）：
- term valuation に共通下界 m がある場合の normalized residual 公式。
- unique minimum の witness がある場合の GN の付値の確定。

carry の有限桁数の仮定 Nat.log q d < bound を維持。必要なら bound=Nat.log q d+1 を使う。Nat.choose の valuation と GN sum の valuation を同一視しない。

## 4. B3 — 指定付値回帰の完結（必須）

既存 GNKummerChannelsAudit.lean を拡張する。ネイティブ計算だけに依存せず、既存 valuation / divisibility / pow lemma を使う。新しい公理依存（native_decide 等）を導入しない。

(1) d=3,a=b=1,q=7：
- GN 3 1 1=7。
- 三つの項 3,3,1 の v₇ はすべて0、GN の v₇ は1。
- 係数 carry count が0の具体回帰を少なくとも一つ追加する。項順は GTail range の順（3,3,1）でよい。
- derivative residue は 5 mod7、既存 digit=4、GN 3 29 1=931 を保持。
- 931=7²*19 より v₇(931)=2 も検査する。

(2) d=2,a=3^r−2,b=1,q=3、r≥1（任意の r）：
- EvaluationDepthFamily.point_pos、GTail_point、point_coprime_value を再利用。
- 二項項 2 と a の v₃ は0。a≠0 と 3∤a を明示する。
- v₃(GN 2 a 1)=r を padicValNat.pow / padicValNat_self 等で証明する。
- d=2 の係数 carry は0。r に依存せず係数側の付値は0、sum 側だけが増えることを一つの回帰にまとめる。
- 余力があれば任意 bound に対する非有界性を valuation の自然数形で公開する。既存の log excess 非有界定理と重複させない。

(3) unique minimum の一般定理を使う具体例：
- q=3、項 [9,3,18] なら唯一の最小付値1、和30の付値1。
- 最小が複数でも上昇しない例 q=3、項 [1,1]、和2の付値0。
- 上昇する例 q=3、項 [1,2]、和3の付値1。
- 同じ値の項を持つ例は Finset の値集合で重複を消さず、添字の有限集合＋関数で扱う。

(4) 既存 exceptional 回帰 d=3,a=3,b=1、GN=21、v₃=v₇=1 と a=4,b=1、GN=31、3∤31 を保持。exceptional excess=0 の既存定理の適用例を加える。d=1 の値1/付値0も回帰で確認する。

## 5. A2 / D — 既存成果の薄い公開接続と監査（必須）

A2: GNPrimeSupportOrder.lean の
- Triple.exists_gnRatioUnit_orderOf_eq_prime
- Triple.prime_dvd_sub_one_of_mem_GNNonExceptionalSupport
- Triple.mod_eq_one_of_mem_GNNonExceptionalSupport

は既に非例外 support の位数と p∣q−1 を与える。新しく証明し直さない。hq.Prime, q∤p, q∣GN p a b、正入力から support membership を作る既存補題を利用し、必要なら Triple.prime_fresh_of_dvd_GN と同形式の薄い wrapper を作る。既存 theorem 自体も監査対象へ追加する。一般指数で d∣q−1 と主張しない。

D: GNBalanceDepthLayers.lean 等の既存
- factorization_pred_mul_log_eq_sum_depths
- GNNonExceptionalValuationExcess_eq_sum_prime_depths
- GNChannelMass_eq_firstLayer_add_repeatedLayers
- GNChannelMass_eq_sum_nonExceptionalLocalMass
- Triple.GNExceptionalValuationExcess_eq_zero_of_oddPrime

を再利用して、正整数/奇素数指数における first layer + repeated layers の意味を公開 API で確認する。既存の有限和の範囲を変えるだけの重複実装は不要。これらは各 prime の有限 valuation の恒等式であって、全 Triple の一様評価ではない。

既存 ABCGNOddPrimeJointContract ε は Type の structure で、hε、p、hp、hpOdd、ρ、C、margin、jointBudget を持つ。ABCConjecture の Prop と混同しない。現行 NOTE-002 の ABCBoundAt ε へ次の薄い橋を追加するか既存同等 API を利用：

    theorem abcBoundAt_of_GNOddPrimeJointContract {ε : ℝ}
      (H : ABCGNOddPrimeJointContract ε) : ABCBoundAt ε := ...

既存 abc_positive_of_GNOddPrimeJointContract と (abcBoundAt_iff_triple ε).2 を使える。必要なら ε>0 ごとの Nonempty contract から ABCConjecture への条件付き帰結を加える。contract の存在そのものを証明したとはしない。

NOTE-009 の主題である一様 residual bound はまだ未証明。定数・指数は T の量化より外側であり、個別 T に依存した選択ではない。局所 lift の一意性から大域一様性を導かない。

## 6. C の追加候補（今回の完了条件外）

一般 Hensel の一桁 lift は完成済み。既存の三次専用 theorem との具体例の照合は受理する。両定理の同値 wrapper を新たな必須条件にしない。

余力があれば、他の q−1 個の digit は正確に valuation j で止まること、derivative residue の安定性、単純根の任意有限深さへの反復を実装してよい。ただし今回の主目的 B/D を妨げない。移動後の global coprime は保存されない場合があるので仮定に注意。q=2 の LTE は第二優先として保留可。

## 7. 検証と完了条件

新規公開宣言全件＋今回再利用する A2/D の主要既存 endpoint を Lean.collectAxioms で監査し、許容 propext / Classical.choice / Quot.sound のみ。既存171宣言の厳格監査を保持する。旧独自公理依存を発見した場合は隠さず、経路を切り替えられるか検討し、未解消なら blocker とする。既存の監査対象を減らさない。旧研究全体の修復は対象外。

既存モジュールを優先し、汎用補題だけが独立する場合は Lib の配置を検討。新規 sorry/admit/axiom、隠れた ABC 仮定、量化順序の変更による問題の弱体化は禁止。

焦点＋既存ABC監査、公開入口、統合ビルド：
~~~bash
lake build DkMathTest.ABC.GNKummerChannelsAudit
lake build DkMath.ABC
lake build DkMath DkMath.FLT DkMath.Lib DkMathTest
git diff --check
~~~

既存8+27+25+38+25+30+18の171宣言について、監査コードが統合入口に残っていることを確認する。最新保存ログの焦点と統合結果を記録し、実行していないものを PASS としない。

更新ファイル：
- IMPLEMENTATION-NOTE008-261212.md（既存の部分実装記録を保持し、continuation の章を追記。完了時のみ表題・状態を更新）
- evidence/validation-note008.txt（最新検証を追記）
- ROADMAP.md（B1/B2/B3、A2/D の接続と監査完了後のみ NOTE-008 完了）

完了条件：
1. 非空有限和における unique minimum の一般定理。
2. GN sum への接続と指定付値回帰。
3. A2/D の既存結果の正確な再利用・公理監査と ABCBoundAt への条件付き橋。
4. 既存18宣言を含む全指定監査とビルド成功。
5. 未実装の第二優先項目、実装済み一般局所則、一様評価の未解決性を区別した報告。

追加候補をすべて閉じる必要はない。A2/D に既存同等定理があればそれを監査し、重複追加なしで完了としてよい。整数 ABC 予想自体は未証明。

まず現 HEAD と作業木を確認し、既存定理探索 → B1 → B2 → B3 → A2/D → 監査・検証・報告の順に進めよ。NOTE-009 の実装は次のレビューまで保留する。
