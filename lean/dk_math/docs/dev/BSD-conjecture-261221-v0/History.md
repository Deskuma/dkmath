# BSD 会話の形式化記録

2026-12-21　会話 cid `6b274865-4eac-83ec-9b9a-9bb40f116a9f`

各段階で `lean/dk_math` から `./lean-build.sh --agent DkMathTest.BSD` を実行した。
このテストは対象モジュールの定理と公理を列挙し、依存公理を
`propext`、`Classical.choice`、`Quot.sound` に限定する。

## 01　GAP-001〜006

- `Lib.Cosmic.Gap.Basic` で既存の `CosmicFormula.GTail` から Body を引く等式を導出。
  多項式の積、合成、反復、尺度変換、原点重複度、一般の中心での分解と指数の一意性を証明。
- `Lib.Cosmic.Gap.Euler` で反復作用の係数公式と `gap_observation` を証明。
  微分値は係数環の元なので、自然数への逆向きの識別には標数零を使用した。
- テストと公理検査に成功。次数 0 の原点評価、次数 13 の重複度、次数 5 の第 3 モーメントを確認。

## 02　GAP-007〜010

- `BSD.Observation` の KUS は自然数の評価値と整数係数多項式を保持する。
  可視係数がともに 0 でも、保持される構造から次数を識別できる。
- `Lib.Cosmic.Gap.Hasse` は Hasse 微分と二項係数、GTail と Taylor 展開の尾部を同定。
  `final_remainder` は最後の一項を取り出す。標数 5 で通常微分が消え、第 5 Hasse 微分が 1 になる例を検査。
- `Lib.Cosmic.Gap.Moment` は任意の多項式のモーメントを導出。
  `Nat.ofDigits X` による桁多項式は基数代入で元の数、1 の代入で桁和を返す。
- テストと公理検査に成功。

## 03　GAP-011〜012

- `DkMath.Lib.Cosmic.Gap.series_normal_form` は非零形式冪級数から冪因子を抽出する。
- `Analytic` で Taylor 形式冪級数と解析的消失次数の一致を無限次数を含めて証明。
  非消失因子の局所分解から、対数微分の極限、正規化した関数の極限と Taylor 係数の一致を導出。
  対数微分の極限から次数を戻す向きには有限次数が必要。
- 3 位の零点と恒等零の無限次数をテスト。公理検査に成功。

## 04　GAP-013

- `BSD.Continuation` で `WeierstrassCurve ℚ` の `LFunction` を直接使用。
  Euler 積の第 1 係数は 1。右半平面での級数の収束と一致を持つ整関数が与えられると、
  一意性、実軸の正の無限遠での極限 1、全点での有限消失次数が従う。
- `BSD.Rank` は楕円曲線と有理点群の有限生成性の下で、階数等式と二方向の含意の組、
  最初の非零係数、局所分解、対数微分極限との同値を証明。
  有理点群の自由性は仮定せず、整数係数での線形独立性を用いる。
- 両方向からの等式復元、階数等式を仮定した階数 2 の係数判定、全対象の公理検査に成功。
  解析接続の構成、有限生成性、両方向の算術命題の証明は入力として残る。

## 05　会話前半の有限計算

- `Intersection` で合同条件の同時像、対数差、偏極、交差数の符号、Gram 行列、
  傾き √2 の直線を確認。交差数を与える幾何学は仮定に分離。
- `Local` で Mathlib の良い還元の局所因子を展開。
  負の Euler 微分を局所多項式で割った形式冪級数の正次数係数が Newton の漸化式に従うことを証明。
  拡大体上の点数との同定は含めない。
- `remainder_order` は二項展開の末項の重複度を証明。次数 2、法 5、負のトレースの例と公理検査に成功。

## 06　重みと極限

- `Window` で区間の重なりと Fourier 変換を積分から導出。
  零周波数を連続延長し、実周波数の逆二乗和の可和性と中心の有限性の下で重複度を抽出。
- `PrimeSum` で指数カットオフに入る素数冪を有限集合として定義し、重みを同定。
  `PrimeEstimate` から極限と階数等式の判定を導出。誤差評価の証明は含まない。
- 負の移動量、零周波数、除外素数、範囲内の素数の例と公理検査に成功。

## 07　公開入口と統合ビルド

- `RankConjecture` に有理点の有限生成性と解析接続の存在を含め、`rankConjecture_iff` を証明。
  `rankFormula_shifted` で変数を s = 1 + u に移した。
- `DkMath.Lib.Cosmic.Gap` と `DkMath.BSD` を公開し、`DkMathTest.BSD` を公開入口経由に変更。
- `./lean-build.sh --agent DkMathTest.BSD` はエラー 0、警告 0。公理検査も成功。
- `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` は終了コード 0、エラー 0、警告 0。
- 追加した Lean 実装には `sorry`、`admit`、独自公理、`native_decide` を使用していない。

## 実装コミット

| 段階 | コミット |
|---|---|
| 01 | `220fb1337` |
| 02 | `ba65cc4f8` |
| 03 | `8efd6869c` |
| 04 | `d40ef96a0` |
| 05 | `e81359b45` |
| 06 | `863858edb` |
| 07 | `9e201bf07` |

[検証報告](./README.md) のローカルリンクと `git diff --check` を確認した。

## 08　Pascal 行と GTail の初区間

- `Lib.NumberTheory.PascalInitial` で任意の正の d の第 1 列から第 p^vₚ(d) 列まで付値の和を決定。
- `Lib.Cosmic.Gap.PascalTail` で任意の法での最初の非零列の判定と、法 p^s での初区間の重複度公式を証明。
  基点に単元を仮定し、零因子のある係数環でも適用可能。
- `./lean-build.sh --agent DkMathTest.BSD` は警告・エラーともに 0 件。
  法 3、9、27 での GN の重複度と、27 行目の第 10 列から切った GTail を検査。公理検査に成功。

## 09　Core・Beam・Gap と係数の gcd

- `CosmicFormula.PascalBeam` で差冪と純冪を接続し、単元を基点とする Beam の多項式としての消失を分類。
  内項の gcd の評価には Mathlib の `Choose` の二定理を使用した。
- `./lean-build.sh --agent DkMathTest.BSD` は警告・エラーともに 0 件。9 行目の法 3 と法 9、18 行目の法 3 を比較。公理検査に成功。

## 10　局所冪和の合同

- `BSD.PascalTrace` は二根の冪和の差を Beam で表し、整数上の二次代数から整数の整除性を引き戻す。
  GN により精度を持ち上げ、良い還元の局所対数微分の係数に適用した。
- `./lean-build.sh --agent DkMathTest.BSD` は警告・エラーともに 0 件。
  q = 3、a = 2 の第 9 項では差が 27 で割れ 81 で割れないこと、p = 2 の場合も検査。公理検査に成功。

## 11　桁上がりによる実行可能な計算

- `carryOrder` は d 行目の r 列以降を繰り上がり数で選別する。
  `tail_order_eq_carryOrder` で多項式の重複度との一致、`carryOrder_initial` で初区間の閉じた式との一致を証明。
- 初区間を越える d = 10、p = 2、r = 3 の重複度 5 と両端の切断を検査。
- `./lean-build.sh --agent DkMathTest.BSD` と `./lean-build.sh --agent DkMath.CosmicFormula DkMath.BSD DkMath DkMath.Lib DkMathTest` は警告・エラーともに 0 件。

## 12　KUS と Euler 作用

- `KUS.PascalObservation` で GN の係数を `cosmicTerm` および前行の隣接和に同定。
  反復 Euler 作用後の Body の係数付値を初区間で証明し、素数冪行全体へ特殊化した。
- `./lean-build.sh --agent DkMathTest.BSD` でテストと公理検査に成功。
  `./lean-build.sh --agent DkMath.CosmicFormula DkMath.KUS DkMath.BSD DkMath DkMath.Lib DkMathTest`
  は終了コード 0、エラー 0、警告 0。追加 6 ファイルの定理宣言は計 51 件。

## 13　考察ノートと整数検算

[GN・GTail、Pascal 行、Core と局所係数](./Pascal-Core-GN-GTail.md) に仮定、証明の流れ、適用範囲、既存モジュールとの接続を記録。
[整数検算](./evidence/pascal_core.py) は切断と精度 128,750 組、局所冪和 1,248 組で一致。
ノート内のローカルリンク 50 件を確認。

| 段階 | コミット |
|---|---|
| 08 | `ac2f52233` |
| 09 | `1f45e7cbc` |
| 10 | `fbaa2c16e` |
| 11 | `4c0c2e6a0` |
| 12 | `7dcd2c458` |

## 14 同時生成と保存

cid: 6b28d93b-a53c-83ec-bacf-97847a08bc82

`Gap.Generation` で再帰と行列の冪、GN、宇宙式の一致を証明。
`Gap.Closure` で有限保存から残余を含む極限、非負項の和、二分分割を導出。
`./lean-build.sh --agent DkMathTest.BSD` 成功。両モジュールの公理監査と自然数の境界例を通過。

## 15 BSD-001・002

`TraceLimit` で整数の反復冪から Teichmüller 代表を構成し、同じ剰余での固定点の一意性を GN から証明。
p ∣ q、n > 0 で冪和の極限と法 p^(t+1) の精度を証明。有限剰余体で良い還元の局所対数微分にも極限を移した。
`./lean-build.sh --agent DkMathTest.BSD` 成功。公理監査、p = 2 の零剰余と p = 3 の負のトレースの例を通過。

## 16 中心の次数と保存則

`Rank` で有限な中心次数を取り出し、中心移動した局所因子、先頭係数、対数微分極限を証明。
`GapObservation` で再帰の第二成分、任意の有限分割、KUS の Hasse 観測を接続。
`RankFormula` は解析次数と算術階数の一致に相当する。
`./lean-build.sh --agent DkMathTest.BSD` 成功。公理監査と中心次数の Hasse 観測例を通過。

## 17 空積と次数の保持

一種類の生成履歴、零次の残余、基数空間の濃度、KUS の観測を接続。
正規化した Pascal 行の総和と、任意の切断位置の尾部を GTail で表す恒等式を証明。
`./lean-build.sh --agent DkMathTest.BSD` 成功。公理監査と空の桁列、等濃度、8 行目の中央と尾部を検証。

## 18 相対観測と単位幅

`DynamicHarmonic` で観測者移動、区間和と上下界、調和近似の累積誤差が Euler–Mascheroni 定数に収束することを証明。
底と指数の両座標で 1 の差を復元し、GN、容量不変量、対数級数、減衰の漸近式を接続。
`./lean-build.sh --agent DkMathTest.BSD` 成功。公理監査、等容量と 8-bit の例を通過。

## 19 BSD-003 の具体例

`BinaryPointCount` で y² + y = x³ の非特異性、奇数次拡大での点数 2^n + 1 と二次拡大での点数 9 を証明。
基礎体の点数 3 から得る Newton 列と基底変換後の点数差が一致し、最初の Beam 合同も満たす。
`./lean-build.sh --agent DkMathTest.BSD` 成功。公理監査と 8 元体上の点数例を通過。

## 20 BSD-004 の有限和

`LocalWindow` は有理素数を ℚ の整数環の高さ 1 の素イデアルに対応させ、完備化の剰余体の濃度を証明。
`GoodOutside E N` の下で実際の局所係数から有限和を構成し、従来の `primeSum` との一致を証明。
階数等式の極限表示は `PrimeEstimate` を仮定する。
`./lean-build.sh --agent DkMathTest.BSD` 成功。公理監査と素数 2 の剰余体の例を通過。

## 21 正規化から指数座標へ

`bodyRatio_eq` と `scale_invariant`、`projectedGap_width` により一般の構造比を指数座標へ移し、逆数を代入して単位幅の級数を復元。
`./lean-build.sh --agent DkMathTest.BSD` と `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` はエラー・警告ともに 0。

## 22 会話の検証ノート

[Gap の生成・保存と BSD への接続](./Gap-Generation-and-BSD.md) に、局所係数と点数、有限和、生成・保存、相対観測、中心次数の関係と仮定を記録。ノート内のローカルリンク 21 件を確認した。

| 段階 | コミット |
|---|---|
| 14 | `f2df59248` |
| 15 | `e433109c9` |
| 16 | `4c837f315` |
| 17 | `6244688bf` |
| 18 | `c5fa3c76e` |
| 19 | `da12296da` |
| 20 | `ddabe3f50` |
| 21 | `2ebce7a36` |

## 23 EGI-001・010　整数線形形式

[研究メモ](./定数%20γ%20は有理数か、無理数か？.md) を起点に、有理数での下界、Dirichlet 近似を使う逆向き、幾何級数による十分条件を `Lib.NumberTheory.IntegerGap` に実装した。
`./lean-build.sh --agent DkMathTest.EulerGamma` 成功。公理監査と分母 3 の例を通過。

## 24 EGI-002・003　局所誤差

`Kernel` で正の実数 n に対する積分表示、GN₂ による分母の同定、両側の狭義不等式を証明。既存の `harmonic_error_hasSum` と接続した。
`./lean-build.sh --agent DkMathTest.EulerGamma` 成功。公理監査と n = 1 の区間を検証。

## 25 EGI-004〜006　内部次数による収束

`Expansion` で有限幾何展開と局所積分の正の残余を証明。正項比較から全体の分解、0 < R_m ≤ γ / 9^m、係数級数の和を導いた。整数化とその増大率を仮定したときの無理数性も証明した。
`./lean-build.sh --agent DkMathTest.EulerGamma` 成功。公理監査、境界比 1/9 と m = 2 の評価を検証。

## 26 調和残余と対数消去の検証

`HarmonicTail` で N(γ − S_N) → 1/2 と有理近似 A_n = 2H_{n−1} − H_{n²−1} → γ を証明。
`Denominator` で最小公倍数による整数化と残余の発散を証明。さらに A_n の既約分母の 2 進付値を求め、n ≥ 2 で整数化誤差 > n/4 を証明した。
`./lean-build.sh --agent DkMathTest.EulerGamma` 成功。公理監査と n = 2, 4, 10 を検証。

## 27 EGI-008・009　対数消去と桁上がり

有限個の素数の付値による対数消去の同値条件を証明。
GTail の単位基点の各係数を D_d で割った場合の最小整数化倍率、中央係数との積の付値、(n+1)D_{2n}² ≤ 16^{2n} を証明。
`./lean-build.sh --agent DkMathTest.EulerGamma` 成功。公理監査と 8 行目での積・商、2 log 2 − log 4 の消去を検証。

## 28 EGI-007　Sondow 型積分

`Sondow` で開正方形上の可積分性、反復積分との一致、正値性を証明。第一冪で分母を抑え、中央係数の評価と合わせて 0 < D_{2n} I_n ≤ 16/√(n+1) と零収束を導出した。
`./lean-build.sh --agent DkMathTest.EulerGamma` 成功。公理監査、中心での重みと n = 256 の厳密上界を検証。

## 29 EGI-007〜009　小数部分による判定

`Criterion` に原論文の整数積・調和線形形式を実装。積の対数の展開と調和部分の整数化を証明。
式 (5) を仮定して、小数部分による判定と候補分母の桁上がり条件を証明。式 (5) は Prop として定義しており、証明は残る。
`./lean-build.sh --agent DkMathTest.EulerGamma` 成功。公理監査と S₁, S₂, A₁, 倍率 4 を検証。

## 30 Wallis 積との接続

中断時の修正 f965e8fb1 を引き継いだ。第 0 層の有限和の Wallis 表示から極限を取り、C₀ = 4 − 2 log π − 2γ を証明した。
残余評価から (4 − 2 log π)/3 < γ ≤ 9(4 − 2 log π)/26 を導いた。
`./lean-build.sh --agent DkMathTest.EulerGamma` 成功。公開入口と公理監査に Wallis を追加した。

## 31 Sondow 線形形式の実効分母

`EffectiveScale` で整数積を展開せずに各素数指数を有限和で計算する。調和形式の分母と素数別対数係数の分母の最小公倍数 Eₙ を定義し、その最小性、Eₙ ∣ D₂ₙ、素数付値の最大値公式を証明した。
縮小した積分の正値性・零収束と、候補分母に対する Eₙ と Kummer の桁上がりによる判定を導いた。判定には従来通り Sondow の積分評価式を仮定する。
`./lean-build.sh --agent DkMathTest.EulerGamma` 成功。公理監査、E₃ = 12、D₆ = 60、E₅ = 1260 および n = 3 の倍率 1200 → 240 を検証。

## 32 γ の研究ノートと全体検証

[EulerGamma-GN-GTail.md](./EulerGamma-GN-GTail.md) に EGI-001〜011 の対応、定理、仮定、未証明範囲をまとめた。
`./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` 成功。エラー 0、警告 0。追加コードの公理監査と差分検査を確認した。

## 33 EGI-Z01〜Z07 と S03

レビュー §4〜§7 の追加候補を検証した。ZetaLayers で座標変換、隣接層差、奇数項ゼータ級数、C₁ の Apéry 定数公式を証明。ZetaMoments で有限保存則、重み 1 と k+1 の和、intrinsicPi への接続を証明した。
ReductionGrowth で削減因子 Fₙ の積・付値公式、残余上界と条件付き無理数性判定を追加した。evidence/euler_gamma_reduction.py により n=1〜300 を有理数の厳密演算で計算した。
`./lean-build.sh --agent DkMathTest.EulerGamma` 成功。エラー・警告 0。公理監査を通過した。

## 34 EGI-S01 の解析部分

SondowMoments で原論文の負対数逆数の積分、単項式二重積分の対角・非対角評価、有限の幾何展開と優収束による極限を証明した。
SondowSeries で各対角・非対角和の極限を求め、符号付き二項和 alternativeLog を用いた Sondow 積分の評価式を無条件に証明した。残る SondowIdentity は alternativeLog = log(Sₙ)/D₂ₙ という有限対数係数恒等式と同値。
`./lean-build.sh --agent DkMathTest.EulerGamma` 成功。公理監査、単項式の逆数・対数の例を通過した。

## 35 EGI-S01 の完了と実効分母の判定

SondowPascal で片側の交代二項和を調和数差で評価し、Pascal 行の横断和を求めた。対数の有限和を再添字付けして alternativeLog = log(Sₙ)/D₂ₙ を証明した。これで全ての正の n に対する SondowIdentity が無条件で成立する。
SondowTheorems に原論文の小数部分判定と、実効分母での判定を追加。n+1 が中央二項係数を割ることから、実効分母での有理性判定も必要十分条件となった。
`./lean-build.sh --agent DkMathTest.EulerGamma` 成功。公理監査、n=1 の評価と n=3 の SondowIdentity を検証。

## 36 レビュー §4〜§8 の研究記録

[EulerGamma-Zeta-Sondow.md](./EulerGamma-Zeta-Sondow.md) に EGI-Z01〜Z07、S01〜S06 の成果、有限計算、判定と残る課題をまとめた。厳密有理数で n=1〜1000 を調べ、977 件で共通分母の削減を確認した。
`./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` 成功。エラー 0、警告 0。追加モジュールの公理監査、差分検査および新規ノート内のローカルリンクを確認した。

| 段階 | コミット |
|---|---|
| 33 | `cb32b1aa1` |
| 34 | `a47a57d63` |
| 35 | `2c25dc4f6` |

## 37 会話抽出と観測位相・有理区間

2026-12-24、cid: 6b2bba8b-edbc-83ec-b631-3ce5e6714691 の会話分岐を抽出した。再利用できる抽出ツールを `baaae5c9d` で確定した。

`bec3d274e` では前方と後方の対数残差、入れ子観測窓、固定整数倍率の位相比の二分定理、Sondow 位相比の等値判定、一般の整数基数における有理位相の周期性、円分多項式による無理性の特徴付けを証明した。既存の対数消去調和近似を用いて γ の DkReal を構成し、任意の正分母を有限の有理区間計算で排除するための必要十分条件を与えた。

`./lean-build.sh --agent DkMathTest.EulerGamma` と `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` が成功。エラー 0、警告 0。追加モジュールの公理監査と、分母 1、3 の排除のカーネル計算を通過した。

詳細は [EulerGamma-ObserverPhase.md](./EulerGamma-ObserverPhase.md) に記録した。

## 38 Farey 窓の衝突と最小正単位

2026-12-25　[レビュー 002 の検証](./EulerGamma-FareyGap.md)。
`5b8a5efb6` で行列式と整数生成群の保存、分母による停止段の上界、γ の分母 122 までの排除を証明した。
`a5e30c81f` で最小正元・任意に小さい残差による判定、格子点数の単調性、有限範囲の共通排除深度を証明した。

各段階で `./lean-build.sh --agent DkMathTest.EulerGamma` が成功。追加 4 モジュールの定理・公理の推移的依存を検査し、許容集合は `propext`、`Classical.choice`、`Quot.sound` とした。
レビューの 8 窓の回帰検査および `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` が成功。エラー 0、警告 0。

## 39 有理区間による Stern–Brocot 更新

2026-12-25　[レビュー 003 の検証](./EulerGamma-FareyUpdate.md)。
`38f9a706b` で有理区間による更新、全深度での保留と衝突の同値、有限経路の健全性と確定条件を証明した。
`d5651f663` で γ の第 16 窓からの再開と 21 手の経路を検証し、分母 3282 以下を排除した。前後の残差和の係数下限と Sondow の不一致から分岐を保証する条件も証明した。

`./lean-build.sh --agent DkMathTest.EulerGamma` と `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` が成功。エラー 0、警告 0。閉区間の端点一致の回帰検査と、追加 2 モジュールを含む推移的公理検査を通過した。

## 40 観測の自動細分と符号付き単位分数展開

2026-12-25　[レビュー 004 の検証と一般化](./EulerGamma-FareySeries.md)。
`7d17e17a0` で任意の発散深度列に対する適応更新の到達条件を証明し、2048 の証明書で第 24 窓と分母下限 4468 を得た。
`894b2db39` で符号付き単位分数の絶対収束、総変動の尾部上界、非零項の無限性と階乗添字での Sondow 不一致の同値を証明した。

`./lean-build.sh --agent DkMathTest.EulerGamma` と `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` が成功。エラー 0、警告 0。追加 4 モジュールの推移的公理監査と、保留を含む 26 回の観測で第 24 窓に達する回帰検査を通過した。

## 41 Farey 級数の復元と実効倍率の位相差

2026-12-26　[レビュー 005 の検証と一般化](./EulerGamma-FareyMultiplier.md)。
`043fd335a` で観測保留時の区間幅を誤差に取り込み、単位開区間上の DkReal を Farey 級数と誤差列から復元できることを証明した。
`40d2c9adb` で部分和が消える可除条件、固定した Sondow 添字での不一致の有限証明書、Pascal の桁上がりを用いた γ の無理性の同値条件を証明した。
同じ添字での項別同値には n = 2, 3 で反例があり、後者では位相差の絶対値が 2/5 を超える。付値の超過が任意に大きな階乗添字で起きるかは未解決。

`./lean-build.sh --agent DkMathTest.EulerGamma` と `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` が成功。エラー 0、警告 0。追加 2 モジュールを含む推移的公理監査と、2/3 の有限復元、倍率 3 の排除、素数付値の回帰検査を通過した。

## 42 層残余の漸近定数と整数帰還

2026-12-26　[レビュー 006 と会話前半の検証](./EulerGamma-MomentPhase.md)。cid `6b2ecc15-4db0-83ee-bf10-dd622918b8d3`。

- `646c3a45b` 行列式 1、正分母の狭義増加、近似列の収束の下で、極限の無理性と分母増分の発散を同値とした。
- `476c5dbb2` 実効倍率の平方根付近に不整除の証人を制限し、添字 8 から 2036 で素数 4073 の付値超過を証明した。
- `e15ad461e` 層の母関数の絶対収束域、スケール微分、ζ の正則化極限、整数化倍率の成長条件を証明した。
- `fadf1fc94` 重み付き残余を 9 の冪で拡大した極限 1/3、整数への接近速度の二分岐、Sondow 積分残差と Farey 尾部の比較を証明した。
- `5a66ed107` 調和誤差の第二補正で旧候補 2579/4468 を排除し、分母下限 21427 と添字 1 から 7 の実効位相不一致を証明した。

`./lean-build.sh --agent DkMathTest.EulerGamma` と `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` が成功。エラー 0、警告 0。追加 6 モジュールの推移的公理監査、線形成長の例、母関数の境界、31 回の観測で 30 手に達する回帰検査を通過した。γ の無理性は未解決。

## 43 奇数基底の分離と三進位相の整数帰還

2026-12-26　[レビュー 007 の検証](./EulerGamma-OddComponent.md)。

- `08fa6f9f3` 奇数基底ごとの二重級数を分離し、3 の主項を引いた後の係数 −1/24 と、3 の全成分を引いた後の係数 1/10 を証明した。
- `7df110f56` 主項との大小関係が第 2 段と第 3 段の間で切り替わること、整数倍率の反復による帰還判定、帰還時の三進位相の漸近係数 b/8 を証明した。
- `700b9caaf` 3 の冪での整数化と Farey 分母の最終的な可除性を結び、3 を除外した Pascal の付値超過による無理性の同値条件を証明した。

`./lean-build.sh --agent DkMathTest.EulerGamma` と `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` が成功。エラー 0、警告 0。追加 4 モジュールの推移的公理監査、符号転換と分母 54 の回帰検査を通過した。全ての正整数倍率で三進位相が閾値 1/10 に無限回到達するかは未解決。

## 44 奇数基底の帰還と基底 5 の有限有理和

2026-12-26　[レビュー 008 の検証](./EulerGamma-RadixReturn.md)。

- `ba828a7f2` 奇数基底の係数を Pascal 係数で正規化し、一般の整数倍率 r で端点 1/r を含む帰還判定と三進位相の閾値 1/9 を証明した。
- `62ca254a0` 基底 5 の隣接する有限和から、実誤差と 5 進付値を同時に制御できる近似を構成し、実効倍率で分母を払う添字の下限を証明した。

`./lean-build.sh --agent DkMathTest.EulerGamma` と `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` が成功。エラー 0、警告 0。追加 3 モジュールの推移的公理監査と回帰検査を通過した。他の層との相殺の制御と γ の無理性は未解決。

## 45 共通背景に対する分母保存と誤差積の下界

2026-12-26　[レビュー 009 の検証](./EulerGamma-ShiftedWindow.md)。

- `8ee5806bf` 差の既約分母を割る素数冪が少なくとも一方の分母を割ること、基底 5 の二候補に任意の共通背景を加えた場合の Sondow 整数化条件、分母を残す候補での誤差積の下界 11/25 を証明した。奇数基底の第二係数を第三の二項係数でも表した。

`./lean-build.sh --agent DkMathTest.EulerGamma DkMath DkMath.Lib DkMathTest` が成功。エラー 0、警告 0。有理分母の補題を含む推移的公理監査と、一方の候補が完全に相殺される例の回帰検査を通過した。

## 46 基底 5 の幾何主項補正と共通素因子

2026-12-26　[レビュー 010 の検証](./EulerGamma-FiveCorrection.md)。

- `c23b46711` 幾何主項による補正の誤差評価と対数表示、補正後の隣接差の既約分母を証明した。Bertrand の仮説で両候補に残る共通素数を取り出し、5 冪分母を保存する候補の誤差積に一様な下界 1/40 を得た。

`./lean-build.sh --agent DkMathTest.EulerGamma DkMath DkMath.Lib DkMathTest` が成功。エラー 0、警告 0。新規モジュールを含む推移的公理監査と、二つの候補に素数 7 が残る回帰検査を通過した。

## 47 補正窓の素数積と Padé 型整数化

2026-12-26　[レビュー 011 の検証](./EulerGamma-PrimeProductPade.md)。

- `3287c5212` 区間素数積の分母可除性と Pascal 側の指数 1、可変背景による最大公約数の除去、素数定理を仮定した誤差積の発散を証明した。Padé 型積分の正値性、指数減衰と最小公倍数による整数化を証明し、log(3/2) と各固定基底 5 成分の無理性を得た。

`./lean-build.sh --agent DkMathTest.EulerGamma DkMath DkMath.Lib DkMathTest` が成功。エラー 0、警告 0。推移的公理監査と素数積の回帰検査を通過した。

## 48 DHNT と e・γ の接続と研究の総まとめ

2026-12-26　[総まとめ](./EulerGamma-DHNTGate.md)。cid `6b2eeb87-a958-83ec-a733-65f148f237f0`。

- `592c0ba3e` DHNT の既存換算に位相、相対格子、正規化誤差、γ の判定群を接続した。内在的 e の有限近似による γ の和・積表示、変形定数のガンマ関数表示、全奇数基底の対数表示と固定成分の無理性を証明した。一般隣接比の Padé 型積分に対する最小公倍数を掛けた後の減衰も証明した。

`./lean-build.sh --agent DkMathTest.EulerGamma DkMath.DHNT DkMath DkMath.Lib DkMathTest` が成功。エラー 0、警告 0。追加 6 モジュールと既存 Padé モジュールの推移的公理監査、変形定数と基底 3 の回帰検査を通過した。
