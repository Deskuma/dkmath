# History of feat/DkMath-theorems-261215-v0

## Log

### 2026/12/15 08:38 JST

#### 目的

会話の `6b1fdb5d-5b68-83ee-89bf-3dd56be27717` にある数式を、仮定、結論、既存の定義との対応が追える形で Lean に移した。
以下の行番号は 5,856 行の会話記録に対応する。重複する解説は一つにまとめた。
表の件数は各ファイルの公開 `theorem` 宣言数で、定義、非公開補題、テスト例を除く。

#### 実装と入口

| 会話の行（docは現在不在なので目安）        | ファイル（DkMath 配下）                                                                       | 件数 | 主な定理                                                                                   |
| ------------------------------------------ | --------------------------------------------------------------------------------------------- | ---: | ------------------------------------------------------------------------------------------ |
| 35–519, 1420–1591                          | [Rotation/CF2D/Bridge/Matrix](../../../DkMath/CosmicFormula/Rotation/CF2D/Bridge/Matrix.lean) |   11 | `relative`, `lagrange`, `phi_star`, `phi_unit`, `shoelace`                                 |
| 519–979, 1667–1804                         | [Multilinear/Selection](../../../DkMath/CosmicFormula/Multilinear/Selection.lean)             |   30 | `big_split`, `body_eq_det`, `cyclic_support`, `extract_alternating`, `wedge_columns`       |
| 1592–1666                                  | [Multilinear/Gram](../../../DkMath/CosmicFormula/Multilinear/Gram.lean)                       |    6 | `hadamard`, `gap_zero_iff`, `gap_columns`                                                  |
| 223–264, 4187–4209                         | [Multilinear](../../../DkMath/CosmicFormula/Multilinear.lean)                                 |    3 | `volume_eq_signed_sum`, `signed_sum_limit`                                                 |
| 5376–5497                                  | [Lib/Cosmic/Tensor](../../../DkMath/Lib/Cosmic/Tensor.lean)                                   |    3 | `ordered_power`, `tensor_power`, `tensor_square`                                           |
| 5421–5456, 5554–5813                       | [Multilinear/Tensor](../../../DkMath/CosmicFormula/Multilinear/Tensor.lean)                   |   19 | `tensor_cosmic`, `tensor_alternating`, `cosmic_formula_LA_of_tensor`, `stereo_wedge`       |
| 4257–4904                                  | [QuadraticEnvelope](../../../DkMath/CosmicFormula/QuadraticEnvelope.lean)                     |   20 | `normalized_tail_limit`, `cross_iff`, `plane`, `rational_dense`, `integer_discrete`        |
| 2601–2974, 3656–3752, 3914–4010            | [PowerCell](../../../DkMath/NumberTheory/Legendre/PowerCell.lean)                             |   19 | `kummer`, `count_real`, `count_delta`, `legendre_iff`, `count_error`                       |
| 2467–2528, 2975–3077, 3194–3913, 5156–5199 | [ShellDefect](../../../DkMath/NumberTheory/Legendre/ShellDefect.lean)                         |   14 | `shell_moebius`, `overlap_correction`, `capacity_excess`, `Q_lt_capacity`, `log_partition` |
| 1048–1334                                  | [EulerDeterminant](../../../DkMath/RH/EulerDeterminant.lean)                                  |   22 | `leibniz_limit`, `beta_det_limit`, `magnitude_det`, `logSum_im`, `first_wave`              |
| 1121–1179, 2349–2397, 5124–5155            | [LeibnizBoundary](../../../DkMath/RH/LeibnizBoundary.lean)                                    |    7 | `LFunction_chi4_one`, `dedekindZeta_rat`, `xi_reflection`                                  |

合計 11 モジュール、公開定理 154 本。入口は `DkMath.Lib`、`DkMath.CosmicFormula`、
`DkMath.NumberTheory.Legendre`、`DkMath.RH` に接続した。

#### 証明の要点

* **行列式**　行テンソルの全座標を列選択写像で添字付けする。
  重複のある写像の寄与を R、偶・奇置換の寄与を P・N とすると、
  Big = R + P + N、permanent = P + N、det = P − N。
  行列式の符号と幾何学的体積の絶対値を区別した。
  巡回行列では一行で右隣を選ぶと単射性から次の行でも右隣が必要になり、全周へ伝播する。
  係数によっては残り二項もゼロになる。
* **Gram**　零列があれば行列式はゼロ。全列が非零なら各列を正規化する。
  グラム行列の固有値の和は次元に等しいので、各 λ に対する λ ≤ exp(λ − 1) を掛けると
  行列式は 1 以下になる。等号のとき全固有値が 1 となり、スペクトル定理から直交性が従う。
  二次元では既存の `Vec.q2_star` から Gap が内積の二乗となる。
* **テンソル**　非可換環の冪差は積の順序を固定した望遠和で証明した。
  中心 M と半差 D は `CosmicFormulaLinear` の規約 D = (C − A)/2 を使った。
  内積縮約は反対称成分を消し、外積への写像は対称成分を消す。
  `altPart_ne_zero` は直交単位ベクトルで前者の核に非零元があることを示す。
* **交点と極限**　異なる二直線の交点には y + u² = (a − b)²/4 > 0 が必要で、
  正の平方根から逆に二直線を構成できる。鏡像との和集合が除くのは原点だけである。
  Taylor 係数の回収には穴あき近傍上の商と `GTail` の連続性を使った。
* **平方間**　上端を除くため幅から 1 を引く。Kummer の床関数差は
  `Nat.log q ((P+u)^d - 1) < b` を満たす任意の b に対し、1 ≤ j < b の有限和で足りる。
  平方間の素数の個数は、既存の小素数被覆の補集合、Möbius 和、二重計上を戻す整数式の三通りで表した。
  Q の標的の単射性により、過剰分を未使用位置と余因子の二つの非負成分に分けた。
  n ≥ 3 なら中央 n(n + 1) は未使用なので第一成分は正になる。
* **級数**　正負の部分和はそれぞれ発散する。β(1) は自然順の極限を計算し、
  実数 x > 1 の交代級数の剰余評価を x → 1⁺ に移して解析接続した L 関数と同定した。
  素数積の対数には各因子の主値対数の和を用い、指数を取ると元の積に戻ることを示した。

#### 成立範囲と注意点

* 選択数の偶奇等分には次元 2 以上、冪による境界計数には正の次数が必要。
  正の次数と正の増分を使う Pascal Cell の階乗表示では自然数の切り捨てによる端点の崩れを防いだ。
* `Q_lt_capacity` は Q とその上界の比較である。全ての平方間での素数存在には
  Q + E < log B が必要で、`defect_negative_iff` がこの同値を示す。
  `model_growth` は期待値として使う式のみの極限、`count_error` は素数計数誤差を仮定した変数変換である。
* 無限 Euler 積の極限と有理数体の Dedekind ゼータの同定は Re(s) > 1。
  有限素数集合での対数展開は Re(s) > 0。臨界線上の一次波は対数展開の一項である。
  鏡映対称性だけから零点の実部は決まらない。会話中の RH・ERH の証明報告や歴史的記述は証明の前提に含めていない。
* 既存の巡回行列式、二項展開、CF2D の測度、Q の床関数表示、θ・ψ の表示を再利用できる。
  動画の切断操作や、仮説として述べられた予想を恒等式と同一視しない。

#### 検証

* `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` が成功。119.06 秒、エラー 0 件、警告 0 件。
* [MultilinearAudit](../../../DkMathTest/CosmicFormula/MultilinearAudit.lean) は 3 次の重複 21 項、
  符号が異なる行列、Pascal Cell、平方間の小さい端点、交点集合からの原点除外を検査する。
  新規 11 モジュールの定理と公理に対して `Lean.collectAxioms` を実行し、
  `propext`、`Classical.choice`、`Quot.sound` 以外への依存があれば失敗させる。
* `git diff --check` と新規ファイルの末尾空白・リンク先の検査を行った。

### RPO2 実装チェックポイント（2026-12-15）

[改訂設計書](../../../DkMath/Analysis/docs/real-polygon-phase-overlap-theta-implementation-plan-260725.md)
の基準から着手時の `dcd01a74ee7f` まで、DkMath 内の変更は設計書のみ。
以下のコマンドは `lean/dk_math` で実行。各段階で
`./lean-build.sh --agent DkMathTest.CosmicFormula.Rotation.CF2D.DyadicPhaseReview`
を再実行し、その時点までの新規モジュールをまとめて検査した。
[検査コード](../../../DkMathTest/CosmicFormula/Rotation/CF2D/DyadicPhaseReview.lean)
は定理・公理の `Lean.collectAxioms` の和集合を検査し、全宣言から
`ConstantInfo.getUsedConstantsAsSet` を再帰的にたどって
`Real.pi`、実数・複素数の標準 sin / cos を拒否する。
`Basic` は Mathlib 全体を import するので、DkMath の import 経路と証明の依存は別に検査した。

#### RPO2-003　符号付き位相と稠密性

* `./lean-build.sh --agent DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseAlgebra`
  と上記テストが成功。最終検査はエラー・警告とも 0 件。使用公理は
  `propext`、`Classical.choice`、`Quot.sound`。禁止依存なし。
* DkMath の推移的 import は本体を含め CF2D 内の 12 ファイル。
  `DyadicPhase` から `HalfKernelRefinementGeometry`、`IntrinsicBounds`、
  `IntrinsicPi` に至る経路にも標準円との比較層は含まれない。
* `sequence_kernel_sq` と `zpow_mul` で負の添字も含めて細分化し、
  共通の深さで分子を比較した。`initial_kernel_pow_four` と
  `initial_kernel_sq_val` を周回・半周に使用。
  `DyadicPhase.vertex_of_index` により元の半開区間の頂点との一致を確認した。
  `floorPhase_error` から負の位相を含む稠密性を得た。

#### RPO2-004　弦長の一様評価

* `./lean-build.sh --agent DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseBounds`
  で本体を検証。初版の監査で `PiLp.instDist` → `Real.rpow` → `Complex.cpow` →
  `Complex.log` → `Complex.arg` → `Real.arcsin` → `Real.sin` の依存を検出した。
  `Vec.d₂` を平方根で直接定義し、共役積の第一座標を `Vec.q2_star` と
  `Vec.q2_conj` で評価して三角不等式を証明した。積距離には
  `Vec.dist_toProd_le` の片方向の評価を使う。
* `halfPerimeterApprox_eq_areaApprox_succ` で一周の弦長総和を計算。
  `Vec.d₂_star` により各辺を同じ長さに帰着し、符号付き添字の差について帰納した。
  `areaApprox_le_four` と `areaApprox_le_intrinsicPi` からそれぞれ定数 8、
  2 intrinsicPi を得た。31/32 と 33/32 の継ぎ目も検査。
* 修正後の本体を含むテストビルドがエラー・警告とも 0 件で成功。
  DkMath の依存は CF2D 内の 14 ファイル（003 に本体と Topology が追加）。
  2 モジュールの監査は前段と同じ 3 公理、禁止依存なし。

#### RPO2-005　完備な座標対への拡張

* `./lean-build.sh --agent DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseCompletion`
  で本体を検査し、稠密性の型変換を修正後、上記テストで本体も再ビルド。
  エラー・警告とも 0 件。DkMath の依存は本体を足した 15 ファイル。
  3 モジュールで同じ 3 公理、禁止依存なし。
* `Dense.lipschitzWith_extend` で実座標対へ拡張し、
  `continuous_vec_iff` と `DenseRange.equalizer` で元の位相での連続性と一意性を得た。
  `tendsto_dyadicKernel` は任意の収束する二分近似に適用できる。
  `DenseRange.induction_on₂` により弦長評価を両定数のまま移した。
  `intrinsicPoint_q2` の後で `intrinsicKernel` を構成。
  `intrinsicPoint_floor_error` は任意の実位相で 8/(4·2^n) 以下。
  実数上の非計算的な拡張である。

#### RPO2-006　実数位相核族

* `./lean-build.sh --agent DkMath.CosmicFormula.Rotation.CF2D.IntrinsicKernelFamily`
  と上記テストがエラー・警告とも 0 件で成功。新規 4 モジュールの公理の和集合は
  `propext`、`Classical.choice`、`Quot.sound`。禁止依存なし。
  テストで import 済みの DkMath モジュールを列挙し、CF2D 内の 17 ファイル
  （005 に本体と `CFSinCos` を追加）の範囲を外れたら失敗するようにした。
* 核積の連続性 `Vec.continuous_star` と稠密な位相対から
  `intrinsicPoint_add` を証明。床関数の加法性は不要。
  `intrinsicKernelFamily` を構成し、`KernelFamily.kernel_add_star`、
  `KernelFamily.cfsin_neg`、`UnitKernel.q2_act` の既存 API と接続した。
  0、1/4、1/2、3/4、1、負の 1/4、整数周回と任意の初期ベクトルの保存則を検査。
  周期 1 は証明済み。最小正周期と単位境界への全射性は別の課題。

#### 公開入口と全体検証

* `DkMath.CosmicFormula.Rotation.CF2D` から 4 モジュールを、
  `DkMathTest` から `DyadicPhaseReview` を公開。
* `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` が成功。
  52.09 秒、終了コード 0、エラー 0 件、警告 0 件。
* `git diff --check`、新規 Lean ファイルの末尾空白・未証明箇所・追加公理の検査、
  設計書と履歴の追加リンクの検査に合格。

### RPO2 追加案件　最適定数・最小周期・内在的偏角（2026-12-15）

着手時 `f8e44cb03` の RPO2-003〜006 に対する `__feat.md` 第 9〜12 節の追加提案。
追加の各段階で `lean/dk_math` から
`./lean-build.sh --agent DkMathTest.CosmicFormula.Rotation.CF2D.DyadicPhaseReview`
を実行。前節と同じ import・証明依存・公理の検査を追加モジュールにも適用した。

#### 最適 Lipschitz 定数と周期分類

* `IntrinsicKernelPeriod` の一辺の比は `phaseCount_mul_stepChord` により
  2 areaApprox(n+1) となる。`areaApprox_monotone` と上限の性質から、
  弦長に対する定数 2 intrinsicPi の最適性を `IsLeast` として証明した。
* 正周期 p の整数倍を `abs_sub_round` で半周点に近づける。距離 2 と
  `intrinsicPoint_bound` から p ≥ 1/2。0 < p < 1 なら 1−p にも適用して
  p = 1/2 を得るが、`intrinsicKernel_half` と矛盾する。
  床を引いて整数周回を分類し、位相差が整数のときに限り核が一致すると示した。
* テストと本体が成功。エラー・警告とも 0 件。5 モジュールの監査で
  許可した 3 公理のみ、禁止依存なし。

#### 単位境界への全射性

* `IntrinsicKernelSurjective` の `intrinsicPoint_core_surjOn` は半周区間の
  第一座標に `intermediate_value_Icc'` を適用する。`intrinsicPoint_q2`
  で第二座標の符号以外が定まり、`intrinsicKernel_neg` で符号を選べる。
  全ての単位核に絶対値 1/2 以下の位相が存在し、`range_intrinsicPoint`
  は像を二乗和 1 の集合と同定する。
* (3/5, −4/5) を検査。テストと本体が成功。エラー・警告とも 0 件。
  6 モジュールの監査で同じ 3 公理のみ、禁止依存なし。

#### 周期商と内在的偏角

* `IntrinsicArgument` は `Function.Periodic.lift` で核を
  `IntrinsicPhase = AddCircle (1 : ℝ)` へ降ろす。位相差の分類と全射性から
  `intrinsicPhaseKernel_bijective` を得て、商のコンパクト性と二座標の
  Hausdorff 性を `Continuous.homeoOfEquivCompactToT2` に渡した。
* 同相写像の逆 `intrinsicArgument` の連続性、相互の逆写像則、積と逆元の
  偏角を証明。整数周回と相対位相を検査。テストと本体はエラー・警告とも 0 件。
  7 モジュールの監査で同じ 3 公理のみ、禁止依存なし。

#### 非零状態の極座標

* `Vec.q2_nonneg`、`Vec.q2_eq_zero_iff`、`Vec.q2_pos_iff_ne_zero` の三つを
  `EuclideanPhase` から `RealSquareMass` へ名前・型・証明を保って分離した。
  `./lean-build.sh --agent DkMath.CosmicFormula.Rotation.CF2D.RealSquareMass DkMath.CosmicFormula.Rotation.CF2D.EuclideanPhase`
  で既存側の import を検証し、エラー・警告とも 0 件。
* `NonzeroState` は原点を型で除く。`Vec.q2_scale` で正規化した方向が単位核になることを示し、
  `NonzeroState.argument` によって連続な周期商値の偏角を得た。
  `intrinsicPolarHomeomorph` は正の半径と偏角による復元、逆向きの再抽出、
  双方向の連続性を含む。全周で連続な実数代表の選択は行わない。
* `IntrinsicPolar` とテストが成功し、エラー・警告とも 0 件。
  DkMath の推移的 import は CF2D 内の 22 モジュール。前段の 4、追加の 4、分離した 1 の
  計 9 モジュールの監査で `propext`、`Classical.choice`、`Quot.sound` のみ。
  標準三角関数・`Real.pi` への禁止依存なし。

#### 追加分の統合検証

* CF2D の集約に追加した 5 ファイルで、新規定理・補題 33 件と既存補題 3 件の分離を確認した。
  `RealSquareMass` へ移した 3 件は旧ファイルの該当箇所と一致する。
* `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` が 139.08 秒で成功。
  終了コード 0、エラー 0 件、警告 0 件。
* `git diff --check`、新規ファイルの末尾空白と未証明箇所、設計書に追加したリンクを検査した。

### 直進 Gap と GN からの内在的 e（2026-12-15）

着手時 `429ac9194` では冪交換の連続極限、Wallis 積、
銀比係数は既存。相対成長と GN の極限および上限の内在的な構成を追加した。

#### 有限段階と上限

* `DkMath.Lib.Cosmic.ExpAccumulation` は有限有理近似 `cosmicExpQ` を定義する。
  d ≥ 1 の下側 E_d と上側 U_d は同じ因子 1 + 1/d の d 乗と d+1 乗。
  隣接する因子の比 1 − 1/(d+1)² と逆比 1 + 1/(d(d+2)) に
  `one_add_mul_le_pow` を適用して両側の狭義単調性を得た。U₅ < 3 が共通上界になる。
* `DkMath.Lib.Cosmic.IntrinsicE` は正次数の有理数列を実数に埋めた値域の上限。
  2 < intrinsicE < 3 と 0 < intrinsicE − E_d < 3/d を証明した。
  `add_pow_eq_mul_GTail_one_add_gap` で正規化 GN と E_d の差は正確に 1/d^d。
  非零単位 u で GN 単独でも狭義単調な正次数列の上限が同じと示した。
  収束定理は次数ごとに異なる単位でも十分大きな次数で非零なら成立する。
* `./lean-build.sh --agent DkMathTest.Lib.Cosmic.IntrinsicEAudit` 成功。エラー・警告 0 件。
  DkMath の依存は上記 2 ファイルと既存の `Lib.Cosmic.GTail` のみ。
  全宣言の依存をたどり実数・複素数の指数、対数、標準 sin / cos、実数冪、標準 π への依存なし。
  依存公理は `propext`、`Classical.choice`、`Quot.sound` のみ。

#### 既存研究との比較

* `./lean-build.sh --agent DkMath.Lib.Cosmic.IntrinsicEBridge` と
  `./lean-build.sh --agent DkMath.CosmicFormula.GapAccumulation` が成功。エラー・警告 0 件。
  `Real.tendsto_one_add_div_pow_exp` と極限の一意性で標準の exp 1 に一致。
  `powerSwap_branch_y_eq_t_mul_x` で二座標が (E_d, U_d) と一致し、
  `powerSwap_branch_limit_to_e` から穴あき近傍の極限も得た。
  `inv_alpha_eq_e_mul_delta` により銀比係数と接続。直進成長と対称積を対にした
  極限の第二座標は `tendsto_cosmicPartialQ_pi_div_two` と
  `intrinsicPi_eq_real_pi` を使う比較層の結果。

#### 素数対数と指数微分差分

* [PrimeLogIndependence](../../../DkMath/Lib/NumberTheory/PrimeLogIndependence.lean)
  で全素数を添字とする実対数族の有理線形独立性を証明した。
  `LinearIndependent.iff_fractionRing` で整数係数に帰着して、正負の部分を自然数の積に分ける。
  対数の単射性で積を同定し、`Nat.factorization_prod_apply` で各係数を回収した。
* [ExponentialDifferential](../../../DkMath/CosmicFormula/ExponentialDifferential.lean)
  で 1 と i intrinsicPi の組、素数対数族に i intrinsicPi を加えた族の有理線形独立性を証明した。
  有理数体上の複素数体の普遍微分 D から w(z) = D z − exp(z)⁻¹ • D(exp z)
  を構成し、加法性・有理線形性、1・半周点・素数対数での値を証明。
  有限集合 s に対し dimℂ span(w(s)) ≤ dimℚ span(s) を証明した。
  逆の次元不等式、シャヌエル予想、e と π や素数対数族の代数的独立性はこの証明には含まれない。
* `./lean-build.sh --agent DkMathTest.CosmicFormula.GapAccumulation` 成功。エラー・警告 0 件。
  比較層と素数対数・微分差分の 4 モジュールを `Lean.collectAxioms` で検査した。
  許可した 3 公理以外への依存なし。

#### 公開と全体検証

* 新規 6 モジュールで補題を含む 50 定理を追加。DkMath.Lib、DkMath.CosmicFormula、
  DkMathTest から各層を公開した。
* `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` 成功。
  36.04 秒、終了コード 0、エラー 0 件、警告 0 件。
* 新規ファイルの未証明箇所・追加公理・末尾空白と `git diff --check` を検査した。

### 2026/12/15 18:19 JST

#### 正規化 GN の有理近似と半周点の微分

* `normalizedGNQ` は自然数で (d+1)^d − 1 と d^d を計算してから有理数の商を取る。
  正次数と任意の非零単位について `normalizedGNQ_cast` で実数の GN に接続。
  `cosmicExpUpperQ` と合わせた幅は E_d/d + 1/d^d に等しい。
* `intrinsicE_eq_iSup_normalizedGNQ` と `intrinsicE_eq_iInf_cosmicExpUpper` は
  ともに d = n+1 を使う。次数 0 の上側近似は 1 であるため、下限の対象から除いた。
  標準指数関数との同定は比較層の `exp_one_eq_iSup_normalizedGNQ` に置いた。
* i² = −1 の普遍微分から D i = 0 を示し、積の微分則と既存の半周点の定理で
  `expDifferentialGap_halfTurn_eq_I_smul` を得た。
* [12 月の研究日誌](../../../../../Journal/261215-1819-rational-gn-approximations-converge-to-e.md)
  に 7 月 5 日の Gap 累積設計と 7 月 31 日の冪交換の極限を結ぶ記事を登録した。

#### 検証

* `./lean-build.sh --agent DkMathTest.Lib.Cosmic.IntrinsicEAudit DkMathTest.CosmicFormula.GapAccumulation`
  成功。次数 0・1・2・3・10、負の単位、上下の挟み込み、幅と上限・下限の一致、
  標準の π による半周点の式を検査した。内在的構成の禁止依存なし。
  検査対象の公理は `propext`、`Classical.choice`、`Quot.sound` の範囲内。
* `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` 成功。
  35.84 秒、終了コード 0、エラー 0 件、警告 0 件。
