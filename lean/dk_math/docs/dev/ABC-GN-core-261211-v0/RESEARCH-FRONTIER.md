# ABC × GN の証明境界

2026-12-13　NOTE-001〜013　`dev/ABC-GN-core-261211-v0`

整数 `ABCConjecture` は **OPEN**。NOTE-010 の出力計数では、出力ごとに全ての原始分解を調べたとき、例外出力の個数が \(2X^{1-\eta/2}\) 以下になると証明した。ABC と同値な目標は、各 \(\eta\) でこの個数が **X に依存せず有界** となること。三次殻には別の部分結果があり、\(b=1\) の全入力で指数 \(1/6\) の線形モーメントを得た。

ソースの起点は [DkMath/ABC](../../../DkMath/ABC/)。以下の宣言は特記しない限り `DkMath.ABC` 内。
\(T>0\) は `Triple` の \(a+b=c,\ \gcd(a,b)=1\) に \(a,b>0\) を加えたもの。
\(H=\log c,\ R=\log\operatorname{rad}(abc),\ g=H-R,\ Y=X+1\) とする。正入力では \(H,R>0\)。

## PROVED

### 1. 正規化と局所・大域の接点

| NOTE | ソースと主要宣言                                                                                                                                                                                                                                                                                                     | 証明されている範囲                                                                                                                                                                                                                                                                                |
| ---- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 001  | `SquareTailGapIdentity.lean` の `Triple.c_mul_rad_ab_eq_sqTail_mul_rad_abc`、`ABCEpsilonIdentity.lean` の `Triple.quality_eq_one_add_abcEpsilon`                                                                                                                                                                     | \(c\ne0\) で \(c\,\operatorname{rad}(ab)=\operatorname{sqTail}(c)\operatorname{rad}(abc)\)。正入力で quality は \(1+g/R\)。旧 ABC 公理は撤去された。                                                                                                                                              |
| 002  | `ABCMainTheorem.lean` の `abcBoundAt_iff_triple`、`abcBoundAt_iff_natural`                                                                                                                                                                                                                                           | 各実数 ε で `ABCBoundAt ε` の自然数版、正の Triple 版との同値。定数 \(K\ge1\) は全入力に共通。                                                                                                                                                                                                    |
| 003  | `ABCUniformEquivalence.lean` の `abcBoundAt_iff_gap`、`abcBoundAt_iff_squareTail`、`abcBoundAt_iff_quality`、`ABCFiniteException.lean` の `abcConjecture_iff_finite_epsilonExceptions`                                                                                                                               | 各 ε の上界は \(\exists C\ge0,\ \forall T>0,\ g\le\varepsilon R+C\) と同値。全 ε>0 での主張は各 δ>0 について \(g/R>\delta\) の正の Triple が有限であることと同値。                                                                                                                                |
| 004  | `MasonStothersBridge.lean` の `PolynomialBridge.mason_add_max_of_derivative`、`PolynomialBridge.mason_add_max_of_nonconstant`、`PolynomialBridge.depth_sum_le_wronskian`                                                                                                                                             | 体上で \(A+B=C\)、各多項式は非零、A,B は互いに素。微分の一つが非零なら最大次数+1 は積の radical の次数以下。標数 0 では非定数性で十分。Wronskian による次数評価にはその非零条件を使う。                                                                                                           |
| 005  | `PolynomialGN.lean` の `PolynomialGN.pow_add_GTail`、`PolynomialGN.unit_GTail_squarefree`、`PolynomialGN.GTail_frobenius`、`PolynomialGN.wronskian_pow_ne_zero_iff`                                                                                                                                                  | \((P+U)^d=U^d+P\,G_d\), \(G_d=\mathrm{GTail}\ d\ 1\ P\ U\)。\(d\ge1\) かつ体で \(d\ne0\) なら単位入力 \(P=X,U=1\) の \(G_d\) は平方自由。標数 p で \(P\ne0\) なら \(G_{p^r m}=P^{p^r-1}G_m^{p^r}\)。                                                                                              |
| 006  | `PolynomialMultiplicityDerivative.lean` の `PolynomialMultiplicityDerivative.emultiplicity_derivative_exact`、`PolynomialMultiplicityDerivative.gcd_derivative_associated_divRadical`、`PolynomialGNReducedBudget.lean` の `PolynomialGN.GTail_reduced_depth_budget`                                                 | 非零 F 中の既約 f の重複度 \(m\ge1\) で \(m\ne0\) が体で成立し \(f'\ne0\) なら微分後は \(m-1\)。標数 0 では \(\gcd(F,F')\) と divRadical F が同伴。下記の reduced 評価も成立。                                                                                                                    |
| 007  | `IntegerPolynomialTransport.lean` の `IntegerPolynomialTransport.eval_GTail`、`IntegerPolynomialTransport.exists_positive_integer_certificate_of_rat_coprime`。`EvaluationDepthDefect.lean` の `valuationExcess_mul_gcd_identity`。`EvaluationDepthFamily.lean` の `EvaluationDepthFamily.valuationExcess_unbounded` | 評価は GTail を保存する。ℚ 上の互いに素性から整数での固定の正の Bézout 定数を得る。\(x,y\ne0\) で excess の積公式の補正項は \(+\log\operatorname{rad}(\gcd(x,y))\)。\(X+2\) を \(3^r-2\) で評価すると \(r\ge1\) で excess は \((r-1)\log3\)。                                                     |
| 008  | `GNKummerChannels.lean` の `Triple.padic_GN_eq_exponent_of_odd_boundary_pos`、`padic_gnBinomialTerm_carries`、`padic_GN_eq_of_unique_min_term`、`cubic_sum_cancellation_seven`。`GNGeneralHenselLift.lean` の `Triple.existsUnique_GN_lift_digit`                                                                    | 正入力、奇素数 \(q\mid a,\ d\ge1\) で \(v_q(GN_d)=v_q(d)\)。carry は各項に適用し、唯一の最小項があるときに和の付値が確定する。同率最小では消去が起こり得る。\(d\ge2,\ q\) 素数、\(q\nmid d,\ j\ge1,\ q^j\mid GN_d\) なら \(a+tq^j,\ 0\le t<q\) の次桁は一意。移動後の大域的互いに素性は別条件。   |
| 009  | `GNUniformCalibration.lean` の `Triple.GNCalibrationResidual_error`、`abcBoundAt_iff_GNCalibrationBoundAt`、`abcConjecture_iff_cubicCalibration`。`GNCalibrationDepthFrontier.lean` の `exists_cubic_seven_depth`、`Triple.GNCalibrationResidual_le_of_output_debt`、`Triple.GNCalibrationResidual_le_of_squarefree` | 固定奇素数 p、任意の実数 ε で calibration と `ABCBoundAt ε` が同値。固定 p=3 でも全 ε>0 の主張は ABC と同値。\(b=1\) で 7 進深さは非有界。ε≥0 かつ \(\operatorname{sqTail}(c)\le B\operatorname{rad}(ab)\), \(B\ge1\) なら残差は \((p-1)\log B+\log p\) 以下。平方自由な c では \(\log p\) 以下。 |

`PolynomialGNReducedDivisibility.lean` の `PolynomialGN.GTail_reduced_divisibility` は \(d\ge1,\ (d:k)\ne0,\ P,U\) 互いに素、\(U,P+U\ne0\) の下で四つの divRadical の積が \(W(U,P+U)\) を割ると示す。さらに \(PG_d\ne0,\ W(U,P)\ne0\) なら
\[
 E_{\rm pol}(U)+E_{\rm pol}(P+U)+E_{\rm pol}(P)+E_{\rm pol}(G_d)\le\deg W(U,P).
\]
ここで \(E_{\rm pol}\) は `PolynomialBridge.depthDegree`。評価後の整数の過剰付値への無条件の置換は NOTE-007 の族で破れる。

### 2. NOTE-010 A と B

`GNCalibrationExactCutoff.lean` で \(U=\mathrm{GNNonExceptionalSupport}\ p\ a\ b,\ v_q=v_q(GN_p),\ S=\sum_U\log q,\ M=\sum_Uv_q\log q\) と書く。任意の Triple、自然数 p、\(K\ge1\) で

\[
 A_K=\sum_U\min(v_q,K)\log q,\quad
 T_K=\sum_U(v_q-K)_+\log q,\quad
 KS-A_K=\sum_U(K-v_q)_+\log q,\quad M=A_K+T_K.
\]

- `GNCalibrationDepthTail_eq_sum_truncated`、`GNChannelMass_eq_shallow_add_tail`、`GNCalibrationShallowSlack_eq_sum`、`GNCalibrationShallowMass_bounds`、`GNChannelMass_eq_cutoff_sub_slack` が上式と \(0\le A_K\le KS\) を与える。
- `GNCalibration_cutoff_one` で \(A_1=S,\ T_1=E,\ S-A_1=0\)。`GNCalibrationDepthTail_step` で \(T_K=T_{K+1}+L_{K+1}\)。`GNCalibrationDepthTail_nonneg`、`GNCalibrationDepthTail_antitone` は \(K=0\) も含む。
- `exists_cubic_tail_gt` は \(\forall K\ge1,\forall B\in\mathbb R,\exists T>0,\ T_K(T,3)>B\)。R に比例する予算への反例にはならない。
- `GNCalibrationBoundAt_iff_exact_cutoff` は、固定 K で \(\exists C\ge0,\forall T>0,\ A_K+T_K\le(p-1)(1+\varepsilon)R+C\) と `GNCalibrationBoundAt p ε` を同値にする。

`ABCHeightFrontier.lean` の `abcConjecture_iff_heightFrontier` が与える同値は

\[
 \mathrm{ABCConjecture}\iff
 \forall\,0<\eta<1,\ \exists N\in\mathbb N,\ \forall T>0,\ c\ge N\Rightarrow (1-\eta)H\le R.
\]

`Triple.height_lt_iff_epsilon_exception` は \(\delta=\eta/(1-\eta)\) で違反と \(g/R>\delta\) を対応させる。必要なものは \(R/H\) の下側の制約であり、比が 1 に収束するとは言えない。
`not_abcBoundAt_iff_high_gap` と `not_abcBoundAt_iff_high_cubic_residual` は、任意の実数 ε で `¬ ABCBoundAt ε` が以下の各条件と同値であると示す。

- \(\forall B\in\mathbb R,\forall N\in\mathbb N,\exists T>0,\ c\ge N,\ g-\varepsilon R>B\)。
- 同じ量化で \(\mathrm{GNCalibrationResidual}(T,3,2(1+\varepsilon))>B\)。

`not_abcBoundAt_iff_unbounded_gap` では高さ条件を外せる。有界高さの集合が有限という事実だけを使う。\(R\to\infty\) を仮定せず、失敗自体も仮定なしには主張しない。

### 3. NOTE-010 で得た全分解に対する部分結果

`ABCHeightDensity.lean` の `abcHeightExceptionalOutputs η X` を \(F_\eta(X)\) と書く。これは \(1\le c\le X\) のうち、**少なくとも一つ**の正の原始分解が高さ条件に違反する c の集合である。同じ c は一度だけ数える。
`card_le_of_oddPart_le` は \([1,X]\) の任意の部分集合で oddPart が Y 以下なら個数を \(2\sqrt{X}\sqrt Y\) 以下に抑える（この補題だけ Y は任意の自然数）。
`abcHeightExceptionalOutputs_card_le` と `abcHeightExceptionalOutputs_density_zero` により \(0<\eta<1,\ X\ge1\) で
\[
 \#F_\eta(X)\le 2X^{1-\eta/2},\qquad \lim_{X\to\infty}\#F_\eta(X)/X=0.
\]
`abcConjecture_iff_bounded_height_count` により \(\forall\,0<\eta<1,\exists B\in\mathbb N,\forall X,\#F_\eta(X)\le B\) は ABC と同値。この定数評価は未証明。

### 4. NOTE-010 C と三次殻

\(Q(a)=a^2+3a+3,\ b=1,\ 0\le a\le X\)。非例外素数のうち付値が 2 以上のものを**その全指数**で掛けた値を \(m(a)=\mathrm{GNNonExceptionalRepeatedPart}\ 3\ a\ 1\) とする。
`GNExcessCubicRealizedLargeModulusSpace X` は実現した \(m(a)>Y\) の集合。任意に選んだ反復因子や入力の多重集合を追加しない。`GNExcessCubicRealizedModuli.lean` の `GNExcessCubicRealizedLargeModulusSpace_exists_witness`、同接頭辞の `_dvd_quadratic`、`_interval_lt`、`_height_le`、`_prime_sq_dvd`、`_prime_mod_three_eq_one` により
\[
 0<a\le X,\quad m\mid Q(a),\quad Y<m\le3Y^2,\quad
 q\ \text{prime},\ q\mid m\ \Longrightarrow\ q^2\mid m,\ q\equiv1\pmod3.
\]

`GNExcessCubicRealizedDyadic.lean` の殻は \([D,2D)\)。\(N(X,D)\) をその個数とし、
\(I_X=\{\lfloor\log_2 m\rfloor:m\text{ は実現した大きな全重複部分}\}\) とする。
`GNExcessCubicRealizedLargeDyadicIndexSpace_endpoint_bounds` は \(k\in I_X\) なら \(Y<2^{k+1}\) かつ \(2^k\le3Y^2\) を与える。
`GNCubicShellFrontierBridge.lean` の `cubicShellCount_le_min` と `cubicShellMoment_comparison` は全 X,D で
\[
 N(X,D)\le\min(X,D),\qquad
 W_X=\sum_{k\in I_X}N(X,2^k)2^{3k/8}
 \le\sum_m m^{3/8}\le 2^{3/8} W_X.
\]
プロファイルと m が一対一であることは `GNExcessJointDepthModulus_injective` と `GNExcessCubicRealizedLargeModulusMoment_eq_sum_modulusSpace` による。

**Pell 障害**　`GNExcessCubicComplementPell.lean` の `GNCubicComplementPell_invariant`、`GNCubicComplementPell_repeatedPart`、`GNCubicComplementPell_complement_eq_three`、`GNCubicComplementPell_strictMono` を用いる。
`exists_large_cubic_pell_shell` は \(\forall B\in\mathbb N,\exists a>B,\ a\ge4,\exists z,\ Q(a)=3z^2,\ m(a)=z^2,\ a^2\le3m(a)\) を与える。\(X=a\) の実現空間に属し、対応する殻の個数は正。これで \(m(a)=o(a^2)\) は否定される。単一点の重みは \(O(a^{3/4})\) で、線形モーメントの反例にはならない。
`GNExcessCubicIncidenceObstruction.lean` の `cubicSquarefullBlock_card_mul_weight_le_realizedModulusMoment` は \(X>0,\ A\subseteq[X,2X]\) の各点で \(m=Q\) が必要。Pell 族は \(Q/m=3\) なので適用できない。

**殻の計数**　`GNExcessCubicComplement.lean` の `GNExcessCubicRealizedLargeModulusSpace_exists_complement_packet` は \(X>0\) の下で \(Q=ms,\ s\le X,\ s\) 平方自由、\(\gcd(m,s)=1\) を与える。
`GNExcessCubicShellFiberUniqueness.lean` の `GNExcessCubicRealizedLargeModulusShellWitness_pair_injective` は同じ殻内で \(a\mapsto(r,s)\) が単射であると示す。\(r=\operatorname{oddPart}(m)\) は付値が奇数の素数の積。`GNExcessCubicPellParameterIncidence.lean` の `GNExcessCubicRealizedLargeModulusSpace_squareCube_packet` によって \(m=u^2r^3\)。
`GNCubicShellCount.lean` の `cubicShellFiber_bounds` は固定 r の **異なる m** の個数 \(n_r\) に
\(Dn_r\le3Y^2,\ r^3n_r^2\le2D\) の両方を与える。
`cubicShellCount_le_two_thirds` でこれを合算し
\[
 \forall X,D\in\mathbb N,\quad N(X,D)\le14Y^{2/3}
\]
を得た。殻ごとの非自明な上界が一つ得られたので、LUNA-022 当時の未解決項目を以下の重み付きの問題に絞った。

**二方向と 7 の分類**　`GNExcessCubicPairedOrientation.lean` の `gcd_GN_three_one_swap_dvd_seven` は \(GN(3,a,1),GN(3,1,a)\) の gcd が 7 を割ることを、`GNCubicPairedRepeatedParts_coprime` は \(a>0\) で両方向の全重複部分が互いに素であることを示す。
`GNExcessCubicSevenDepthIncidence.lean` の `GNCubicPairedSevenSectorWitnessSpace_card_eq_threeState_cards` は殻の入力のうち \(a\equiv1\pmod7\) に限り、49 を法として 29（順方向）、22（交換方向）、そのいずれでもない場合の三つに分割する。各状態の個数上界をこの等式だけから得ることはできない。

**指数和**　`GNAverageExcess.lean` の `GNNonExceptionalIntervalPrimeFamily 3 1 X` は区間の非例外 support の和集合から b を割る素数を除いたもの。
`GNExcessMassAt` はその有限族上の \(\sum_q(v_q-1)_+\log q\)。
`cubic_interval_mass_eq_valuationExcess` は \(0\le a\le X\) でこの和が \(E(a)=\mathrm{GNValuationExcess}\ 3\ a\ 1\) に一致することを確定する。例外素数 3 の excess が零なので \(a=0\) も含む。

`GNCubicShellMoment.lean` で \(\rho=2^t,\ C_t=14\rho^2 3^t/(\rho-1),\ C_E=\mathrm{GNExcessHalfEulerConstant}\ 3\) と書く。

| 宣言                                                        | 結論                                                                                                                       |
| ----------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------- |
| `cubic_modulus_moment_le`                                   | \(t>0\) で \(\sum_m m^t\le C_tY^{2/3+2t}\)。対象は異なる実現 m。                                                           |
| `GNExcessFiniteEulerDensity_le_half_of_le`                  | 有限な素数族、任意の \(t\le1/2\) で `GNExcessEulerMajorant.lean` の `GNExcessFiniteEulerDensity_half_le` の定数を使える。  |
| `cubic_profile_charge_sixth`、`cubic_boundary_sixth_le`     | 反復素数集合 S の CRT の費用を \(2^{\#S}e^{E/6}\le 2^{64}m^{1/6}\) とし、大きい実現プロファイルに限って合算する。          |
| `cubic_excess_sixth_linear`                                 | 全 X で \(\sum_{a=0}^X e^{E(a)/6}\le (2C_E+2^{64} C_{1/6})Y\)。入力の重複を含めた評価。                                    |
| `cubic_excess_three_eighths_le`                             | 全 X で \(\sum_{a=0}^X e^{3E(a)/8}\le 2C_EY+C_{3/8}Y^{17/12}\)。                                                           |
| `cubic_excess_card_le_of_moment`、`cubic_excess_card_sixth` | \(t>0,\ \sum e^{tE}\le B\) なら任意の実数 h で \(\#\{a\le X:E(a)\ge h\}\le Be^{-th}\)。\(t=1/6\) は上記の線形 B で無条件。 |

### 5. 三次の整数行列式

`GNCubicDeterminant.lean` では \(b\) も変動する。\(T=(a,b,c), U=(x,y,z)\) に対し
\(Q_T=GN(3,a,b),\ \Delta_{TU}=ay-bx,\ \Sigma_{TU}=ay+bx+3by,\ d_{TU}=\gcd(a,x)\gcd(b,y)\gcd(c,z)\)。

- `cubic_pair_dvd` で \(m\mid Q_T,Q_U\) なら \(m\mid|\Delta_{TU}|\Sigma_{TU}\)。
  `cubic_prime_power_branches` は正の二点、素数 \(q\nmid3,\ k\ge1,\ q^k\mid Q_T,Q_U\) のとき一方を \(q^k\) が割り他方を q が割らないことを示す。
- `cubic_same_branch_bound` はさらに \(T\ne U,\ q\mid|\Delta_{TU}|\) の下で
  \(q^k d_{TU}\le|\Delta_{TU}|\)。枝を無視する推論は偽。
- `cubic_three_dvd` は三点共通の任意の m が \(|\Delta_{TU}\Delta_{UV}\Delta_{VT}|\) を割ると示す。
  `cubic_three_overlap_dvd`、`cubic_three_overlap_bound` は正の三点、\(\gcd(m,3)=1\) で
  \(m d_{TU}d_{UV}d_{VT}\) の可除性を与え、三点が対ごとに相異なるとき絶対値以下となる。
- `cubic_three_spacing` は \(a<x<z\) で \(m\mid Q(a),Q(x),Q(z)\) なら \(4m\le(z-a)^3\) を与える。3 の除外も素数冪への限定も不要。

三点の共通因子や同一枝という条件が、仮想的な ABC の失敗列で確保できるかは未解決。導出と反例は [算術研究ノート](ASTRA-RESEARCH-NOTE010.md) に記した。

### 6. NOTE-011 算術 Wronskian

この節だけ H は素数重みの高さ、R は rad(abc) とする。宣言は `DkMath.ABC.Arithmetic` 内。
正の原始三つ組に対して平衡条件 D(a)+D(b)=D(c) を課す。

- `relaxed_image`、`exact_image`、`slopes` が square tail の緩和像 Lℤ、実像 Δℤ、退化傾き Jℤ を与える。c>2 で Δ>0。1+1=2 では実像は零。
- `unbounded_separation` は任意の K,N に対し、c>N、a=2、b>1、c 素数の三つ組で、生成元 ±Δ のどの持ち上げもある非退化重みの K 倍より高いことを示す。この族は R≥c である。
- `residue_bound`、`improved` により、第三成分の gcd と評価上限の差の剰余から Lνk+F≤U を得た。ν=Δ/L、k=|W|/Δ、U=abHσ。F は三対の最小を取った後にも残る強制損失。`log_calibration` は log(U/L)+abcGap=log(U/(ab))。
- `lift_tail` は GN 持ち上げ先の平衡だけから、補完項の square tail が (n+1)|cD(b)−bD(c)| を割ることを示す。

[研究ノート](ASTRA-RESEARCH-NOTE011.md) に構成、鋭い算例、出典と独立に導いた部分を記した。

### 7. NOTE-012 素数住所、退化方向の収容量と高さ

この節で R=rad(abc)、H は重みの高さ、eₚ=vₚ(abc)、E=Σeₚ、B=∏_{p∣eₚ} p とする。宣言は `DkMath.ABC.Arithmetic` 内。

- **Lean**　`prime_address` と `address_diff` は j=W/L の剰余を素数ごとの重みの制約に変換する。`fibre_iff` は ν∣j のとき任意の持ち上げを基準に、高さ制約を整数和と共通シフトで記述する。5+27=32 で j=9 は高さ 8 で不可能、9 で可能。
- **Lean**　`rectangle` は退化方向だけでは収容できない直方体から W≠0 の解を抽出する。`radical_height` は異なる二成分の素数 i,j について min(i,j) が全体の最小、max(i,j)²≤R、R<c、(c(1+E)B)²≤H²R の下で高さ H 以下の平衡非退化重みを与える。
- **紙上の系**　a,b>1, R<c で H₀≪ε c^(1+ε)/√R。三ブロックの最小素数を並べ最初の二つを選ぶ。p∣eₚ の大素数部分は任意の固定乗が abc を割るように切断できる。[導出と適用範囲](ASTRA-RESEARCH-NOTE012.md) を参照。
- **Lean**　`extension_iff` と `extension_scale` は元の座標を保持する三次 GN 拡張の障害と最小倍率を決める。1+80=81 は倍率 1 で拡張できるが、元が非退化なら持ち上げ先の高さは 208656 以上となる。

### 8. NOTE-013 到達しない欠損値

- **Lean**　`defect_image` は出力の座標を反射して欠損像を非負整数の和集合に移す。`modular_bound` はピボット群の補集合だけから到達数を上から抑える。`exact_pivot` は単一ピボットで剰余類内の穴も除いた正確な個数を与える。
- **Lean**　高さ上界は 1+80 で 4、1+2400 で 20、5+27 で 3、3+125 で 6、1+63 で 5。最後の例では剰余上界 181、到達数 165、箱の体積 180。
- **紙上**　[研究ノート §3](ASTRA-RESEARCH-NOTE013.md) に R=rad(abc)<c の具体的な無限列を構成し、H₀/c≪log log log c / log log c を導いた。旧判定との非有界な差は使用する二座標を固定した比較である。

## CONDITIONAL

次の各含意は Lean で証明済み。前提を全範囲で供給する仕事が残る。

1. `GNJointPressureOddPrime.lean` の `abcBoundAt_of_GNOddPrimeJointContract` は `ABCGNOddPrimeJointContract ε` を受け取る。必要なのは \(\varepsilon>0\)、奇素数 p、実数 \(\rho,C\)、\(\rho\le(p-1)(1+\varepsilon)\)、全正 Triple に対する `GNOddPrimeJointPressureBudgetAffine T p ρ C`。`GNUniformCalibration.lean` の同値を使えば、固定した p=3 の `GNCalibrationBoundAt 3 ε` でも十分。いずれも定数を T の後で選ぶことはできない。
2. `GNCalibrationDepthFrontier.lean` の `abcBoundAt_of_GN_depth_tail_budget` は \(K\ge1\)、奇素数 p、\(K\sigma+\tau\le(p-1)(1+\varepsilon)\) の下で、全正 Triple に共通の \(S\le\sigma R+C_s,\ T_K\le\tau R+C_t\) を受け取る。\(K>1\) の \(KS+T_K\) には浅層の過大計上がある。別々の上界は相関を失い得るため、必要性は主張しない。
3. `GNExcessCubicResearchFrontier.lean` の LUNA-022 の型を以下に示す。B は X ごとに選べる。仮定は実現添字だけに課される。

```lean
theorem exp_GNExcessMassAt_sum_cubic_three_eighths_le_of_dyadicShellCardBounds
    {X : ℕ} (B : ℕ → ℝ)
    (hB : ∀ k ∈ GNExcessCubicRealizedLargeDyadicIndexSpace X,
      (GNExcessCubicRealizedLargeModulusShellCount X (2 ^ k) : ℝ) ≤ B k) :
    ∑ a ∈ Finset.Icc 0 X,
        Real.exp ((3 / 8 : ℝ) * GNExcessMassAt
          (GNNonExceptionalIntervalPrimeFamily 3 1 X) 3 1 a) ≤
      2 * (X + 1 : ℝ) *
          GNExcessFiniteEulerDensity
            (GNNonExceptionalIntervalPrimeFamily 3 1 X) 3 1 X
            (3 / 8 : ℝ) +
        ∑ k ∈ GNExcessCubicRealizedLargeDyadicIndexSpace X,
          B k * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (3 / 8 : ℝ)
```

今回 \(B(k)=14Y^{2/3}\) は無条件に供給した。重み付きの和を \(O(Y)\) にする B は得ていない。
仮に \(t=3/8,\ B_{\rm total}=CY\) の入力モーメントを得ても、直接の個数評価は \(CY\exp(-3h/8)\)。
\(h=\lambda\log Y\) なら \(CY^{1-3\lambda/8}\) で、例えば \(\lambda=1\) では例外が消える保証がない。また \(E\) 単独の評価と \(M=S+E\) の評価には差がある。

NOTE-011 で同じ重みが元の三つ組と GN 持ち上げで平衡、かつ元の W≠0 なら `joint_height` により補完項の square tail は (n+1)U 以下。存在の結論を含まない。

## OPEN

- **非退化高さ**　NOTE-012 の R≥c^δ での節約から、その下限自体は導けない。小さい R、単位成分、反復 GN 拡張での一様制御が残る。

- **算術微分**　rad(abc)<c の族で k を自由に動かして非退化高さを制御すること。最適な一様係数の達成や像の生成元の存在だけではこの評価を与えない。

- **整数 ABC**　\(\forall\varepsilon>0,\exists K\ge1,\forall T>0,\ c\le K\operatorname{rad}(abc)^{1+\varepsilon}\)。同値な未解決の型は `∀ ε : ℝ, 0 < ε → GNCalibrationBoundAt 3 ε`、`ABCHeightFrontier`、上記の出力数の一様有界性。任意に固定した \(K_0\ge1\) で \(A_{K_0}+T_{K_0}\le2(1+\varepsilon)R+C_\varepsilon\) を全正 Triple に同時に示してもよい。
- **三次殻**　\(\exists C,\forall X,\ W_X\le C(X+1)\) と、これが十分条件になる \(\sum_{a=0}^X\exp(3E(a)/8)=O(X+1)\)。後者から前者への逆向きは確立していない。非自明な個数上界自体と指数 \(1/6\) の線形和は PROVED。
- **輸送**　\(b=1\) の有限平均から b が変動する原始対への拡張、平均から各点への移行、入力 radical と深さを同時に制約する仕組みは別々に必要。三点が必ず大きな共通約数を持つという仮定を置いていない。
- **補助研究**　NOTE-007 の整数係数 factorization certificate の分離、平方自由な有理多項式から bad-prime の有限証明書を自動生成する接続。NOTE-008 の 2 進境界の別 LTE、一般 lift の反復と原始性の維持、非選択桁の正確な停止深さ。NOTE-009 の指数間比較と交換による slack の改善。

## 監査の範囲

[NOTE-013 の監査](../../../DkMathTest/ABC/ArithmeticHolesAudit.lean) は新規 20 件。[検証記録](evidence/validation-note013.txt) に 8 例の独立計算結果を収録した。

[NOTE-012 の監査](../../../DkMathTest/ABC/ArithmeticAddressAudit.lean) は 57 件。既存 457 件と合わせた [検証記録](evidence/validation-note012.txt) に統合ビルドと独立整数検算を収録した。

[NOTE-011 の監査](../../../DkMathTest/ABC/ArithmeticWronskianAudit.lean) は 86 件。NOTE-010 までの 325 件と GAP-001 の 46 件を含め、457 項目の検査結果を [検証記録](evidence/validation-note011.txt) にまとめた。

[DkMathTest/ABC/ABCResearchFrontierAudit.lean](../../../DkMathTest/ABC/ABCResearchFrontierAudit.lean) に 54 件の新規公開宣言と 57 件の再利用宣言を登録した。既存 214 件を含む選択した 325 件で `Lean.collectAxioms` の許容集合は `propext`、`Classical.choice`、`Quot.sound` に限る。
旧研究には `RatioBound.lean` の `MiddleBand_exception_bound`、`ChernoffSinglePrime.lean` の `mgf_padic_excess_bound_uniform`、`AdjacentDiagonalBasic.lean` の `Bad_diagonal_sublinear` 等が残る。今回の高さ例外と指数和にはこの種の独自公理への推移依存がない。リポジトリ全体の無公理性は主張しない。

[検証記録](evidence/validation-note010.txt) ・ [実装報告](IMPLEMENTATION-NOTE010-261212.md) ・ [引き継ぎ](HANDOFF-ABC-GN-core.md)
