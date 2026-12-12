# NOTE-008 — 実装途中

開始時 HEAD `8a8077414e6d0ec3a752d0a44645edc2007b410c`。既存の GN valuation split、奇素数境界 LTE、非例外素数の位数、三次 Hensel lift、depth layer および Mathlib `Nat.factorization_choose` を探索した。

`GNKummerChannels.lean` に以下を追加した。

- `Triple.padic_GN_eq_exponent_of_odd_boundary`: d≥2、正の入力、q が奇素数かつ境界を割るとき、GN の q 進付値は指数 d の付値に等しい。既存 `padicValNat_pow_sub_pow_of_odd_boundary_prime` と `Triple.padic_powerDiff_eq_boundary_add_GN` を使用。
- `Triple.prime_fresh_of_dvd_GN`: d≥2、q∤d と q∣GN の場合、既存 fresh-support 定理を用い q∤abc を導く。
- `padic_binomial_GN_term`, `GN_choose_padic_carry_count`, `padic_binomial_GN_term_carries`: 各正整数項の付値を係数 carry 数と両境界の付値に分解する。
- `GN_choose_carry_count`: Mathlib の `Nat.factorization_choose` を利用し、係数の付値を有限桁の carry 数に接続する。和全体の付値とは区別する。
- `sum_eq_primePower_mul_quotients`, `padic_sum_eq_common_add_quotients`: 有限和から共通 q^m を正確に抽出し、非零な和の付値を m と正規化和の付値に分解する。最小値の存在や唯一の最小項からの帰結は未実装。
- `cubic_sum_cancellation_seven`: 1,3,3 の各項は 7 で割れないが和は 7 で割れる有限回帰。

追加の成果：

- `GN_one_nat`、`Triple.padic_GN_eq_exponent_of_odd_boundary_pos`、`Triple.prime_fresh_of_dvd_GN_pos` は d=1 を含む。`Triple.oddPrime_exponent_channel` は既存の prime-row 合同と valuation 定理をつなぎ、p∣GN ↔ p∣a と、出現時の付値 1 を与える。既存 `Triple.GNExceptionalValuationExcess_eq_zero_of_oddPrime` は exceptional excess が零であることを示す。
- `GNGeneralHenselLift.lean` では GTail から整数多項式を定義し、自然数 GN への評価と微分恒等式を証明した。`Triple.gnPolynomial_derivative_not_dvd` は q∤d の根に対する単純性を fresh support から導き、`Triple.existsUnique_GN_lift_digit` は既存整数多項式 Hensel 補題を用いて任意の正の深さから次の一桁を一意に持ち上げる。移動後の大域的 coprime は主張しない。
- 三次の q=7, a=b=1 で一意 lift を一般定理により検査し、digit 4、a=29、GN=931=49×19 を計算した。既存三次専用 lift にも同じ例を適用した。GN 3 3 1=21 の 3 進・7 進付値がいずれも 1、GN 3 4 1=31 と 3∤31、および既存 `EvaluationDepthFamily.GTail_point` の任意深さ族も回帰に使用した。
- 深さについて既存 `factorization_pred_mul_log_eq_sum_depths`、`GNNonExceptionalValuationExcess_eq_sum_prime_depths`、`GNChannelMass_eq_firstLayer_add_repeatedLayers` が有限層の正確な分解を供給する。`abc_positive_of_GNOddPrimeJointContract` は ε>0、固定の奇素数 p、ρ と C、および全正 Triple に対する `GNOddPrimeJointPressureBudgetAffine T p ρ C` をフィールドに持つ契約から ABC の正入力版を導く。ρ と C は T の量化の外にある。この一様契約は局所定理からは構成していない。

B の唯一の最小項の一般補題と指定された全ての付値回帰は未実装。既存の三次専用 lift との一般定理同士の同値性は未実装（具体例で照合済み）。したがって NOTE-008 の全指定が完了したとはしない。

単純根の lift の背景として MIT 18.785 Lecture Notes 9 (https://math.mit.edu/classes/18.785/2016fa/LectureNotes9.pdf) を参照した。外部コードは使用していない。

これは NOTE-008 の完成ではなく、整数 ABC の証明でもない。検証記録は evidence を参照。
