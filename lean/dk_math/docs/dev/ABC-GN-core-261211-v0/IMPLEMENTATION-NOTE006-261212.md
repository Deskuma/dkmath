# NOTE-006 — Reduced Wronskian Budget / Multiplicity Derivative

開始時 HEAD `d4397e3f5b7a47ffd5a21f61f21aa55bc8b724cd`、作業木 clean。Mathlib checkout は指定の `d13f23b723b8a846827a245b89c10fc7d3f11612`。既存の NOTE-004/005、Mathlib の polynomial derivative、radical / divRadical、multiplicity、gcd を探索し、既存の定義を再利用した。

## A: 既知の冪多重度を除いた budget

`PolynomialGNReducedBudget.lean` の公開定理は Field k / DecidableEq k の下にある（`natDegree_wronskian_pow` は DecidableEq 不要）。

- `depthDegree_pow`: F≠0、d≥1 で `E(F^d)=E(F)+(d−1)*natDegree F`。`supportDegree_pow` と `natDegree_eq_support_add_depth`、`natDegree_pow` を使用し、標数仮定はない。
- `natDegree_wronskian_pow`: d≥1、U,V≠0、(d:k)≠0、W(U,V)≠0 で `deg W(U^d,V^d)=(d−1)(deg U+deg V)+deg W(U,V)`。
- `completion_reduced_depth_budget`: IsCoprime P U、U≠0、V=P+U≠0、H=P*GTail d 1 P U≠0 と上の係数・Wronskian 条件の下で `E(U)+E(V)+E(H)≤deg W(U,V)`。
- `GTail_reduced_depth_budget`: 同条件下で H=P*G を coprime に分解し、`E(U)+E(V)+E(P)+E(G)≤deg W(U,P)`。

三つ組は (U^d,H,V^d) とし、`wronskian_sum_right` で W(U^d,H)=W(U^d,V^d) の向きを合わせる。`depth_sum_le_wronskian` と上の二つの次数公式により、両冪から来る `(d−1)(deg U+deg V)` を消去する。実際の多項式を冪因子で割った後の可除性を証明したものではない。

## B: 既約因子の局所微分則

`PolynomialMultiplicityDerivative.lean` では f,Q : k[X]、m≥1 のとき `derivative_pow_mul` が `derivative (f^m*Q)=f^(m−1)*(m*f'*Q+f*Q')` を与え、`pow_pred_dvd_derivative` は常に f^(m−1) ∣ F' を示す。

`pow_dvd_derivative_iff` はさらに Irreducible f、¬f∣Q の下で `f^m ∣ F' ↔ (m:k)=0 ∨ derivative f=0`。既約元の素性と `Polynomial.dvd_derivative_iff` を使い、標数による係数消失と因子自体の微分消失を分離する。

`exists_factor_at_multiplicity` は Mathlib の `FiniteMultiplicity.of_not_isUnit`、`FiniteMultiplicity.exists_eq_pow_mul_and_not_dvd` を使い、F≠0、既約 f から m=`multiplicity f F` の正確な分解を得る。`emultiplicity_eq_multiplicity_of_irreducible` がこの m と `emultiplicity f F` の有限表示を接続する。m≥1 では：

- `emultiplicity_derivative_lower`: m−1 ≤ emultiplicity f F'。
- `emultiplicity_derivative_exact`: (m:k)≠0、f'≠0 なら emultiplicity f F'=m−1。
- `emultiplicity_derivative_ge`: (m:k)=0 または f'=0 なら m ≤ emultiplicity f F'。F'=0 の ⊤ も許す。
- `irreducible_derivative_ne_zero`, `emultiplicity_derivative_charZero`: 標数 0 で実際の既約因子が一段低下する。
- `exponent_cast_eq_zero_iff`: CharP k p の下で `(m:k)=0 ↔ p ∣ m`。

同様の三つの結果を明示分解 F=f^m Q についても公開した。m=0 の一段低下は主張しない。

## C: Radical / GCD

`divRadical_dvd_gcd_derivative` は任意標数で `divRadical F ∣ gcd(F,F')` を示す。`emultiplicity_gcd_exact_of_factor` と `emultiplicity_gcd_vanish_of_factor` は、それぞれ局所の gcd 多重度が m−1 または m であることを示し、F'=0 の場合も許す。

`emultiplicity_radical_one`、`emultiplicity_divRadical_of_dvd` は既約因子の radical における 1 個と quotient における m−1 個を示す。`gcd_derivative_associated_divRadical` は CharZero k、F≠0 で `Associated (gcd F F') (divRadical F)` を証明する。`dvd_iff_emultiplicity_le` で各素因子を比較し、逆方向は上記の一般可除性を利用する。文字どおりの多項式等号は主張せず、非零定数も含む。

## 回帰と研究上の境界

`PolynomialMultiplicityDerivativeAudit.lean` に以下をカーネル検査として追加した。

- ℚ[X] の X³(X+1)² について X: 3→2、X+1: 2→1、X(X+1) の X: 1→0、F=1 の零微分と emultiplicity ⊤。
- ZMod 2[X] の X²(X+1): X の多重度 2→2、X²: 微分 0 かつ emultiplicity ⊤、X³: 3→2。
- ℚ[X] の U=1,P=X では任意 d≥1 について reduced budget から E(G)=0。U=1,P=X²−2,d=2 では E(U)=E(P)=E(P+U)=0、E(G)=deg W=1 の等号例。
- ZMod 2[X] の U=1,P=X,d=4 では E(G)=2、deg W=0。指数の体での非零仮定を外した budget は成立しない。

非完全体の例 k=𝔽₂(t), f=X²−t は、t が平方でないので既約である一方 f'=0 となり、m=1 でも低下しない。この例の既約性は今回 Lean で形式化していない。NOTE-007 の整数への輸送、整数 ABC、および冪因子の実際の可除性による約分は未証明。

## 監査と検証

新規公開定理を `Lean.collectAxioms` の許容リスト `propext`, `Classical.choice`, `Quot.sound` で検査し、既存 98 宣言の厳格な監査を保持する。コマンド、個々の公理依存、回帰とビルド結果は `evidence/validation-note006.txt` を参照。
