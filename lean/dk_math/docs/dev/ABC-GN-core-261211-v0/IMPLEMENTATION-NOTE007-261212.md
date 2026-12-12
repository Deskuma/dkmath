# NOTE-007 — Integer–Polynomial Transport / evaluation defect

開始時 HEAD `8451f6323ec40b970343f6a1d8c937cd277f33ee`、作業木 clean。固定 Mathlib checkout は `d13f23b723b8a846827a245b89c10fc7d3f11612`。GTail、radical、sqTail、valuationExcess、NOTE-004〜006、Mathlib の localization・Taylor を調査し、既存定義を利用した。

## A: 評価と Bézout certificate

`IntegerPolynomialTransport.lean` の `eval_GTail` は任意の可換半環で既存 `map_GN` を evalRingHom に適用し、評価が GTail を保存する。`eval_int_map_rat` は ℤ→ℚ の係数写像と評価が可換であることを示す。

`common_dvd_certificate`, `eval_gcd_dvd_certificate`, `prime_not_common_of_certificate`, `eval_coprime_of_unit_certificate` は AF+BG=C(N) から、それぞれ評価値の共通約数、natAbs の gcd、N を割らない素数、N=±1 の場合を扱う。評価値が 0 の場合も含む。素数除外は固定 N を共有する素数についてであり、評価点の有限例外ではない。

`exists_integer_certificate_of_rat_coprime` と `exists_positive_integer_certificate_of_rat_coprime` は ℚ[X] 上で写像後の F,G が IsCoprime なら、Mathlib の `IsLocalization.integerNormalization_spec` で有理 Bézout 係数の分母を同時に払い、固定された非零整数、さらに正の自然数 N の証明書を得る。ℚ→ℤ の環準同型は仮定しない。

## B: 整数の共有 support と depth

`EvaluationDepthDefect.lean` は既存 `rad_mul_general`, `rad_dvd_of_dvd`, `nat_eq_sqTail_mul_rad`, `valuationExcess_eq_log_sqTail` を再利用する。

- `rad_mul_gcd_identity`: x≠0 の下で `rad(xy)*rad(gcd(x,y))=rad(x)*rad(y)`。y=0 も含む。
- `sqTail_mul_gcd_identity`: x,y≠0 で `sqTail(xy)=sqTail(x)*sqTail(y)*rad(gcd(x,y))`。
- `valuationExcess_mul_gcd_identity`: 同じ非零条件で `E(xy)=E(x)+E(y)+log(rad(gcd(x,y)))`。
- `valuationExcess_le_of_certificate`: 非零の N と二つの非零評価値について、共通 support 項を固定 `log(rad(|N|))` で抑える。

この上界は二つの値それぞれの E を一様に抑えるものではない。D∣R^j を仮定する追加の整数係数 factorization certificate の分離補題は実装していない。

## C: 評価で生じる新しい depth の無限族

`EvaluationDepthFamily.lean` の `point r = 3^r−2` について r≥1 のとき、正値、`GTail 2 1 (point r) 1=3^r`、`rad(3^r)=3`、`sqTail(3^r)=3^(r−1)`、`E(3^r)=(r−1)log 3` を証明した。`point_coprime_value` は `Coprime (point r) (3^r)`、`valuationExcess_unbounded` は任意の実数 B を超える r の存在を示す。

回帰では ℚ[X] の g₂=X+2 が monic・squarefree、supportDegree=1、depthDegree=0、W(1,X)=1、g₂'=1 を確認した。入力のもう一方は 1 であり、評価値との gcd も 1。p=3 は d=2 を割らない。それでも整数評価値の radical は常に3で depth は非有界になる。これは固定多項式の次数・Wronskian だけから評価後の整数 depth を一様に抑えられないことを示し、入力や radical のスケールが変化する ABC 予想への反例ではない。

## D: 良い素数での次桁の持ち上げ

`IntegerPolynomialTaylor.lean` は Mathlib `Polynomial.exists_mul_sq_add_linear_part_eq_eval_add` により、h=0 を含め `h² ∣ F(n+h)−F(n)−hF'(n)` を証明する。`eval_add_prime_power_linear` は j≥1 の下で p^(j+1) を法とする一次合同を導く。

`unique_lift_digit_mod` は p が素数で p∤b なら ZMod p 上の a+tb=0 の解が一意であることを示す。`lift_digit_iff` は `F(n)=p^j*q` の正確な整数等式の下で、この剰余方程式と次の冪による評価値の可除性を同値にする。`existsUnique_lift_digit` は p^j∣F(n)、p∤F'(n) の下で 0≤t<p の自然数代表を一意に得る。整数除算は可除性から `Int.ediv_mul_cancel` で正当化している。

ℚ[X] の squarefree 性から F,F' の rational coprimality と有限の bad-prime certificate を自動生成する接続は追加していない。明示的な rational coprime 仮定からの certificate 生成は A で提供する。

## E: 多項式上の reduced divisibility

`PolynomialGNReducedDivisibility.lean` の `divRadical_pow` は d≥1 で `divRadical(F^d)=F^(d−1)*divRadical F` を示す。`completion_reduced_divisibility` は IsCoprime P U、U≠0、P+U≠0、d≥1、(d:k)≠0 の下で、NOTE-005 の共通可除性と power Wronskian を使い、非零な `(U(P+U))^(d−1)` を正当に約分した後、非零定数 d を単元として除く。結論は

`divRadical U * divRadical H * divRadical (P+U) ∣ W(U,P+U)`。

`GTail_reduced_divisibility` は H=P*G の quotient を、coprime P G により分割する。これは Field k の多項式内の結果であり、ℚ[X] の単元を整数の単元として輸送するものではない。

## 回帰・監査・次工程

`IntegerPolynomialTransportAudit.lean` で F=X+1,G=X−1,N=2 の全整数点での gcd 可除性、n=3 の gcd=2、奇素数の非共有、x=12,y=18 の square-tail 衝突、および互いに素な例を検査した。無限族の式、固定多項式の性質、非有界性、X+2 の n=1,7,25 の値と微分、最初の二つの一意な lift もカーネル検査した。

新規公開宣言と既存123宣言を Lean.collectAxioms の allowlist（propext / Classical.choice / Quot.sound）で監査する。焦点・公開入口・統合ビルドの結果は `evidence/validation-note007.txt` を参照する。

NOTE-008 では、評価後の prime channel の depth を既存 p-adic valuation・LTE・Kummer carry・primitive support と比較し、入力 support と radical scale との関係を研究する。局所 lift、有限の共有素数、または多項式の reduced divisibility から整数 ABC の一様上界は導いていない。
