# NOTE-005 — Polynomial GN / Frobenius / Wronskian

開始時 HEAD `e03e589969e49c8af4f64d1e8e1a464752001314`、作業木 clean。Mathlib checkout と manifest の revision は `d13f23b723b8a846827a245b89c10fc7d3f11612`。`GTail` の有限和、`GN_zero_eval`, `GN_tail_rec`, `add_pow_eq_mul_GTail_one_add_gap`, `map_GN`, `GN_mul_degree` と NOTE-004 の `PolynomialBridge` を利用した。新しい GN 定義や除算による定義は設けていない。

## A: 多項式への特殊化

`DkMath.ABC.PolynomialGN` の `pow_add_GTail`, `mul_GTail_eq_pow_sub` は全 d、P=0、任意標数で (P+U)^d=U^d+P*GTail および差の式を与える。`eval_GTail`, `GTail_mul_degree` は既存の `map_GN`, `GN_mul_degree` の特殊化。`GTail_zero`, `GTail_one`, `GTail_gap_zero`, `GTail_base_zero` は指定された境界を扱い、U=0 の式は d≥1 を要求する。

## B: 境界互いに素性と次数

`coprime_power_sum`, `coprime_gap_body`, `coprime_sum_body` は IsCoprime P U から U^d と (P+U)^d、および H=P*GTail とそれぞれの冪の互いに素性を示す。`coprime_base_GTail`, `coprime_sum_GTail` は d≥1 の下で U および P+U と GN の互いに素性を得る。`GTail_sub_head_dvd` は `P ∣ GTail d 1 P U - d*U^(d-1)`、`coprime_gap_GTail` はさらに `(d:k)≠0` なら P と GN が互いに素であることを示す。逆に `dvd_GTail_of_cast_eq_zero` は `(d:k)=0` なら P が GN を割ることを証明する。

`GTail_natDegree_of_lt` は d≥1、`natDegree U < natDegree P` のときのみ `natDegree GTail = (d-1)*natDegree P` を示す。仮定は P≠0 を含意し、次数の相殺を防ぐ。`GTail_X_one_monic`, `GTail_X_one_natDegree`, `GTail_X_one_coeff_zero` は単位入力について、任意標数で monic、次数 d−1、定数係数 d を保証する。

## C: 単位 GN の分離性

`unit_body_coprime_succ` は (X+1)^d−1 と X+1 の Bézout 等式を構成する。d≥1 かつ `(d:k)≠0` なら `unit_body_separable` は微分との互いに素性を証明し、`unit_GTail_separable` は因子への分離性を継承する。`unit_body_squarefree`, `unit_GTail_squarefree`、および `squarefree_support_depth` を通じた `unit_GTail_support_depth` は S(g_d)=d−1, E(g_d)=0 を与える。分離可能から平方因子なしへの方向を使用し、逆向きを一般体に仮定していない。X と g_d の互いに素性は `coprime_gap_GTail` を特殊化する。

## D: Frobenius の指数分離

`body_frobenius` は素数 p、CharP k p、q=p^r の下で P=0 を含む任意 P,U に対し H_(qm)=H_m^q を証明する。`GTail_frobenius` は明示的な P≠0 の仮定のもとでのみ約分し `G_(qm)=P^(q−1)*G_m^q` を得る。m=0 および r=0 も恒等式の範囲に含む。

単位入力、m≥1、p∤m の場合：

- `unit_GTail_frobenius_zero_support_depth`: r=0 で S=m−1、E=0。
- `unit_GTail_frobenius_support_depth`: r≠0 で S=m、`E+m+1=p^r*m`。

後者は自然数の切り捨て減算を避けた加法形である。m=1 や E=0 も含む。この多項式の多重度を整数の p-adic valuation や Kummer carry と同一視しない。

## E: Wronskian

`wronskian_pow` は d≥1 のとき `W(U^d,V^d)=(d:k[X])*(U*V)^(d−1)*W(U,V)` を証明し、`wronskian_pow_sum` は V=P+U の場合に `W(U,V)=W(U,P)` の向きを維持する。`wronskian_pow_ne_zero_iff` は U,V 非零かつ `(d:k)≠0` の仮定で非零性の同値を、`wronskian_pow_eq_zero_of_cast_eq_zero` は係数消失を示す。

`completion_divRadical_dvd_wronskian` は NOTE-004 の divRadical 可除性を (U^d,H,(P+U)^d) に適用し、`completion_body_depth_budget` は H を第二座標として `E(H)+1≤S(U^d)+S((P+U)^d)` を与える。後者は三座標の非零性と power Wronskian の非零性を明示する。

## 回帰・残る境界

`PolynomialGNAudit.lean` は ℚ 上の g₁,g₂,g₃、g₃ の S/E、(P,U)=(X²−2,1), d=2 で G=X²・S=1・E=1、立方 Wronskian を検査する。標数 2 では d=2,3,4,6,8 の GN の式と S/E、d=2 で power Wronskian が 0 でも元が 1 であること、X と g₂ の互いに素性が失われることを検査する。d=0,1 と P=0 も扱う。

任意 P=0 にまで拡張した GN 自体の Frobenius 積公式、primitive-root 分解の特殊化、E の最後に挙げられた冪の既知多重度を消去する強い評価は追加していない。前者は本体の Frobenius 式では扱っている。後二者は本指示の優先度が低い／第二優先の拡張であり、一般の代入による squarefree 性や整数への輸送を主張するものではない。

NOTE-006 の一般的な微分による多重度低下、NOTE-007 の整数への輸送、整数 ABC 予想は未証明のまま。追加公開宣言の allowlist 監査、既存 8+27+25 宣言の監査、焦点・公開入口・統合ビルドの結果は `evidence/validation-note005.txt` に記録する。
