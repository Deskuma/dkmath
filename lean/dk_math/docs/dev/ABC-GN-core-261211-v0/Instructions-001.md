# DkMath — ABC × GN Core Research

## IMPLEMENTATION NOTE-003 — SquareTail・Quality・Epsilon の一様上界への接続

- 基準日: 2026-12-11
- Repository: Deskuma/dkmath
- Branch: dev/ABC-GN-core-261211-v0
- Review HEAD: bf68b8d1846c566c08fc0b4c83cc2740f5824e82
- Working directory: lean/dk_math/

## 1. NOTE-001 / 002 レビュー（受理）

以下を GitHub の review HEAD から直接取得し、照合した。

- IMPLEMENTATION-NOTE001-261211.md
- IMPLEMENTATION-NOTE002-261211.md
- evidence/validation-note001-002.txt
- DkMath/ABC/ABCMainTheorem.lean
- DkMathTest/ABC/ConjectureAudit.lean
- DkMath/ABC/SquareTailGapIdentity.lean
- DkMath/ABC/ABCEpsilonIdentity.lean
- DkMath/ABC/ABCEpsilonSlopeBridge.lean（宣言一覧）
- DkMath/ABC/Triple.lean（宣言一覧）

ABCConjecture と ABCBoundAt の正規化は妥当であり、旧 abc_main_axiom および固定値 K_eps の撤去を受理する。abcBoundAt_iff_triple と abcBoundAt_iff_natural は同じ K を保つ。ゼロ座標は Coprime により (0,1,1) または (1,0,1) となり、rad 0 = 1、K ≥ 1 で処理される。ABC 予想の証明ではない。

保存済み検証記録では焦点ビルド、ABC 全体および統合ビルド（12518 jobs）が成功し、8 個の主要宣言の推移的公理依存は propext / Classical.choice / Quot.sound のみ。レビュー側は独立した Lean ビルドを実行していない。

NOTE-001 の表には撤去済み abc_main_axiom を除いて18件の独自 axiom が列挙される。旧研究ファイル3件の sorry/admit も報告されているが、それらの elaboration や公開入口への推移依存は未確認。従って「ABC 全域が no-custom-axiom / no-sorry」とは判定しない。残存する密度・対角線・Chernoff の研究経路は今工程の証明供給源にしない。

ConjectureAudit の旧密度定理に対する「MiddleBand_exception_bound が存在すること」の assert は現状確認として妥当だが、公理撤去後もその依存を要求する恒久的なテストにしてはならない。今回の新 Core の厳格な allowlist 監査とは分離し、旧依存は情報ログまたは別の legacy audit にする。既存の厳格な8宣言監査を弱めない。

## 2. NOTE-003 の目的

NOTE-002 の ABCBoundAt / ABCConjecture を、過去に完成した恒等式へ正式に接続する。単一 Triple での恒等式と全 Triple に対する一様定数の存在を区別する。

正整数 Triple T=(a,b,c), a+b=c, gcd(a,b)=1 に対し、以下を記す。

- R = rad(abc), A = rad(ab), U = sqTail(c)
- L = log R = T.radLog > 0
- G = log c - log R = T.abcGap
- E = valuationExcess c = log U
- e = T.abcEpsilon = G/L（符号付き）
- Q = quality T = 1+e

既存定理を優先して再利用し、定義を複製しない。sqTail は c/rad(c) であって最大平方約数や平方部分そのものではない。

既存の主要な接続：

- Triple.rad_abc_eq_rad_ab_mul_rad_c
- Triple.c_mul_rad_ab_eq_sqTail_mul_rad_abc
- Triple.c_div_rad_abc_eq_sqTail_div_rad_ab
- Triple.abcGap_eq_squareTailDebt
- valuationExcess_eq_log_sqTail
- Triple.abcGap_eq_valuationExcess_sub_log_rad_ab
- Triple.abcGap_eq_abcEpsilon_mul_radLog
- Triple.quality_eq_one_add_abcEpsilon
- Triple.abcGap_le_mul_radLog_add_log_of_abc_bound
- Triple.abcEpsilon_le_add_log_div_radLog_of_abc_bound
- eventually_abcEpsilon_lt_of_abc_bound
- eventually_quality_lt_one_add_of_abc_bound

既に同等の逆向き定理や一様同値が存在しないか、ABC 全体および Lib を rg で探索してから実装する。

## 3. 実装 A — 固定 Triple・固定定数での可逆な変換（必須）

正値条件 ha : 0 < T.a, hb : 0 < T.b と 0 < K の下で、任意の実数 ε に対し、次を同一 K のまま双方向に証明する。

$$
c \le K R^{1+\varepsilon}
\iff U \le K A R^\varepsilon
\iff G \le \varepsilon L+\log K
\iff E-\log A \le \varepsilon L+\log K
\iff e \le \varepsilon+\frac{\log K}{L}
\iff Q\le 1+\varepsilon+\frac{\log K}{L}.
$$

実装では必要な型変換と正値性を明示し、Real.rpow / log の補題を用いる。既存の片方向証明を再利用し、欠けている逆方向を実装する。K ≥ 1 は一様版で要求し、点ごとの同値に不必要な強い仮定を課さない。

公開名候補（既存規約に合わせて変更可）：

- Triple.abc_bound_iff_squareTail_bound
- Triple.abc_bound_iff_abcGap_le_affine
- Triple.abc_bound_iff_abcEpsilon_le_add_log_div_radLog
- Triple.abc_bound_iff_quality_le_add_log_div_radLog

必要なら e による逆復元 c = R^(1+e) と U = A*R^e も薄い派生定理として追加する。中心成果は同値であり、恒等式の再証明ではない。

## 4. 実装 B — 一様量化と Prop の同値（必須）

既存 ABCBoundAt ε / ABCTripleBoundAt ε と次の命題の同値を示す。名前は既存資産に合わせる。

- 一様 square-tail 上界：∃ K ≥ 1, ∀ positive T, U ≤ K*A*R^ε
- 一様 affine gap 上界：∃ C ≥ 0, ∀ positive T, G ≤ ε*L+C
- 一様 intrinsic epsilon 上界：∃ C ≥ 0, ∀ positive T, e ≤ ε+C/L
- 一様 quality 上界：∃ C ≥ 0, ∀ positive T, Q ≤ 1+ε+C/L

K ↦ log K、C ↦ exp C の対応を証明する。正値・C 非負を失わない。各命題で定数は ε だけに依存し、T の量化より外側にあること。

固定 ε の同値を全 ε>0 に持ち上げ、ABCConjecture と各一様形式の同値を公開する。hABC を仮定して帰結を得る API と、仮定なしで同値関係を証明する API を区別する。ABCConjecture 自体の inhabitant を作らない。

## 5. 実装 C — 有限例外への橋（第二優先）

A/B が閉じた後、既存の有限性 API と照合し、余力があれば次を実装する。大規模な別理論を要する場合は到達した補題と正確な未証明条件を報告して停止してよい。

正整数 Triple のみを対象とし、例えば

$$
F_\delta=\{T: a,b>0,\ \delta<T.abcEpsilon\}
$$

とする（集合の Lean 表現は既存 Triple/Set.Finite を利用）。固定 δ>0 について：

1. F_δ が有限なら ABCBoundAt δ。有限例外上の c/R^(1+δ) の最大値と 1 を吸収する。空集合も扱う。有限集合の全要素に同じ K を与える。
2. ABCBoundAt ε と 0<ε<δ なら F_δ は有限。例外では (δ−ε)*L < log K から R が有界となる。さらに元の一様 ABC 上界から c が有界となるため、a+b=c と正値条件によって Triple 全体が有限となる。rad が有界というだけで整数や Triple の有限性を結論しない（例えば rad(2^n)=2）。
3. 上記を用い、ABCConjecture ↔ ∀ δ>0, F_δ.Finite を示す。順方向では ε=δ/2 等の指数余裕を使用する。

同じ固定指数 ε の ABCBoundAt ε から F_ε の有限性を直接推論してはならない。一般に multiplicative constant K の存在は同一指数の厳密な閾値を超える例外の有限性を与えない。

既存の quality 版を再利用できる場合は e と quality の同値で接続する。密度ゼロ、平均的評価、確率上界、任意の有限探索を有限例外の証明と混同しない。

## 6. 回帰と監査（必須）

- 既存の正整数条件、rad 0=1 の旧自然数版との同値を維持する。
- 具体例 T=(1,8,9)：R=6, U=3, A=2, c/R=U/A=3/2。正の gap の回帰に利用可能。
- T=(1,2,3)：R=6, U=1, A=2, c/R=U/A=1/2。負の gap の回帰に利用可能。intrinsic epsilon を非負と仮定しない。
- T=(1,1,2)：R=2, U=A=1, Q=1, e=0。境界回帰。
- 旧ゼロ座標を正整数ログ比定理へ誤輸送しない。
- 新規公開定理の推移的公理依存を Lean.collectAxioms で検査し、許容は propext / Classical.choice / Quot.sound のみ。型に現れる定義の依存にも注意。
- 旧研究の独自公理への依存が将来減ることをエラー扱いしない。厳格な Core 監査と legacy 監査を区別する。

## 7. モジュール・作業範囲

新規 module 候補 DkMath/ABC/ABCUniformEquivalence.lean（必要なら finite exception のみ別ファイル）、監査候補 DkMathTest/ABC/UniformEquivalenceAudit.lean。

名前は既存命名規約を尊重し、既存モジュールで自然に閉じるならそこに追加してよい。循環 import を生じさせない。公開 Facade と DkMathTest の import section へ必要な登録を行う。A/B は必須、C は第二優先。NOTE-004 Mason–Stothers の実装にはまだ入らない。

禁止事項：新規 sorry/admit/axiom、隠れた仮定、密度公理を使った finite exception、無意味な True 化、既存証明の弱体化、ABCConjecture の証明完了を偽装すること。独自公理の残る旧研究全体の改修、FLT 等への無関係な変更は今回の範囲外。

## 8. 検証・報告

焦点ビルド（実際のモジュール名に合わせる）の後：

~~~bash
lake build DkMath.ABC
lake build DkMath DkMath.FLT DkMath.Lib DkMathTest
git diff --check
~~~

新規・変更公開宣言の公理監査、具体例の回帰、既存の ConjectureAudit の保持を確認する。統合ビルドの未実行を成功と報告しない。

報告：
- IMPLEMENTATION-NOTE003-261211.md
- evidence/validation-note003.txt
- ROADMAP.md の実際の進捗を更新（001/002 完了・003 の到達点・004 未着手）。

既存・追加 API の一覧、点ごとの同値と一様同値、定数輸送、有限例外の両方向と指数余裕、実装できなかった部分、監査結果を記録する。研究命題・条件付き結果・証明済み同値を区別する。

## 9. 次の研究への出口

NOTE-003 の成果は ABC 予想と等価な「加法による output multiplicity と input primitive support の不均衡に対する一様制御」を、独自公理なしに表現すること。

NOTE-004 では Mathlib の Mason–Stothers の証明を読み、整数の log / radical / valuation excess と多項式の degree / radical degree / multiplicity の対応を検討する。その比較で必要になる定理を明確にする。整数版への輸送は未証明であり、今回の成果をもって可能と仮定しない。

まず現 HEAD と作業木を確認し、既存定理を探索してから A → B → C の順に実装せよ。
