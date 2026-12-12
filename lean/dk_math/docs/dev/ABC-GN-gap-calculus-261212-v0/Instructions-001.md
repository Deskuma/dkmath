# GAP-001 — Equilibrium & Gap Calculus

2026-12-12 / branch `dev/ABC-GN-gap-calculus-261212-v0`
Base: `dev/ABC-GN-core-261211-v0` @ `19b246105ef2e824265555859422dabc5d79f63a`

## 目的と作業境界

不等式を均衡等式へ持ち上げ、不足量を証明付きのデータとして保持する共通核を作る。差を定義するだけでなく、原因別の不足成分・零点・下界から元の評価を改善する。ABC 専用にせず DkMath.Lib に所有させ、ABC から利用する。

今回は軽量な実装。大規模な一般化・既存モジュールの一括書換え・新しい ABC 計数研究は行わない。親ブランチおよび PR #122 は変更しない。PR 作成、merge は不要。

既存の `DkMath/Lib/Cosmic/CompletionDefect.lean` は符号付き完成不足・自然数不足・再構成・正性・cast を既に持つ。これを置き換えず、新しい型への接続例として再利用する。`GTail.lean` の `add_pow_eq_mul_GTail_one_add_gap` / `GN_tail_decomposition` も再利用。実際の型を確認してから適用する。

## A. 共通核（必須）

候補ファイル: `DkMath/Lib/Gap/Basic.lean`, `Decomposition.lean`, `CosmicBridge.lean`。必要ならさらにまとめてよい。名前空間は `DkMath.Lib.Gap`。Lib → ABC の逆依存は禁止。

- `GapStructure` は body, big を型の添字にし、gap と balance : body + gap = big を保持する。一般の順序付き carrier では gap_nonneg : 0 ≤ gap も保持する。Nat では自明。等式だけの Int/Real 構造を順序付き不足と混同しない。
- Nat および Real を利用可能にする。共通の簡潔な型を採用してよいが、過剰な型クラス一般化に時間を費やさない。証明に必要な仮定を明示する。
- ofLE : a ≤ b → GapStructure a b（def/noncomputable def、Type の値を返すため theorem ではない）、toLE、gap = b - a、存在一意性、Subsingleton、gap = 0 ↔ a = b、0 < gap ↔ a < b、a ≤ b ↔ Nonempty (GapStructure a b)。
- refl（零 gap）、comp（a→b→c、gap は和）、恒等律と結合律。improve : lower ≤ g.gap → a + lower ≤ b。可能なら gap を使い切らない部分補填 a + lower → b も返す。
- Nat の切捨て減算は ofLE の証明付きで使用する。a > b では順方向の GapStructure は存在しない。
- Real の signedDefect a b := a - b。signedDefect + gap = 0、負/零/正と順序の対応。負の放物線の回帰例 -(x^2) + x^2 = 0 と零点 x = 0。Int への一般化は容易なら追加、必須ではない。

## B. 原因別不足成分（必須）

有限添字型 ι（Fintype または明示 Finset）による GapDecomposition。component : ι → carrier、各 component の非負性、balance : body + ∑ component = big を保持。総 gap への変換、総和＝一意 gap、各成分が 0 ↔ 総 gap = 0、ある成分が正なら strict、成分別下界の総和による improve を証明する。

各成分の分解自体の一意性は主張しない。負の成分を含む一般の符号付き収支は別概念。零点の同時到達不能性が strict を与えることを、有限和の非負性から導く。

## C. 宇宙式への接続（必須）

Nat で Y ≤ X、d ≥ 1、h = X - Y として

    Y^d + h * GTail d 1 h Y = X^d.

既存 GTail 定理を使用し、この Body を gap とする GapStructure を返す。d=0 の扱いは既存の規約に従い、無理に一般化しない。加えて既存 completionDefect を gap とする typed bridge を一つ用意。既存定義・定理は維持する。

## D. ABC への実際の応用（必須）

### D1. 三点配置不等式を改善

候補: `DkMath/ABC/GNCubicSpacingGap.lean`。既存 `GNCubicDeterminant.lean` の cubic_three_dvd を再利用。

a < x < z, m ∣ GN 3 a 1, m ∣ GN 3 x 1, m ∣ GN 3 z 1 とする。
r = x-a, s = z-x, H = r+s, V = rsH。既存定理から m ∣ V、V > 0、m ≤ V。

幾何成分 Ggeo = H (r-s)^2、算術成分 Garith = 4(V-m) とすると

    4m + Ggeo + Garith = H^3.

r-s は整数差（Nat で片方向の切捨て減算をしてはいけない）。Nat の絶対差、または Int 差の natAbs 等で表す。V-m は m ≤ V により正確。
geometry/arithmetic の二成分を持つ GapDecomposition を返し、各零点条件を示す。

GN 3 a 1 = a^2+3a+3 は奇数（a(a+3) が偶数）。よって m は正の奇数。V = rs(r+s) は偶数。m ∣ V と V>0 から V/m は正の偶数、従って 2m ≤ V。よって Garith ≥ 4m。
B の下界還元 API を実際に使用し、

    theorem cubic_three_spacing_eight ... : 8 * m ≤ (z-a)^3

を証明。既存 cubic_three_spacing は互換性のため残す。単に既存定理と独立に 8 を証明して終わらず、型付き不足成分を経由すること。

回帰: (a,x,z,m)=(1,2,3,1) は新上界で等号、(1,3,8,7) は非対称、(8,15,73,91) は合成数、(3,6,9,3) は例外素数3。m=0 は仮定下では不可能。左右非対称 r<s と r>s の双方で絶対差が正しいことを確認。

### D2. 既存深さ切断への接続

`GNCalibrationExactCutoff.lean` の GNChannelMass_eq_cutoff_sub_slack, GNCalibrationShallowSlack_eq_sum 等を使い、

    M + Δ_K = K S + D_K,
    Δ_K = ∑_q (K - v_q)_+ log q

を Real の型付き GapStructure として返す薄い bridge を追加。K≥1 を保持。可能なら Finset 上の成分分解にも接続するが、時間が足りなければ総 gap の接続だけでよい。既存 ABC の 325 監査根は保持する。

## E. 検証・完了条件

- 新規モジュールを `DkMath.Lib`, `DkMath.ABC` の公開入口へ追加。既存のテスト構成に従って新規回帰・公理監査を登録。
- Nat の 7≤10、等号、逆向き不存在、合成、複数成分、Real の符号を回帰。D1/D2 の利用例を検証。
- 新規公開宣言を Lean.collectAxioms で監査、許容 propext / Classical.choice / Quot.sound のみ。既存325件の変更・削減なし。新規 sorry/admit/axiom/unsafe/native_decide 禁止。
- `lean-build.sh --agent --check` を用いる。先に新規モジュールと監査の focused build、成功後に DkMath.Lib DkMath.ABC DkMath DkMath.FLT DkMathTest の統合確認。利用枠が不足する場合は焦点ビルド・確実に完了した範囲を優先し、未実行項目を明記する。git diff --check。
- 同じ docs ディレクトリに IMPLEMENTATION-GAP001.md（数学的仕様・宣言名・依存・検証結果・未完事項）、evidence/validation-gap001.txt を残す。ABC 予想は未解決。係数改善は三点共通 modulus の配置定理であり、ABC 有限性を導いたわけではない。
- 過去の NOTE-010 の記録は改変しない。次の NOTE-011 の研究では本ライブラリを使う。今回は固定 Radical の計数上界や一般の p 点定理には着手しない。

**最優先は A/B と D1 の実際の接続。** 広い一般化ではなく、均衡・符号・不足成分・零点・下界還元という最小の共通核を確実に閉じる。
