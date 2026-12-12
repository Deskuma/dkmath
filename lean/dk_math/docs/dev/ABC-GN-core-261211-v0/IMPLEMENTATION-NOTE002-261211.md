# NOTE-002 — ABC 予想の明示的な命題化

`DkMath.ABC.ABCMainTheorem` に次の正規定義を置いた。

```lean
def ABCBoundAt (ε : ℝ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ a b c : ℕ, 0 < a → 0 < b →
    a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε)

def ABCConjecture : Prop := ∀ ε : ℝ, 0 < ε → ABCBoundAt ε
```

`abcBoundAt_iff_triple` は既存の `Triple` に `0 < T.a` と `0 < T.b` を加えた `ABCTripleBoundAt` との同値を、同一の K で示す。構造体の意味を変更していない。`abcBoundAt_iff_natural` は旧自然数版 `ABCNaturalBoundAt` との同値を示す。`rad 0 = 1` であり、一方の座標が 0 の場合、互いに素の条件から他方と c が 1 になるので `K ≥ 1` で処理できる。

`abc_main_of_conjecture` および `abc_main_natural_of_conjecture` はそれぞれ正整数版・旧自然数版を `hABC : ABCConjecture` から返す。旧 `abc_main_axiom` と、その公理を無条件に用いる `abc_main` を撤去した。旧 `K_eps` は参照がなく性質もないため撤去した。いずれも証明を別の公理に移したものではない。

SquareTail、valuation excess、quality、intrinsic epsilon、GN の既存定理は変更していない。新しい同値と条件付き API の `Lean.collectAxioms` は許容した論理公理のみを返した。公理監査、ビルドの詳細と限界は NOTE-001 と evidence を参照。

ABC 予想、有限例外からの一様定数の構成、および cubic shell の非自明評価は未証明。次の NOTE-003 では SquareTail・primitive support・intrinsic epsilon の既存恒等式を、正値性・互いに素・一様性を明示して接続する。有限恒等式や密度ゼロだけから ABC の一様上界を結論しない。
