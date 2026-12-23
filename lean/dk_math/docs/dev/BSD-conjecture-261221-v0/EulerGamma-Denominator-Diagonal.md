# Euler–Mascheroni γ: 実効分母の有限排除と対角判定

基点: `feat/BSD-conjecture-261221-v0`。これは EulerGamma-Zeta-Sondow.md の EGI-S01〜S06 を引き継ぐ追加研究ノート。

## 実装レビュー

- `SondowPascal.lean` と `SondowSeries.lean` の積分・Pascal 恒等式から、正整数 n における `SondowIdentity n` は `sondowIdentity_proved` で証明される。
- `EffectiveScale.lean` は整数化に必要な有理係数の分母の最小公倍数を `reducedScale n` と定義している。「最小」の意味は **選んだ表示の各係数を個別に整数化する** ことであり、対数間の未知の整数関係を考慮した最小性までは主張しない。
- `SondowTheorems.lean` の `reduced_fract_iff` は、γ が有理数であると仮定した場合の、候補分母の整除条件と小数部分の一致の同値を与える。
- `succ_dvd_reducedMultiplier` と `reduced_fract_eq_on_progression` により、仮に γ=a/b（既約）なら n≥256 かつ b∣n+1 となる添字で必ず一致する。
- 有理数性自体・対数の小数部分の下界・実効分母の漸近的削減率は未証明のままである。

## 今回追加した有限排除定理

`reduced_mismatch_excludes_denominator`:

n≥256 で `fract (reducedLog n) ≠ reducedScaled n` と証明できたなら、γ と等しいいかなる有理数 r の分母も `reducedMultiplier n` を割れない。

つまり有限の不一致は、**全ての有理候補を排除するわけではなく**、実効倍率が捕捉する分母だけを排除する。

## 対角添字への還元

`gamma_irrational_iff_denominator_diagonal`:

```text
Irrational γ
 ↔ ∀ b>0, fract (reducedLog (257*b-1)) ≠ reducedScaled (257*b-1)
```

理由:

1. 無理数であるなら `gamma_irrational_iff_all_reduced_ne` により全ての正の n で不一致。
2. 有理数 γ=a/b（既約）なら n=257b-1 は n≥256 かつ b∣n+1 を満たす。
3. `reduced_fract_eq_on_progression` によって、この n で等式が成立するため、対角添字の全不一致とは両立しない。

定数 257 は n≥256 を保証する便宜的な選択で、最適化定数ではない。これは元の判定の**論理的な再編成**であり、γ の無理数性が証明されたわけではない。また、実際に全ての b の不一致を証明する難度を自動的に下げるものでもない。

## 次の独立課題

1. **対数の算術正規化:** `reducedExponent` を用いて `reducedLog n` を整数の対数 `log T_n` として書き、`T_n>0`、および素因数の指数の公式を得る。巨大な `sondowProduct` の明示的構築を回避する。
2. **厳密な比較証明:** `frac(log T_n)` と `16/(F_n*sqrt(n+1))` の不等式を、数値近似ではなく証明可能な有理区間で扱う。有限 n の検査は個別分母の排除でしかない。
3. **普遍性の障害を識別:** `b∣(n+1)` を持つ無限添字で、不一致を数学的に保証できる新しい下界が必要。これが γ 無理数性への本当の未解決入力。
4. **漸近誤差の研究:** 有限実験の `F_n>1` の頻度は指数的成長を意味しない。条件を明記した定理として `F_n` の成長と対数小数部分下界を別々に扱う。

## 検証状態

GitHub へ Lean ソースをコミットしたが、この対話環境には `lake` / Lean 実行系がないため、新たな定理の Lean ビルド・公理監査は**未実施**。定理は既存の証明済み補題を組み合わせて記述したものであり、次の作業で `./lean-build.sh --agent DkMathTest.EulerGamma` と統合ビルドを行い、依存公理と `sorryAx` 不在を確認すること。
