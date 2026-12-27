---
journal_id: "261216-1219"
title: "The Exponential Quotient Measures Residual Directions"
title_ja: "指数差分の商空間に残る微分方向"
date: "2026-12-16T12:19:00+09:00"
status: "lean-confirmed"
source_ref: "feat/DkMath-Schanuel-261216-v0"
source_files:
  - "lean/dk_math/DkMath/Schanuel/ExponentialQuotient.lean"
  - "lean/dk_math/DkMath/Schanuel/Transcendence.lean"
  - "lean/dk_math/DkMath/Schanuel/HalfTurnTranscendence.lean"
  - "lean/dk_math/DkMath/Schanuel/EulerGate.lean"
definitions:
  - "DkMath.Schanuel.expDefectFinset"
  - "DkMath.Schanuel.expDifferentialSpace"
  - "DkMath.Schanuel.expGapSpace"
  - "DkMath.Schanuel.ExpQuotient"
theorems:
  - "DkMath.Schanuel.expQuotient_relation"
  - "DkMath.Schanuel.expDifferentialSpace_finrank"
  - "DkMath.Schanuel.schanuel_iff_finset_defect_le_quotient"
  - "DkMath.Schanuel.expQuotient_nontrivial_iff_derivation"
  - "DkMath.Schanuel.expQuotient_unitHalfTurn_subsingleton"
  - "DkMath.Schanuel.transcendental_intrinsicE"
  - "DkMath.Schanuel.transcendental_intrinsicPi"
  - "DkMath.Schanuel.defect_unitHalfTurn_le_one"
  - "DkMath.Schanuel.defect_one_iff_differentials_proportional"
  - "DkMath.Schanuel.expUnit_scale_equiv_iff"
tags:
  - "DHNT"
  - "Schanuel"
  - "Kähler-differentials"
  - "transcendence"
---

# 指数差分の商空間に残る微分方向

cid: 6b20eaf0-3858-83e8-a7d2-73be6f00fd1e

## 序文

DHNT の原点にある「単位を動かしたら何が変わるか」という問いを、指数観測に移してみる。
入力を $z$ から $az$ に変えたいとき、観測値 $e^z$ だけから可逆に変更できる尺度は $a=1,-1$ に限られる。
では、指数の前後の微分を同じものとして扱うと、何方向の情報が残るだろうか。

## 結果

有限集合 $S$ に対し、有理数体上の普遍微分を $D$ とする。次の二つは複素線形空間である。

$$V=\langle Dz,D\exp(z)\mid z\in S\rangle,\quad W=\langle Dz-\exp(z)^{-1}D\exp(z)\mid z\in S\rangle.$$

$Q=V/W$ では $[Dz]=[\exp(z)^{-1}D\exp(z)]$ となる。
入力の有理階数を $r$、差分の複素階数を $g$、入力と指数値が生成する体の超越次数を $t$ とすると、

$$t=g+\dim_{\mathbb C} Q,\qquad r\le t\iff r-g\le\dim_{\mathbb C} Q.$$

## 一般数学での読み方

$Q$ が非自明であることは、$S$ 上で $\delta(\exp z)=\exp(z)\delta z$ を満たし、少なくとも一点で $\delta z\ne0$ となる有理導分の存在と同値である。
この連鎖律を課すのは指定した集合上だけでよい。証明では $W$ に入らない入力微分を線形汎関数で分離し、普遍微分と合成する。

## DkMath での読み方

[前号の GN 近似](261215-1819-rational-gn-approximations-converge-to-e.md) が与える $e$ と二分核が与える $\pi$ を調べるには、入力を $1,i\pi$ に取る。
最初の点では入力の微分が消え、次の点では指数値の微分が消える。そのため $W=V$ となる。

## 構造図

```text
W ──包含──▶ V ──射影──▶ Q
g            t           t − g
```

## 例

二点では $r=2$、$Q=0$ である。個別超越性により $De,D\pi$ はそれぞれ非零で、欠損は 0 または 1 に限られる。
欠損 1 は、実数上の二つの微分が非零の実数倍で結ばれる場合にちょうど対応する。

## 考察

一般の集合では商の次元が欠損を補う可能性がある。次元公式は必要な下界を明示する。
二点において欠損が 0 であることや、全有限集合に対するシャヌエルの下界は、今回の結論には含まれない。

## Lean source anchors

- [ExponentialQuotient.lean](../lean/dk_math/DkMath/Schanuel/ExponentialQuotient.lean)
- [Transcendence.lean](../lean/dk_math/DkMath/Schanuel/Transcendence.lean)
- [HalfTurnTranscendence.lean](../lean/dk_math/DkMath/Schanuel/HalfTurnTranscendence.lean)
- [EulerGate.lean](../lean/dk_math/DkMath/Schanuel/EulerGate.lean)

- `DkMath.Schanuel.expDefectFinset`
- `DkMath.Schanuel.expDifferentialSpace`
- `DkMath.Schanuel.expGapSpace`
- `DkMath.Schanuel.ExpQuotient`
- `DkMath.Schanuel.expQuotient_relation`
- `DkMath.Schanuel.expDifferentialSpace_finrank`
- `DkMath.Schanuel.schanuel_iff_finset_defect_le_quotient`
- `DkMath.Schanuel.expQuotient_nontrivial_iff_derivation`
- `DkMath.Schanuel.expQuotient_unitHalfTurn_subsingleton`
- `DkMath.Schanuel.transcendental_intrinsicE`
- `DkMath.Schanuel.transcendental_intrinsicPi`
- `DkMath.Schanuel.defect_unitHalfTurn_le_one`
- `DkMath.Schanuel.defect_one_iff_differentials_proportional`
- `DkMath.Schanuel.expUnit_scale_equiv_iff`
