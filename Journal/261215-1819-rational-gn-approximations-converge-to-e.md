---
journal_id: "261215-1819"
title: "Rational GN Approximations Converge to e"
title_ja: "正規化した GN の有理近似は e に収束する"
date: "2026-12-15T18:19:00+09:00"
status: "lean-confirmed"
source_ref: "feat/DkMath-theorems-261215-v0"
source_files:
  - "lean/dk_math/DkMath/Lib/Cosmic/ExpAccumulation.lean"
  - "lean/dk_math/DkMath/Lib/Cosmic/IntrinsicE.lean"
  - "lean/dk_math/DkMath/Lib/Cosmic/IntrinsicEBridge.lean"
  - "lean/dk_math/DkMath/CosmicFormula/GapAccumulation.lean"
definitions:
  - "DkMath.CosmicFormula.cosmicExpQ"
  - "DkMath.CosmicFormula.normalizedGNQ"
  - "DkMath.CosmicFormula.cosmicExpUpperQ"
  - "DkMath.CosmicFormula.normalizedGN"
  - "DkMath.CosmicFormula.intrinsicE"
theorems:
  - "DkMath.CosmicFormula.normalizedGNQ_eq_sub"
  - "DkMath.CosmicFormula.normalizedGNQ_cast"
  - "DkMath.CosmicFormula.cosmicExpUpperQ_cast"
  - "DkMath.CosmicFormula.cosmicExpUpperQ_sub_normalizedGNQ"
  - "DkMath.CosmicFormula.normalizedGN_strictMono"
  - "DkMath.CosmicFormula.intrinsicE_rational_bounds"
  - "DkMath.CosmicFormula.tendsto_normalizedGNQ_intrinsicE"
  - "DkMath.CosmicFormula.intrinsicE_eq_iSup_normalizedGNQ"
  - "DkMath.CosmicFormula.intrinsicE_eq_iInf_cosmicExpUpper"
  - "DkMath.CosmicFormula.intrinsicE_eq_exp_one"
  - "DkMath.CosmicFormula.exp_one_eq_iSup_normalizedGNQ"
  - "DkMath.CosmicFormula.powerSwap_cosmicExp_pair"
tags:
  - "CosmicFormula"
  - "GN"
  - "rational-approximation"
  - "Euler-number"
  - "PowerSwap"
---

# 正規化した GN の有理近似は e に収束する

## 1. 序文

[7 月 5 日の設計記録](../lean/dk_math/docs/dev/gap-accumulation-constants-260705/cf-gap-Gap_Accumulation_Constants_e_and_pi.md) は、同じ相対増分を繰り返す成長と、左右対称な因子を掛ける Wallis 積を並べた。[7 月 31 日の研究日誌](260731-1158-power-swap-branch-converges-to-e.md) は、冪交換の実数枝の両座標が $e$ に収束することを記録した。

今回はその二つの座標の間に $e$ を挟み、さらに下側の座標から単位項を取り除く。残った GN 成分だけで同じ定数を復元できるだろうか。

## 2. 結果

正整数 $d$ に対して、三つの有理数を定める。

$$G_d=\frac{(d+1)^d-1}{d^d},\qquad E_d=\frac{(d+1)^d}{d^d},\qquad U_d=\frac{(d+1)^{d+1}}{d^{d+1}}.$$

これらを実数に埋め込むと、次の関係が成り立つ。

$$G_d<E_d<\mathrm{intrinsicE}<U_d.$$

$$\boxed{\sup_{d\ge 1}G_d=\mathrm{intrinsicE}=\inf_{d\ge 1}U_d=\exp(1)}$$

任意の実数 $u\ne 0$ に対して、$G_d$ は正規化した GN と一致する。

$$G_d=\frac{\mathrm{GN}_d(du,u)}{(du)^{d-1}}.$$

## 3. 一般数学での読み方

冪交換の実数枝に $t=1+1/d$ を代入すると、$1/(t-1)=d$ と $t/(t-1)=d+1$ から二つの座標は $(E_d,U_d)$ になる。$E_d$ は狭義に増加し、$U_d$ は狭義に減少する。上側と下側の差は $E_d/d$ である。

$G_d$ を使うと、下側の端点がちょうど $1/d^d$ だけ下がる。したがって、端点の差は有限の有理演算で正確に求まる。

$$U_d-G_d=\frac{E_d}{d}+\frac{1}{d^d}.$$

$E_d<3$ なのでこの幅は 0 に収束する。$G_d$ も狭義に増えるため、その上限と $U_d$ の下限は一致する。

## 4. DkMath での読み方

宇宙式 $(x+u)^d=x\,\mathrm{GN}_d(x,u)+u^d$ に $x=du$ を代入し、両辺を $x^d$ で割る。単位項の寄与は $u^d/(du)^d=1/d^d$ となり、単位量の選択が消える。

Lean の `normalizedGNQ` は分子 $(d+1)^d-1$ と分母 $d^d$ を自然数で計算してから有理数にする。正次数を $d=n+1$ と書く理由は、次数 0 では上側の実数式が 1 となり、下限の計算に含められないためである。

## 5. 構造図

```text
冪交換の枝 (E_d, U_d)     →  上側近似 U_d  ↘
                                             intrinsicE = exp(1)
整数の冪 (d+1)^d − 1, d^d →  下側近似 G_d  ↗
```

## 6. 例

|  $d$ | $G_d$ |   $E_d$ |    $U_d$ | $U_d-G_d$ |
| ---: | ----: | ------: | -------: | --------: |
|    1 |   $1$ |     $2$ |      $4$ |       $3$ |
|    2 |   $2$ |   $9/4$ |   $27/8$ |    $11/8$ |
|    3 | $7/3$ | $64/27$ | $256/81$ |   $67/81$ |

次数 3 のとき、冪交換の二座標の差は $64/81$ である。単位項 $1/27$ を下側から引くと幅は $67/81$ になる。

## 7. 考察

GN を直接展開せず、二つの整数冪から下側の近似を計算できる。近似の精度を判定する際には、上下の幅と、単位項を除くことで追加される幅を区別できる。標準指数関数との一致は、上下近似の構成を終えてから極限の一意性で得られる。

## 8. Lean source anchors

- [ExpAccumulation.lean](../lean/dk_math/DkMath/Lib/Cosmic/ExpAccumulation.lean)
- [IntrinsicE.lean](../lean/dk_math/DkMath/Lib/Cosmic/IntrinsicE.lean)
- [IntrinsicEBridge.lean](../lean/dk_math/DkMath/Lib/Cosmic/IntrinsicEBridge.lean)
- [GapAccumulation.lean](../lean/dk_math/DkMath/CosmicFormula/GapAccumulation.lean)

### 定義

- `DkMath.CosmicFormula.cosmicExpQ`
- `DkMath.CosmicFormula.normalizedGNQ`
- `DkMath.CosmicFormula.cosmicExpUpperQ`
- `DkMath.CosmicFormula.normalizedGN`
- `DkMath.CosmicFormula.intrinsicE`

### 定理

- `DkMath.CosmicFormula.normalizedGNQ_eq_sub`
- `DkMath.CosmicFormula.normalizedGNQ_cast`
- `DkMath.CosmicFormula.cosmicExpUpperQ_cast`
- `DkMath.CosmicFormula.cosmicExpUpperQ_sub_normalizedGNQ`
- `DkMath.CosmicFormula.normalizedGN_strictMono`
- `DkMath.CosmicFormula.intrinsicE_rational_bounds`
- `DkMath.CosmicFormula.tendsto_normalizedGNQ_intrinsicE`
- `DkMath.CosmicFormula.intrinsicE_eq_iSup_normalizedGNQ`
- `DkMath.CosmicFormula.intrinsicE_eq_iInf_cosmicExpUpper`
- `DkMath.CosmicFormula.intrinsicE_eq_exp_one`
- `DkMath.CosmicFormula.exp_one_eq_iSup_normalizedGNQ`
- `DkMath.CosmicFormula.powerSwap_cosmicExp_pair`
