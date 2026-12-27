/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Multilinear.Selection
import DkMath.CosmicFormula.Multilinear.Tensor
import DkMath.CosmicFormula.Multilinear.Gram
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicRefinementCapMeasure

#print "file: DkMath.CosmicFormula.Multilinear"

/-! # 多重線形宇宙式から CF2D の多角形へ

隣接頂点を二列に持つ行列に、置換で定義した符号付き Body を適用する。
内接多角形の向きは既存の正値定理で固定されている。 -/

open Filter Topology MeasureTheory
namespace DkMath.CosmicFormula.Rotation.CF2D

theorem areaApprox_eq_signed_sum (n : ℕ) :
    areaApprox n = (∑ j, Selection.body (originTriangleMatrix n j)) / 2 := by
  simp only [Selection.body_eq_det, originTriangleMatrix_det, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold areaApprox dyadicSides
  push_cast
  ring

theorem volume_eq_signed_sum (n : ℕ) :
    volume (intrinsicPolygonRegion n) =
      ENNReal.ofReal ((∑ j, Selection.body (originTriangleMatrix n j)) / 2) := by
  rw [intrinsicPolygonRegion_volume_eq_areaApprox, areaApprox_eq_signed_sum]

theorem signed_sum_limit :
    Tendsto (fun n => (∑ j, Selection.body (originTriangleMatrix n j)) / 2)
      atTop (𝓝 intrinsicPi) := by
  simp_rw [← areaApprox_eq_signed_sum]
  exact tendsto_areaApprox_intrinsicPi

end DkMath.CosmicFormula.Rotation.CF2D
