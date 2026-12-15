/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseBounds

#print "file: DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseCompletion"

/-!
# 二分位相核の実数への連続拡張

完備な座標対へ一様連続に拡張し、二乗和の保存と弦長の評価を閉性で移す。
床近似は誤差保証を与える。拡張の値は近似列の選び方に依存しない。
-/

noncomputable section
open Filter Topology
namespace DkMath.CosmicFormula.Rotation.CF2D
open QuadrantUnitKernel

/-- 座標の対による位相は Hausdorff である。 -/
theorem Vec.t2Space : T2Space (Vec ℝ) :=
  (Vec.equivProd (R := ℝ)).injective.isEmbedding_induced.t2Space

attribute [local instance] Vec.t2Space

theorem Vec.continuous_d₂ {X : Type*} [TopologicalSpace X] {f g : X → Vec ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => (f x).d₂ (g x) := by
  obtain ⟨hf₁, hf₂⟩ := continuous_vec_iff.mp hf
  obtain ⟨hg₁, hg₂⟩ := continuous_vec_iff.mp hg
  exact Real.continuous_sqrt.comp (((hf₁.sub hg₁).pow 2).add ((hf₂.sub hg₂).pow 2))

theorem signedDyadics_dense_set : Dense (signedDyadics : Set ℝ) := by
  refine Dense.mono ?_ signedDyadics_dense
  rintro _ ⟨a, rfl⟩
  exact a.property

/-- 二分核の座標対の一意な連続拡張を元の座標型に戻す。 -/
def intrinsicPoint (t : ℝ) : Vec ℝ :=
  Vec.ofProd (signedDyadics_dense_set.extend (fun a => (dyadicKernel a).val.toProd) t)

theorem intrinsicPoint_lipschitz :
    LipschitzWith 8 (fun t => (intrinsicPoint t).toProd) :=
  signedDyadics_dense_set.lipschitzWith_extend dyadicKernel_lipschitz

theorem continuous_intrinsicPoint : Continuous intrinsicPoint :=
  continuous_vec_iff.mpr ⟨intrinsicPoint_lipschitz.continuous.fst,
    intrinsicPoint_lipschitz.continuous.snd⟩

theorem intrinsicPoint_dyadic (a : SignedDyadic) :
    intrinsicPoint a = (dyadicKernel a).val := by
  exact (congrArg Vec.ofProd (signedDyadics_dense_set.extend_eq
    dyadicKernel_lipschitz.continuous a)).trans (Vec.ofProd_toProd _)

theorem intrinsicPoint_directVertex (n : ℕ) (j : Fin (4 * 2 ^ n)) :
    intrinsicPoint (dyadicPhase n j) = directVertex n j := by
  rw [dyadicPhase_cast, ← SignedDyadic.coe_sample, intrinsicPoint_dyadic,
    dyadicKernel_eq_directVertex]

theorem intrinsicPoint_vertex (t : DyadicPhase) : intrinsicPoint t.val = t.vertex :=
  (intrinsicPoint_dyadic t.toSigned).trans t.dyadicKernel_toSigned

/-- 稠密な全位相で一致する連続写像は一意。 -/
theorem intrinsicPoint_unique {f : ℝ → Vec ℝ} (hf : Continuous f)
    (h : ∀ a : SignedDyadic, f a = (dyadicKernel a).val) : f = intrinsicPoint :=
  signedDyadics_dense.equalizer hf continuous_intrinsicPoint
    (funext fun a => (h a).trans (intrinsicPoint_dyadic a).symm)

/-- 任意の収束する二分近似に対する極限。整数の継ぎ目にも適用できる。 -/
theorem tendsto_dyadicKernel {ι : Type*} {l : Filter ι} {a : ι → SignedDyadic} {t : ℝ}
    (h : Tendsto (fun i => (a i : ℝ)) l (𝓝 t)) :
    Tendsto (fun i => (dyadicKernel (a i)).val) l (𝓝 (intrinsicPoint t)) := by
  simpa only [Function.comp_def, intrinsicPoint_dyadic] using
    (continuous_intrinsicPoint.tendsto t).comp h

theorem tendsto_floorKernel (t : ℝ) :
    Tendsto (fun n => (dyadicKernel (floorPhase n t)).val) atTop (𝓝 (intrinsicPoint t)) :=
  tendsto_dyadicKernel (tendsto_floorPhase t)

/-- 座標対の完備性で得た極限も単位二乗和を持つ。 -/
theorem intrinsicPoint_q2 (t : ℝ) : (intrinsicPoint t).q2 = 1 := by
  refine signedDyadics_dense.induction_on t ?_ ?_
  · obtain ⟨hc, hb⟩ := continuous_vec_iff.mp continuous_intrinsicPoint
    exact isClosed_eq ((hc.pow 2).add (hb.pow 2)) continuous_const
  · intro a
    rw [intrinsicPoint_dyadic, UnitKernel.coe_q2]

/-- 二乗和を確認してから単位核に持ち上げる。 -/
def intrinsicKernel (t : ℝ) : UnitKernel ℝ := ⟨intrinsicPoint t, intrinsicPoint_q2 t⟩

theorem intrinsicKernel_dyadic (a : SignedDyadic) : intrinsicKernel a = dyadicKernel a :=
  UnitKernel.ext (intrinsicPoint_dyadic a)

/-- 座標対の最大距離への変換による定数の損失を避け、元の弦長評価を閉性で移す。 -/
theorem intrinsicPoint_bound_of_dyadic {C : ℝ}
    (h : ∀ a b : SignedDyadic, (dyadicKernel a).val.d₂ (dyadicKernel b).val ≤
      C * |(a : ℝ) - b|) (s t : ℝ) :
    (intrinsicPoint s).d₂ (intrinsicPoint t) ≤ C * |s - t| := by
  refine signedDyadics_dense.induction_on₂ ?_ ?_ s t
  · exact isClosed_le (Vec.continuous_d₂ (continuous_intrinsicPoint.comp continuous_fst)
      (continuous_intrinsicPoint.comp continuous_snd))
      (continuous_const.mul (continuous_fst.sub continuous_snd).abs)
  · intro a b
    rw [intrinsicPoint_dyadic, intrinsicPoint_dyadic]
    exact h a b

theorem intrinsicPoint_bound (s t : ℝ) :
    (intrinsicPoint s).d₂ (intrinsicPoint t) ≤ 8 * |s - t| :=
  intrinsicPoint_bound_of_dyadic dyadicKernel_bound s t

theorem intrinsicPoint_bound_intrinsicPi (s t : ℝ) :
    (intrinsicPoint s).d₂ (intrinsicPoint t) ≤ 2 * intrinsicPi * |s - t| :=
  intrinsicPoint_bound_of_dyadic dyadicKernel_bound_intrinsicPi s t

/-- 左端近似の弦長誤差。位相の閉じ残りとは別の量である。 -/
theorem intrinsicPoint_floor_error (n : ℕ) (t : ℝ) :
    (intrinsicPoint t).d₂ (dyadicKernel (floorPhase n t)).val ≤ 8 / phaseCount n := by
  rw [← intrinsicPoint_dyadic]
  refine (intrinsicPoint_bound _ _).trans ?_
  obtain ⟨h₀, h₁⟩ := floorPhase_error n t
  rw [abs_of_nonneg h₀, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left h₁.le (by norm_num)

end DkMath.CosmicFormula.Rotation.CF2D
