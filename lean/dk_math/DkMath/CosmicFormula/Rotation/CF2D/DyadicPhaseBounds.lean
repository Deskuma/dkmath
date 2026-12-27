/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseAlgebra
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPi
import DkMath.CosmicFormula.Rotation.CF2D.Topology

#print "file: DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseBounds"

/-!
# 二分核の位相差と弦長

二座標の L² 距離を使う。単位核の作用で差の二乗和が保存されるので、
任意の隣接二点の距離は最初の一辺の長さに等しい。整数添字の差だけ
三角不等式を反復し、周長の上界を位相に関する一様な評価に変換する。
-/

noncomputable section
namespace DkMath.CosmicFormula.Rotation.CF2D

/-- 二乗和から定める弦長。一般の実数冪を経由せずに平方根を取る。 -/
def Vec.d₂ (x y : Vec ℝ) : ℝ :=
  Real.sqrt ((x.core - y.core) ^ 2 + (x.beam - y.beam) ^ 2)

theorem Vec.d₂_comm (x y : Vec ℝ) : x.d₂ y = y.d₂ x := by
  rw [d₂, d₂, sub_sq_comm x.core, sub_sq_comm x.beam]

@[simp] theorem Vec.d₂_self (x : Vec ℝ) : x.d₂ x = 0 := by simp [d₂]

/-- 座標の積距離は弦長以下。完備空間への拡張でこの向きの評価を使う。 -/
theorem Vec.dist_toProd_le (x y : Vec ℝ) : dist x.toProd y.toProd ≤ x.d₂ y := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

/-- 共役積の第一座標が内積。第二座標の平方を落とすと Cauchy–Schwarz を得る。 -/
private theorem core_conj_star_le (u v : Vec ℝ) :
    (u.conj.star v).core ≤ Real.sqrt u.q2 * Real.sqrt v.q2 := by
  rw [← Real.sqrt_mul (show 0 ≤ u.q2 by unfold Vec.q2; positivity),
    ← Vec.q2_conj u, ← Vec.q2_star]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem Vec.d₂_triangle (x y z : Vec ℝ) : x.d₂ z ≤ x.d₂ y + y.d₂ z := by
  have h := core_conj_star_le ⟨x.core - y.core, x.beam - y.beam⟩
    ⟨y.core - z.core, y.beam - z.beam⟩
  simp only [star, conj, q2] at h
  unfold d₂
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith

/-- 核の積は差に分配され、差の二乗和は単位核で不変。 -/
theorem Vec.d₂_star (r : UnitKernel ℝ) (x y : Vec ℝ) :
    (star r.val x).d₂ (star r.val y) = x.d₂ y := by
  let δ (v w : Vec ℝ) : Vec ℝ := ⟨v.core - w.core, v.beam - w.beam⟩
  have h : δ (star r.val x) (star r.val y) = star r.val (δ x y) := by
    simp only [δ, star, Vec.mk.injEq]
    constructor <;> ring
  change Real.sqrt (q2 (δ _ _)) = Real.sqrt (q2 (δ x y))
  rw [h, q2_star, UnitKernel.coe_q2, one_mul]

namespace QuadrantUnitKernel
open SignedDyadic

def stepChord (n : ℕ) := (sequence n).kernel.val.d₂ (Vec.one ℝ)

theorem stepChord_sq (n : ℕ) : stepChord n ^ 2 = 2 * (1 - (sequence n).core) := by
  have h := UnitKernel.coe_q2 (sequence n).kernel
  rw [stepChord, Vec.d₂, Real.sq_sqrt (by positivity)]
  simp only [Vec.q2, Vec.one, core] at *
  nlinarith

/-- 一周の弦長の総和を既存の半周長候補に帰着する。 -/
theorem phaseCount_mul_stepChord (n : ℕ) :
    phaseCount n * stepChord n = 2 * areaApprox (n + 1) := by
  have h : Real.sqrt (2 - 2 * (sequence n).core) = stepChord n := by
    rw [show 2 - 2 * (sequence n).core = stepChord n ^ 2 by rw [stepChord_sq]; ring,
      Real.sqrt_sq (show 0 ≤ stepChord n from Real.sqrt_nonneg _)]
  rw [← halfPerimeterApprox_eq_areaApprox_succ, halfPerimeterApprox, h, phaseCount, pow_succ]
  ring

theorem stepChord_eq (n : ℕ) : stepChord n = 2 * (sequence (n + 1)).beam := by
  apply mul_left_cancel₀ (phaseCount_pos n).ne'
  rw [phaseCount_mul_stepChord, areaApprox, phaseCount, pow_succ, pow_succ]
  ring

theorem phaseCount_mul_stepChord_le (n : ℕ) : phaseCount n * stepChord n ≤ 8 := by
  rw [phaseCount_mul_stepChord]
  linarith [areaApprox_le_four (n + 1)]

private theorem dist_powers (g : UnitKernel ℝ) (j k : ℤ) (h : k ≤ j) :
    (g ^ j).val.d₂ (g ^ k).val ≤ |(j : ℝ) - k| * g.val.d₂ (Vec.one ℝ) := by
  obtain ⟨m, rfl⟩ := Int.le.dest h
  clear h
  induction m with
  | zero => simp
  | succ m ih =>
    have he : (g ^ (k + (↑(m + 1) : ℤ))).val.d₂ (g ^ (k + (m : ℤ))).val =
        g.val.d₂ (Vec.one ℝ) := by
      rw [Nat.cast_succ, ← add_assoc, zpow_add, zpow_one]
      simpa only [Vec.star_one] using! Vec.d₂_star (g ^ (k + (m : ℤ))) g.val (Vec.one ℝ)
    refine (Vec.d₂_triangle _ (g ^ (k + (m : ℤ))).val _).trans ?_
    rw [he]
    simp only [Int.cast_add, Int.cast_natCast, Nat.cast_succ, Int.cast_one, add_sub_cancel_left,
      abs_of_nonneg (show (0 : ℝ) ≤ m by positivity),
      abs_of_nonneg (show (0 : ℝ) ≤ m + 1 by positivity)] at ih ⊢
    linarith

/-- 固定した深さでの評価。周回をまたいでも添字を剰余に落とす必要はない。 -/
theorem dyadicKernel_sample_bound (n : ℕ) (j k : ℤ) :
    (dyadicKernel (sample n j)).val.d₂ (dyadicKernel (sample n k)).val ≤
      phaseCount n * stepChord n * |phaseAt n j - phaseAt n k| := by
  rw [dyadicKernel_sample, dyadicKernel_sample, phaseAt, phaseAt, ← sub_div,
    abs_div, abs_of_pos (phaseCount_pos n)]
  have hp := phaseCount_pos n
  rw [show phaseCount n * stepChord n * (|(j : ℝ) - k| / phaseCount n) =
    |(j : ℝ) - k| * stepChord n by field_simp]
  rcases le_total k j with h | h
  · exact dist_powers _ j k h
  · rw [abs_sub_comm, Vec.d₂_comm]
    exact dist_powers _ k j h

theorem dyadicKernel_bound_of_perimeter {C : ℝ} (hC : ∀ n, phaseCount n * stepChord n ≤ C)
    (a b : SignedDyadic) :
    (dyadicKernel a).val.d₂ (dyadicKernel b).val ≤ C * |(a : ℝ) - b| := by
  obtain ⟨n, j, k, rfl, rfl⟩ := common a b
  exact (dyadicKernel_sample_bound n j k).trans (mul_le_mul_of_nonneg_right (hC n) (abs_nonneg _))

theorem dyadicKernel_bound (a b : SignedDyadic) :
    (dyadicKernel a).val.d₂ (dyadicKernel b).val ≤ 8 * |(a : ℝ) - b| :=
  dyadicKernel_bound_of_perimeter phaseCount_mul_stepChord_le a b

theorem dyadicKernel_bound_intrinsicPi (a b : SignedDyadic) :
    (dyadicKernel a).val.d₂ (dyadicKernel b).val ≤ 2 * intrinsicPi * |(a : ℝ) - b| := by
  apply dyadicKernel_bound_of_perimeter
  intro n
  rw [phaseCount_mul_stepChord]
  exact mul_le_mul_of_nonneg_left (areaApprox_le_intrinsicPi _) (by norm_num)

theorem dyadicKernel_lipschitz :
    LipschitzWith 8 (fun a : SignedDyadic => (dyadicKernel a).val.toProd) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change _ ≤ _ * dist (a : ℝ) (b : ℝ)
  rw [Real.dist_eq]
  refine (Vec.dist_toProd_le _ _).trans ?_
  exact_mod_cast dyadicKernel_bound a b

end QuadrantUnitKernel
end DkMath.CosmicFormula.Rotation.CF2D
