/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.BSD.Continuation
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Log.Basic

#print "file: DkMath.BSD.Intersection"

/-! # 交差と独立性をめぐる有限計算 -/
noncomputable section
namespace DkMath.BSD

/-- 二条件の同時観測。 -/
def paired (p : ℕ) (x : ZMod p × ZMod p) := (x.1, x.1 + p * x.2)

theorem paired_count (p : ℕ) [NeZero p] :
    Nat.card (ZMod p × ZMod p) = p ^ 2 ∧ (Set.range (paired p)).ncard = p := by
  have he : Set.range (paired p) = Set.range (fun u : ZMod p => (u, u)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.1, by simp [paired]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(y, 0), by simp [paired]⟩
  rw [he, Set.ncard_range_of_injective (fun _ _ h => congrArg Prod.fst h)]
  simp [Nat.card_eq_fintype_card, ZMod.card, sq]

theorem paired_log_gap (p : ℕ) [NeZero p] :
    Real.log (Nat.card (ZMod p × ZMod p)) - Real.log (Set.range (paired p)).ncard =
      Real.log p := by
  rw [(paired_count p).1, (paired_count p).2, Nat.cast_pow, Real.log_pow]
  norm_num
  ring

section Pairing
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

theorem polarization (x y : V) (a b : ℝ) (hs : B x y = B y x) :
    (B (a • x + b • y) (a • x + b • y) - a ^ 2 * B x x - b ^ 2 * B y y) / 2 =
      a * b * B x y := by
  simp [map_add, map_smul, hs]
  ring

/-- 数値的交差条件を明示する。幾何学的な交差条件そのものは入力。 -/
theorem normalized_intersection (D G H V' : V) (q N : ℝ)
    (hp : B D G = N) (hdh : B D H = 1) (hdv : B D V' = 1)
    (hhg : B H G = 1) (hvg : B V' G = q)
    (hh : B H H = 0) (hv : B V' V' = 0) (hhv : B H V' = 1) (hvh : B V' H = 1) :
    B (D - H - V') (G - q • H - V') = -(q + 1 - N) := by
  simp [map_sub, map_smul, hp, hdh, hdv, hhg, hvg, hh, hv, hhv, hvh]
  ring
end Pairing

open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem gram_gap (x y : V) :
    (Matrix.gram ℝ ![x, y]).det = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 := by
  simp [Matrix.det_fin_two, real_inner_comm y x, sq]

theorem gram_gap_pos_iff (x y : V) :
    0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 ↔ LinearIndependent ℝ ![x, y] := by
  rw [← gram_gap]
  exact ⟨fun h => Matrix.linearIndependent_of_det_gram_ne_zero h.ne',
    fun h => (Matrix.posDef_gram_of_linearIndependent h).det_pos⟩

/-- 実直線 ℝ(1,√2) 上の有理点は原点だけ。 -/
theorem irrational_line (x y : ℚ) :
    (∃ t : ℝ, ((x : ℝ), (y : ℝ)) = t • ((1 : ℝ), Real.sqrt 2)) ↔ x = 0 ∧ y = 0 := by
  constructor
  · rintro ⟨t, h⟩
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at h
    have hx : x = 0 := by
      by_contra hx
      apply irrational_sqrt_two
      refine ⟨y / x, ?_⟩
      rw [Rat.cast_div, div_eq_iff (by exact_mod_cast hx : (x : ℝ) ≠ 0), h.2, h.1, mul_comm]
    exact ⟨hx, by simpa [← h.1, hx] using h.2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, by simp⟩

end DkMath.BSD
