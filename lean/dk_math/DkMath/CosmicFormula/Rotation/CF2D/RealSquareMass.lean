/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Rotation.CF2D.Basic

#print "file: DkMath.CosmicFormula.Rotation.CF2D.RealSquareMass"

/-! # 実二座標の二乗和と原点 -/

namespace DkMath.CosmicFormula.Rotation.CF2D

namespace Vec

/-- Real CF2D square mass is always nonnegative. -/
theorem q2_nonneg (z : Vec ℝ) :
    0 ≤ q2 z := by
  exact add_nonneg (sq_nonneg z.core) (sq_nonneg z.beam)

/-- Real square mass vanishes exactly at the zero state. -/
theorem q2_eq_zero_iff (z : Vec ℝ) :
    q2 z = 0 ↔ z = Vec.mk 0 0 := by
  cases z with
  | mk x y =>
      simp only [q2, Vec.mk.injEq]
      constructor
      · intro h
        have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        exact ⟨hx, hy⟩
      · rintro ⟨rfl, rfl⟩
        norm_num

/-- A nonzero real CF2D state has strictly positive square mass. -/
theorem q2_pos_iff_ne_zero (z : Vec ℝ) :
    0 < q2 z ↔ z ≠ Vec.mk 0 0 := by
  constructor
  · intro h hz
    rw [hz] at h
    norm_num [q2] at h
  · intro hz
    have hq : q2 z ≠ 0 := by
      intro hzero
      exact hz ((q2_eq_zero_iff z).1 hzero)
    exact lt_of_le_of_ne (q2_nonneg z) hq.symm

end Vec

end DkMath.CosmicFormula.Rotation.CF2D
