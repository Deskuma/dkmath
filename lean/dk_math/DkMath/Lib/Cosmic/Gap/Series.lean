/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib.RingTheory.PowerSeries.Order

#print "file: DkMath.Lib.Cosmic.Gap.Series"

/-! # 形式冪級数の最初の非零項と標準分解 -/
noncomputable section
namespace DkMath.Lib.Cosmic.Gap
open PowerSeries
variable {R : Type*} [CommRing R] [IsDomain R]

theorem series_order_of_factor {g : R⟦X⟧} (hg : constantCoeff g ≠ 0) (d : ℕ) :
    (X ^ d * g).order = (d : ℕ∞) := by
  have h : g.order = 0 := by
    by_contra he
    exact hg (order_ne_zero_iff_constCoeff_eq_zero.mp he)
  rw [PowerSeries.order_mul, order_X_pow, h, add_zero]

theorem series_normal_form {f : R⟦X⟧} (hf : f ≠ 0) :
    ∃! d : ℕ, ∃ g : R⟦X⟧, f = X ^ d * g ∧ constantCoeff g ≠ 0 := by
  refine ⟨f.order.toNat, ⟨divXPowOrder f, X_pow_order_mul_divXPowOrder.symm,
    mt constantCoeff_divXPowOrder_eq_zero_iff.mp hf⟩, ?_⟩
  rintro d ⟨g, rfl, hg⟩
  simp [series_order_of_factor hg]

end DkMath.Lib.Cosmic.Gap
