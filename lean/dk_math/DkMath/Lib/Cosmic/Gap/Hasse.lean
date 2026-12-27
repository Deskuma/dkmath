/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.Gap.Euler
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.CharP.Defs

#print "file: DkMath.Lib.Cosmic.Gap.Hasse"

/-! # 正標数での次数復元と二項展開の尾部 -/
noncomputable section
namespace DkMath.Lib.Cosmic.Gap
open Polynomial
variable {R : Type*} [CommRing R]

theorem hasse_gap (d k : ℕ) :
    hasseDeriv k (gap d) = C (d.choose k : R) * gap (d - k) := by
  rw [gap, ← monomial_one_right_eq_X_pow, hasseDeriv_monomial, mul_one,
    gap, C_mul_X_pow_eq_monomial]

theorem hasse_gap_top (d : ℕ) : hasseDeriv d (gap d : R[X]) = 1 := by
  rw [hasse_gap]
  simp [gap]

theorem hasse_gap_origin (d k : ℕ) :
    (hasseDeriv k (gap d)).eval (0 : R) = if d = k then 1 else 0 := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
  simp [gap, coeff_X_pow, eq_comm]

theorem derivative_gap_char (p : ℕ) [CharP R p] :
    derivative (gap p : R[X]) = 0 := by simp [gap, derivative_X_pow]

/-- GTail の添字を Hasse 微分の階数と一致させる。 -/
theorem gTail_hasse (d r : ℕ) (x u : R) :
    CosmicFormula.GTail d r x u =
      ∑ k ∈ Finset.range (d + 1 - r), (hasseDeriv (r + k) (gap d)).eval u * x ^ k := by
  unfold CosmicFormula.GTail
  apply Finset.sum_congr rfl
  intro k _
  simp [hasse_gap, mul_right_comm]

theorem hasse_expansion (d r : ℕ) (x u : R) (hr : r ≤ d) :
    (x + u) ^ d = (∑ k ∈ Finset.range r, (hasseDeriv k (gap d)).eval u * x ^ k) +
      x ^ r * CosmicFormula.GTail d r x u := by
  rw [CosmicFormula.add_pow_eq_prefix_add_xpow_mul_GTail d r x u hr]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp [hasse_gap, mul_right_comm]

theorem final_remainder (d : ℕ) (x u : R) :
    (x + u) ^ d - (∑ k ∈ Finset.range d, (hasseDeriv k (gap d)).eval x * u ^ k) =
      (gap d).eval u := by
  rw [add_comm x u, hasse_expansion d d u x le_rfl, add_sub_cancel_left, gTail_hasse]
  simp [hasse_gap_top]

/-- 最終項だけを残した二項展開を u の多項式とみなすと、重複度は x に依存しない。 -/
theorem remainder_order [Nontrivial R] (d : ℕ) (x : R) :
    rootMultiplicity 0 ((C x + X) ^ d -
      ∑ k ∈ Finset.range d, C (d.choose k : R) * C x ^ (d - k) * X ^ k) = d := by
  have he := final_remainder d (C x) X
  simp only [hasse_gap, eval_mul, eval_gap, eval_C] at he
  simp only [map_natCast] at he ⊢
  rw [he]
  exact gap_order d

end DkMath.Lib.Cosmic.Gap
