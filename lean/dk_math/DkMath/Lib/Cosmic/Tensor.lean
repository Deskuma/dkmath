/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Abel

#print "file: DkMath.Lib.Cosmic.Tensor"

/-! # 非可換な冪差とテンソル代数 -/

namespace DkMath.CosmicFormula

/-- 非可換環での望遠和。右端の純粋な u の列の長さで分類する。 -/
theorem ordered_power {R : Type*} [Ring R] (p u : R) (d : ℕ) :
    (p + u)^d = (∑ k ∈ Finset.range d, (p + u)^k * p * u^(d-1-k)) + u^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, pow_succ (p + u) d, mul_add, pow_succ u d]
    have h : (p + u)^d * u =
        (∑ k ∈ Finset.range d, (p + u)^k * p * u^(d+1-1-k)) + u^d * u := by
      conv_lhs => rw [ih, add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mul_assoc, ← pow_succ, show d-1-k+1 = d+1-1-k by
        have := Finset.mem_range.mp hk
        omega]
    rw [h]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    abel

/-- テンソル代数の次数 d の恒等式。d = 0 では空和となる。 -/
theorem tensor_power {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (p u : V) (d : ℕ) :
    TensorAlgebra.ι R (p + u)^d =
      (∑ k ∈ Finset.range d, TensorAlgebra.ι R (p + u)^k * TensorAlgebra.ι R p *
        TensorAlgebra.ι R u^(d-1-k)) + TensorAlgebra.ι R u^d := by
  simp only [map_add]
  exact ordered_power _ _ _

open TensorProduct

/-- 二次では二つの混合項を入れ替えずに残す。 -/
theorem tensor_square {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (A C : V) :
    (A + C) ⊗ₜ[R] (A + C) =
      A ⊗ₜ[R] A + A ⊗ₜ[R] C + C ⊗ₜ[R] A + C ⊗ₜ[R] C := by
  simp only [add_tmul, tmul_add]
  abel

end DkMath.CosmicFormula
