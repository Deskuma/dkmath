/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.GNSuccessor
import DkMath.Lib.Cosmic.CoreNested
import Mathlib.LinearAlgebra.Matrix.Notation

#print "file: DkMath.Lib.Cosmic.Gap.Generation"

/-! # GN と Gap の同時生成
初期値と一段の遷移に冪演算を使わず、既存の GTail と一致することを証明する。
-/
namespace DkMath.Lib.Cosmic.Gap
open CosmicFormula NumberTheory.GapFocusing Matrix
variable {R : Type*}

def gapState [Semiring R] (x u : R) : ℕ → R × R
  | 0 => (0, 1)
  | n + 1 =>
    let s := gapState x u n
    ((x + u) * s.1 + s.2, u * s.2)

section
variable [Semiring R] (x u : R)

@[simp] theorem gapState_zero : gapState x u 0 = (0, 1) := rfl

theorem gapState_succ (n : ℕ) :
    gapState x u (n + 1) =
      ((x + u) * (gapState x u n).1 + (gapState x u n).2, u * (gapState x u n).2) := rfl

theorem gapState_gap (n : ℕ) : (gapState x u n).2 = u ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [gapState_succ, pow_succ', ← ih]

def transition : Matrix (Fin 2) (Fin 2) R := !![x + u, 1; 0, u]

/-- 行列の右列が状態、左列が Big と 0 を同時に記録する。 -/
theorem transition_pow (n : ℕ) :
    transition x u ^ n = !![(x + u) ^ n, (gapState x u n).1; 0, (gapState x u n).2] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ', ih, gapState_succ, pow_succ']
    simp [transition]

theorem gapState_eq_matrix_pow (n : ℕ) :
    transition x u ^ n *ᵥ ![0, 1] = ![(gapState x u n).1, (gapState x u n).2] := by
  rw [transition_pow]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
end

variable [CommSemiring R] (x u : R)

theorem gapState_gn (d : ℕ) : (gapState x u d).1 = GTail d 1 x u := by
  induction d with
  | zero => simp
  | succ d ih => rw [gapState_succ, GN_succ_left, ← ih, ← gapState_gap]

theorem gapState_cosmic (d : ℕ) :
    x * (gapState x u d).1 + (gapState x u d).2 = (x + u) ^ d := by
  rw [gapState_gn, gapState_gap, add_pow_eq_mul_GTail_one_add_gap]

/-- 合成後の状態は次数を二つに分割しても同じ。 -/
theorem gapState_add (m n : ℕ) :
    (gapState x u (m + n)).1 =
      (x + u) ^ m * (gapState x u n).1 + (gapState x u m).1 * u ^ n := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1)
    (pow_add (transition x u) m n)
  simpa [transition_pow, Matrix.mul_apply, Fin.sum_univ_two, gapState_gap] using h

/-- 単に和が一致するという条件を任意の一段の再分解が保存する。 -/
def ClosedAt (total body rest : R) : Prop := body + rest = total

theorem closure_preserved {total body : R} {d : ℕ}
    (h : ClosedAt total body ((x + u) ^ d)) :
    ClosedAt total (body + x * (gapState x u d).1) (u ^ d) := by
  unfold ClosedAt at *
  rw [add_assoc, ← gapState_gap x u d, gapState_cosmic]
  exact h

/-- 任意の有限段の停止位置で、未展開の冪を含めて総量が保存される。 -/
theorem nested_gap_conservation (d : ℕ) (a b : ℕ → R)
    (h : ∀ n, b n = a n + b (n + 1)) (N : ℕ) :
    (∑ n ∈ Finset.range N, a n * GTail d 1 (a n) (b (n + 1))) + b N ^ d = b 0 ^ d := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← gapState_gn]
    apply closure_preserved
    unfold ClosedAt
    rw [← h N]
    exact ih

end DkMath.Lib.Cosmic.Gap
