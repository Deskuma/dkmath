/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.Gap.Generation
import DkMath.Lib.Cosmic.Gap.Hasse
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic

#print "file: DkMath.Lib.Cosmic.Gap.Structure"

/-! # 空積・生成履歴・基数空間と単位の Pascal 展開 -/
namespace DkMath.Lib.Cosmic.Gap
open CosmicFormula

/-- 生成回数 0 の残余。底 0 も許す。 -/
def structuralUnit {R : Type*} [Semiring R] (u : R) := (gapState 0 u 0).2

@[simp] theorem structuralUnit_zero {R : Type*} [Semiring R] (u : R) :
    structuralUnit u = 1 := rfl

/-- 一種類の印を繰り返して作る生成履歴。 -/
def steps (d : ℕ) := List.replicate d ()

theorem steps_add (m n : ℕ) : steps (m + n) = steps m ++ steps n :=
  List.replicate_add ..

theorem steps_length (l : List Unit) : steps l.length = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change steps (l.length + 1) = _
    rw [show steps (l.length + 1) = () :: steps l.length from List.replicate_succ, ih]

/-- 空履歴と一歩の解釈を指定すれば、すべての履歴での評価が決まる。 -/
theorem steps_eval {M : Type*} [Monoid M] (u : M) (f : List Unit → M)
    (he : f [] = 1) (hs : ∀ l, f (() :: l) = u * f l) (l : List Unit) :
    f l = u ^ l.length := by
  induction l with
  | nil => simpa using he
  | cons a l ih => rw [show a = () from rfl, hs, ih, List.length_cons, pow_succ']

abbrev radixSpace (a d : ℕ) := Fin d → Fin a

theorem card_radixSpace (a d : ℕ) : Fintype.card (radixSpace a d) = a ^ d := by
  simp [radixSpace]

theorem radix_equiv_iff (a d b e : ℕ) :
    Nonempty (radixSpace a d ≃ radixSpace b e) ↔ a ^ d = b ^ e := by
  rw [← Fintype.card_eq, card_radixSpace, card_radixSpace]

theorem radix_empty (a : ℕ) : Fintype.card (radixSpace a 0) = 1 := by
  rw [card_radixSpace, pow_zero]

/-- 第 k 成分は b を k 回取った項。符号付きでも和は計算できる。 -/
def pascalWeight {R : Type*} [CommSemiring R] (a b : R) (d k : ℕ) : R :=
  (d.choose k : R) * a ^ (d - k) * b ^ k

theorem pascalWeight_total {R : Type*} [CommSemiring R] {a b : R} (h : a + b = 1) (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), pascalWeight a b d k = 1 := by
  calc
    _ = (b + a) ^ d := by
      rw [add_pow]
      exact Finset.sum_congr rfl fun k _ => by unfold pascalWeight; ac_rfl
    _ = 1 := by rw [add_comm, h, one_pow]

theorem pascalWeight_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d k : ℕ) :
    0 ≤ pascalWeight a b d k := by unfold pascalWeight; positivity

theorem pascalWeight_half {d k : ℕ} (hk : k ≤ d) :
    pascalWeight (1 / 2 : ℝ) (1 / 2) d k = (d.choose k : ℝ) / 2 ^ d := by
  rw [pascalWeight, mul_assoc, ← pow_add, Nat.sub_add_cancel hk, one_div, inv_pow, div_eq_mul_inv]

/-- Pascal 行を任意の位置 r で切る。b = 0 でも割り算を使わずに成立する。 -/
theorem pascalWeight_tail {R : Type*} [CommSemiring R] (a b : R) (d r : ℕ) :
    ∑ k ∈ Finset.range (d + 1 - r), pascalWeight a b d (r + k) = b ^ r * GTail d r b a := by
  rw [GTail, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pascalWeight, pow_add]
  ac_rfl

/-- 第 0 項が残余、残りが GN による Body。 -/
theorem pascalWeight_body {R : Type*} [CommSemiring R] (a b : R) (d : ℕ) :
    ∑ k ∈ Finset.range d, pascalWeight a b d (k + 1) = b * GTail d 1 b a := by
  simpa only [Nat.add_sub_cancel, pow_one, Nat.add_comm 1] using pascalWeight_tail a b d 1

end DkMath.Lib.Cosmic.Gap
