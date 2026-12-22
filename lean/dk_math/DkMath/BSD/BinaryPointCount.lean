/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.BSD.PascalTrace
import Mathlib.FieldTheory.Finite.GaloisField

#print "file: DkMath.BSD.BinaryPointCount"

/-! # y² + y = x³ の拡大体上の点数と Newton 冪和

奇数次拡大では三乗写像が全単射となる。座標の組を実際に数え、
無限遠点を加えた後に局所係数の漸化式と比較する。
-/
noncomputable section
namespace DkMath.BSD.Binary
open WeierstrassCurve

variable (K : Type*) [Field K] [CharP K 2]

def curve : WeierstrassCurve K := ⟨0, 0, 1, 0, 0⟩

instance elliptic : (curve K).IsElliptic := by
  have hd : (curve K).Δ = 1 := by
    simp [curve, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
    linear_combination -14 * CharP.cast_eq_zero K 2
  exact ⟨hd.symm ▸ isUnit_one⟩

abbrev Solutions := {xy : K × K // xy.2 ^ 2 + xy.2 = xy.1 ^ 3}

theorem card_curve [Finite K] :
    Nat.card (curve K).toAffine.Point = Nat.card (Solutions K) + 1 := by
  let e : (curve K).toAffine.Point ≃ Option (Solutions K) :=
    (curve K).toAffine.pointEquiv.trans (Equiv.optionCongr
      (Equiv.subtypeEquivProp (by funext xy; simp [Affine.equation_iff, curve])))
  rw [Nat.card_congr e]
  simp

variable [Fintype K]

omit [CharP K 2] in
private theorem cube_inverse {d : ℕ} (hd : 3 * d = (Fintype.card K - 1) * 2 + 1)
    (x : K) : (x ^ 3) ^ d = x := by
  rw [← pow_mul, hd, pow_succ]
  by_cases hx : x = 0
  · simp [hx]
  · rw [pow_mul, FiniteField.pow_card_sub_one_eq_one x hx, one_pow, one_mul]

/-- 三乗の逆写像で y から一意に x を復元する。 -/
def solutionsEquiv (hq : Fintype.card K % 3 = 2) : Solutions K ≃ K :=
  let d := (2 * Fintype.card K - 1) / 3
  have hd : 3 * d = (Fintype.card K - 1) * 2 + 1 := by unfold d; omega
  { toFun := fun xy => xy.1.2
    invFun := fun y => ⟨((y ^ 2 + y) ^ d, y), by
      dsimp
      rw [← pow_mul, mul_comm d, pow_mul, cube_inverse K hd]⟩
    left_inv := by
      rintro ⟨⟨x, y⟩, h⟩
      change y ^ 2 + y = x ^ 3 at h
      apply Subtype.ext
      exact Prod.ext (by dsimp; rw [h, cube_inverse K hd]) rfl
    right_inv := fun _ => rfl }

theorem card_odd {m : ℕ} (hq : Fintype.card K = 2 ^ (2 * m + 1)) :
    Nat.card (curve K).toAffine.Point = 2 ^ (2 * m + 1) + 1 := by
  have h : Fintype.card K % 3 = 2 := by
    rw [hq, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [card_curve, Nat.card_congr (solutionsEquiv K h), Nat.card_eq_fintype_card, hq]

theorem trace_odd (m : ℕ) : tracePower 2 0 (2 * m + 1) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, tracePower, ih]
    ring

/-- 奇数次の全拡大について、点数差と局所冪和を独立に計算する。 -/
theorem trace_eq_count_odd (m : ℕ) :
    tracePower 2 0 (2 * m + 1) = (2 : ℤ) ^ (2 * m + 1) + 1 -
      Nat.card (curve (GaloisField 2 (2 * m + 1))).toAffine.Point := by
  let L := GaloisField 2 (2 * m + 1)
  let := Fintype.ofFinite L
  have h : Fintype.card L = 2 ^ (2 * m + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (by omega)
  rw [trace_odd, card_odd L h]
  simp


/-- 4 元体では x³ は 0 または 1。y²+y の各ファイバーの大きさは 2。 -/
theorem card_four (hq : Fintype.card K = 4) : Nat.card (curve K).toAffine.Point = 9 := by
  classical
  have hzero : Fintype.card {y : K // y ^ 2 + y = 0} = 2 := by
    rw [Fintype.card_subtype]
    have he : Finset.univ.filter (fun y : K => y ^ 2 + y = 0) = {0, -1} := by
      ext y
      simp [show y ^ 2 + y = y * (y + 1) by ring, mul_eq_zero, eq_neg_iff_add_eq_zero]
    rw [he]
    simp
  have hone (y : K) : y ^ 2 + y = 1 ↔ ¬ y ^ 2 + y = 0 := by
    have hy := FiniteField.pow_card y
    rw [hq] at hy
    have h : (y ^ 2 + y) * (y ^ 2 + y - 1) = 0 := by
      linear_combination hy + y ^ 3 * CharP.cast_eq_zero K 2
    rw [mul_eq_zero, sub_eq_zero] at h
    exact ⟨fun e => by rw [e]; exact one_ne_zero, h.resolve_left⟩
  have hf (x : K) : Fintype.card {y : K // y ^ 2 + y = x ^ 3} = 2 := by
    by_cases hx : x = 0
    · simpa [hx] using hzero
    have hx' := FiniteField.pow_card_sub_one_eq_one x hx
    rw [hq] at hx'
    change x ^ 3 = 1 at hx'
    let e : {y : K // y ^ 2 + y = x ^ 3} ≃ {y : K // ¬ y ^ 2 + y = 0} :=
      Equiv.subtypeEquivProp (by funext y; exact propext (hx' ▸ hone y))
    rw [Fintype.card_congr e, Fintype.card_subtype_compl, hzero, hq]
  rw [card_curve, Nat.card_eq_fintype_card, Fintype.card_congr
    (Equiv.subtypeProdEquivSigmaSubtype fun x y : K => y ^ 2 + y = x ^ 3), Fintype.card_sigma]
  simp [hf, hq]

theorem trace_eq_count_two :
    tracePower 2 0 2 = (2 : ℤ) ^ 2 + 1 -
      Nat.card (curve (GaloisField 2 2)).toAffine.Point := by
  let := Fintype.ofFinite (GaloisField 2 2)
  have h : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  rw [card_four _ h]
  decide


theorem card_base : Nat.card (curve (ZMod 2)).toAffine.Point = 3 :=
  card_odd (ZMod 2) (m := 0) (ZMod.card 2)

omit [CharP K 2] [Fintype K] in
/-- 係数を基礎体から移しても同一の方程式になる。 -/
theorem curve_baseChange [Algebra (ZMod 2) K] :
    (curve (ZMod 2)).baseChange K = curve K := by
  simp [curve, WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- 基礎体での実測点数から作った局所因子と拡大体での点数を比較する。 -/
theorem trace_eq_count {n : ℕ} (hn : Odd n ∨ n = 2) :
    tracePower 2 ((2 : ℤ) + 1 - Nat.card (curve (ZMod 2)).toAffine.Point) n =
      (2 : ℤ) ^ n + 1 -
        Nat.card ((curve (ZMod 2)).baseChange (GaloisField 2 n)).toAffine.Point := by
  rw [card_base, curve_baseChange, show (2 : ℤ) + 1 - (↑(3 : ℕ) : ℤ) = 0 by decide]
  rcases hn with ⟨m, rfl⟩ | rfl
  · exact trace_eq_count_odd m
  · exact trace_eq_count_two

/-- 既知の二つの点数を直接比較した最初の Beam 合同。 -/
theorem point_count_lift :
    (2 : ℤ) * 2 ∣
      ((2 : ℤ) + 1 - Nat.card (curve (ZMod 2)).toAffine.Point) ^ 2 -
        ((2 : ℤ) ^ 2 + 1 - Nat.card ((curve (ZMod 2)).baseChange (GaloisField 2 2)).toAffine.Point) := by
  rw [← trace_eq_count (Or.inr rfl)]
  simpa only [Nat.cast_ofNat, one_mul, pow_one, tracePower] using tracePower_prime_dvd 2
    ((2 : ℤ) + 1 - Nat.card (curve (ZMod 2)).toAffine.Point) 1 Nat.prime_two

end DkMath.BSD.Binary
