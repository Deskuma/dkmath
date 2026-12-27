/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Lib.NumberTheory.IntegerWindow
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

#print "file: DkMath.Lib.NumberTheory.FareyGap"

noncomputable section
namespace DkMath.Lib.NumberTheory

/-- 正分母と向き付き行列式 1 を保持する隣接分数。 -/
structure FareyWindow where
  a : ℤ
  b : ℕ
  c : ℤ
  d : ℕ
  hb : 0 < b
  hd : 0 < d
  det : (b : ℤ) * c - a * d = 1
  deriving DecidableEq

namespace FareyWindow
variable (w : FareyWindow) (x : ℝ)

def leftGap := (w.b : ℝ) * x - w.a
def rightGap := (w.c : ℝ) - w.d * x
def Inside := 0 < w.leftGap x ∧ 0 < w.rightGap x
def mediant : ℝ := ((w.a : ℝ) + w.c) / (w.b + w.d)

theorem inside_iff :
    w.Inside x ↔ (w.a : ℝ) / w.b < x ∧ x < (w.c : ℝ) / w.d := by
  have hb : (0 : ℝ) < w.b := by exact_mod_cast w.hb
  have hd : (0 : ℝ) < w.d := by exact_mod_cast w.hd
  simp only [Inside, leftGap, rightGap, sub_pos, div_lt_iff₀ hb, lt_div_iff₀ hd,
    mul_comm x]

theorem conservation : w.d * w.leftGap x + w.b * w.rightGap x = 1 := by
  have h : (w.b : ℝ) * w.c - w.a * w.d = 1 := by exact_mod_cast w.det
  unfold leftGap rightGap
  linarith only [h]

theorem width : (w.c : ℝ) / w.d - (w.a : ℝ) / w.b = 1 / ((w.b : ℝ) * w.d) := by
  have hb := w.hb
  have hd := w.hd
  have h : (w.b : ℝ) * w.c - w.a * w.d = 1 := by exact_mod_cast w.det
  field_simp
  linarith only [h]

theorem normalized_position :
    w.d * w.leftGap x = (x - (w.a : ℝ) / w.b) / ((w.c : ℝ) / w.d - (w.a : ℝ) / w.b) ∧
    w.b * w.rightGap x = ((w.c : ℝ) / w.d - x) / ((w.c : ℝ) / w.d - (w.a : ℝ) / w.b) := by
  have hb := w.hb
  have hd := w.hd
  rw [width]
  unfold leftGap rightGap
  constructor <;> field_simp

theorem normalized_bounds (hi : w.Inside x) :
    w.d * w.leftGap x ∈ Set.Ioo (0 : ℝ) 1 ∧ w.b * w.rightGap x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hl := mul_pos (Nat.cast_pos.mpr w.hd) hi.1
  have hr := mul_pos (Nat.cast_pos.mpr w.hb) hi.2
  have he := w.conservation x
  exact ⟨⟨hl, by linarith⟩, ⟨hr, by linarith⟩⟩

theorem mediant_gap_eq_sub :
    ((w.b : ℝ) + w.d) * x - (w.a + (w.c : ℝ)) = w.leftGap x - w.rightGap x := by
  unfold leftGap rightGap
  ring

theorem collision_iff : w.leftGap x = w.rightGap x ↔ x = w.mediant := by
  have hb := w.hb
  rw [← sub_eq_zero, ← mediant_gap_eq_sub, sub_eq_zero, mediant,
    eq_div_iff (by positivity), mul_comm x]

theorem collision_unitFraction (h : w.leftGap x = w.rightGap x) :
    w.leftGap x = 1 / ((w.b : ℝ) + w.d) ∧ w.rightGap x = 1 / ((w.b : ℝ) + w.d) := by
  have hb := w.hb
  have he := w.conservation x
  rw [h] at he
  rw [h, and_self, eq_div_iff (by positivity)]
  linarith only [he]

/-- 内部の整数格子点は左右に少なくとも一単位ずつ余裕を持つ。 -/
theorem denominator_lower {q : ℕ} (hq : 0 < q) (hi : w.Inside x)
    (hm : IntegerMultiple q x) : w.b + w.d ≤ q := by
  obtain ⟨p, hp⟩ := hm
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hl : (0 : ℤ) < w.b * p - w.a * q := by
    have h := mul_pos hqR hi.1
    unfold leftGap at h
    rw [mul_sub, mul_left_comm, hp, mul_comm (q : ℝ)] at h
    exact_mod_cast h
  have hr : (0 : ℤ) < w.c * q - w.d * p := by
    have h := mul_pos hqR hi.2
    unfold rightGap at h
    rw [mul_sub, mul_left_comm (q : ℝ) (w.d : ℝ), hp, mul_comm (q : ℝ)] at h
    exact_mod_cast h
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (show 1 ≤ (w.b : ℤ) * p - w.a * q by omega)
      (Int.natCast_nonneg w.d))
    (mul_le_mul_of_nonneg_left (show 1 ≤ w.c * q - (w.d : ℤ) * p by omega)
      (Int.natCast_nonneg w.b))
  have he : (w.b : ℤ) + w.d ≤ q := by
    linarith only [h, congrArg (fun t : ℤ => t * q) w.det]
  exact_mod_cast he

def raiseLeft : FareyWindow :=
  ⟨w.a + w.c, w.b + w.d, w.c, w.d, Nat.add_pos_left w.hb _, w.hd, by
    push_cast
    linarith only [w.det]⟩

def lowerRight : FareyWindow :=
  ⟨w.a, w.b, w.a + w.c, w.b + w.d, w.hb, Nat.add_pos_left w.hb _, by
    push_cast
    linarith only [w.det]⟩

theorem raiseLeft_gap : w.raiseLeft.leftGap x = w.leftGap x - w.rightGap x := by
  simpa [raiseLeft, leftGap] using w.mediant_gap_eq_sub x

theorem lowerRight_gap : w.lowerRight.rightGap x = w.rightGap x - w.leftGap x := by
  simp only [lowerRight, rightGap, leftGap, Int.cast_add, Nat.cast_add]
  ring

/-- 行列式 1 による逆変換から、任意の隣接窓で整数生成群が一致する。 -/
theorem gap_integerSpan_invariant :
    AddSubgroup.closure {w.leftGap x, w.rightGap x} = AddSubgroup.closure {x, (1 : ℝ)} := by
  apply le_antisymm
  · let G := AddSubgroup.closure {x, (1 : ℝ)}
    have hx : x ∈ G := AddSubgroup.subset_closure (by simp)
    have hu : (1 : ℝ) ∈ G := AddSubgroup.subset_closure (by simp)
    rw [AddSubgroup.closure_le, Set.pair_subset_iff]
    constructor
    · simpa [leftGap, nsmul_eq_mul, zsmul_eq_mul] using
        G.sub_mem (G.nsmul_mem hx w.b) (G.zsmul_mem hu w.a)
    · simpa [rightGap, nsmul_eq_mul, zsmul_eq_mul] using
        G.sub_mem (G.zsmul_mem hu w.c) (G.nsmul_mem hx w.d)
  · let G := AddSubgroup.closure {w.leftGap x, w.rightGap x}
    have hl : w.leftGap x ∈ G := AddSubgroup.subset_closure (by simp)
    have hr : w.rightGap x ∈ G := AddSubgroup.subset_closure (by simp)
    rw [AddSubgroup.closure_le, Set.pair_subset_iff]
    have he : (w.c : ℝ) * w.leftGap x + w.a * w.rightGap x = x := by
      have h : (w.b : ℝ) * w.c - w.a * w.d = 1 := by exact_mod_cast w.det
      unfold leftGap rightGap
      linarith only [congrArg (fun t : ℝ => t * x) h]
    change x ∈ G ∧ (1 : ℝ) ∈ G
    constructor
    · simpa only [zsmul_eq_mul, he] using G.add_mem (G.zsmul_mem hl w.c) (G.zsmul_mem hr w.a)
    · simpa only [nsmul_eq_mul, conservation] using
        G.add_mem (G.nsmul_mem hl w.d) (G.nsmul_mem hr w.b)

theorem dense_gaps_iff :
    Dense (AddSubgroup.closure {w.leftGap x, w.rightGap x} : Set ℝ) ↔ Irrational x := by
  rw [gap_integerSpan_invariant, dense_addSubgroupClosure_pair_iff, div_one]

/-- 行列式 1 により媒介分数は既約。整数化できる倍率は分母和の倍数に限る。 -/
theorem mediant_integerMultiple_iff (w : FareyWindow) (q : ℕ) :
    IntegerMultiple q w.mediant ↔ w.b + w.d ∣ q := by
  have hb := w.hb
  have hm : ((w.b : ℝ) + w.d) * w.mediant = w.a + (w.c : ℝ) := by
    rw [mediant, mul_div_cancel₀ _ (by positivity)]
  constructor
  · rintro ⟨z, hz⟩
    have he : (q : ℤ) = ((w.b : ℤ) + w.d) * (w.b * z - w.a * q) := by
      have h : (q : ℝ) = ((w.b : ℝ) + w.d) * (w.b * (z : ℝ) - w.a * q) := by
        have hd : (w.b : ℝ) * w.c - w.a * w.d = 1 := by exact_mod_cast w.det
        rw [← hz]
        linarith only [congrArg (fun t : ℝ => q * (w.b : ℝ) * t) hm,
          congrArg (fun t : ℝ => q * t) hd]
      exact_mod_cast h
    exact_mod_cast (show ((w.b : ℤ) + w.d) ∣ (q : ℤ) from ⟨_, he⟩)
  · intro h
    apply integerMultiple_of_dvd h
    exact ⟨w.a + w.c, by push_cast; exact hm⟩

/-- 隣接窓の媒介分母。 -/
def denomSum : ℕ := w.b + w.d

theorem denomSum_pos : 0 < w.denomSum := Nat.add_pos_left w.hb _

theorem child_growth {v : FareyWindow} (h : v = w.lowerRight ∨ v = w.raiseLeft) :
    w.denomSum + 1 ≤ v.denomSum := by
  have hb := w.hb
  have hd := w.hd
  rcases h with rfl | rfl <;> simp only [denomSum, lowerRight, raiseLeft] <;> omega

theorem lowerRight_delta : w.lowerRight.mediant - w.mediant =
    -1 / ((w.denomSum : ℝ) * w.lowerRight.denomSum) := by
  have hb := w.hb
  have hd := w.hd
  have det : (w.b : ℝ) * w.c - w.a * w.d = 1 := by exact_mod_cast w.det
  simp only [mediant, denomSum, lowerRight, Int.cast_add, Nat.cast_add]
  field_simp
  linarith only [det]

theorem raiseLeft_delta : w.raiseLeft.mediant - w.mediant =
    1 / ((w.denomSum : ℝ) * w.raiseLeft.denomSum) := by
  have hb := w.hb
  have hd := w.hd
  have det : (w.b : ℝ) * w.c - w.a * w.d = 1 := by exact_mod_cast w.det
  simp only [mediant, denomSum, raiseLeft, Int.cast_add, Nat.cast_add]
  field_simp
  linarith only [det]

theorem child_distance {v : FareyWindow} (h : v = w.lowerRight ∨ v = w.raiseLeft) :
    |v.mediant - w.mediant| = 1 / ((w.denomSum : ℝ) * v.denomSum) := by
  rcases h with rfl | rfl
  · rw [lowerRight_delta, neg_div, abs_neg, abs_of_nonneg (by positivity)]
  · rw [raiseLeft_delta, abs_of_nonneg (by positivity)]

theorem reciprocal_drop {s t : ℕ} (hs : 0 < s) (hst : s + 1 ≤ t) :
    1 / ((s : ℝ) * t) ≤ 1 / (s : ℝ) - 1 / (t : ℝ) := by
  have ht : 0 < t := by omega
  have h : (s : ℝ) + 1 ≤ t := by exact_mod_cast hst
  field_simp
  linarith

end FareyWindow
end DkMath.Lib.NumberTheory
