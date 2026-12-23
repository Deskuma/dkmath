/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Lib.NumberTheory.RationalGrid
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.Algebraic.Integral

#print "file: DkMath.Lib.NumberTheory.ObserverCoordinates"

/-! # 観測単位による有理直線と円環位相 -/
noncomputable section
namespace DkMath.Lib.NumberTheory
open Complex

def rationalLine (u : ℝ) : Set ℝ := Set.range fun q : ℚ => (q : ℝ) * u

theorem rationalLine_mem_iff {u x : ℝ} (hu : u ≠ 0) :
    x ∈ rationalLine u ↔ ¬ Irrational (x / u) := by
  unfold rationalLine Irrational
  rw [not_not]
  exact ⟨fun ⟨q, hq⟩ => ⟨q, (eq_div_iff hu).mpr hq⟩,
    fun ⟨q, hq⟩ => ⟨q, (eq_div_iff hu).mp hq⟩⟩

theorem rationalLine_eq_of_ratio {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ¬ Irrational (u / v)) : rationalLine u = rationalLine v := by
  obtain ⟨q, hq⟩ := (rationalLine_mem_iff hv).mpr h
  change (q : ℝ) * v = u at hq
  have hq' : q ≠ 0 := by
    intro he
    rw [he, Rat.cast_zero, zero_mul] at hq
    exact hu hq.symm
  ext x
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r * q, ?_⟩
    change ((r * q : ℚ) : ℝ) * v = (r : ℝ) * u
    rw [Rat.cast_mul, mul_assoc, hq]
  · rintro ⟨r, rfl⟩
    refine ⟨r / q, ?_⟩
    change ((r / q : ℚ) : ℝ) * u = (r : ℝ) * v
    rw [Rat.cast_div, ← hq]
    field_simp [show (q : ℝ) ≠ 0 by exact_mod_cast hq']

theorem rationalLine_inter_eq_zero {u v : ℝ} (hv : v ≠ 0)
    (h : Irrational (u / v)) : rationalLine u ∩ rationalLine v = {0} := by
  ext x
  constructor
  · rintro ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
    change (q : ℝ) * u = x at hq
    change (r : ℝ) * v = x at hr
    by_contra hx
    have hq' : q ≠ 0 := by
      intro he
      rw [he, Rat.cast_zero, zero_mul] at hq
      exact hx hq.symm
    apply h
    refine ⟨r / q, ?_⟩
    rw [Rat.cast_div]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq'
    apply (div_eq_div_iff hqR hv).mpr
    rw [mul_comm u, hq, hr]
  · rintro rfl
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-- 一周を 1 とする位相。 -/
def turnPhase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * (2 * Real.pi * Complex.I))

theorem turnPhase_add (x y : ℝ) : turnPhase (x + y) = turnPhase x * turnPhase y := by
  rw [turnPhase, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem turnPhase_nat_mul (b : ℕ) (x : ℝ) : turnPhase ((b : ℝ) * x) = turnPhase x ^ b := by
  rw [turnPhase, turnPhase, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

theorem turnPhase_one_iff (x : ℝ) : turnPhase x = 1 ↔ x ∈ Set.range ((↑) : ℤ → ℝ) := by
  rw [turnPhase, Complex.exp_eq_one_iff]
  have hp : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by exact_mod_cast (mul_right_cancel₀ hp ha).symm⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [← ha, Complex.ofReal_intCast]⟩

theorem turnPhase_pow_one_iff (b : ℕ) (x : ℝ) :
    turnPhase x ^ b = 1 ↔ IntegerMultiple b x := by
  rw [← turnPhase_nat_mul, turnPhase_one_iff]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

theorem irrational_iff_turnPhase_no_return (x : ℝ) :
    Irrational x ↔ ∀ b : ℕ, 0 < b → turnPhase x ^ b ≠ 1 := by
  rw [irrational_iff_no_integer_multiple]
  exact forall_congr' fun b => forall_congr' fun _ => not_congr (turnPhase_pow_one_iff b x).symm

theorem irrational_iff_cyclotomic_no_root (x : ℝ) :
    Irrational x ↔ ∀ n : ℕ, 0 < n → ¬ (Polynomial.cyclotomic n ℂ).IsRoot (turnPhase x) := by
  rw [irrational_iff_turnPhase_no_return]
  constructor
  · intro h n hn hr
    exact h n hn ((Polynomial.isRoot_cyclotomic_iff_charZero hn).mp hr).pow_eq_one
  · intro h b hb he
    have ho : IsOfFinOrder (turnPhase x) := isOfFinOrder_iff_pow_eq_one.mpr ⟨b, hb, he⟩
    exact h (orderOf (turnPhase x)) ho.orderOf_pos
      ((Polynomial.isRoot_cyclotomic_iff_charZero ho.orderOf_pos).mpr (IsPrimitiveRoot.orderOf _))

theorem turnPhase_norm (x : ℝ) : ‖turnPhase x‖ = 1 := by
  rw [turnPhase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem turnPhase_reflect (x : ℝ) : turnPhase (1 - x) = (starRingEnd ℂ) (turnPhase x) := by
  have h := (turnPhase_one_iff 1).mpr ⟨1, by norm_num⟩
  unfold turnPhase at *
  simp only [Complex.ofReal_one, one_mul] at h
  rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, Complex.exp_sub, one_mul]
  rw [h, one_div, ← Complex.exp_neg, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

/-- 観測原点を移した一周単位の相対位相。 -/
def relativePhase (a u : ℝ) : ℝ := Int.fract (a - u)

/-- 超越数を原点とすると代数的数の相対位相は超越数になる。 -/
theorem relativePhase_transcendental {a u : ℝ} (ha : IsAlgebraic ℚ a)
    (hu : Transcendental ℚ u) : Transcendental ℚ (relativePhase a u) := by
  intro hr
  have hk : IsAlgebraic ℚ (⌊a - u⌋ : ℝ) := isAlgebraic_intCast _
  have he := ((ha.isIntegral.sub hk.isIntegral).sub hr.isIntegral).isAlgebraic
  apply hu
  convert he using 1
  unfold relativePhase Int.fract
  ring

/-- 有理パラメータから単位円を構成する。 -/
def rationalCircle (x u : ℝ) : ℝ × ℝ :=
  ((x ^ 2 - u ^ 2) / (x ^ 2 + u ^ 2), 2 * x * u / (x ^ 2 + u ^ 2))

theorem rationalCircle_unit (x u : ℝ) (h : x ^ 2 + u ^ 2 ≠ 0) :
    (rationalCircle x u).1 ^ 2 + (rationalCircle x u).2 ^ 2 = 1 := by
  dsimp [rationalCircle]
  field_simp
  ring

theorem rationalCircle_scale (x u a : ℝ) (ha : a ≠ 0) (h : x ^ 2 + u ^ 2 ≠ 0) :
    rationalCircle (a * x) (a * u) = rationalCircle x u := by
  have he : (a * x) ^ 2 + (a * u) ^ 2 = a ^ 2 * (x ^ 2 + u ^ 2) := by ring
  have hn := mul_ne_zero (pow_ne_zero 2 ha) h
  ext <;> dsimp [rationalCircle] <;> rw [he] <;> field_simp

end DkMath.Lib.NumberTheory
