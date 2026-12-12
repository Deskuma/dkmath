/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticBound

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

def Slope (T : Triple) (ξ : ℕ → ℤ) (t : ℤ) : Prop :=
  deriv ξ T.a = t*T.a ∧ deriv ξ T.b = t*T.b ∧ deriv ξ T.c = t*T.c

def step (n : ℕ) := block n / Nat.gcd (block n) n

def J (T : Triple) := Nat.lcm (step T.a) (Nat.lcm (step T.b) (step T.c))

theorem common_slope (h : defect T ξ = 0) : W T ξ = 0 ↔ ∃ t, Slope T ξ t := by
  constructor
  · intro hw
    obtain ⟨x,y,he⟩ := T.hcop.isCoprime
    rw [W] at hw
    rw [defect,sub_eq_zero] at h
    let t := x * deriv ξ T.a + y * deriv ξ T.b
    have ha : deriv ξ T.a = t*T.a := by
      unfold t
      linear_combination -deriv ξ T.a * he - y * hw
    have hb : deriv ξ T.b = t*T.b := by
      unfold t
      linear_combination -deriv ξ T.b * he + x * hw
    exact ⟨t, ha,hb,by rw [← h,ha,hb,← T.hsum,Nat.cast_add,mul_add]⟩
  · rintro ⟨t,ha,hb,_⟩
    rw [W,ha,hb]
    ring

theorem unit_slope {t : ℤ} (h : Slope T ξ t) (hu : T.a = 1 ∨ T.b = 1) : t = 0 := by
  obtain ⟨ha,hb,_⟩ := h
  rcases hu with e | e
  · simpa [e] using ha.symm
  · simpa [e] using hb.symm

theorem step_iff {n : ℕ} (hn : 0 < n) (t : ℤ) :
    (block n : ℤ) ∣ t*n ↔ (step n : ℤ) ∣ t := by
  rw [Int.natCast_dvd,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast,step]
  let g := Nat.gcd (block n) n
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hn
  have ha : g * (block n / g) = block n := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hb : g * (n / g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have he : block n ∣ t.natAbs*n ↔ block n/g ∣ t.natAbs*(n/g) := by
    conv_rhs => rw [← mul_dvd_mul_iff_left hg.ne',ha,mul_left_comm g,hb]
  rw [he]
  exact ⟨(Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right,
    fun hd => dvd_mul_of_dvd_left hd _⟩

theorem slopes (ha : 0 < T.a) (hb : 0 < T.b) (t : ℤ) :
    (J T : ℤ) ∣ t ↔ ∃ ξ, Supported T ξ ∧ Slope T ξ t := by
  have hc : 0 < T.c := by rw [← T.hsum]; omega
  rw [Int.natCast_dvd,J,Nat.lcm_dvd_iff,Nat.lcm_dvd_iff,
    ← Int.natCast_dvd,← Int.natCast_dvd,← Int.natCast_dvd,
    ← step_iff ha,← step_iff hb,← step_iff hc]
  constructor
  · rintro ⟨hu,hv,hw⟩
    exact block_lift T hu hv hw
  · rintro ⟨η,_,hu,hv,hw⟩
    rw [← hu,← hv,← hw]
    exact ⟨block_dvd ..,block_dvd ..,block_dvd ..⟩

private theorem slope_bound {n : ℕ} {t : ℤ} (hn : 0 < n) (ht : t ≠ 0)
    (hd : (J T : ℤ) ∣ t) (he : deriv ξ n = t * n)
    (hb : (deriv ξ n).natAbs ≤ height T ξ * mass n) :
    (J T : ℚ) ≤ height T ξ * S n := by
  rw [he,Int.natAbs_mul,Int.natAbs_natCast] at hb
  rw [S,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right n
    (Nat.le_of_dvd (Int.natAbs_pos.mpr ht) (Int.natCast_dvd.mp hd))).trans hb

theorem nondegenerate (ha : 0 < T.a) (hb : 0 < T.b) (h : defect T ξ = 0)
    (hne : deriv ξ T.a ≠ 0 ∨ deriv ξ T.b ≠ 0 ∨ deriv ξ T.c ≠ 0)
    (hsmall : (height T ξ : ℚ) * min (S T.a) (min (S T.b) (S T.c)) < J T) :
    W T ξ ≠ 0 := by
  intro hw
  obtain ⟨t,hu,hv,hz⟩ := (common_slope h).mp hw
  have ht : t ≠ 0 := by rintro rfl; simp [hu,hv,hz] at hne
  have hc : 0 < T.c := by rw [← T.hsum]; omega
  have hd : (J T : ℤ) ∣ t := (slopes ha hb t).mpr
    (block_lift T (hu ▸ block_dvd ξ T.a) (hv ▸ block_dvd ξ T.b) (hz ▸ block_dvd ξ T.c))
  obtain ⟨ea,eb,ec⟩ := eval_bounds T ξ
  rw [mul_min_of_nonneg _ _ (by positivity),mul_min_of_nonneg _ _ (by positivity)] at hsmall
  exact hsmall.not_ge (le_min (slope_bound ha ht hd hu ea)
    (le_min (slope_bound hb ht hd hv eb) (slope_bound hc ht hd hz ec)))

end DkMath.ABC.Arithmetic
