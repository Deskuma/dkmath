/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticDerivative

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

theorem L_rad (ha : 0 < T.a) (hb : 0 < T.b) :
    L T * rad (T.a * T.b * T.c) = T.a * T.b * T.c := by
  have hc : 0 < T.c := by rw [← T.hsum]; omega
  rw [L, T.rad_abc_eq_rad_ab_mul_rad_c, rad_mul_coprime T.hcop]
  calc
    _ = sqTail T.a * rad T.a * (sqTail T.b * rad T.b) * (sqTail T.c * rad T.c) := by ring
    _ = _ := by rw [← nat_eq_sqTail_mul_rad _ ha.ne', ← nat_eq_sqTail_mul_rad _ hb.ne',
      ← nat_eq_sqTail_mul_rad _ hc.ne']

theorem L_pos (ha : 0 < T.a) (hb : 0 < T.b) : 0 < L T := by
  have h := L_rad ha hb
  have hc : 0 < T.c := by rw [← T.hsum]; omega
  exact Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at h; exact (by positivity : 0 < T.a*T.b*T.c).ne h

theorem relaxed_dvd {u v : ℤ} (hu : (sqTail T.a : ℤ) ∣ u) (hv : (sqTail T.b : ℤ) ∣ v)
    (hw : (sqTail T.c : ℤ) ∣ u + v) : (L T : ℤ) ∣ T.a * v - T.b * u := by
  rw [Int.natCast_dvd, L]
  apply (Nat.Coprime.of_dvd (Nat.mul_dvd_mul (tail_dvd _) (tail_dvd _))
    (tail_dvd _) T.coprime_ab_c).mul_dvd_of_dvd_of_dvd
  · apply (Nat.Coprime.of_dvd (tail_dvd _) (tail_dvd _) T.hcop).mul_dvd_of_dvd_of_dvd
    · exact Int.natCast_dvd.mp (dvd_sub (dvd_mul_of_dvd_left
        (Int.natCast_dvd_natCast.mpr (tail_dvd _)) _) (dvd_mul_of_dvd_right hu _))
    · exact Int.natCast_dvd.mp (dvd_sub (dvd_mul_of_dvd_right hv _)
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (tail_dvd _)) _))
  · rw [show (T.a : ℤ)*v - T.b*u = T.a*(u+v) - T.c*u by rw [← T.hsum]; push_cast; ring]
    exact Int.natCast_dvd.mp (dvd_sub (dvd_mul_of_dvd_right hw _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (tail_dvd _)) _))

theorem L_dvd_W (h : defect T ξ = 0) : (L T : ℤ) ∣ W T ξ := by
  rw [defect, sub_eq_zero] at h
  exact relaxed_dvd (tail_deriv ξ _) (tail_deriv ξ _) (by rw [h]; exact tail_deriv ξ _)

theorem relaxed_image (ha : 0 < T.a) (hb : 0 < T.b) (w : ℤ) :
    (L T : ℤ) ∣ w ↔ ∃ u v : ℤ, (sqTail T.a : ℤ) ∣ u ∧ (sqTail T.b : ℤ) ∣ v ∧
      (sqTail T.c : ℤ) ∣ u + v ∧ T.a * v - T.b * u = w := by
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨x,y,he⟩ := (Nat.Coprime.of_dvd (rad_dvd_nonzero _ ha.ne')
      (rad_dvd_nonzero _ hb.ne') T.hcop).isCoprime
    refine ⟨(sqTail T.a : ℤ)*(-y*sqTail T.c*k), (sqTail T.b : ℤ)*(x*sqTail T.c*k),
      dvd_mul_right .., dvd_mul_right .., ?_, ?_⟩
    · exact ⟨-(sqTail T.a : ℤ)*y*k + sqTail T.b*x*k, by ring⟩
    · have ea : (T.a : ℤ) = sqTail T.a * (rad T.a : ℤ) := by
        exact_mod_cast nat_eq_sqTail_mul_rad _ ha.ne'
      have eb : (T.b : ℤ) = sqTail T.b * (rad T.b : ℤ) := by
        exact_mod_cast nat_eq_sqTail_mul_rad _ hb.ne'
      rw [ea, eb, L]
      push_cast
      linear_combination (sqTail T.a : ℤ)*sqTail T.b*sqTail T.c*k * he
  · rintro ⟨u,v,hu,hv,hw,rfl⟩
    exact relaxed_dvd hu hv hw

end DkMath.ABC.Arithmetic
