/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticBound

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

/-- The signed imbalance of the two extremal evaluations, reduced modulo g(c). -/
def residue (T : Triple) (H : ℕ) : ℤ :=
  ((H * mass T.a : ℕ) - ((H * mass T.b : ℕ) : ℤ)) % (block T.c : ℤ)

def loss (T : Triple) (H : ℕ) : ℕ :=
  (min ((T.b : ℤ) * residue T H) ((T.a : ℤ) * (block T.c - residue T H))).toNat

private theorem signed_loss {a b d A B u v : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d)
    (hu : -A ≤ u) (hv : v ≤ B) (hw : d ∣ u + v) :
    a*v-b*u + min (b*((A-B)%d)) (a*(d-(A-B)%d)) ≤ a*B+b*A := by
  obtain ⟨s,hs⟩ := hw
  let r := (A-B)%d
  let t := (A-B)/d+s
  have he : A+u - (B-v) = r + d*t := by
    dsimp [r,t]
    rw [mul_add,← add_assoc,Int.emod_add_mul_ediv]
    omega
  have hl : min (b*r) (a*(d-r)) ≤ b*(A+u) + a*(B-v) := by
    rcases le_or_gt 0 t with ht|ht
    · have := mul_nonneg hd.le ht
      exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left (by omega : r ≤ A+u) hb).trans
        (le_add_of_nonneg_right (mul_nonneg ha (by omega))))
    · have := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) hd.le
      rw [mul_neg_one] at this
      exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left (by omega : d-r ≤ B-v) ha).trans
        (le_add_of_nonneg_left (mul_nonneg hb (by omega))))
  unfold r at hl
  linarith

/-- Height-dependent loss. Both orientations have the same obstruction.
No loss is asserted when the two caps agree modulo the third block. -/
theorem residue_bound (hc : 1 < T.c) (h : defect T ξ = 0) :
    (W T ξ).natAbs + loss T (height T ξ) ≤ height T ξ * pair T.a T.b := by
  obtain ⟨hu,hv,_⟩ := eval_bounds T ξ
  have hd : (0 : ℤ) < block T.c := by exact_mod_cast block_pos hc
  have hw := block_dvd ξ T.c
  rw [defect,sub_eq_zero] at h
  rw [← h] at hw
  let A : ℤ := ↑(height T ξ * mass T.a)
  let B : ℤ := ↑(height T ξ * mass T.b)
  have h1 := signed_loss (a := T.a) (b := T.b) (A := A) (B := B)
    (by positivity) (by positivity) hd (by unfold A; omega) (by unfold B; omega) hw
  have hw' : (block T.c : ℤ) ∣ -deriv ξ T.a + -deriv ξ T.b := by
    rw [← neg_add]; exact dvd_neg.mpr hw
  have h2 := signed_loss (a := T.a) (b := T.b) (A := A) (B := B)
    (by positivity) (by positivity) hd (by unfold A; omega) (by unfold B; omega) hw'
  have hr : 0 ≤ (A-B) % (block T.c : ℤ) := Int.emod_nonneg _ hd.ne'
  have hr' := Int.emod_lt_of_pos (A-B) hd
  have he : (↑(height T ξ * pair T.a T.b) : ℤ) = T.a * B + T.b * A := by
    unfold A B pair
    push_cast
    ring
  have hx : 0 ≤ (T.b : ℤ)*((A-B) % (block T.c : ℤ)) := by positivity
  have hy := mul_nonneg (Int.natCast_nonneg T.a) (sub_nonneg.mpr hr'.le)
  rw [mul_neg,mul_neg] at h2
  rw [← he] at h1 h2
  unfold W loss residue
  unfold A B at *
  omega

end DkMath.ABC.Arithmetic
