/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticPacking

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

/-- Bounded signed fibre. The right side of the determinant equation is L*j,
so negative addresses and the zero fibre use the same definition. -/
def Fibre (T : Triple) (j : ℤ) (H : ℕ) : Prop :=
  ∃ ξ, Supported T ξ ∧ defect T ξ = 0 ∧ W T ξ = L T * j ∧ height T ξ ≤ H

theorem attainable (ha : 0 < T.a) (hb : 0 < T.b) (j : ℤ) :
    (nu T : ℤ) ∣ j ↔ ∃ ξ, Supported T ξ ∧ defect T ξ = 0 ∧ W T ξ = L T * j := by
  have hc : 1 < T.c := by rw [← T.hsum]; omega
  have he : L T * nu T = delta T := Nat.mul_div_cancel' (L_dvd_delta hc)
  rw [← exact_image hc,← he,Nat.cast_mul,mul_dvd_mul_iff_left
    (by exact_mod_cast (L_pos ha hb).ne' : (L T : ℤ) ≠ 0)]

def correction (T : Triple) (z : ℕ → ℤ) (p : ℕ) : ℤ :=
  if p ∈ channels T then (modulus T p : ℤ) * z p else 0

/-- Starting at any one lift supplied by attainable, the only remaining
unknowns are a common shift and one bounded integer correction per prime.
Slope expands to three weighted sums with the denominators cleared. -/
theorem fibre_iff (ha : 0 < T.a) (hb : 0 < T.b) {j : ℤ} {H : ℕ}
    (hs : Supported T ξ) (hd : defect T ξ = 0) (hw : W T ξ = L T * j) :
    Fibre T j H ↔ ∃ (t : ℤ) (z : ℕ → ℤ), Slope T (correction T z) t ∧
      ∀ p ∈ channels T, (ξ p + modulus T p * z p).natAbs ≤ H := by
  constructor
  · rintro ⟨η,hη,hb',hw',hh⟩
    have he : address T η = address T ξ := by rw [address,address,hw,hw']
    have hv : ∀ p, ∃ k : ℤ, η p - ξ p = if p ∈ channels T then modulus T p * k else 0 := by
      intro p
      by_cases hp : p ∈ channels T
      · obtain ⟨k,hk⟩ := Int.natCast_dvd.mpr
          ((address_diff ha hb hb' hd hp).mp (by rw [he,sub_self];exact dvd_zero _))
        exact ⟨k,by simp [hp,hk]⟩
      exact ⟨0,by simp [hp,hη p hp,hs p hp]⟩
    choose z hz using hv
    have hc : η - ξ = correction T z := funext hz
    have hd' : defect T (η - ξ) = 0 := by rw [defect_sub,hb',hd,sub_zero]
    obtain ⟨t,ht⟩ := (common_slope hd').mp (by rw [W_sub,hw,hw',sub_self])
    refine ⟨t,z,hc ▸ ht,?_⟩
    intro p hp
    have he' := hz p
    simp only [hp,↓reduceIte] at he'
    rw [← he',add_sub_cancel]
    exact (Finset.le_sup (f := fun p => (η p).natAbs) hp).trans hh
  · rintro ⟨t,z,ht,hz⟩
    let η := ξ + correction T z
    have he : η - ξ = correction T z := by unfold η; abel
    have hδ : defect T (correction T z) = 0 := by
      rw [defect,ht.1,ht.2.1,ht.2.2,← T.hsum,Nat.cast_add]
      ring
    have hW := (common_slope hδ).mpr ⟨t,ht⟩
    refine ⟨η,?_,?_,?_,?_⟩
    · intro p hp
      simp [η,correction,hp,hs p hp]
    · rw [← he,defect_sub,hd,sub_zero] at hδ
      exact hδ
    · rw [← he,W_sub,hw,sub_eq_zero] at hW
      exact hW
    · apply Finset.sup_le
      intro p hp
      simpa [η,correction,hp] using hz p hp

end DkMath.ABC.Arithmetic
