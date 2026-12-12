/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticImage

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

def gcd3 (A B C : ℕ) := Nat.gcd (Nat.gcd A B) C

def minors (T : Triple) (A B C : ℕ) := gcd3 (T.c*A*B) (T.b*A*C) (T.a*B*C)

/-- Laniewski–Müller, Lemma 4.1 (https://arxiv.org/html/2610.26490v1).
The proof below explicitly lifts a Bézout combination of the three minors. -/
def delta (T : Triple) :=
  minors T (block T.a) (block T.b) (block T.c) / gcd3 (block T.a) (block T.b) (block T.c)

private theorem bez3 (A B C : ℕ) :
    ∃ i j k : ℤ, (gcd3 A B C : ℤ) = A*i + B*j + C*k := by
  refine ⟨Nat.gcdA A B * Nat.gcdA (Nat.gcd A B) C,
    Nat.gcdB A B * Nat.gcdA (Nat.gcd A B) C, Nat.gcdB (Nat.gcd A B) C, ?_⟩
  rw [gcd3, Nat.gcd_eq_gcd_ab, Nat.gcd_eq_gcd_ab A B]
  ring

private theorem dvd3 (A B C : ℕ) :
    gcd3 A B C ∣ A ∧ gcd3 A B C ∣ B ∧ gcd3 A B C ∣ C :=
  ⟨(Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..),
    (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..), Nat.gcd_dvd_right ..⟩

private theorem minors_div (T : Triple) (A B C : ℕ) :
    gcd3 A B C * (minors T A B C / gcd3 A B C) = minors T A B C := by
  obtain ⟨ha,hb,_⟩ := dvd3 A B C
  exact Nat.mul_div_cancel' (Nat.dvd_gcd (Nat.dvd_gcd
    (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _))

private theorem matrix_image (T : Triple) (A B C : ℕ) (hC : 0 < C) (w : ℤ) :
    ((minors T A B C / gcd3 A B C : ℕ) : ℤ) ∣ w ↔
      ∃ x y z : ℤ, A*x+B*y = C*z ∧ T.a*(B*y)-T.b*(A*x) = w := by
  have hg : (gcd3 A B C : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_right (Nat.gcd A B) hC).ne'
  rw [← mul_dvd_mul_iff_left hg, ← Nat.cast_mul, minors_div]
  have hs : (T.c : ℤ) = T.a + (T.b : ℤ) := by exact_mod_cast T.hsum.symm
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨i,j,k,h⟩ := bez3 (T.c*A*B) (T.b*A*C) (T.a*B*C)
    rw [minors, h] at hl
    obtain ⟨hA,hB,hD⟩ := dvd3 A B C
    obtain ⟨u,hu⟩ := Int.natCast_dvd_natCast.mpr hA
    obtain ⟨v,hv⟩ := Int.natCast_dvd_natCast.mpr hB
    obtain ⟨s,hs'⟩ := Int.natCast_dvd_natCast.mpr hD
    refine ⟨(-v*i-s*j)*l,(u*i+s*k)*l,(-u*j+v*k)*l,?_,?_⟩
    · rw [hu,hv,hs']; ring
    · apply mul_left_cancel₀ hg
      rw [hl]
      push_cast
      rw [hs,hu,hv,hs']
      ring
  · rintro ⟨x,y,z,h,rfl⟩
    obtain ⟨i,j,k,he⟩ := bez3 A B C
    obtain ⟨ha,hb,hc⟩ := dvd3 (T.c*A*B) (T.b*A*C) (T.a*B*C)
    rw [he]
    have hd := dvd_add (dvd_add
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr ha) (i*y-j*x))
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hb) (-i*z-k*x)))
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hc) (j*z+k*y))
    refine hd.trans (dvd_of_eq ?_)
    push_cast
    rw [hs]
    linear_combination ((T.b : ℤ)*A*i - T.a*B*j) * h

theorem exact_image (hc : 1 < T.c) (w : ℤ) :
    (delta T : ℤ) ∣ w ↔ ∃ ξ, Supported T ξ ∧ defect T ξ = 0 ∧ W T ξ = w := by
  rw [delta, matrix_image T _ _ _ (block_pos hc)]
  constructor
  · rintro ⟨x,y,z,h,rfl⟩
    obtain ⟨ξ,hξ,ha,hb,hd⟩ := block_lift T (dvd_mul_right (block T.a : ℤ) x)
      (dvd_mul_right (block T.b : ℤ) y) (dvd_mul_right (block T.c : ℤ) z)
    exact ⟨ξ,hξ,by rw [defect,ha,hb,hd,h,sub_self],by rw [W,ha,hb]⟩
  · rintro ⟨ξ,_,h,rfl⟩
    obtain ⟨x,hx⟩ := block_dvd ξ T.a
    obtain ⟨y,hy⟩ := block_dvd ξ T.b
    obtain ⟨z,hz⟩ := block_dvd ξ T.c
    rw [defect, hx, hy, hz, sub_eq_zero] at h
    exact ⟨x,y,z,h,by rw [W,hx,hy]⟩

theorem delta_dvd_W (hc : 1 < T.c) (h : defect T ξ = 0) : (delta T : ℤ) ∣ W T ξ := by
  rw [delta, matrix_image T _ _ _ (block_pos hc)]
  obtain ⟨x,hx⟩ := block_dvd ξ T.a
  obtain ⟨y,hy⟩ := block_dvd ξ T.b
  obtain ⟨z,hz⟩ := block_dvd ξ T.c
  rw [defect, hx, hy, hz, sub_eq_zero] at h
  exact ⟨x,y,z,h,by rw [W,hx,hy]⟩

theorem L_dvd_delta (hc : 1 < T.c) : L T ∣ delta T := by
  obtain ⟨ξ,_,h,hw⟩ := (exact_image hc _).mp (dvd_refl (delta T : ℤ))
  exact Int.natCast_dvd_natCast.mp (hw ▸ L_dvd_W h : (L T : ℤ) ∣ (delta T : ℤ))

theorem delta_pos (ha : 0 < T.a) (hb : 0 < T.b) (hc : 2 < T.c) : 0 < delta T := by
  have hd := block_pos (show 1 < T.c by omega)
  have hm : 0 < minors T (block T.a) (block T.b) (block T.c) := by
    by_cases he : 1 < T.b
    · exact Nat.gcd_pos_of_pos_right _ (Nat.mul_pos (Nat.mul_pos ha (block_pos he)) hd)
    · have hf : 1 < T.a := by have := T.hsum; omega
      exact Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_right _
        (Nat.mul_pos (Nat.mul_pos hb (block_pos hf)) hd))
  rw [← minors_div T (block T.a) (block T.b) (block T.c)] at hm
  exact Nat.pos_of_mul_pos_left hm

end DkMath.ABC.Arithmetic
