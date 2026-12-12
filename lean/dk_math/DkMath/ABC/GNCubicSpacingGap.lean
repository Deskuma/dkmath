/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.GNCubicDeterminant
import DkMath.ABC.GNCalibrationExactCutoff
import DkMath.Lib.Gap.Basic

namespace DkMath.ABC
open DkMath.CosmicFormulaBinom DkMath.NumberTheory DkMath.Lib.Gap

/-- The distance asymmetry uses both directions of natural subtraction. -/
def cubicGeometryGap (r s : ℕ) : ℕ := (r + s) * ((r - s) + (s - r)) ^ 2

def cubicArithmeticGap (r s m : ℕ) : ℕ := 4 * (r * s * (r + s) - m)

theorem cubicGeometryGap_zero (r s : ℕ) : cubicGeometryGap r s = 0 ↔ r = s := by
  simp only [cubicGeometryGap, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0)]
  omega

theorem cubicArithmeticGap_zero {r s m : ℕ} (hm : m ≤ r * s * (r + s)) :
    cubicArithmeticGap r s m = 0 ↔ r * s * (r + s) = m := by
  simp only [cubicArithmeticGap, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  omega

private theorem geometry_balance (r s : ℕ) :
    4 * (r * s * (r + s)) + cubicGeometryGap r s = (r + s) ^ 3 := by
  unfold cubicGeometryGap
  rcases le_total r s with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    ring

private theorem sum_bool (f : Bool → ℕ) : (∑ i, f i) = f true + f false := by
  rw [show (Finset.univ : Finset Bool) = {true, false} by decide]
  simp

/-- false indexes geometry and true indexes the unused arithmetic budget. -/
def cubicThreeGap {a x z m : ℕ} (hax : a < x) (hxz : x < z)
    (ha : m ∣ GN 3 a 1) (hx : m ∣ GN 3 x 1) (hz : m ∣ GN 3 z 1) :
    GapDecomposition Bool (4 * m) ((z - a) ^ 3) where
  component i := if i then cubicArithmeticGap (x - a) (z - x) m
    else cubicGeometryGap (x - a) (z - x)
  component_nonneg _ := Nat.zero_le _
  balance := by
    have hs : z - a = (x - a) + (z - x) := by omega
    have hp : 0 < (x - a) * (z - x) * (z - a) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hm := Nat.le_of_dvd hp (cubic_three_distance_dvd hax hxz ha hx hz)
    rw [hs] at hm ⊢
    simp only [sum_bool, Bool.false_eq_true, ite_false, ite_true, cubicArithmeticGap]
    rw [← add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hm]
    exact geometry_balance _ _

private theorem twice_modulus_le {a x z m : ℕ} (hax : a < x) (hxz : x < z)
    (ha : m ∣ GN 3 a 1) (hx : m ∣ GN 3 x 1) (hz : m ∣ GN 3 z 1) :
    2 * m ≤ (x - a) * (z - x) * (z - a) := by
  have hm : (m : ZMod 2) ≠ 0 := by
    obtain ⟨j, hj⟩ := ha
    rw [GN_three_dual_explicit] at hj
    have h := congrArg (fun n : ℕ => (n : ZMod 2)) hj
    push_cast at h
    have hodd : ∀ t : ZMod 2, t ^ 2 + 3 * t * 1 + 3 = 1 := by decide
    rw [hodd] at h
    exact fun he => by simp [he] at h
  obtain ⟨k, hk⟩ := cubic_three_distance_dvd hax hxz ha hx hz
  have hs : z - a = (x - a) + (z - x) := by omega
  have h := congrArg (fun n : ℕ => (n : ZMod 2)) hk
  change (↑((x - a) * (z - x) * (z - a)) : ZMod 2) = ↑(m * k) at h
  rw [hs] at h
  push_cast at h
  have heven : ∀ r s : ZMod 2, r * s * (r + s) = 0 := by decide
  rw [heven] at h
  have hdiv := (ZMod.natCast_eq_zero_iff k 2).mp
    ((mul_eq_zero.mp h.symm).resolve_left hm)
  have hp : 0 < (x - a) * (z - x) * (z - a) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hk2 : 2 ≤ k := by
    have : k ≠ 0 := by intro he; simp [he] at hk; omega
    omega
  rw [hk]
  simpa only [Nat.mul_comm m k] using Nat.mul_le_mul_right m hk2

theorem cubic_three_spacing_eight {a x z m : ℕ} (hax : a < x) (hxz : x < z)
    (ha : m ∣ GN 3 a 1) (hx : m ∣ GN 3 x 1) (hz : m ∣ GN 3 z 1) :
    8 * m ≤ (z - a) ^ 3 := by
  have h := (cubicThreeGap hax hxz ha hx hz).improve (fun i => if i then 4 * m else 0)
    (by
      intro i
      cases i
      · exact Nat.zero_le _
      · change 4 * m ≤ cubicArithmeticGap (x - a) (z - x) m
        have hs : z - a = (x - a) + (z - x) := by omega
        have hb := twice_modulus_le hax hxz ha hx hz
        rw [hs] at hb
        unfold cubicArithmeticGap
        exact Nat.mul_le_mul_left _ (by omega))
  simpa [sum_bool, ← Nat.add_mul] using h

noncomputable def calibrationCutoffGap (T : Triple) (p K : ℕ) (hK : 1 ≤ K) :
    GapStructure (GNChannelMass T p)
      ((K : ℝ) * GNChannelSupportMass T p + GNCalibrationDepthTail T p K) :=
  ⟨GNCalibrationShallowSlack T p K,
    by rw [GNChannelMass_eq_cutoff_sub_slack T p K hK, sub_add_cancel],
    sub_nonneg.mpr (GNCalibrationShallowMass_bounds T p K).2⟩

end DkMath.ABC
