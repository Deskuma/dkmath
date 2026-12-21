/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.CoreBeamGap
import DkMath.NumberTheory.PascalPrimeDial
import DkMath.Lib.Cosmic.Gap.PascalTail
import DkMath.Lib.Cosmic.GTailFactor
import Mathlib.Data.Nat.Choose.Lucas

#print "file: DkMath.CosmicFormula.PascalBeam"

/-!
# Pascal 係数の可除性と Core・Beam・Gap

CoreBeamGap.Core は左端の純冪。Lib.Cosmic.powerCore は左端と Beam の和。
基点 u が単元なら、X の関数として Beam が消える法を内項の係数 gcd が分類する。
-/
noncomputable section
namespace DkMath.CosmicFormula
open Polynomial DkMath.Lib.Cosmic DkMath.Lib.Cosmic.Gap DkMath.NumberTheory
open CoreBeamGap
variable {d m p r k s : ℕ}

theorem powerCore_eq_core_add_beam {R : Type*} [CommRing R] (hd : 0 < d) (x u : R) :
    powerCore d u x = Core d x + Beam d x u := by
  rw [powerCore_eq_gtail_one]
  exact body_eq_core_add_beam hd x u

/-- 元の Pascal 行の高さは、GTail の係数が消える精度の上限。 -/
theorem tail_coeff_zero_iff_height (hp : p.Prime) (hk : r + k ≤ d)
    {u : ZMod (p ^ s)} (hu : IsUnit u) :
    (GTail d r X (C u)).coeff k = 0 ↔ s ≤ pascalPrimeDialHeight p d (r + k) := by
  rw [tail_coeff u d r k hk, hasse_gap_zero_iff hu]
  exact (Lib.NumberTheory.padicValNat_le_iff_dvd hp (Nat.choose_ne_zero hk) s).symm

theorem interior_content (hd : 1 < d) :
    coeffGCD d (Finset.Ico 1 d) = if IsPrimePow d then d.minFac else 1 := by
  rw [coeffGCD, activeSelectedIndices_interior,
    show Finset.Ico 1 d = Finset.Icc 1 (d - 1) by ext; simp; omega]
  split
  · exact Choose.gcd_choose_eq_minFac_of_isPrimePow ‹_›
  · exact Choose.gcd_choose_eq_one_of_not_isPrimePow hd ‹_›

/-- GN が純冪に縮退することは、内項の全係数が法 m で消えることと同値。 -/
theorem gn_eq_monomial_iff (hd : 0 < d) {u : ZMod m} (hu : IsUnit u) :
    GN d X (C u) = X ^ (d - 1) ↔ m ∣ coeffGCD d (Finset.Ico 1 d) := by
  rw [dvd_coeffGCD_iff, activeSelectedIndices_interior]
  constructor
  · intro h i hi
    obtain ⟨hi, hid⟩ := Finset.mem_Ico.mp hi
    have he := tail_coeff u d 1 (i - 1) (by omega)
    rw [show 1 + (i - 1) = i by omega, show GTail d 1 X (C u) = _ from h,
      coeff_X_pow, ite_eq_right (by omega)] at he
    exact (hasse_gap_zero_iff hu d i).mp he.symm
  · intro h
    rw [GN, tail_shift u hd le_rfl (fun i hi hi' => h i (Finset.mem_Ico.mpr ⟨hi, hi'⟩)),
      GTail_self_eq_one, mul_one]

/-- 変数 X の多項式としての消失を判定する。特定の評価点での消失とは区別する。 -/
theorem beam_zero_iff_content (hd : 0 < d) {u : ZMod m} (hu : IsUnit u) :
    Beam d X (C u) = 0 ↔ m ∣ coeffGCD d (Finset.Ico 1 d) := by
  rw [← gn_eq_monomial_iff hd hu]
  have h : X * GN d X (C u) = X * X ^ (d - 1) + Beam d X (C u) := by
    rw [← pow_succ', Nat.sub_add_cancel hd, ← powerCore_eq_gtail_one]
    exact powerCore_eq_core_add_beam hd X (C u)
  constructor
  · intro hz
    rw [hz, add_zero] at h
    ext k
    simpa only [coeff_X_mul] using congrArg (fun f : (ZMod m)[X] => f.coeff (k + 1)) h
  · intro hg
    rw [hg] at h
    exact add_left_cancel ((add_zero _).trans h) |>.symm

theorem beam_zero_iff_spacing (hp : p.Prime) (hd : 0 < d) (hs : 0 < s)
    {u : ZMod (p ^ s)} (hu : IsUnit u) :
    Beam d X (C u) = 0 ↔ spacing p d s = d := by
  constructor
  · intro h
    have : Nontrivial (ZMod (p ^ s)) := ZMod.nontrivial_iff.mpr (ne_of_gt (one_lt_pow₀ hp.one_lt hs.ne'))
    rw [← powerCore_order hp hd hs hu, powerCore_eq_core_add_beam hd, h, add_zero]
    exact gap_order d
  · intro h
    rw [beam_zero_iff_content hd hu, dvd_coeffGCD_iff, activeSelectedIndices_interior]
    intro i hi
    obtain ⟨hi, hid⟩ := Finset.mem_Ico.mp hi
    have hle : d ≤ p ^ padicValNat p d :=
      h.ge.trans (Nat.le_of_dvd (pow_pos hp.pos _) (spacing_dvd hs))
    by_contra hn
    have hb : spacing p d s ∣ i :=
      (Lib.NumberTheory.choose_visible_iff hp hd hi (hid.le.trans hle)).mp hn
    exact hid.not_ge (h.ge.trans (Nat.le_of_dvd hi hb))

/-- 非自明な法で内項全体が消えるのは、行が素数冪で法がその底の素数のときに限る。 -/
theorem beam_zero_iff_prime_power (hd : 1 < d) (hm : 1 < m)
    {u : ZMod m} (hu : IsUnit u) :
    Beam d X (C u) = 0 ↔ IsPrimePow d ∧ m = d.minFac := by
  rw [beam_zero_iff_content (by omega) hu, interior_content hd]
  by_cases h : IsPrimePow d
  · rw [ite_eq_left h, (Nat.minFac_prime hd.ne').dvd_iff_eq hm.ne']
    simp [h, eq_comm]
  · rw [ite_eq_right h]
    simp [h, hm.ne']

/-- 各内項には二つの座標と Pascal 係数の gcd が共通に入る。
任意の可換半環で成立するため、整数上の二次代数にも適用できる。 -/
theorem content_mul_coords_dvd_beam {R : Type*} [CommSemiring R] (d : ℕ) (x u : R) :
    (coeffGCD d (Finset.Ico 1 d) : R) * x * u ∣ Beam d x u := by
  cases d with
  | zero => exact dvd_zero _
  | succ n =>
    unfold Beam
    apply Finset.dvd_sum
    intro k hk
    have hkn := Finset.mem_range.mp hk
    have h := coeffGCD_dvd_choose (n+1) (Finset.Ico 1 (n+1)) (k+1)
      (by rw [activeSelectedIndices_interior]; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    exact mul_dvd_mul (mul_dvd_mul (Nat.cast_dvd_cast h) (dvd_pow_self x (by omega)))
      (dvd_pow_self u (by omega))

/-- 差が p の倍数ならば d=p の GN はさらに p を供給する。 -/
theorem prime_dvd_gn_of_dvd {R : Type*} [CommRing R] (hp : p.Prime) {x : R}
    (hx : (p : R) ∣ x) (u : R) : (p : R) ∣ GN p x u := by
  rw [GN, GTail_rec p 1 x u hp.one_lt, Nat.choose_one_right]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hx _)

end DkMath.CosmicFormula
