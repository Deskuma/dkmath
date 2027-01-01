/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.NumberTheory.BinomialPrimePower

#print "file: DkMath.Lib.NumberTheory.PascalInitial"

/-!
# 任意の Pascal 行で正確な付値が読める最初の区間

正の d に対して e = vₚ(d) とする。前の行の 0 番から p^e - 1 番までは
法 p で交互に ±1 となり、そこでの付値はゼロである。
これにより素数冪の行の付値公式が一般の d の初区間まで延びる。
-/
namespace DkMath.Lib.NumberTheory

variable {p d k s : ℕ}

theorem pow_padicValNat_le (hp : p.Prime) (hd : 0 < d) :
    p ^ padicValNat p d ≤ d :=
  Nat.le_of_dvd hd ((padicValNat_le_iff_dvd hp hd.ne' _).mp le_rfl)

/-- 列の番号を掛けると、前の行の係数の付値が補正項として現れる。 -/
theorem choose_height_balance (hp : p.Prime) (hk : 0 < k) (hkd : k ≤ d) :
    padicValNat p (d.choose k) + padicValNat p k =
      padicValNat p d + padicValNat p ((d - 1).choose (k - 1)) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain _ | d := d
  · omega
  obtain _ | k := k
  · omega
  simp only [Nat.add_sub_cancel]
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
  rw [← Nat.multiplicity_mul (Nat.choose_ne_zero hkd) hk.ne',
    ← Nat.multiplicity_mul (Nat.succ_ne_zero d) (Nat.choose_ne_zero (by omega)),
    Nat.add_one_mul_choose_eq]

/-- p^e 番より前の正の列は全て p で消える。 -/
theorem dvd_choose_before (hp : p.Prime) (hd : 0 < d) (hk : 0 < k)
    (hlt : k < p ^ padicValNat p d) : p ∣ d.choose k := by
  have hkd := hlt.le.trans (pow_padicValNat_le hp hd)
  have hv : padicValNat p k < padicValNat p d := by
    by_contra! h
    exact hlt.not_ge (Nat.le_of_dvd hk ((padicValNat_le_iff_dvd hp hk.ne' _).mp h))
  have := choose_height_balance hp hk hkd
  exact (Vp_ge_one_iff hp (Nat.choose_ne_zero hkd)).mp (by omega)

theorem not_dvd_choose_pred_initial (hp : p.Prime) (hd : 0 < d)
    (hk : k < p ^ padicValNat p d) : ¬ p ∣ (d - 1).choose k := by
  induction k with
  | zero => simpa using hp.not_dvd_one
  | succ k ih =>
    have hv := dvd_choose_before hp hd (Nat.succ_pos k) hk
    nth_rw 1 [← Nat.sub_add_cancel hd] at hv
    rw [Nat.choose_succ_succ'] at hv
    exact fun h => ih (by omega) ((Nat.dvd_add_iff_left h).mpr hv)

/-- 初区間全体で、係数の付値と列番号の付値の和が行番号の付値に等しい。 -/
theorem choose_height_initial (hp : p.Prime) (hd : 0 < d) (hk : 0 < k)
    (hkd : k ≤ p ^ padicValNat p d) :
    padicValNat p (d.choose k) + padicValNat p k = padicValNat p d := by
  have hzero : padicValNat p ((d - 1).choose (k - 1)) = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (not_dvd_choose_pred_initial hp hd (by omega))
  rw [choose_height_balance hp hk (hkd.trans (pow_padicValNat_le hp hd)), hzero, add_zero]

/-- 法 p^s で係数が残る列は、この区間では一定間隔で並ぶ。 -/
theorem choose_visible_iff (hp : p.Prime) (hd : 0 < d) (hk : 0 < k)
    (hkd : k ≤ p ^ padicValNat p d) :
    ¬ p ^ s ∣ d.choose k ↔ p ^ (padicValNat p d + 1 - s) ∣ k := by
  have := choose_height_initial hp hd hk hkd
  rw [← padicValNat_le_iff_dvd hp (Nat.choose_ne_zero (hkd.trans (pow_padicValNat_le hp hd))),
    ← padicValNat_le_iff_dvd hp hk.ne']
  omega

end DkMath.Lib.NumberTheory
