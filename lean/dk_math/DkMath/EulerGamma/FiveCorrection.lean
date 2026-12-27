/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.FiveWindow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Bertrand

/-! # 基底 5 の幾何主項による補正 -/
namespace DkMath.EulerGamma
open Filter Topology

def fiveLeadQ (n : ℕ) : ℚ := 1 / (10 * 25 ^ n)

def fiveLogAtomQ (n : ℕ) : ℚ :=
  2 / (((2 * n + 3 : ℕ) : ℚ) * 5 ^ (2 * n + 3))

def fiveCorrectedWindow (m l : ℕ) : ℚ := fiveWindow m l + fiveLeadQ (m + l)

theorem fiveAtom_geometric_split (n : ℕ) :
    fiveAtomQ n = 12 / 5 ^ (2 * n + 3) - fiveLogAtomQ n := by
  unfold fiveAtomQ fiveLogAtomQ
  push_cast
  field_simp
  ring

theorem fiveCorrectedWindow_gap (m l : ℕ) :
    fiveCorrectedWindow m (l + 1) - fiveCorrectedWindow m l = -fiveLogAtomQ (m + l) := by
  simp only [fiveCorrectedWindow, fiveWindow, Finset.sum_range_succ]
  rw [Nat.add_comm l m, fiveAtom_geometric_split]
  unfold fiveLeadQ
  rw [pow_succ, pow_add, pow_mul]
  norm_num
  ring

theorem fiveLogAtomQ_den (n : ℕ) :
    (fiveLogAtomQ n).den = (2 * n + 3) * 5 ^ (2 * n + 3) := by
  let d : ℕ := (2 * n + 3) * 5 ^ (2 * n + 3)
  have hd : 0 < d := by dsimp [d]; positivity
  have hodd : Odd d := by
    exact (show Odd (2 * n + 3) from ⟨n + 1, by omega⟩).mul
      ((show Odd (5 : ℕ) by decide).pow)
  have h := Rat.den_div_eq_of_coprime (a := 2) (b := (d : ℤ)) (by exact_mod_cast hd)
    (by simpa using hodd.coprime_two_left)
  have hq : fiveLogAtomQ n = (2 : ℚ) / (d : ℤ) := by norm_num [fiveLogAtomQ, d]
  rw [hq]
  exact_mod_cast h

theorem fiveCorrectedWindow_gap_den (m l : ℕ) :
    (fiveCorrectedWindow m (l + 1) - fiveCorrectedWindow m l).den =
      (2 * (m + l) + 3) * 5 ^ (2 * (m + l) + 3) := by
  rw [fiveCorrectedWindow_gap, Rat.neg_den, fiveLogAtomQ_den]

theorem fiveCorrectedWindow_shift_pair (m : ℕ) (h : ℚ) :
    5 ^ (10 * m + 3) ∣ (h + fiveCorrectedWindow m (4 * m)).den ∨
    5 ^ (10 * m + 3) ∣ (h + fiveCorrectedWindow m (4 * m + 1)).den := by
  apply Lib.NumberTheory.den_prime_pow_shift_pair _ _ (by decide)
  rw [fiveCorrectedWindow_gap_den, show 2 * (m + 4 * m) + 3 = 10 * m + 3 by omega]
  exact dvd_mul_left _ _

theorem fiveLeadQ_den (n : ℕ) : (fiveLeadQ n).den = 10 * 25 ^ n := by
  have h := Rat.den_div_eq_of_coprime (a := 1) (b := ((10 * 25 ^ n : ℕ) : ℤ))
    (by positivity) (by simp)
  have hq : fiveLeadQ n = (1 : ℚ) / ((10 * 25 ^ n : ℕ) : ℤ) := by
    norm_num [fiveLeadQ]
  rw [hq]
  exact_mod_cast h

/-- p とその倍数のうち、窓に入るのが p 自身だけの場合の分母判定。 -/
theorem fiveCorrectedWindow_prime_dvd_den_iff {p m l : ℕ}
    (hp : p.Prime) (hp5 : 5 < p) (hm : 2 * m + 1 < p) (hl : 2 * (m + l) + 1 < 2 * p) :
    p ∣ (fiveCorrectedWindow m l).den ↔ p ≤ 2 * (m + l) + 1 := by
  have h5 : ¬ p ∣ 5 := fun h => (not_le_of_gt hp5) (Nat.le_of_dvd (by decide) h)
  have hpow (i : ℕ) : ¬ p ∣ 5 ^ i := fun h => h5 (hp.dvd_of_dvd_pow h)
  induction l with
  | zero =>
    simp only [fiveCorrectedWindow, fiveWindow, Finset.range_zero, Finset.sum_empty,
      zero_add, add_zero, fiveLeadQ_den]
    have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    rw [show (10 : ℕ) = 2 * 5 by decide, show (25 : ℕ) = 5 ^ 2 by decide, ← pow_mul, hp.dvd_mul, hp.dvd_mul]
    simp [h2, h5, hpow, Nat.not_le_of_gt hm]
  | succ l ih =>
    specialize ih (by omega)
    let x := fiveCorrectedWindow m l
    let y := fiveCorrectedWindow m (l + 1)
    have hg : p ∣ (y - x).den ↔ p = 2 * (m + l) + 3 := by
      dsimp [x, y]
      rw [fiveCorrectedWindow_gap_den, hp.dvd_mul]
      simp only [hpow, or_false]
      constructor
      · rintro ⟨a, ha⟩
        have ha' : a = 1 := by
          by_contra hn
          by_cases hz : a = 0
          · simp [hz] at ha
          · have htwo : 2 ≤ a := by omega
            have hb := Nat.mul_le_mul_left p htwo
            omega
        simpa [ha', eq_comm] using ha
      · intro he
        rw [← he]
    change p ∣ y.den ↔ _
    by_cases hg' : p = 2 * (m + l) + 3
    · have hx : ¬ p ∣ x.den := by
        change ¬ p ∣ (fiveCorrectedWindow m l).den
        intro h
        have := ih.mp h
        omega
      have hy := (Lib.NumberTheory.prime_dvd_den_add_iff_of_not_dvd hp (y - x) x hx).2 (hg.mpr hg')
      rw [sub_add_cancel] at hy
      simp [hy, show p ≤ 2 * (m + (l + 1)) + 1 by omega]
    · have hy := Lib.NumberTheory.prime_dvd_den_add_iff_of_not_dvd hp x (y - x)
        (fun h => hg' (hg.mp h))
      rw [add_sub_cancel] at hy
      refine hy.trans (ih.trans ?_)
      have ho := hp.odd_of_ne_two (by omega)
      obtain ⟨k, hk⟩ := ho
      omega

/-- Bertrand の仮説により、5 とは別の素数が両方の候補に残る。 -/
theorem fiveCorrectedWindow_common_prime {m : ℕ} (hm : 0 < m) :
    ∃ p : ℕ, p.Prime ∧ 5 * m + 1 < p ∧
      p ∣ (fiveCorrectedWindow m (4 * m)).den ∧
      p ∣ (fiveCorrectedWindow m (4 * m + 1)).den := by
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (5 * m + 1) (by omega)
  have hp5 : 5 < p := by omega
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨p, hp, hlo,
    (fiveCorrectedWindow_prime_dvd_den_iff hp hp5 (by omega) (by omega)).2 (by omega),
    (fiveCorrectedWindow_prime_dvd_den_iff hp hp5 (by omega) (by omega)).2 (by omega)⟩

noncomputable def fiveDefect (n : ℕ) : ℝ := (fiveLeadQ n : ℝ) - oddComponent 1 n

theorem cast_fiveLeadQ (n : ℕ) : (fiveLeadQ n : ℝ) = 1 / (10 * 25 ^ n) := by
  norm_num [fiveLeadQ]

theorem fiveComponent_normalized_defect (n : ℕ) :
    HasSum (fun i : ℕ => (1 / (25 : ℝ)) ^ i * (2 / 125 / (2 * ((i : ℝ) + n) + 3)))
      (25 ^ n * fiveDefect n) := by
  have h := component_defect 1 n
  norm_num [oddBase, oddLead] at h
  convert h using 1
  rw [fiveDefect, cast_fiveLeadQ, mul_sub]
  field_simp

theorem fiveComponent_exact_defect (n : ℕ) :
    HasSum (fun i : ℕ => (fiveLogAtomQ (i + n) : ℝ)) (fiveDefect n) := by
  have h := (fiveComponent_normalized_defect n).mul_left (1 / (25 : ℝ) ^ n)
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), one_mul] at h
  apply h.congr_fun
  intro i
  norm_num [fiveLogAtomQ, pow_add, pow_mul, div_pow]
  field_simp

theorem fiveComponent_defect_bounds (n : ℕ) :
    2 / (125 * (2 * (n : ℝ) + 3)) ≤ 25 ^ n * fiveDefect n ∧
    25 ^ n * fiveDefect n ≤ 1 / (60 * (2 * (n : ℝ) + 3)) := by
  have h := fiveComponent_normalized_defect n
  constructor
  · have hl := h.summable.le_tsum 0 (fun i _ => by positivity)
    rw [h.tsum_eq] at hl
    simpa [div_div] using hl
  · have hu := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 : ℝ) / 25)
      (by norm_num : (1 : ℝ) / 25 < 1)).mul_right (2 / 125 / (2 * (n : ℝ) + 3))
    have hb := hasSum_le (fun i => ?_) h hu
    · convert hb using 1
      norm_num
      ring
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) i]

theorem fiveCorrectedWindow_error (m l : ℕ) :
    (fiveCorrectedWindow m l : ℝ) - oddComponent 1 m = fiveDefect (m + l) := by
  have h := fiveWindow_split m l
  rw [Nat.add_comm l m] at h
  rw [fiveCorrectedWindow, Rat.cast_add, fiveDefect, ← h]
  ring

theorem fiveCorrected_scaled_error_tendsto :
    Tendsto (fun n : ℕ => (25 : ℝ) ^ n * fiveDefect n) atTop (𝓝 0) := by
  have h := (component_defect_limit 1).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  norm_num [oddBase, oddLead] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mul_div_cancel_left₀ _ (by positivity), fiveDefect, cast_fiveLeadQ, mul_sub]
  field_simp

theorem fiveCorrected_scaled_error_first_order :
    Tendsto (fun n : ℕ => (n : ℝ) * ((25 : ℝ) ^ n * fiveDefect n)) atTop (𝓝 (1 / 120)) := by
  have h := component_defect_limit 1
  norm_num [oddBase, oddLead] at h
  apply h.congr'
  filter_upwards with n
  rw [fiveDefect, cast_fiveLeadQ, mul_sub]
  field_simp

def fiveLogPartialQ (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1), 2 / (((2 * i + 1 : ℕ) : ℚ) * 5 ^ (2 * i + 1))

theorem fiveDefect_log (n : ℕ) :
    fiveDefect n = Real.log (3 / 2) - (fiveLogPartialQ n : ℝ) := by
  have h := Real.hasSum_log_one_add_inv (a := (2 : ℝ)) (by norm_num)
  norm_num at h
  have hs := (hasSum_nat_add_iff' (n + 1)).mpr h
  have ht := hs.congr_fun (g := fun i => (fiveLogAtomQ (i + n) : ℝ)) (fun i => by
    rw [show 2 * (i + (n + 1)) + 1 = 2 * (i + n) + 3 by omega]
    norm_num [fiveLogAtomQ, div_pow]
    field_simp
    ring)
  rw [(fiveComponent_exact_defect n).unique ht]
  congr 1
  norm_num [fiveLogPartialQ, Rat.cast_sum, div_pow, Nat.cast_add, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← inv_pow]
  field_simp
  rw [div_pow]
  field_simp
  simp

theorem fiveComponent_log (n : ℕ) :
    oddComponent 1 n = (fiveLeadQ n : ℝ) + fiveLogPartialQ n - Real.log (3 / 2) := by
  have h := fiveDefect_log n
  unfold fiveDefect at h
  linarith

theorem fiveComponent_zero_log : oddComponent 1 0 = 1 / 2 - Real.log (3 / 2) := by
  rw [fiveComponent_log]
  norm_num [fiveLeadQ, fiveLogPartialQ]

/-- 二候補に残る素数と 5 冪を合わせると、補正後も誤差積の下限が残る。 -/
theorem fiveCorrected_den_error_obstruction {m l : ℕ} (hm : 0 < m)
    (hl : l = 4 * m ∨ l = 4 * m + 1) (h : ℚ) (hh : h.den ≤ 5 * m + 1)
    (h5 : 5 ^ (10 * m + 3) ∣ (h + fiveCorrectedWindow m l).den) :
    (1 : ℝ) / 40 ≤ (h + fiveCorrectedWindow m l).den *
      (((h + fiveCorrectedWindow m l : ℚ) : ℝ) - ((h : ℝ) + oddComponent 1 m)) := by
  obtain ⟨p, hp, hlo, hx, hy⟩ := fiveCorrectedWindow_common_prime hm
  have hc : p.Coprime (5 ^ (10 * m + 3)) := by
    apply Nat.Coprime.pow_right
    exact hp.coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 5) hd
      omega)
  have hp' : p ∣ (fiveCorrectedWindow m l).den := by
    rcases hl with rfl | rfl
    · exact hx
    · exact hy
  have hpH : ¬ p ∣ h.den :=
    fun hd => (not_le_of_gt (hh.trans_lt hlo)) (Nat.le_of_dvd h.den_pos hd)
  have hp'' : p ∣ (h + fiveCorrectedWindow m l).den := by
    rw [add_comm]
    exact (Lib.NumberTheory.prime_dvd_den_add_iff_of_not_dvd hp _ h hpH).mpr hp'
  have hle : l ≤ 4 * m + 1 := by omega
  rw [Rat.cast_add, show (h : ℝ) + (fiveCorrectedWindow m l : ℝ) -
    ((h : ℝ) + oddComponent 1 m) = (fiveCorrectedWindow m l : ℝ) - oddComponent 1 m by ring,
    fiveCorrectedWindow_error]
  have hd : (p : ℝ) * 5 ^ (10 * m + 3) ≤ ((h + fiveCorrectedWindow m l).den : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Rat.den_pos _) (hc.mul_dvd_of_dvd_of_dvd hp'' h5)
  have hpow : (5 : ℝ) ^ (10 * m + 3) = 5 * 25 ^ (5 * m + 1) := by
    rw [show 10 * m + 3 = 1 + 2 * (5 * m + 1) by omega, pow_add, pow_mul]
    norm_num
  rw [hpow] at hd
  have hsmall : (25 : ℝ) ^ (m + l) ≤ (25 : ℝ) ^ (5 * m + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have he := (fiveComponent_defect_bounds (m + l)).1
  have hpos : 0 ≤ fiveDefect (m + l) :=
    nonneg_of_mul_nonneg_right ((by positivity : (0 : ℝ) ≤ 2 /
      (125 * (2 * ((m + l : ℕ) : ℝ) + 3))).trans he) (by positivity)
  have hratio : (1 : ℝ) / 40 ≤ (p * 5) * (2 / (125 * (2 * ((m + l : ℕ) : ℝ) + 3))) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hi : 125 * (2 * (m + l) + 3) ≤ 400 * p := by omega
    have hi' : (125 : ℝ) * (2 * ((m + l : ℕ) : ℝ) + 3) ≤ 400 * (p : ℝ) := by
      exact_mod_cast hi
    linarith
  calc
    (1 : ℝ) / 40 ≤ _ := hratio
    _ ≤ (p * 5) * ((25 : ℝ) ^ (m + l) * fiveDefect (m + l)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ (h + fiveCorrectedWindow m l).den * fiveDefect (m + l) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hpos
      exact (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans (by simpa [mul_assoc] using hd)

end DkMath.EulerGamma
