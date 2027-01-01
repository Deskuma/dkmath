/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.FareyMultiplier
import Mathlib.Tactic.NormNum.Prime

#print "file: DkMath.EulerGamma.FareyEscape"

namespace DkMath
open Lib.NumberTheory Lib.NumberTheory.FareyWindow Analysis.DkReal Filter

namespace Lib.NumberTheory.FareyWindow

/-- 媒介分母は両親の素因子を継承しない。 -/
theorem denomSum_coprime (w : FareyWindow) : w.denomSum.Coprime (w.b * w.d) := by
  have h : w.b.Coprime w.d := by
    apply Nat.coprime_of_dvd'
    intro p _ hb hd
    have he : (p : ℤ) ∣ 1 := w.det ▸ dvd_sub
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hb) w.c)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd) w.a)
    exact_mod_cast he
  exact Nat.Coprime.mul_right (Nat.coprime_self_add_left.mpr h.symm)
    (Nat.coprime_add_self_left.mpr h)

end Lib.NumberTheory.FareyWindow

namespace Analysis.DkReal.FareyState

theorem observe_den (s : FareyState) (I : GapInterval) :
    let a := s.window.denomSum
    let b := (s.observe I).window.denomSum
    b = a ∨ a.Coprime b ∧ b < 2 * a := by
  have hb := s.window.hb
  have hd := s.window.hd
  have h := Nat.coprime_mul_iff_right.mp s.window.denomSum_coprime
  unfold observe selectStep
  split_ifs
  · exact .inr ⟨Nat.coprime_add_self_right.mpr h.1, by simp [denomSum, lowerRight]; omega⟩
  · exact .inr ⟨Nat.coprime_self_add_right.mpr h.2, by simp [denomSum, raiseLeft]; omega⟩
  · exact .inl rfl

/-- 初めて S² > 2M になる更新を挟む二分母は互いに素で、積は M を超える。
従って少なくとも一方は M を割らない。両方とも M より小さい。 -/
theorem small_nondivisor (obs : ℕ → GapInterval) {M : ℕ} (hm : 8 ≤ M)
    (hc : ∃ i, 2 * M < (run obs i).window.denomSum ^ 2) :
    ∃ i, let S := (run obs i).window.denomSum
         M < 2 * S ^ 2 ∧ S ^ 2 < 8 * M ∧ S < M ∧ ¬ S ∣ M := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hc = n + 1 := by
    cases he : Nat.find hc with
    | zero =>
      have h := Nat.find_spec hc
      rw [he] at h
      change 2 * M < 2 ^ 2 at h
      omega
    | succ n => exact ⟨n, rfl⟩
  let a := (run obs n).window.denomSum
  let b := (run obs (n + 1)).window.denomSum
  have ha : a ^ 2 ≤ 2 * M := le_of_not_gt (Nat.find_min hc (show n < Nat.find hc by omega))
  have hb : 2 * M < b ^ 2 := by
    have h := Nat.find_spec hc
    rw [hn] at h
    exact h
  have hr : b = a ∨ a.Coprime b ∧ b < 2 * a := observe_den (run obs n) (obs n)
  obtain ⟨hcop, hlt⟩ := hr.resolve_left (fun h => by rw [h] at hb; omega)
  have hsq : b ^ 2 < (2 * a) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
  have hmul : M < a * b := by nlinarith [Nat.mul_le_mul_right b hlt.le]
  have hM := Nat.mul_le_mul_right M hm
  by_cases h : a ∣ M
  · refine ⟨n + 1, show M < 2 * b ^ 2 ∧ b ^ 2 < 8 * M ∧ b < M ∧ ¬ b ∣ M from
      ⟨by omega, by nlinarith, by nlinarith, fun h' =>
        hmul.not_ge (Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h h'))⟩⟩
  · exact ⟨n, show M < 2 * a ^ 2 ∧ a ^ 2 < 8 * M ∧ a < M ∧ ¬ a ∣ M from
      ⟨by nlinarith, by omega, by nlinarith, h⟩⟩

end Analysis.DkReal.FareyState

namespace EulerGamma
open Real
local notation "γ" => eulerMascheroniConstant

/-- 有限の分母下限だけで適応観測が所定の大きさまで進む。 -/
theorem gamma_reaches_bound {B : ℕ}
    (h : ∀ q : ℕ, 0 < q → IntegerMultiple q γ → B ≤ q) :
    ∃ n, B ≤ gammaMediantDen n := by
  have hx : semanticValue gammaDkReal ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [gammaDkReal_semantic]; exact gamma_unit_interval
  by_cases hi : Irrational (semanticValue gammaDkReal)
  · exact ((adaptive_denomSum_atTop gammaDkReal (depth := id) tendsto_id hx hi).eventually
      (eventually_ge_atTop B)).exists
  rw [irrational_iff_no_collision hx] at hi
  push Not at hi
  obtain ⟨n, hn⟩ := (adaptive_stops gammaDkReal (depth := id) tendsto_id hi).exists
  rw [gammaDkReal_semantic] at hn
  refine ⟨n, h _ (gammaMediantDen_pos n) ?_⟩
  rw [← hn, mediant_integerMultiple_iff]
  exact dvd_refl _

theorem gamma_small_nondivisor {M : ℕ} (hm : 8 ≤ M) (hu : 2 * M < 4468 ^ 2) :
    ∃ n, let S := gammaMediantDen n
         M < 2 * S ^ 2 ∧ S ^ 2 < 8 * M ∧ S < M ∧ ¬ S ∣ M := by
  obtain ⟨n, hn⟩ := gamma_reaches_bound (fun _ => gamma_denominator_lower_4468)
  exact FareyState.small_nondivisor gammaInterval hm
    ⟨n, hu.trans_le (Nat.pow_le_pow_left hn 2)⟩

/-- 前回の判定の強化。付値超過の証人を実効倍率の平方根の近くに制限できる。 -/
theorem gamma_irrational_iff_small_deficit :
    Irrational γ ↔ ∃ᶠ j : ℕ in atTop, ∃ n p : ℕ, let k := j.factorial - 1
      let S := gammaMediantDen n
      let M := reducedMultiplier k
      M < 2 * S ^ 2 ∧ S ^ 2 < 8 * M ∧ S < M ∧ p.Prime ∧
        padicValNat p (reducedScale k) + Lib.Cosmic.Gap.pascalCarries p (2 * k) k <
          padicValNat p S := by
  constructor
  · intro hi
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 8] with j hj
    let k := j.factorial - 1
    let M := reducedMultiplier k
    have hm : 8 ≤ M := by
      have hg : j ≤ j.factorial :=
        Nat.le_of_dvd (Nat.factorial_pos j) (Nat.dvd_factorial (by omega) le_rfl)
      exact (show 8 ≤ k + 1 by unfold k; omega).trans (Nat.le_of_dvd
        (Nat.mul_pos (reducedScale_pos k) (Nat.centralBinom_pos k)) (succ_dvd_reducedMultiplier k))
    obtain ⟨i, hi'⟩ := gamma_reaches_bound (B := 2 * M + 1) (fun q hq h =>
      ((irrational_iff_no_integer_multiple γ).mp hi q hq h).elim)
    obtain ⟨n, hl, hu, hs, hd⟩ := FareyState.small_nondivisor gammaInterval hm
      ⟨i, show 2 * M < gammaMediantDen i ^ 2 by nlinarith⟩
    obtain ⟨p, hp, hv⟩ := (farey_not_dvd_iff_carry_deficit n k).mp hd
    exact ⟨n, p, hl, hu, hs, hp, hv⟩
  · intro hf
    apply gamma_irrational_iff_carry_deficit.mpr
    exact hf.mono fun _ ⟨n, p, _, _, _, hp, h⟩ => ⟨n, p, hp, h⟩

/-- 実効倍率には 2k より大きい素因子が入らない。 -/
theorem reducedMultiplier_prime_bound {p k : ℕ} (hp : p.Prime)
    (h : p ∣ reducedMultiplier k) : p ≤ 2 * k := by
  apply hp.dvd_factorial.mp
  apply dvd_trans _ (Nat.lcmUpto_dvd_factorial _)
  rcases hp.dvd_mul.mp h with he | hc
  · exact he.trans (reducedScale_dvd k)
  · exact hc.trans (Chebyshev.choose_dvd_lcmUpto (show k ≤ 2 * k by omega))

/-- 観測を保留しても、確定した手数を飛び越すことはない。 -/
theorem gamma_reaches_4073 : ∃ n, gammaMediantDen n = 4073 := by
  have hs := FareyState.run_valid stagedObservation_valid 23
  have hv : (FareyState.run stagedObservation 23).moves = 23 := by decide +kernel
  have hw : (FareyState.run stagedObservation 23).window.denomSum = 4073 := by decide +kernel
  unfold FareyState.Valid at hs
  rw [hv] at hs
  have h := adaptive_reaches_iff gammaDkReal (depth := id) tendsto_id 23
  rw [gammaDkReal_semantic] at h
  have he := h.mpr hs.2
  have hmin : (adaptive gammaDkReal id (Nat.find he)).moves = 23 := by
    apply le_antisymm _ (Nat.find_spec he)
    cases hn : Nat.find he with
    | zero => decide +kernel
    | succ i =>
      have hl := Nat.find_min he (show i < Nat.find he by omega)
      change ¬ 23 ≤ (FareyState.run gammaInterval i).moves at hl
      change ((FareyState.run gammaInterval i).observe (gammaInterval i)).moves ≤ 23
      unfold FareyState.observe
      split
      · omega
      · exact Nat.succ_le_of_lt (Nat.lt_of_not_ge hl)
  have hr := (adaptive_valid gammaDkReal id (Nat.find he)).1
  rw [hmin, gammaDkReal_semantic, ← hs.1] at hr
  exact ⟨Nat.find he, (congrArg denomSum hr).trans hw⟩

/-- 同じ観測・同じ素数で 8 ≤ k ≤ 2036 の全添字を扱う。 -/
theorem fixed_prime_deficit :
    ∃ n, gammaMediantDen n = 4073 ∧ ∀ k : ℕ, 8 ≤ k → k ≤ 2036 →
      gammaMediantDen n < reducedMultiplier k ∧
      padicValNat 4073 (reducedScale k) + Lib.Cosmic.Gap.pascalCarries 4073 (2 * k) k <
        padicValNat 4073 (gammaMediantDen n) := by
  obtain ⟨n, hn⟩ := gamma_reaches_4073
  refine ⟨n, hn, fun k hk hu => ?_⟩
  have hp : Nat.Prime 4073 := by norm_num
  have hd : ¬ 4073 ∣ reducedMultiplier k := fun h => by
    have := reducedMultiplier_prime_bound hp h
    omega
  rw [hn, ← reducedMultiplier_valuation k _ hp,
    Nat.padicValNat_def, Nat.padicValNat_def,
    multiplicity_eq_zero_of_not_dvd hd, Nat.multiplicity_self hp.one_lt]
  exact ⟨(show 4073 < Nat.centralBinom 8 by decide +kernel).trans_le
    ((Nat.centralBinom_strictMono.monotone hk).trans (Nat.le_mul_of_pos_left _ (reducedScale_pos k))),
    zero_lt_one⟩

end EulerGamma
end DkMath
