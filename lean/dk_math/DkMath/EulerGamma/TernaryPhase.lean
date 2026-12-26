/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.OddComponent
import DkMath.EulerGamma.FareyMultiplier

#print "file: DkMath.EulerGamma.TernaryPhase"

noncomputable section
namespace DkMath.EulerGamma
open Filter Topology Lib.NumberTheory Real
local notation "γ" => eulerMascheroniConstant

/-- 各段の誤差が 1/(r+1) 未満なら、整数列にも倍率 r がそのまま伝わる。 -/
theorem integer_orbit_rigid {r : ℕ} (hr : 1 < r) (x : ℕ → ℝ) (z : ℕ → ℤ)
    (hx : ∀ n, x (n + 1) = r * x n) {N : ℕ}
    (he : ∀ n ≥ N, |x n - z n| < 1 / ((r : ℝ) + 1)) :
    x N = z N := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have hz (n : ℕ) (hn : N ≤ n) : (z (n + 1) : ℝ) = r * (z n : ℝ) := by
    have h := abs_lt.mp (he (n + 1) (by omega))
    rw [hx] at h
    have h' := abs_lt.mp (he n hn)
    have hd : (r : ℝ) * (1 / (r + 1)) + 1 / (r + 1) = 1 := by field_simp
    have hl := mul_lt_mul_of_pos_left h'.1 (by positivity : (0 : ℝ) < r)
    have hu := mul_lt_mul_of_pos_left h'.2 (by positivity : (0 : ℝ) < r)
    have hab : |(z (n + 1) : ℝ) - r * (z n : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hi : |z (n + 1) - (r : ℤ) * z n| < 1 := by exact_mod_cast hab
    exact_mod_cast sub_eq_zero.mp (Int.abs_lt_one_iff.mp hi)
  have hd (i : ℕ) : x (N + i) - z (N + i) = (r : ℝ) ^ i * (x N - z N) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, hx, hz _ (by omega), ← mul_sub, ih, pow_succ]
      ring
  by_contra hn
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hr').atTop_mul_const
    (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨i, hi⟩ := (ht.eventually (eventually_ge_atTop (1 / ((r : ℝ) + 1)))).exists
  have hu := he (N + i) (by omega)
  rw [hd, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ i)] at hu
  exact hu.not_ge hi

/-- b·3^(2m+1) 倍した重み付き有限部分和の小数部分。 -/
def ternaryPhase (b m : ℕ) := Int.fract (((b * 3 * 9 ^ m : ℕ) : ℝ) *
  ∑ k ∈ Finset.range m, ((k : ℝ) + 1) * layerDrop k)

def ternaryError (b m : ℕ) := (b : ℝ) * (1 - 3 * (9 ^ m * momentTail m))

theorem ternaryError_limit (b : ℕ) :
    Tendsto (fun m : ℕ => (m : ℝ) * ternaryError b m) atTop (𝓝 ((b : ℝ) / 8)) := by
  have h := momentTail_second.const_mul (-3 * (b : ℝ))
  rw [show -3 * (b : ℝ) * -(1 / 24) = b / 8 by ring] at h
  apply h.congr'
  filter_upwards with m
  unfold ternaryError
  ring

theorem ternaryError_small {b : ℕ} (hb : 0 < b) :
    ∀ᶠ m in atTop, 0 < ternaryError b m ∧ ternaryError b m < 1 / 10 := by
  have h := (ternaryError_limit b).eventually (lt_mem_nhds (by positivity : (0 : ℝ) < b / 8))
  have ht : Tendsto (ternaryError b) atTop (𝓝 0) := by
    have t := (tendsto_const_nhds (x := (1 : ℝ))).sub (momentTail_limit.const_mul 3)
    norm_num at t
    simpa only [mul_zero] using! t.const_mul (b : ℝ)
  filter_upwards [h, ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with m hm hu
  exact ⟨pos_of_mul_pos_right hm (Nat.cast_nonneg _), hu⟩

theorem ternaryPhase_balance (b m : ℕ) :
    ∃ z : ℤ, ((b * 3 * 9 ^ m : ℕ) : ℝ) * γ - z = ternaryPhase b m - ternaryError b m := by
  unfold ternaryPhase ternaryError momentTail Int.fract
  refine ⟨⌊((b * 3 * 9 ^ m : ℕ) : ℝ) *
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) * layerDrop k⌋ + b, ?_⟩
  push_cast
  ring

theorem ternaryPhase_eq_error {b N : ℕ} (hb : 0 < b)
    (hN : IntegerMultiple (b * 3 * 9 ^ N) γ) :
    ∀ᶠ m in atTop, ternaryPhase b m = ternaryError b m := by
  filter_upwards [eventually_ge_atTop N, ternaryError_small hb] with m hm he
  obtain ⟨a, ha⟩ := integerMultiple_of_dvd
    (Nat.mul_dvd_mul_left (b * 3) (pow_dvd_pow 9 hm)) hN
  obtain ⟨z, hz⟩ := ternaryPhase_balance b m
  rw [ha] at hz
  have hp : 0 ≤ ternaryPhase b m := Int.fract_nonneg _
  have hu : ternaryPhase b m < 1 := Int.fract_lt_one _
  have h : |(a : ℝ) - z| < 1 := by rw [abs_lt]; constructor <;> linarith [he.1, he.2]
  have hi : |a - z| < 1 := by exact_mod_cast h
  rw [sub_eq_zero.mp (Int.abs_lt_one_iff.mp hi)] at hz
  linarith

theorem ternaryPhase_lock {b : ℕ} (hb : 0 < b) :
    (∀ᶠ m in atTop, ternaryPhase b m < 1 / 10) ↔
      ∃ N : ℕ, IntegerMultiple (b * 3 * 9 ^ N) γ := by
  constructor
  · intro h
    obtain ⟨N, hn⟩ := eventually_atTop.1 (h.and (ternaryError_small hb))
    choose z hz using ternaryPhase_balance b
    refine ⟨N, z N, integer_orbit_rigid (r := 9) (by decide)
      (fun m => ((b * 3 * 9 ^ m : ℕ) : ℝ) * γ) z ?_ ?_⟩
    · intro m
      push_cast
      rw [pow_succ]
      ring
    · intro m hm
      obtain ⟨hu, hl, he⟩ := hn m hm
      rw [hz, abs_lt]
      have hp : 0 ≤ ternaryPhase b m := Int.fract_nonneg _
      norm_num
      constructor <;> linarith
  · rintro ⟨N, hN⟩
    filter_upwards [ternaryPhase_eq_error hb hN, ternaryError_small hb] with m hm he
    exact hm.trans_lt he.2

theorem ternaryPhase_rate {b : ℕ} (hb : 0 < b) :
    Tendsto (fun m : ℕ => (m : ℝ) * ternaryPhase b m) atTop (𝓝 ((b : ℝ) / 8)) ↔
      ∃ N : ℕ, IntegerMultiple (b * 3 * 9 ^ N) γ := by
  constructor
  · intro h
    apply (ternaryPhase_lock hb).mp
    have ht : Tendsto (ternaryPhase b) atTop (𝓝 0) := by
      apply (h.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
      filter_upwards [eventually_gt_atTop 0] with m hm
      rw [mul_div_cancel_left₀ _ (by positivity)]
    exact ht.eventually (gt_mem_nhds (by norm_num))
  · rintro ⟨N, hN⟩
    apply (ternaryError_limit b).congr'
    filter_upwards [ternaryPhase_eq_error hb hN] with m hm
    rw [hm]

theorem gamma_irrational_iff_ternaryPhase :
    Irrational γ ↔ ∀ b : ℕ, 0 < b → ∃ᶠ m in atTop, 1 / 10 ≤ ternaryPhase b m := by
  rw [irrational_iff_no_integer_multiple]
  simp only [Filter.Frequently, not_le]
  constructor
  · intro h b hb hl
    obtain ⟨N, hN⟩ := (ternaryPhase_lock hb).mp hl
    exact h _ (by positivity) hN
  · intro h b hb hm
    exact h b hb ((ternaryPhase_lock hb).mpr
      ⟨0, integerMultiple_of_dvd (dvd_mul_of_dvd_left (dvd_mul_right b 3) _) hm⟩)

end DkMath.EulerGamma
