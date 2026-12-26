/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.OddHierarchy
import DkMath.EulerGamma.EffectiveScale
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import DkMath.Lib.NumberTheory.PadicValNat

#print "file: DkMath.EulerGamma.FiveWindow"

/-! # 基底 5 の有限有理和の実誤差と 5 進付値 -/
namespace DkMath.EulerGamma
open Filter Topology

def fiveAtomQ (k : ℕ) : ℚ :=
  ((24 * k + 34 : ℕ) : ℚ) / (((2 * k + 3 : ℕ) : ℚ) * 5 ^ (2 * k + 3))

def fiveWindow (m l : ℕ) : ℚ := ∑ i ∈ Finset.range l, fiveAtomQ (i + m)

theorem cast_fiveAtomQ (k : ℕ) : (fiveAtomQ k : ℝ) = oddAtom 1 k := by
  rw [oddAtom_eq]
  norm_num [fiveAtomQ, oddBase, pow_add, pow_mul, div_pow]
  field_simp
  ring

theorem fiveWindow_split (m l : ℕ) :
    oddComponent 1 m - (fiveWindow m l : ℝ) = oddComponent 1 (l + m) := by
  have h := ((hasSum_nat_add_iff' l).mpr (component_summable 1 m).hasSum).tsum_eq
  simpa only [oddComponent, fiveWindow, Rat.cast_sum, cast_fiveAtomQ, Nat.add_assoc] using h.symm

theorem fiveWindow_error (m l : ℕ) :
    0 < oddComponent 1 m - (fiveWindow m l : ℝ) ∧
    25 ^ (l + m) * (oddComponent 1 m - (fiveWindow m l : ℝ)) < 1 / 10 := by
  rw [fiveWindow_split]
  refine ⟨component_pos _ _, ?_⟩
  have h := component_lt 1 (l + m)
  norm_num [oddBase, oddLead] at h
  exact h

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- k = 5m なら分子も 2k+3 も 5 と互いに素。 -/
theorem fiveAtomQ_val (m : ℕ) : padicValRat 5 (fiveAtomQ (5 * m)) = -(10 * (m : ℤ) + 3) := by
  have h₁ : ¬ 5 ∣ 24 * (5 * m) + 34 := by omega
  have h₂ : ¬ 5 ∣ 2 * (5 * m) + 3 := by omega
  have h5 : padicValRat 5 5 = 1 := by
    exact_mod_cast padicValRat.self (by decide : 1 < (5 : ℕ))
  rw [fiveAtomQ, padicValRat.div (by positivity) (by positivity),
    padicValRat.mul (by positivity) (by positivity), padicValRat.pow, h5,
    padicValRat.of_nat, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h₁,
    padicValNat.eq_zero_of_not_dvd h₂]
  push_cast
  ring

/-- 隣接する二つの有限和の少なくとも一方は深い 5 の分母を持つ。
和の内部でどれだけ相殺が起きても、差の付値がこの下限を保証する。 -/
theorem fiveWindow_pair (m : ℕ) :
    ∃ l ∈ ({4 * m, 4 * m + 1} : Finset ℕ),
      padicValRat 5 (fiveWindow m l) ≤ -(10 * (m : ℤ) + 3) := by
  have he : fiveWindow m (4 * m + 1) + -fiveWindow m (4 * m) = fiveAtomQ (5 * m) := by
    rw [fiveWindow, Finset.sum_range_succ, ← fiveWindow, show 4 * m + m = 5 * m by omega]
    ring
  have h := padicValRat.min_le_padicValRat_add (p := 5)
    (ne_of_eq_of_ne he (by unfold fiveAtomQ; positivity))
  rw [padicValRat.neg, he, fiveAtomQ_val, min_le_iff] at h
  rcases h with h | h
  · exact ⟨4 * m + 1, by simp, h⟩
  · exact ⟨4 * m, by simp, h⟩

/-- 3·9^m 倍しても 5 進付値は変わらない。 -/
theorem fiveWindow_scaled_val (m l : ℕ) :
    padicValRat 5 ((3 * 9 ^ m : ℚ) * fiveWindow m l) = padicValRat 5 (fiveWindow m l) := by
  by_cases h : fiveWindow m l = 0
  · simp [h]
  have hz (n : ℕ) (hn : ¬ 5 ∣ n) : padicValRat 5 n = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hn, Int.natCast_zero]
  have h3 : padicValRat 5 3 = 0 := by simpa using hz 3 (by decide)
  have h9 : padicValRat 5 9 = 0 := by simpa using hz 9 (by decide)
  rw [padicValRat.mul (by positivity) h, padicValRat.mul (by positivity) (by positivity),
    padicValRat.pow, h3, h9]
  ring

/-- 二候補を有理演算だけで選ぶ。 -/
def fiveLength (m : ℕ) : ℕ :=
  if padicValRat 5 (fiveWindow m (4 * m)) ≤ -(10 * (m : ℤ) + 3) then 4 * m else 4 * m + 1

def fiveApprox (m : ℕ) := fiveWindow m (fiveLength m)

theorem fiveApprox_val (m : ℕ) :
    padicValRat 5 ((3 * 9 ^ m : ℚ) * fiveApprox m) ≤ -(10 * (m : ℤ) + 3) := by
  rw [fiveApprox, fiveWindow_scaled_val, fiveLength]
  obtain ⟨l, hl, hv⟩ := fiveWindow_pair m
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  split
  · assumption
  · rcases hl with rfl | rfl
    · contradiction
    · exact hv

theorem fiveApprox_den (m : ℕ) :
    5 ^ (10 * m + 3) ∣ ((3 * 9 ^ m : ℚ) * fiveApprox m).den := by
  apply (Lib.NumberTheory.padicValNat_le_iff_dvd (by decide : Nat.Prime 5)
    (Rat.den_ne_zero _) _).mp
  have h := fiveApprox_val m
  rw [padicValRat_def] at h
  omega

theorem fiveApprox_error (m : ℕ) :
    0 < oddComponent 1 m - (fiveApprox m : ℝ) ∧
    25 ^ (5 * m) * (oddComponent 1 m - (fiveApprox m : ℝ)) < 1 / 10 := by
  have h := fiveWindow_error m (fiveLength m)
  refine ⟨h.1, lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ h.1.le) h.2⟩
  apply pow_le_pow_right₀ (by norm_num)
  unfold fiveLength
  split <;> omega

theorem fiveApprox_limit :
    Tendsto (fun m : ℕ => 25 ^ m * (fiveApprox m : ℝ)) atTop (𝓝 (1 / 10)) := by
  have h := (component_defect_limit 1).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  norm_num [oddLead, oddBase] at h
  have ht : Tendsto (fun m : ℕ => 25 ^ m * oddComponent 1 m) atTop (𝓝 (1 / 10)) := by
    have t := (tendsto_const_nhds (x := (1 : ℝ) / 10)).sub h
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [mul_div_cancel_left₀ _ (by positivity), sub_sub_cancel]
  have he : Tendsto (fun m : ℕ => 25 ^ m * (oddComponent 1 m - (fiveApprox m : ℝ)))
      atTop (𝓝 0) := by
    have hl := tendsto_const_nhds (x := (1 : ℝ) / 10) |>.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 25 ^ 4))
    apply squeeze_zero (fun m => mul_nonneg (by positivity) (fiveApprox_error m).1.le) _ hl
    intro m
    rw [le_div_iff₀ (by positivity), mul_right_comm, ← pow_mul, ← pow_add,
      show m + 4 * m = 5 * m by omega]
    exact (fiveApprox_error m).2.le
  simpa only [sub_zero, mul_sub, sub_sub_cancel] using ht.sub he

theorem scaled_fiveApprox_limit :
    Tendsto (fun m : ℕ => 3 * 9 ^ m * (fiveApprox m : ℝ)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9 : ℝ) / 25)
    (by norm_num) (by norm_num)).mul fiveApprox_limit).const_mul 3
  rw [zero_mul, mul_zero] at h
  apply h.congr'
  filter_upwards with m
  rw [div_pow]
  field_simp

theorem scaled_fiveApprox_val_atBot :
    Tendsto (fun m : ℕ => padicValRat 5 ((3 * 9 ^ m : ℚ) * fiveApprox m)) atTop atBot := by
  apply tendsto_atBot.2
  intro z
  filter_upwards [eventually_ge_atTop z.natAbs] with m hm
  exact (fiveApprox_val m).trans (by omega)

/-- 実効倍率の各素数の指数は、最小公倍数の指数の二倍以下。 -/
theorem reducedMultiplier_val_upper (k p : ℕ) (hp : p.Prime) :
    padicValNat p (reducedMultiplier k) ≤ 2 * Nat.log p (2 * k) := by
  have h : reducedMultiplier k ∣ Nat.lcmUpto (2 * k) ^ 2 := by
    rw [sq]
    exact Nat.mul_dvd_mul (reducedScale_dvd k)
      (Chebyshev.choose_dvd_lcmUpto (show k ≤ 2 * k by omega))
  have hd := (Nat.factorization_prime_le_iff_dvd
    (Nat.mul_pos (reducedScale_pos k) (Nat.centralBinom_pos k)).ne'
    (pow_ne_zero 2 (Nat.lcmUpto_ne_zero (2 * k)))).mpr h p hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_lcmUpto _ hp, Nat.factorization_def _ hp] at hd
  exact hd

/-- 選んだ有限近似の分母を実効倍率で払うための必要条件。 -/
theorem fiveApprox_clearing_cost {m k : ℕ}
    (hd : ((3 * 9 ^ m : ℚ) * fiveApprox m).den ∣ reducedMultiplier k) :
    10 * m + 3 ≤ padicValNat 5 (reducedScale k) +
      Lib.Cosmic.Gap.pascalCarries 5 (2 * k) k ∧ 5 ^ (5 * m + 2) ≤ 2 * k := by
  have hp : Nat.Prime 5 := by decide
  have h := (Lib.NumberTheory.padicValNat_le_iff_dvd hp
    (show reducedMultiplier k ≠ 0 from (Nat.mul_pos (reducedScale_pos k)
      (Nat.centralBinom_pos k)).ne') _).mpr ((fiveApprox_den m).trans hd)
  rw [← reducedMultiplier_valuation k 5 hp]
  have hl := h.trans (reducedMultiplier_val_upper _ _ hp)
  have hs : 5 * m + 2 ≤ Nat.log 5 (2 * k) := by omega
  have hn : 2 * k ≠ 0 := by intro he; rw [he, Nat.log_zero_right] at hs; omega
  exact ⟨h, (Nat.pow_le_pow_right (by decide : 0 < 5) hs).trans (Nat.pow_log_le_self 5 hn)⟩

end DkMath.EulerGamma
