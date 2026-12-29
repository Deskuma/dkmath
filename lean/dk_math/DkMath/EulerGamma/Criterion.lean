/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.EulerGamma.Sondow
import DkMath.EulerGamma.Denominator
import Mathlib.NumberTheory.Real.Irrational

#print "file: DkMath.EulerGamma.Criterion"

/-! # Sondow の有理性判定の算術部分

J. Sondow, Criteria for Irrationality of Euler's Constant, arXiv:math/0209070,
式 (2)–(6)。積分と線形形式を結ぶ式 (5) は明示的な仮定とする。
-/
noncomputable section
namespace DkMath.EulerGamma
open Nat Real Filter

/-- 原論文の式 (3)。j は常に正で、D_{2n} を割る。 -/
def sondowProduct (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 n, ∏ i ∈ Finset.range (min (k - 1) (n - k) + 1),
    ∏ j ∈ Finset.Icc (i + 1) (n - i),
      (n + k) ^ (2 * (lcmUpto (2 * n) / j) * n.choose i ^ 2)

theorem sondowProduct_pos (n : ℕ) : 0 < sondowProduct n := by
  apply Finset.prod_pos
  intro k hk
  have := (Finset.mem_Icc.mp hk).1
  apply Finset.prod_pos
  intro i _
  exact Finset.prod_pos fun j _ => pow_pos (by omega) _

def harmonicForm (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) ^ 2 * harmonic (n + i)

/-- 左辺は積分、右辺には実際の整数積の対数と有限調和和が現れる。 -/
def SondowIdentity (n : ℕ) : Prop :=
  sondow n = n.centralBinom * eulerMascheroniConstant +
    Real.log (sondowProduct n) / lcmUpto (2 * n) - harmonicForm n

theorem cast_mul_integer {a : ℚ} {d : ℕ} (h : a.den ∣ d) :
    ∃ z : ℤ, (d : ℝ) * a = z := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k * a.num, ?_⟩
  rw [Rat.cast_def a]
  push_cast
  have := a.den_pos
  field_simp

theorem harmonicForm_integral (n : ℕ) :
    ∃ z : ℤ, (lcmUpto (2 * n) : ℝ) * harmonicForm n = z := by
  have h (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      ∃ z : ℤ, (lcmUpto (2 * n) : ℝ) * harmonic (n + i) = z := by
    apply cast_mul_integer
    apply (harmonic_den_dvd_lcm _).trans
    apply Finset.lcm_dvd
    intro j hj
    have := Finset.mem_Icc.mp hj
    have := Finset.mem_range.mp hi
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  choose! z hz using h
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) ^ 2 * z i, ?_⟩
  rw [harmonicForm, Rat.cast_sum, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  push_cast
  rw [mul_left_comm, hz i hi]

def multiplier (n : ℕ) := lcmUpto (2 * n) * n.centralBinom

theorem multiplier_pos (n : ℕ) : 0 < multiplier n :=
  Nat.mul_pos (lcmUpto_pos _) (centralBinom_pos _)

theorem scaled_form {n : ℕ} (h : SondowIdentity n) :
    ∃ z : ℤ, scaled n = (multiplier n : ℝ) * eulerMascheroniConstant +
      Real.log (sondowProduct n) - z := by
  obtain ⟨z, hz⟩ := harmonicForm_integral n
  refine ⟨z, ?_⟩
  rw [scaled, h, mul_sub, mul_add, hz, mul_div_cancel₀ _ (by exact_mod_cast lcmUpto_ne_zero _),
    multiplier, Nat.cast_mul, mul_assoc]

/-- ただ一つの一致でも、式 (5) が成り立つ添字なら有理性が従う。 -/
theorem rational_of_fract_eq {n : ℕ} (h : SondowIdentity n)
    (he : Int.fract (Real.log (sondowProduct n)) = scaled n) :
    ¬ Irrational eulerMascheroniConstant := by
  obtain ⟨z, hz⟩ := scaled_form h
  rw [hz, Int.fract] at he
  intro hi
  have hm := multiplier_pos n
  apply (hi.natCast_mul hm.ne').ne_int (z - ⌊Real.log (sondowProduct n)⌋)
  push_cast
  linarith

theorem fract_eq_of_rational {n : ℕ} (h : SondowIdentity n)
    {r : ℚ} (hr : (r : ℝ) = eulerMascheroniConstant) (hd : r.den ∣ multiplier n)
    (hs : scaled n ∈ Set.Ico (0 : ℝ) 1) :
    Int.fract (Real.log (sondowProduct n)) = scaled n := by
  obtain ⟨z, hz⟩ := scaled_form h
  obtain ⟨w, hw⟩ := cast_mul_integer hd
  rw [hr] at hw
  rw [hw, add_comm] at hz
  calc
    _ = Int.fract (scaled n) := by rw [hz, Int.fract_sub_intCast, Int.fract_add_intCast]
    _ = _ := Int.fract_eq_self.mpr hs

theorem rational_iff_eventually_fract (h : ∀ n, 0 < n → SondowIdentity n) :
    ¬ Irrational eulerMascheroniConstant ↔
      ∀ᶠ n in atTop, Int.fract (Real.log (sondowProduct n)) = scaled n := by
  constructor
  · intro hr
    unfold Irrational at hr
    obtain ⟨r, hr⟩ := not_not.mp hr
    filter_upwards [eventually_ge_atTop r.den, scaled_tendsto.eventually (gt_mem_nhds zero_lt_one)]
      with n hn hs
    have hp := r.den_pos.trans_le hn
    apply fract_eq_of_rational (h n hp) hr _ ⟨(scaled_bounds hp).1.le, hs⟩
    exact dvd_mul_of_dvd_left (Finset.dvd_lcm (f := id)
      (Finset.mem_Icc.mpr ⟨r.den_pos, by omega⟩)) _
  · intro he
    obtain ⟨n, hn, hn'⟩ := (he.and (eventually_gt_atTop 0)).exists
    exact rational_of_fract_eq (h n hn') hn


theorem den_dvd_of_cast_mul {a : ℚ} {d : ℕ} (hd : 0 < d)
    {z : ℤ} (h : (d : ℝ) * a = z) : a.den ∣ d := by
  have he : a = Rat.divInt z d := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_divInt, Int.cast_natCast, eq_div_iff (by positivity), mul_comm, h]
  rw [he]
  exact_mod_cast Rat.den_dvd z d

/-- n ≥ 256 なら積分の上界だけで、整数部分が 0 と確定する。 -/
theorem scaled_mem {n : ℕ} (hn : 256 ≤ n) : scaled n ∈ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨hp, hl⟩ := scaled_bounds (n := n) (by omega)
  refine ⟨hp.le, hl.trans_lt ?_⟩
  rw [div_lt_iff₀ (by positivity), one_mul]
  have : (256 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- γ が有理数なら、候補分母の全素数における許容付値を桁上がりで記述できる。 -/
theorem fract_eq_iff_carries {n : ℕ} (hn : 256 ≤ n) (h : SondowIdentity n)
    {r : ℚ} (hr : (r : ℝ) = eulerMascheroniConstant) :
    Int.fract (Real.log (sondowProduct n)) = scaled n ↔
      ∀ p : ℕ, p.Prime → padicValNat p r.den ≤
        Nat.log p (2 * n) + Lib.Cosmic.Gap.pascalCarries p (2 * n) n := by
  have hd : r.den ∣ multiplier n ↔ ∀ p : ℕ, p.Prime →
      padicValNat p r.den ≤ Nat.log p (2 * n) + Lib.Cosmic.Gap.pascalCarries p (2 * n) n := by
    rw [← factorization_prime_le_iff_dvd r.den_ne_zero (multiplier_pos n).ne']
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    rw [factorization_def _ hp, factorization_def _ hp, multiplier]
    have hval := central_multiplier_valuation hp n
    rw [Nat.padicValNat_def] at hval
    rw [hval]
    simp only [Nat.padicValNat_def]
  rw [← hd]
  refine ⟨fun he => ?_, fun hdiv => fract_eq_of_rational h hr hdiv (scaled_mem hn)⟩
  obtain ⟨z, hz⟩ := scaled_form h
  rw [hz, Int.fract] at he
  apply den_dvd_of_cast_mul (multiplier_pos n) (z := z - ⌊Real.log (sondowProduct n)⌋)
  rw [hr, Int.cast_sub]
  linarith

/-- 判定に必要な未知の入力を、積分の評価式と小数部分の不一致に分離する。 -/
theorem irrational_iff_frequently_ne (h : ∀ n, 0 < n → SondowIdentity n) :
    Irrational eulerMascheroniConstant ↔
      ∃ᶠ n in atTop, Int.fract (Real.log (sondowProduct n)) ≠ scaled n := by
  simp only [Filter.Frequently, Ne, not_not, ← rational_iff_eventually_fract h]


/-- S_n の指数に含まれる自然数除算は割り切れる。正規化後の対数には D が残らない。 -/
theorem log_sondowProduct (n : ℕ) :
    Real.log (sondowProduct n) / lcmUpto (2 * n) =
      ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range (min (k - 1) (n - k) + 1),
        ∑ j ∈ Finset.Icc (i + 1) (n - i),
          2 * (n.choose i : ℝ) ^ 2 * Real.log ((n : ℝ) + k) / j := by
  have hd : 0 < (lcmUpto (2 * n) : ℝ) := by exact_mod_cast lcmUpto_pos _
  unfold sondowProduct
  rw [Nat.cast_prod, Real.log_prod, Finset.sum_div]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkp := (Finset.mem_Icc.mp hk).1
    have hp : 0 < n + k := by omega
    rw [Nat.cast_prod, Real.log_prod, Finset.sum_div]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.cast_prod, Real.log_prod, Finset.sum_div]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have h := Finset.mem_Icc.mp hj
        have hjp : 0 < j := by omega
        have hdiv : j ∣ lcmUpto (2 * n) :=
          Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hjp, by omega⟩)
        rw [Nat.cast_pow, Real.log_pow]
        push_cast
        rw [Nat.cast_div_charZero hdiv]
        field_simp
      · exact fun j _ => Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne')
    · exact fun i _ => Nat.cast_ne_zero.mpr
        (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ hp.ne')
  · intro k hk
    have hp := (Finset.mem_Icc.mp hk).1
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (by omega))

end DkMath.EulerGamma
