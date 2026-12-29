/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.EulerGamma.Criterion

#print "file: DkMath.EulerGamma.EffectiveScale"

/-! # 素因子に展開した Sondow 線形形式の実効分母

整数積 S を生成せず、各素数の指数を有限和から求める。
-/
namespace DkMath.EulerGamma
open Nat Real Filter Topology

def primeExponent (n p : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range (min (k - 1) (n - k) + 1),
    ∑ j ∈ Finset.Icc (i + 1) (n - i),
      (2 * (lcmUpto (2 * n) / j) * n.choose i ^ 2) * (n + k).factorization p

theorem factorization_sondowProduct (n p : ℕ) :
    (sondowProduct n).factorization p = primeExponent n p := by
  unfold sondowProduct primeExponent
  rw [factorization_prod_apply]
  · apply Finset.sum_congr rfl
    intro k hk
    have hp : n + k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    rw [factorization_prod_apply]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [factorization_prod_apply]
      · simp only [factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      · exact fun _ _ => pow_ne_zero _ hp
    · exact fun _ _ => Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hp
  · intro k hk
    have hp : n + k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    exact Finset.prod_ne_zero_iff.mpr fun _ _ =>
      Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hp

theorem primeExponent_zero {n p : ℕ} (hp : 2 * n < p) :
    primeExponent n p = 0 := by
  unfold primeExponent
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  have hn : n + k ≠ 0 := by omega
  have hnd : ¬ p ∣ n + k := fun hd => by
    have := Nat.le_of_dvd (by omega : 0 < n + k) hd
    omega
  have h : (n + k).factorization p = 0 := by
    by_cases hprime : p.Prime
    · rw [factorization_def _ hprime, multiplicity_eq_zero_of_not_dvd hnd]
    · exact factorization_eq_zero_of_not_prime _ hprime
  simp [h]

def primeCoefficient (n p : ℕ) : ℚ :=
  (primeExponent n p : ℚ) / lcmUpto (2 * n)

def reducedScale (n : ℕ) : ℕ :=
  (harmonicForm n).den.lcm ((Finset.range (2 * n + 1)).lcm fun p => (primeCoefficient n p).den)

theorem reducedScale_pos (n : ℕ) : 0 < reducedScale n :=
  Nat.pos_of_ne_zero (Nat.lcm_ne_zero (harmonicForm n).den_ne_zero
    (Finset.lcm_ne_zero_iff.mpr fun p _ => (primeCoefficient n p).den_ne_zero))

theorem primeCoefficient_den_dvd (n p : ℕ) :
    (primeCoefficient n p).den ∣ lcmUpto (2 * n) := by
  apply den_dvd_of_cast_mul (lcmUpto_pos _) (z := primeExponent n p)
  rw [primeCoefficient, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Int.cast_natCast]
  have hd : (lcmUpto (2 * n) : ℝ) ≠ 0 := by exact_mod_cast lcmUpto_ne_zero _
  field_simp

theorem reducedScale_dvd (n : ℕ) : reducedScale n ∣ lcmUpto (2 * n) := by
  obtain ⟨z, hz⟩ := harmonicForm_integral n
  exact Nat.lcm_dvd (den_dvd_of_cast_mul (lcmUpto_pos _) hz)
    (Finset.lcm_dvd fun p _ => primeCoefficient_den_dvd n p)

theorem reducedScale_minimal (n d : ℕ) :
    reducedScale n ∣ d ↔ (harmonicForm n).den ∣ d ∧
      ∀ p ∈ Finset.range (2 * n + 1), (primeCoefficient n p).den ∣ d := by
  rw [reducedScale, Nat.lcm_dvd_iff, Finset.lcm_dvd_iff]

theorem prime_log_form (n : ℕ) :
    Real.log (sondowProduct n : ℝ) / lcmUpto (2 * n) =
      ∑ p ∈ Finset.range (2 * n + 1), (primeCoefficient n p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  unfold Finsupp.sum
  rw [Finset.sum_div]
  have hsubset : (sondowProduct n).factorization.support ⊆ Finset.range (2 * n + 1) := by
    intro p hp
    have hn := Finsupp.mem_support_iff.mp hp
    rw [factorization_sondowProduct] at hn
    exact Finset.mem_range.mpr (by by_contra! h; exact hn (primeExponent_zero (by omega)))
  rw [Finset.sum_subset hsubset]
  · apply Finset.sum_congr rfl
    intro p _
    rw [primeCoefficient, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, factorization_sondowProduct]
    ring
  · intro p _ hp
    rw [Finsupp.notMem_support_iff.mp hp]
    simp

/-- 各係数を整数化する自然数の指数。 -/
def reducedExponent (n p : ℕ) : ℕ :=
  (reducedScale n / (primeCoefficient n p).den) * (primeCoefficient n p).num.natAbs

theorem reducedExponent_spec (n p : ℕ) (hp : p ∈ Finset.range (2 * n + 1)) :
    (reducedExponent n p : ℝ) = reducedScale n * (primeCoefficient n p : ℝ) := by
  have hd := ((reducedScale_minimal n (reducedScale n)).mp dvd_rfl).2 p hp
  have hn : 0 ≤ primeCoefficient n p := by unfold primeCoefficient; positivity
  have he : ((primeCoefficient n p).num.natAbs : ℝ) = (primeCoefficient n p).num := by
    exact (Int.cast_natCast _).symm.trans (congrArg (fun z : ℤ => (z : ℝ))
      (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hn)))
  rw [reducedExponent, Nat.cast_mul, Nat.cast_div_charZero hd, he, Rat.cast_def]
  ring

noncomputable def reducedLog (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (2 * n + 1), (reducedExponent n p : ℝ) * Real.log p

theorem reducedLog_spec (n : ℕ) :
    reducedLog n = reducedScale n * (Real.log (sondowProduct n) / lcmUpto (2 * n)) := by
  rw [prime_log_form, Finset.mul_sum, reducedLog]
  apply Finset.sum_congr rfl
  intro p hp
  rw [reducedExponent_spec n p hp, mul_assoc]

noncomputable def reducedScaled (n : ℕ) : ℝ := (reducedScale n : ℝ) * sondow n

theorem reducedScaled_bounds {n : ℕ} (hn : 0 < n) :
    0 < reducedScaled n ∧ reducedScaled n ≤ scaled n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hi := (sondow_bounds m).1
  exact ⟨mul_pos (by exact_mod_cast reducedScale_pos (m + 1)) hi,
    mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_of_dvd (lcmUpto_pos _) (reducedScale_dvd (m + 1))) hi.le⟩

theorem reducedScaled_tendsto : Tendsto reducedScaled atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds scaled_tendsto
    ((eventually_gt_atTop 0).mono fun _ hn => (reducedScaled_bounds hn).1.le)
    ((eventually_gt_atTop 0).mono fun _ hn => (reducedScaled_bounds hn).2)

def reducedMultiplier (n : ℕ) : ℕ := reducedScale n * n.centralBinom

theorem reduced_form {n : ℕ} (h : SondowIdentity n) :
    ∃ z : ℤ, reducedScaled n = (reducedMultiplier n : ℝ) * eulerMascheroniConstant +
      reducedLog n - z := by
  obtain ⟨z, hz⟩ := cast_mul_integer ((reducedScale_minimal n (reducedScale n)).mp dvd_rfl).1
  refine ⟨z, ?_⟩
  rw [reducedScaled, h, mul_sub, mul_add, hz, ← reducedLog_spec,
    reducedMultiplier, Nat.cast_mul, mul_assoc]

/-- 実効分母を使うと、同じ判定からさらに強い候補分母の制約が得られる。 -/
theorem reduced_fract_iff_of_lt_one {n : ℕ} (h : SondowIdentity n) (hn : 0 < n)
    (hs : reducedScaled n < 1)
    {r : ℚ} (hr : (r : ℝ) = eulerMascheroniConstant) :
    Int.fract (reducedLog n) = reducedScaled n ↔ r.den ∣ reducedMultiplier n := by
  obtain ⟨z, hz⟩ := reduced_form h
  have hp : 0 < reducedMultiplier n := Nat.mul_pos (reducedScale_pos n) (centralBinom_pos n)
  constructor
  · intro he
    rw [hz, Int.fract] at he
    apply den_dvd_of_cast_mul hp (z := z - ⌊reducedLog n⌋)
    rw [hr, Int.cast_sub]
    linarith
  · intro hd
    obtain ⟨w, hw⟩ := cast_mul_integer hd
    rw [hr] at hw
    rw [hw, add_comm] at hz
    have hb := reducedScaled_bounds hn
    calc
      _ = Int.fract (reducedScaled n) := by
        rw [hz, Int.fract_sub_intCast, Int.fract_add_intCast]
      _ = _ := Int.fract_eq_self.mpr ⟨hb.1.le, hs⟩

theorem reduced_fract_iff {n : ℕ} (h : SondowIdentity n) (hn : 256 ≤ n)
    {r : ℚ} (hr : (r : ℝ) = eulerMascheroniConstant) :
    Int.fract (reducedLog n) = reducedScaled n ↔ r.den ∣ reducedMultiplier n :=
  reduced_fract_iff_of_lt_one h (by omega)
    ((reducedScaled_bounds (by omega)).2.trans_lt (scaled_mem hn).2) hr

theorem reducedMultiplier_dvd (n : ℕ) : reducedMultiplier n ∣ multiplier n :=
  Nat.mul_dvd_mul_right (reducedScale_dvd n) (centralBinom n)

theorem reducedScale_valuation (n p : ℕ) (hp : p.Prime) :
    padicValNat p (reducedScale n) =
      max (padicValNat p (harmonicForm n).den)
        ((Finset.range (2 * n + 1)).sup fun q => padicValNat p (primeCoefficient n q).den) := by
  rw [Nat.padicValNat_def]
  rw [← factorization_def _ hp, reducedScale, factorization_lcm (harmonicForm n).den_ne_zero
    (Finset.lcm_ne_zero_iff.mpr fun q _ => (primeCoefficient n q).den_ne_zero), Finsupp.sup_apply,
    Finset.factorization_lcm (fun q _ => (primeCoefficient n q).den_ne_zero)]
  simp only [factorization_def _ hp]
  simp only [Nat.padicValNat_def]

theorem reducedMultiplier_valuation (n p : ℕ) (hp : p.Prime) :
    padicValNat p (reducedMultiplier n) =
      padicValNat p (reducedScale n) + Lib.Cosmic.Gap.pascalCarries p (2 * n) n := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, reducedMultiplier,
    Nat.multiplicity_mul (reducedScale_pos n).ne' (centralBinom_pos n).ne',
    Lib.Cosmic.Gap.pascalCarries_eq hp (by omega)]
  rw [Nat.centralBinom_eq_two_mul_choose]
  simp only [Nat.padicValNat_def]

theorem reduced_fract_iff_carries {n : ℕ} (h : SondowIdentity n) (hn : 256 ≤ n)
    {r : ℚ} (hr : (r : ℝ) = eulerMascheroniConstant) :
    Int.fract (reducedLog n) = reducedScaled n ↔
      ∀ p : ℕ, p.Prime → padicValNat p r.den ≤
        padicValNat p (reducedScale n) + Lib.Cosmic.Gap.pascalCarries p (2 * n) n := by
  rw [reduced_fract_iff h hn hr,
    ← factorization_prime_le_iff_dvd r.den_ne_zero
      (show reducedMultiplier n ≠ 0 from (Nat.mul_pos (reducedScale_pos n) (centralBinom_pos n)).ne')]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [factorization_def _ hp, factorization_def _ hp]
  have hval := reducedMultiplier_valuation n p hp
  rw [Nat.padicValNat_def] at hval
  rw [hval]
  simp only [Nat.padicValNat_def]

end DkMath.EulerGamma
