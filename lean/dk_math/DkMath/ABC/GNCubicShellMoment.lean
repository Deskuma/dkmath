/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.GNCubicShellCount
import DkMath.ABC.GNExcessEulerMajorant

/-! 実現した三次殻から b = 1 の区間上の指数モーメントへ。 -/
namespace DkMath.ABC

/-- 幾何級数に由来する定数。評価には 0 < t を仮定する。 -/
noncomputable def cubicShellMomentConstant (t : ℝ) : ℝ :=
  14 * (2 ^ t * (2 ^ t * 3 ^ t / (2 ^ t - 1)))

private theorem dyadic_sum_le (X : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ k ∈ GNExcessCubicRealizedLargeDyadicIndexSpace X,
      14 * (X + 1 : ℝ) ^ (2 / 3 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ) ^ t ≤
        cubicShellMomentConstant t * (X + 1 : ℝ) ^ (2 / 3 + 2 * t) := by
  let Y := 3 * (X + 1) ^ 2
  let L := Nat.log 2 Y
  let r := (2 : ℝ) ^ t
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) ht
  have hp (n : ℕ) : ((2 ^ n : ℕ) : ℝ) ^ t = r ^ n := by
    push_cast
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
  have he : r ^ L ≤ 3 ^ t * (X + 1 : ℝ) ^ (2 * t) := by
    have hy : 2 ^ L ≤ Y := Nat.pow_log_le_self _ (by unfold Y; positivity)
    rw [← hp]
    apply (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hy) ht.le).trans
    unfold Y
    push_cast
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hi : GNExcessCubicRealizedLargeDyadicIndexSpace X ⊆ Finset.range (L + 1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_log_iff_pow_le
      (by decide : 1 < 2) (by unfold Y; positivity : Y ≠ 0)).mpr
        (GNExcessCubicRealizedLargeDyadicIndexSpace_endpoint_bounds hk).2))
  apply (Finset.sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)).trans
  simp_rw [hp, pow_succ r, ← Finset.mul_sum, ← Finset.sum_mul, geom_sum_eq hr.ne']
  have hd : 0 < r - 1 := by linarith
  have hr0 : 0 < r := by linarith
  calc
    _ ≤ 14 * (X + 1 : ℝ) ^ (2 / 3 : ℝ) *
        ((3 ^ t * (X + 1 : ℝ) ^ (2 * t) * r) / (r - 1) * r) := by
      rw [pow_succ]
      gcongr
      exact (sub_le_self _ zero_le_one).trans (mul_le_mul_of_nonneg_right he hr0.le)
    _ = _ := by
      rw [Real.rpow_add (by positivity : (0 : ℝ) < X + 1)]
      unfold cubicShellMomentConstant r
      ring

/-- 補因子と平方商による殻評価の帰結。全重複部分ごとに一度だけ加算。 -/
theorem cubic_modulus_moment_le (X : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ m ∈ GNExcessCubicRealizedLargeModulusSpace X, (m : ℝ) ^ t ≤
      cubicShellMomentConstant t * (X + 1 : ℝ) ^ (2 / 3 + 2 * t) := by
  have hm : Set.MapsTo (Nat.log 2) (GNExcessCubicRealizedLargeModulusSpace X : Set ℕ)
      (GNExcessCubicRealizedLargeDyadicIndexSpace X : Set ℕ) :=
    fun _ h => Finset.mem_image_of_mem _ h
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply le_trans _ (dyadic_sum_le X ht)
  apply Finset.sum_le_sum
  intro k _
  let F := (GNExcessCubicRealizedLargeModulusSpace X).filter (fun m => Nat.log 2 m = k)
  have hsub : F ⊆ GNExcessCubicRealizedLargeModulusShell X (2 ^ k) := by
    intro m h
    obtain ⟨hm', rfl⟩ := Finset.mem_filter.mp h
    obtain ⟨hl, hu⟩ := GNExcessCubicRealizedLargeModulus_dyadic_bounds hm'
    rw [pow_succ, Nat.mul_comm] at hu
    exact mem_GNExcessCubicRealizedLargeModulusShell_iff.mpr ⟨hm', hl, hu⟩
  calc
    _ ≤ ∑ _m ∈ F, ((2 ^ (k + 1) : ℕ) : ℝ) ^ t := by
      apply Finset.sum_le_sum
      intro m h
      obtain ⟨hm', rfl⟩ := Finset.mem_filter.mp h
      exact Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (GNExcessCubicRealizedLargeModulus_dyadic_bounds hm').2.le) ht.le
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (cubicShellCount_le_two_thirds X _))
        (by positivity)

/-- 1/2 の既存 Euler 上界はそれ以下の指数でも使える。 -/
theorem GNExcessFiniteEulerDensity_le_half_of_le {Q : Finset ℕ} {p b X : ℕ} {t : ℝ}
    (hQ : ∀ q ∈ Q, Nat.Prime q) (ht : t ≤ 1 / 2) :
    GNExcessFiniteEulerDensity Q p b X t ≤ GNExcessHalfEulerConstant p := by
  apply le_trans _ (GNExcessFiniteEulerDensity_half_le (p := p) (b := b) (X := X) hQ)
  apply Finset.sum_le_sum
  intro e _
  have hm : 0 ≤ GNExcessActiveProfileMass Q e := by
    apply Finset.sum_nonneg
    intro q hq
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (hQ q hq).pos))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hm))
    (by positivity)

private theorem small_prime_loss (S : Finset ℕ) :
    (S.card : ℝ) * Real.log 2 ≤ 64 * Real.log 2 +
      (1 / 6 : ℝ) * ∑ q ∈ S, Real.log (q : ℝ) := by
  have hc : (S.filter (fun q => q < 64)).card ≤ 64 :=
    (Finset.card_le_card (show S.filter (fun q => q < 64) ⊆ Finset.range 64 from
      fun q h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)).trans_eq (Finset.card_range _)
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [← sub_le_iff_le_add, ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ S, if q < 64 then Real.log 2 else 0 := by
      apply Finset.sum_le_sum
      intro q _
      split_ifs with h
      · exact sub_le_self _ (mul_nonneg (by norm_num) (Real.log_natCast_nonneg q))
      · have hq : (2 : ℝ) ^ 6 ≤ q := by norm_num; exact_mod_cast le_of_not_gt h
        have hh := Real.log_le_log (by positivity) hq
        rw [Real.log_pow] at hh
        norm_num at hh
        linarith
    _ ≤ _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hl

/-- 一つのプロファイルの費用。64 未満の素数の寄与を絶対定数に移す。 -/
theorem cubic_profile_charge_sixth {Q : Finset ℕ} (hQ : ∀ q ∈ Q, Nat.Prime q)
    (e : ∀ q ∈ Q, ℕ) :
    ((2 ^ (GNExcessActivePrimeSet Q e).card : ℕ) : ℝ) *
        Real.exp ((1 / 6 : ℝ) * GNExcessActiveProfileMass Q e) ≤
      2 ^ 64 * (GNExcessJointDepthModulus Q e : ℝ) ^ (1 / 6 : ℝ) := by
  have hm : 0 < (GNExcessJointDepthModulus Q e : ℝ) :=
    Nat.cast_pos.mpr (GNExcessJointDepthModulus_pos hQ)
  push_cast
  rw [Real.rpow_def_of_pos hm, log_GNExcessJointDepthModulus_eq_support_add_excess hQ]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  unfold GNExcessActiveSupportMass
  push_cast
  linarith only [small_prime_loss (GNExcessActivePrimeSet Q e)]

/-- 大きい実現プロファイルの合計。m への単射により同じ m を再度加算しない。 -/
theorem cubic_boundary_sixth_le (X : ℕ) :
    GNExcessRealizedLargeBoundaryProfileSum (GNNonExceptionalIntervalPrimeFamily 3 1 X)
      3 1 X (1 / 6 : ℝ) ≤
      2 ^ 64 * (cubicShellMomentConstant (1 / 6) * (X + 1 : ℝ)) := by
  classical
  have h := cubic_modulus_moment_le X (by norm_num : (0 : ℝ) < 1 / 6)
  rw [show (2 / 3 + 2 * (1 / 6) : ℝ) = 1 by norm_num, Real.rpow_one] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ 64))
  have hq : ∀ q ∈ GNNonExceptionalIntervalPrimeFamily 3 1 X, Nat.Prime q :=
    fun _ hmem => GNNonExceptionalIntervalPrimeFamily_prime hmem
  rw [GNExcessCubicRealizedLargeModulusSpace,
    Finset.sum_image (GNExcessJointDepthModulus_injective hq).injOn, Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => cubic_profile_charge_sixth hq e

/-- 全入力で数える区間の指数モーメント。指数 1/6 では一様な線形上界。 -/
theorem cubic_excess_sixth_linear (X : ℕ) :
    ∑ a ∈ Finset.Icc 0 X, Real.exp ((1 / 6 : ℝ) * GNValuationExcess 3 a 1) ≤
      (2 * GNExcessHalfEulerConstant 3 + 2 ^ 64 * cubicShellMomentConstant (1 / 6)) *
        (X + 1 : ℝ) := by
  calc
    _ = ∑ a ∈ Finset.Icc 0 X, Real.exp ((1 / 6 : ℝ) *
        GNExcessMassAt (GNNonExceptionalIntervalPrimeFamily 3 1 X) 3 1 a) := by
      exact Finset.sum_congr rfl fun _ ha => by rw [cubic_interval_mass_eq_valuationExcess ha]
    _ ≤ _ := by
      apply (exp_GNExcessMassAt_sum_le_finiteEuler_add_realizedLarge_cubic
        (X := X) (t := 1 / 6)).trans
      rw [add_mul, mul_right_comm 2 (GNExcessHalfEulerConstant 3),
        mul_assoc ((2 : ℝ) ^ 64)]
      exact add_le_add (mul_le_mul_of_nonneg_left (GNExcessFiniteEulerDensity_le_half_of_le
        (fun _ hq => GNNonExceptionalIntervalPrimeFamily_prime hq) (by norm_num)) (by positivity))
        (cubic_boundary_sixth_le X)

/-- LUNA-022 の B(k) に殻評価を代入する。指数 3/8 で得た上界は超線形。 -/
theorem cubic_excess_three_eighths_le (X : ℕ) :
    ∑ a ∈ Finset.Icc 0 X, Real.exp ((3 / 8 : ℝ) * GNValuationExcess 3 a 1) ≤
      2 * (X + 1 : ℝ) * GNExcessHalfEulerConstant 3 +
        cubicShellMomentConstant (3 / 8) * (X + 1 : ℝ) ^ (17 / 12 : ℝ) := by
  have h := exp_GNExcessMassAt_sum_cubic_three_eighths_le_of_dyadicShellCardBounds
    (X := X) (fun _ => 14 * (X + 1 : ℝ) ^ (2 / 3 : ℝ))
    (fun _ _ => cubicShellCount_le_two_thirds X _)
  have hd := dyadic_sum_le X (by norm_num : (0 : ℝ) < 3 / 8)
  rw [show (2 / 3 + 2 * (3 / 8) : ℝ) = 17 / 12 by norm_num] at hd
  apply le_trans _ (h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (GNExcessFiniteEulerDensity_le_half_of_le
      (fun _ hq => GNNonExceptionalIntervalPrimeFamily_prime hq) (by norm_num))
    (by positivity)) hd))
  exact le_of_eq (Finset.sum_congr rfl fun _ ha => by rw [cubic_interval_mass_eq_valuationExcess ha])

/-- 閾値との等号を含めるため、狭義版の bad set を使わず有限和を直接比較する。 -/
theorem cubic_excess_card_le_of_moment (X : ℕ) (h : ℝ) {t B : ℝ} (ht : 0 < t)
    (hm : ∑ a ∈ Finset.Icc 0 X, Real.exp (t * GNValuationExcess 3 a 1) ≤ B) :
    (((Finset.Icc 0 X).filter fun a => h ≤ GNValuationExcess 3 a 1).card : ℝ) ≤
      B * Real.exp (-(t * h)) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  let S := (Finset.Icc 0 X).filter (fun a => h ≤ GNValuationExcess 3 a 1)
  calc
    _ = ∑ _a ∈ S, Real.exp (t * h) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ S, Real.exp (t * GNValuationExcess 3 a 1) := by
      apply Finset.sum_le_sum
      intro a ha
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp ha).2 ht.le)
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => (Real.exp_pos _).le)).trans hm

theorem cubic_excess_card_sixth (X : ℕ) (h : ℝ) :
    (((Finset.Icc 0 X).filter fun a => h ≤ GNValuationExcess 3 a 1).card : ℝ) ≤
      (2 * GNExcessHalfEulerConstant 3 + 2 ^ 64 * cubicShellMomentConstant (1 / 6)) *
        (X + 1 : ℝ) * Real.exp (-((1 / 6 : ℝ) * h)) :=
  cubic_excess_card_le_of_moment X h (by norm_num : (0 : ℝ) < 1 / 6) (cubic_excess_sixth_linear X)

end DkMath.ABC
