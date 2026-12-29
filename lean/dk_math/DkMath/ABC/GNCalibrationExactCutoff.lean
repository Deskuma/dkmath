/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.GNCalibrationDepthFrontier

/-! 深さ K での正確な分解。K は第一層を含む。支持集合の外では付値を用いない。 -/

namespace DkMath.ABC
open DkMath.CosmicFormulaBinom

/-- 各素数で最初の K 層まで実際に現れた質量。 -/
noncomputable def GNCalibrationShallowMass (T : Triple) (p K : ℕ) : ℝ :=
  ∑ q ∈ GNNonExceptionalSupport p T.a T.b,
    (min ((GN p T.a T.b).factorization q) K : ℕ) * Real.log (q : ℝ)

/-- 全素数が K 層に届くと仮定したときの過大計上分。 -/
noncomputable def GNCalibrationShallowSlack (T : Triple) (p K : ℕ) : ℝ :=
  (K : ℝ) * GNChannelSupportMass T p - GNCalibrationShallowMass T p K

private theorem support_log_nonneg {p a b q : ℕ} (h : q ∈ GNNonExceptionalSupport p a b) :
    0 ≤ Real.log (q : ℝ) := by
  have hp := (mem_support_factorization_iff.mp (Finset.mem_filter.mp h).1).2.1
  exact Real.log_nonneg (by exact_mod_cast hp.one_le)

/-- 有限和の順序を交換し、各素数で深さ K を超えた層を数える。 -/
theorem GNCalibrationDepthTail_eq_sum_truncated (T : Triple) (p K : ℕ) (hK : 1 ≤ K) :
    GNCalibrationDepthTail T p K =
      ∑ q ∈ GNNonExceptionalSupport p T.a T.b,
        (((GN p T.a T.b).factorization q - K : ℕ) : ℝ) * Real.log (q : ℝ) := by
  let G := GN p T.a T.b
  let s := ((Finset.range G).filter (fun k => 2 ≤ k)).filter (fun k => K < k)
  unfold GNCalibrationDepthTail GNNonExceptionalDepthMass GNNonExceptionalDepthSupport
  simp only [Finset.sum_filter (s := GNNonExceptionalSupport p T.a T.b)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  have hG : G ≠ 0 := (mem_support_factorization_iff.mp (Finset.mem_filter.mp hq).1).1
  have hset : s.filter (fun k => k ≤ G.factorization q) = Finset.Ioc K (G.factorization q) := by
    ext k
    simp only [s, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    have := Nat.factorization_lt q hG
    omega
  rw [← Finset.sum_filter, hset, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]

theorem GNChannelMass_eq_shallow_add_tail (T : Triple) (p K : ℕ) (hK : 1 ≤ K) :
    GNChannelMass T p = GNCalibrationShallowMass T p K + GNCalibrationDepthTail T p K := by
  rw [GNChannelMass_eq_sum_nonExceptionalLocalMass, GNCalibrationShallowMass,
    GNCalibrationDepthTail_eq_sum_truncated T p K hK, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [GNNonExceptionalLocalMass, ← add_mul, ← Nat.cast_add]
  congr 2
  omega

theorem GNCalibrationShallowSlack_eq_sum (T : Triple) (p K : ℕ) :
    GNCalibrationShallowSlack T p K =
      ∑ q ∈ GNNonExceptionalSupport p T.a T.b,
        ((K - (GN p T.a T.b).factorization q : ℕ) : ℝ) * Real.log (q : ℝ) := by
  rw [GNCalibrationShallowSlack, GNChannelSupportMass_eq_nonExceptionalSupportLogMass,
    GNNonExceptionalSupportLogMass, GNCalibrationShallowMass, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← sub_mul, ← Nat.cast_sub (min_le_right _ _)]
  congr 2
  omega

theorem GNCalibrationShallowMass_bounds (T : Triple) (p K : ℕ) :
    0 ≤ GNCalibrationShallowMass T p K ∧
      GNCalibrationShallowMass T p K ≤ (K : ℝ) * GNChannelSupportMass T p := by
  constructor
  · exact Finset.sum_nonneg fun _ hq => mul_nonneg (Nat.cast_nonneg _) (support_log_nonneg hq)
  · apply sub_nonneg.mp
    change 0 ≤ GNCalibrationShallowSlack T p K
    rw [GNCalibrationShallowSlack_eq_sum]
    exact Finset.sum_nonneg fun _ hq => mul_nonneg (Nat.cast_nonneg _) (support_log_nonneg hq)

theorem GNChannelMass_eq_cutoff_sub_slack (T : Triple) (p K : ℕ) (hK : 1 ≤ K) :
    GNChannelMass T p = (K : ℝ) * GNChannelSupportMass T p + GNCalibrationDepthTail T p K -
      GNCalibrationShallowSlack T p K := by
  rw [GNChannelMass_eq_shallow_add_tail T p K hK, GNCalibrationShallowSlack]
  ring

/-- 第一層では浅い部分が support 全体となり、過大計上が消える。 -/
theorem GNCalibration_cutoff_one (T : Triple) (p : ℕ) :
    GNCalibrationShallowMass T p 1 = GNChannelSupportMass T p ∧
    GNCalibrationDepthTail T p 1 = GNChannelDepthMass T p ∧
    GNCalibrationShallowSlack T p 1 = 0 := by
  have hs : GNCalibrationShallowMass T p 1 = GNChannelSupportMass T p := by
    rw [GNCalibrationShallowMass, GNChannelSupportMass_eq_nonExceptionalSupportLogMass,
      GNNonExceptionalSupportLogMass]
    apply Finset.sum_congr rfl
    intro q hq
    rw [min_eq_right (one_le_factorization_of_mem_support (Finset.mem_filter.mp hq).1),
      Nat.cast_one, one_mul]
  have hm := GNChannelMass_eq_shallow_add_tail T p 1 le_rfl
  rw [GNChannelMass, hs] at hm
  exact ⟨hs, (add_left_cancel hm).symm, by rw [GNCalibrationShallowSlack, hs]; simp⟩

theorem GNCalibrationDepthTail_nonneg (T : Triple) (p K : ℕ) :
    0 ≤ GNCalibrationDepthTail T p K := by
  apply Finset.sum_nonneg
  intro k _
  exact Finset.sum_nonneg fun _ hq => support_log_nonneg (Finset.mem_filter.mp hq).1

theorem GNCalibrationDepthTail_antitone (T : Triple) (p : ℕ) :
    Antitone (GNCalibrationDepthTail T p) := by
  intro i j hij
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨hs, h⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hs, hij.trans_lt h⟩
  · intro k _ _
    exact Finset.sum_nonneg fun _ hq => support_log_nonneg (Finset.mem_filter.mp hq).1

/-- 切断位置を一つ進めると、尾部からちょうど次の層が抜ける。 -/
theorem GNCalibrationDepthTail_step (T : Triple) (p K : ℕ) (hK : 1 ≤ K) :
    GNCalibrationDepthTail T p K = GNCalibrationDepthTail T p (K + 1) +
      GNNonExceptionalDepthMass p T.a T.b (K + 1) := by
  rw [GNCalibrationDepthTail_eq_sum_truncated T p K hK,
    GNCalibrationDepthTail_eq_sum_truncated T p (K + 1) (by omega),
    GNNonExceptionalDepthMass, GNNonExceptionalDepthSupport, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  generalize (GN p T.a T.b).factorization q = v
  split_ifs with h
  · rw [show v - K = v - (K + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  · rw [show v - K = 0 by omega, show v - (K + 1) = 0 by omega, add_zero]

/-- 一つの定数が同じ入力の浅層と尾部の和を抑える。 -/
theorem GNCalibrationBoundAt_iff_exact_cutoff (p K : ℕ) (hK : 1 ≤ K) (ε : ℝ) :
    GNCalibrationBoundAt p ε ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Triple, 0 < T.a → 0 < T.b →
        GNCalibrationShallowMass T p K + GNCalibrationDepthTail T p K ≤
          ((p - 1 : ℕ) : ℝ) * (1 + ε) * T.radLog + C := by
  simp only [GNCalibrationBoundAt, GNCalibrationResidual,
    GNChannelMass_eq_shallow_add_tail _ p K hK, sub_le_iff_le_add']

/-- 任意の固定切断に対し、三次の尾部だけで任意の定数を超える。 -/
theorem exists_cubic_tail_gt (K : ℕ) (hK : 1 ≤ K) (B : ℝ) :
    ∃ T : Triple, 0 < T.a ∧ 0 < T.b ∧ B < GNCalibrationDepthTail T 3 K := by
  have hlog : 0 < Real.log (7 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (B / Real.log 7)
  obtain ⟨T, ha, hb, h7, hdepth⟩ := exists_cubic_seven_depth (K + n)
  refine ⟨T, ha, hb, ?_⟩
  rw [GNCalibrationDepthTail_eq_sum_truncated T 3 K hK]
  have hval : n ≤ (GN 3 T.a T.b).factorization 7 - K := by
    have hdepth' : K + n + 1 ≤ (GN 3 T.a T.b).factorization 7 := by
      rw [Nat.factorization_def _ (by decide : Nat.Prime 7), ← Nat.padicValNat_def]
      exact hdepth
    omega
  apply lt_of_lt_of_le _ (Finset.single_le_sum
    (fun _ hq => mul_nonneg (Nat.cast_nonneg _) (support_log_nonneg hq)) h7)
  push_cast
  exact ((div_lt_iff₀ hlog).mp hn).trans_le
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hval) hlog.le)

end DkMath.ABC
