/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.FareyEscape

#print "file: DkMath.EulerGamma.SecondCorrection"

/-! # 調和誤差の第二補正と Farey 窓の再開 -/
namespace DkMath.EulerGamma
open Real Filter Topology Analysis Analysis.DkReal Lib.NumberTheory Lib.NumberTheory.FareyWindow
open intervalIntegral Set
local notation "γ" => eulerMascheroniConstant

set_option maxHeartbeats 1000000 in
-- The pointwise kernel comparison is integrated against two rational bounds.
/-- 台形補正の後には t(1-t) が残る。積分値 1/6 が第二補正の係数を決める。 -/
theorem local_second_bounds {x : ℝ} (hx : 0 < x) :
    1 / (6 * x * (x + 1) * (x + 1)) ≤ localGap x - 1 / (2 * x * (x + 1)) ∧
    localGap x - 1 / (2 * x * (x + 1)) ≤ 1 / (6 * x * (x + 1) * x) := by
  let f := fun c t : ℝ => t * (1 - t) / (x * (x + 1) * c)
  have hf (c : ℝ) (hc : 0 < c) :
      (∫ t in (0 : ℝ)..1, f c t) = 1 / (6 * x * (x + 1) * c) := by
    unfold f
    simp_rw [mul_sub, mul_one, ← sq]
    rw [integral_div, integral_sub
      (by exact continuous_id.intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ => t ^ 2) by fun_prop).intervalIntegrable _ _),
      integral_id, integral_pow]
    norm_num
    field_simp
  have he : localGap x - 1 / (2 * x * (x + 1)) =
      ∫ t in (0 : ℝ)..1, f (x + t) t := by
    have hdivcont : Continuous (fun t : ℝ => t / (x * (x + 1))) := by
      fun_prop
    rw [localGap_integral hx,
      show 1 / (2 * x * (x + 1)) =
        ∫ t in (0 : ℝ)..1, t / (x * (x + 1)) by
          rw [integral_div, integral_id]
          field_simp
          ring,
      ← integral_sub ((continuous_kernel hx).intervalIntegrable_of_Icc zero_le_one)
        (hdivcont.intervalIntegrable _ _)]
    apply integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hxt : 0 < x + t := add_pos_of_pos_of_nonneg hx ht.1
    unfold f kernel
    field_simp
    ring
  have hi : IntervalIntegrable (fun t => f (x + t) t) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    unfold f
    have hnum : ContinuousOn (fun t : ℝ => t * (1 - t)) (Icc 0 1) := by
      exact continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
    have hden : ContinuousOn
        (fun t : ℝ => x * (x + 1) * (x + t)) (Icc 0 1) := by
      exact continuousOn_const.mul (continuousOn_const.add continuousOn_id)
    exact hnum.div hden fun t ht => by
      have hxt : 0 < x + t := add_pos_of_pos_of_nonneg hx ht.1
      positivity
  have hc (c : ℝ) : IntervalIntegrable (f c) MeasureTheory.volume 0 1 :=
    (show Continuous (f c) by unfold f; fun_prop).intervalIntegrable _ _
  rw [he, ← hf _ (by positivity), ← hf _ (by positivity)]
  constructor
  · apply integral_mono_on zero_le_one (hc _) hi
    intro t ht
    have hnum : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have hden : 0 < x * (x + 1) * (x + t) :=
      mul_pos (mul_pos hx (by linarith)) (add_pos_of_pos_of_nonneg hx ht.1)
    exact div_le_div_of_nonneg_left hnum hden
      (by gcongr; exact ht.2)
  · apply integral_mono_on zero_le_one hi (hc _)
    intro t ht
    have hnum : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    exact div_le_div_of_nonneg_left hnum (by positivity)
      (by gcongr; exact le_add_of_nonneg_right ht.1)

private noncomputable def corr (x : ℝ) := 1 / (12 * x * (x + 1))

private theorem corr_sub {x : ℝ} (hx : 0 < x) :
    corr x - corr (x + 1) = 1 / (6 * x * (x + 1) * (x + 1 + 1)) := by
  unfold corr
  field_simp
  ring

private theorem corr_tendsto : Tendsto (fun n : ℕ => corr (n + 1)) atTop (𝓝 0) := by
  have h := tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop ((h.const_mul_atTop (by norm_num : (0 : ℝ) < 12)).atTop_mul_atTop₀
    (tendsto_atTop_add_const_right _ _ h))

/-- 観測 x = N+2。第一補正後の幅を O(x⁻³) に縮める。 -/
theorem tail_second_bounds (N : ℕ) :
    let x := (N : ℝ) + 1 + 1
    1 / (12 * x * (x + 1)) ≤ tail (N + 1) - 1 / (2 * x) ∧
    tail (N + 1) - 1 / (2 * x) ≤ 1 / (12 * (N + 1 : ℝ) * x) := by
  let f := fun n : ℕ => tail (n + 1) - 1 / (2 * ((n : ℝ) + 1 + 1))
  have ht : Tendsto f atTop (𝓝 0) := by
    have h := tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    have ht' : Tendsto (fun n : ℕ => 1 / (2 * ((n : ℝ) + 1 + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_atTop_add_const_right _ _ h).const_mul_atTop
        (by norm_num))
    simpa only [sub_zero] using! (tail_tendsto.comp (tendsto_add_atTop_nat 1)).sub ht'
  have hd (n : ℕ) : corr (n + 1 + 1) - corr (n + 1 + 1 + 1) ≤ f n - f (n + 1) ∧
      f n - f (n + 1) ≤ corr (n + 1) - corr (n + 1 + 1) := by
    have h := local_second_bounds (x := (n : ℝ) + 1 + 1) (by positivity)
    have he := tail_step (n + 1)
    simp only [f, Nat.cast_succ] at he ⊢
    rw [corr_sub (by positivity), corr_sub (by positivity)]
    have hh (x : ℝ) (hx : 0 < x) :
        1 / (2 * x) - 1 / (2 * (x + 1)) = 1 / (2 * x * (x + 1)) := by field_simp; ring
    have hs := hh ((n : ℝ) + 1 + 1) (by positivity)
    constructor
    · refine le_trans (b := 1 / (6 * ((n : ℝ) + 1 + 1) * (n + 1 + 1 + 1) * (n + 1 + 1 + 1))) ?_
        (by linarith [h.1])
      gcongr
      linarith
    · refine le_trans (b := 1 / (6 * ((n : ℝ) + 1 + 1) * (n + 1 + 1 + 1) * (n + 1 + 1)))
        (by linarith [h.2]) ?_
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      ring_nf
      linarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]
  have hl : Antitone (fun n : ℕ => f n - corr ((n : ℝ) + 1 + 1)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [Nat.cast_succ]
    linarith [(hd n).1]
  have hu : Monotone (fun n : ℕ => f n - corr ((n : ℝ) + 1)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Nat.cast_succ]
    linarith [(hd n).2]
  have hc := corr_tendsto.comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_one] at hc
  exact ⟨sub_nonneg.mp (hl.le_of_tendsto (by simpa using ht.sub hc) N),
    sub_nonpos.mp (hu.ge_of_tendsto (by simpa using ht.sub corr_tendsto) N)⟩


/-- 同じ 2048 の調和和を再利用し、第二補正で幅を 6·10⁻⁹ にする。 -/
def corrected2048 : GapInterval :=
  ⟨577215662 / 1000000000, 577215668 / 1000000000, by norm_num⟩

set_option maxRecDepth 16384 in
theorem gamma_mem_corrected2048 :
    γ ∈ Icc (corrected2048.lo : ℝ) (corrected2048.hi : ℝ) := by
  have hh : 820159049056 / 100000000000 < harmonic 2047 ∧
      harmonic 2047 < 820159049057 / 100000000000 := by decide +kernel
  have hl := (Rat.cast_lt (K := ℝ)).mpr hh.1
  have hu := (Rat.cast_lt (K := ℝ)).mpr hh.2
  push_cast at hl hu
  have ht := tail_second_bounds 2046
  norm_num [tail, eulerMascheroniSeq] at ht
  have he : log 2048 = 11 * log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, log_pow]
    norm_num
  norm_num [corrected2048, Set.mem_Icc]
  constructor <;> linarith [ht.1, ht.2, log_two_gt_d9, log_two_lt_d9]

def gammaFarey21427 : FareyWindow :=
  ⟨9333, 16169, 3035, 5258, by decide, by decide, by decide⟩

theorem corrected2048_resume :
    follow corrected2048 gammaFarey4468 6 = some gammaFarey21427 := by decide +kernel

theorem gamma_inside_21427 : gammaFarey21427.Inside γ :=
  follow_inside gamma_mem_corrected2048 gamma_inside_4468 corrected2048_resume

theorem gamma_denominator_lower_21427 {q : ℕ} (hq : 0 < q) (hm : IntegerMultiple q γ) :
    21427 ≤ q :=
  gammaFarey21427.denominator_lower γ hq gamma_inside_21427 hm

theorem corrected2048_pending : follow corrected2048 gammaFarey4468 7 = none := by
  decide +kernel

/-- Catalan の因子 k+1 と互いに素な素数冪を桁上がりから追加する。
実効倍率を数値展開せずに整数化を証明できる。 -/
theorem integerMultiple_of_extra_carries {k p r : ℕ} {x : ℝ} (hp : p.Prime)
    (hc : Nat.Coprime (p ^ r) (k + 1))
    (hv : r ≤ Lib.Cosmic.Gap.pascalCarries p (2 * k) k)
    (hm : IntegerMultiple (p ^ r * (k + 1)) x) : IntegerMultiple (reducedMultiplier k) x := by
  have hd : p ^ r ∣ Nat.centralBinom k := by
    rw [Lib.Cosmic.Gap.pascalCarries_eq hp (show k ≤ 2 * k by omega)] at hv
    exact (padicValNat_le_iff_dvd hp (Nat.centralBinom_pos k).ne' r).mp hv
  exact integerMultiple_of_dvd (dvd_mul_of_dvd_right
    (hc.mul_dvd_of_dvd_of_dvd hd (Nat.succ_dvd_centralBinom k)) (reducedScale k)) hm

/-- 第 24 窓の媒介分数は旧区間に含まれ、k = 1116 の実効倍率で整数化する。
一手前の 4073 の付値超過だけでは、この候補を排除できない。 -/
theorem old_candidate_returns :
    (2579 / 4468 : ℝ) ∈ Icc (observation2048.lo : ℝ) (observation2048.hi : ℝ) ∧
    IntegerMultiple (reducedMultiplier 1116) (2579 / 4468) ∧
    γ < 2579 / 4468 := by
  refine ⟨by norm_num [Set.mem_Icc, observation2048, observation1024, observation512], ?_, ?_⟩
  · refine integerMultiple_of_extra_carries (k := 1116) (r := 2) Nat.prime_two
      (by decide +kernel) (by decide +kernel) ?_
    exact ⟨2579, by norm_num⟩
  · have h := gamma_mem_corrected2048.2
    norm_num [corrected2048] at h
    linarith


theorem gamma_small_nondivisor_corrected {M : ℕ} (hm : 8 ≤ M) (hu : 2 * M < 21427 ^ 2) :
    ∃ n, let S := gammaMediantDen n
         M < 2 * S ^ 2 ∧ S ^ 2 < 8 * M ∧ S < M ∧ ¬ S ∣ M := by
  obtain ⟨n, hn⟩ := gamma_reaches_bound (fun _ => gamma_denominator_lower_21427)
  exact FareyState.small_nondivisor gammaInterval hm
    ⟨n, hu.trans_le (Nat.pow_le_pow_left hn 2)⟩

/-- 一つの観測区間を複数の倍率に再利用する。 -/
theorem reduced_gap_of_corrected {k M : ℕ} (hk : 0 < k) (hm : reducedMultiplier k = M)
    (z : ℤ) (δ : ℝ)
    (hl : (z : ℝ) + δ < M * (corrected2048.lo : ℝ))
    (hu : (M : ℝ) * corrected2048.hi < (z : ℝ) + 1 - δ) :
    δ < |Int.fract (reducedLog k) - reducedScaled k| := by
  apply reduced_gap_lower hk z
  · rw [hm]
    exact hl.trans_le (mul_le_mul_of_nonneg_left gamma_mem_corrected2048.1 (by positivity))
  · rw [hm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left gamma_mem_corrected2048.2 (by positivity)) hu

theorem reduced_gap_four :
    1 / 4 < |Int.fract (reducedLog 4) - reducedScaled 4| := by
  apply reduced_gap_of_corrected (M := 58800) (by decide) (by decide +kernel) 33940
  all_goals norm_num [corrected2048]

theorem reduced_gap_six :
    1 / 3 < |Int.fract (reducedLog 6) - reducedScaled 6| := by
  apply reduced_gap_of_corrected (M := 25613280) (by decide) (by decide +kernel) 14784386
  all_goals norm_num [corrected2048]

theorem reduced_gap_seven :
    1 / 100 < |Int.fract (reducedLog 7) - reducedScaled 7| := by
  apply reduced_gap_of_corrected (M := 112432320) (by decide) (by decide +kernel) 64897696
  all_goals norm_num [corrected2048]

theorem reduced_mismatch_through_seven {k : ℕ} (hk : 0 < k) (hu : k ≤ 7) :
    Int.fract (reducedLog k) ≠ reducedScaled k := by
  interval_cases k
  · exact reduced_mismatch_of_small_multiplier (by decide) (by decide +kernel)
  · exact reduced_mismatch_of_small_multiplier (by decide) (by decide +kernel)
  · exact reduced_mismatch_of_small_multiplier (by decide) (by decide +kernel)
  · exact sub_ne_zero.mp (abs_pos.mp (lt_trans (by norm_num) reduced_gap_four))
  · exact sub_ne_zero.mp (abs_pos.mp (lt_trans (by norm_num) reduced_gap_five))
  · exact sub_ne_zero.mp (abs_pos.mp (lt_trans (by norm_num) reduced_gap_six))
  · exact sub_ne_zero.mp (abs_pos.mp (lt_trans (by norm_num) reduced_gap_seven))

end DkMath.EulerGamma
