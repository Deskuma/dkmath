/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.FiveCorrection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # log(3/2) の Padé 型積分 -/

namespace DkMath.EulerGamma
open Filter Topology intervalIntegral

private noncomputable def padeKernel (t : ℝ) := (t - 2) * (3 - t) / t

noncomputable def logThreeHalvesPadeIntegral (n : ℕ) : ℝ :=
  ∫ t in (2 : ℝ)..3, padeKernel t ^ n / t

theorem logThreeHalvesPadeIntegral_eq (n : ℕ) :
    logThreeHalvesPadeIntegral n = ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n / (2 + x) ^ (n + 1) := by
  unfold logThreeHalvesPadeIntegral
  have he := integral_comp_add_right (f := fun t : ℝ => padeKernel t ^ n / t)
    (a := 0) (b := 1) 2
  norm_num at he
  rw [← he]
  apply integral_congr
  intro x _
  dsimp only [padeKernel]
  rw [show x + 2 - 2 = x by ring, show 3 - (x + 2) = 1 - x by ring, div_pow, mul_pow,
    div_div, pow_succ, add_comm x 2]

private theorem padeKernel_cont : ContinuousOn padeKernel (Set.Icc 2 3) := by
  unfold padeKernel
  apply ContinuousOn.div
  · exact (continuousOn_id.sub continuousOn_const).mul
      (continuousOn_const.sub continuousOn_id)
  · exact continuousOn_id
  intro t ht
  change t ≠ 0
  linarith [ht.1]

theorem logThreeHalvesPade_pos (n : ℕ) : 0 < logThreeHalvesPadeIntegral n := by
  apply intervalIntegral.integral_pos (by norm_num)
    ((padeKernel_cont.pow n).div continuousOn_id
      (fun t ht => by change t ≠ 0; linarith [ht.1]))
  · intro t ht
    change 0 ≤ padeKernel t ^ n / t
    by_cases hn : Even n
    · exact div_nonneg (hn.pow_nonneg _) (by linarith [ht.1])
    · have hnodd : Odd n := Nat.not_even_iff_odd.mp hn
      have hk : 0 ≤ padeKernel t := by
        unfold padeKernel
        exact div_nonneg (mul_nonneg (by linarith [ht.1]) (by linarith [ht.2]))
          (by linarith [ht.1])
      exact div_nonneg (pow_nonneg hk _) (by linarith [ht.1])
  · refine ⟨5 / 2, by constructor <;> norm_num, ?_⟩
    change 0 < padeKernel (5 / 2) ^ n / (5 / 2)
    have hp : 0 < padeKernel (5 / 2) := by norm_num [padeKernel]
    exact div_pos (pow_pos hp _) (by norm_num)

theorem padeKernel_le_sharp {t : ℝ} (ht : t ∈ Set.Icc (2 : ℝ) 3) :
    padeKernel t ≤ 5 - 2 * Real.sqrt 6 := by
  have hp : 0 < t := by linarith [ht.1]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  unfold padeKernel
  rw [div_le_iff₀ hp]
  nlinarith [sq_nonneg (t - Real.sqrt 6)]

theorem logThreeHalvesPade_bound (n : ℕ) :
    logThreeHalvesPadeIntegral n ≤ Real.log (3 / 2) * (5 - 2 * Real.sqrt 6) ^ n := by
  let q : ℝ := 5 - 2 * Real.sqrt 6
  have hi : ContinuousOn (fun t : ℝ => padeKernel t ^ n / t) (Set.Icc 2 3) :=
    (padeKernel_cont.pow n).div continuousOn_id
      (fun t ht => by change t ≠ 0; linarith [ht.1])
  have hj : ContinuousOn (fun t : ℝ => q ^ n * (1 / t)) (Set.Icc 2 3) :=
    continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun t ht => by change t ≠ 0; linarith [ht.1]))
  have hb := integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (2 : ℝ) ≤ 3)
    (hi.intervalIntegrable_of_Icc (by norm_num)) (hj.intervalIntegrable_of_Icc (by norm_num))
    (fun t ht => ?_)
  · rw [integral_const_mul, integral_one_div_of_pos (by norm_num) (by norm_num), mul_comm] at hb
    exact hb
  · rw [mul_one_div]
    apply div_le_div_of_nonneg_right _ (by linarith [ht.1])
    have h0 : 0 ≤ padeKernel t := by
      unfold padeKernel
      exact div_nonneg (mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])) (by linarith [ht.1])
    exact pow_le_pow_left₀ h0 (padeKernel_le_sharp ht) _

private noncomputable def padeSym (k : ℕ) (t : ℝ) := t ^ k + (6 / t) ^ k

private noncomputable def padeMoment (n k : ℕ) : ℝ :=
  ∫ t in (2 : ℝ)..3, padeKernel t ^ n * padeSym k t / t

private theorem padeMoment_cont (n k : ℕ) :
    ContinuousOn (fun t : ℝ => padeKernel t ^ n * padeSym k t / t) (Set.Icc 2 3) := by
  unfold padeSym
  have hn : ∀ t ∈ Set.Icc (2 : ℝ) 3, t ≠ 0 := fun t ht => by linarith [ht.1]
  exact ((padeKernel_cont.pow n).mul ((continuousOn_id.pow k).add
    ((continuousOn_const.div continuousOn_id hn).pow k))).div continuousOn_id hn

private theorem padeMoment_int (n k : ℕ) :
    IntervalIntegrable (fun t : ℝ => padeKernel t ^ n * padeSym k t / t)
      MeasureTheory.volume 2 3 :=
  (padeMoment_cont n k).intervalIntegrable_of_Icc (by norm_num)

private theorem padeI_int (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => padeKernel t ^ n / t) MeasureTheory.volume 2 3 :=
  ((padeKernel_cont.pow n).div continuousOn_id
    (fun t ht => by change t ≠ 0; linarith [ht.1]))
    |>.intervalIntegrable_of_Icc (by norm_num)

private theorem padeKernel_eq {t : ℝ} (ht : t ≠ 0) : padeKernel t = 5 - (t + 6 / t) := by
  unfold padeKernel
  field_simp
  ring

private theorem padeI_succ (n : ℕ) :
    logThreeHalvesPadeIntegral (n + 1) =
      5 * logThreeHalvesPadeIntegral n - padeMoment n 1 := by
  unfold logThreeHalvesPadeIntegral padeMoment
  rw [← integral_const_mul, ← integral_sub ((padeI_int n).const_mul _) (padeMoment_int n 1)]
  apply integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
  have ht0 : t ≠ 0 := by have := ht.1; positivity
  dsimp only
  rw [pow_succ, padeSym, pow_one, pow_one]
  nth_rewrite 2 [padeKernel_eq ht0]
  ring

private theorem padeMoment_zero_right (n : ℕ) :
    padeMoment n 0 = 2 * logThreeHalvesPadeIntegral n := by
  unfold padeMoment logThreeHalvesPadeIntegral
  rw [← integral_const_mul]
  apply integral_congr
  intro t _
  simp [padeSym]
  ring

private theorem padeMoment_succ (n k : ℕ) :
    padeMoment (n + 1) (k + 1) =
      5 * padeMoment n (k + 1) - padeMoment n (k + 2) - 6 * padeMoment n k := by
  unfold padeMoment
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((padeMoment_int n (k + 1)).const_mul _) (padeMoment_int n (k + 2)),
    ← integral_sub (((padeMoment_int n (k + 1)).const_mul _).sub (padeMoment_int n (k + 2)))
      ((padeMoment_int n k).const_mul _)]
  apply integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
  have ht0 : t ≠ 0 := by have := ht.1; positivity
  dsimp only
  rw [pow_succ, padeKernel_eq ht0]
  unfold padeSym
  simp only [show k + 2 = k + 1 + 1 by omega, pow_succ _ (k + 1), pow_succ _ k]
  field_simp
  ring

private theorem padeI_zero : logThreeHalvesPadeIntegral 0 = Real.log (3 / 2) := by
  unfold logThreeHalvesPadeIntegral
  simp only [pow_zero]
  exact integral_one_div_of_pos (by norm_num) (by norm_num)

private theorem padeMoment_base (k : ℕ) (hk : 0 < k) :
    padeMoment 0 k = 2 * ((3 : ℝ) ^ k - 2 ^ k) / k := by
  have hcont : ContinuousOn (fun t : ℝ => padeSym k t / t) (Set.Icc 2 3) := by
    simpa using padeMoment_cont 0 k
  have hder (t : ℝ) (ht : t ∈ Set.uIcc (2 : ℝ) 3) :
      HasDerivAt (fun x : ℝ => (x ^ k - (6 / x) ^ k) / (k : ℝ)) (padeSym k t / t) t := by
    rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
    have ht0 : t ≠ 0 := by have := ht.1; positivity
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have h := (((hasDerivAt_id t).pow k).sub
      (((hasDerivAt_const t (6 : ℝ)).div (hasDerivAt_id t) ht0).pow k)).div_const (k : ℝ)
    change HasDerivAt (fun x : ℝ => (x ^ k - (6 / x) ^ k) / (k : ℝ))
      (((k : ℝ) * t ^ (k - 1) * 1 -
        (k : ℝ) * (6 / t) ^ (k - 1) * ((0 * t - 6 * 1) / t ^ 2)) / (k : ℝ)) t at h
    convert h using 1
    calc
      padeSym k t / t = (t ^ (k - 1) * t + (6 / t) ^ (k - 1) * (6 / t)) / t := by
        rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel hk]
        rfl
      _ = _ := by field_simp; ring
  unfold padeMoment
  simp only [pow_zero, one_mul]
  rw [integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable_of_Icc (by norm_num))]
  norm_num
  ring

private def LogForm (n : ℕ) (x : ℝ) : Prop :=
  ∃ a b : ℤ, x = (a : ℝ) * Real.log (3 / 2) + (b : ℝ) / (Nat.lcmUpto n : ℝ)

private theorem LogForm.mono {i j : ℕ} {x : ℝ} (h : LogForm i x) (hij : i ≤ j) : LogForm j x := by
  obtain ⟨a, b, h⟩ := h
  have hd : Nat.lcmUpto i ∣ Nat.lcmUpto j := by
    apply Finset.lcm_dvd
    intro k hk
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hij⟩)
  obtain ⟨c, hc⟩ := hd
  refine ⟨a, b * (c : ℤ), ?_⟩
  have hpos : 0 < c := by have := Nat.lcmUpto_pos j; rw [hc] at this; exact Nat.pos_of_mul_pos_left this
  rw [h, hc]
  push_cast
  field_simp

private theorem LogForm.sub {n : ℕ} {x y : ℝ} (hx : LogForm n x) (hy : LogForm n y) :
    LogForm n (x - y) := by
  obtain ⟨a, b, hx⟩ := hx
  obtain ⟨c, d, hy⟩ := hy
  exact ⟨a - c, b - d, by rw [hx, hy]; push_cast; ring⟩

private theorem LogForm.mul_int {n : ℕ} {x : ℝ} (h : LogForm n x) (c : ℤ) :
    LogForm n ((c : ℝ) * x) := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨c * a, c * b, by rw [h]; push_cast; ring⟩

private theorem padeLogForm (n : ℕ) : LogForm n (logThreeHalvesPadeIntegral n) ∧
    ∀ k : ℕ, LogForm (n + k) (padeMoment n k) := by
  induction n with
  | zero =>
    have hI : LogForm 0 (logThreeHalvesPadeIntegral 0) :=
      ⟨1, 0, by rw [padeI_zero]; simp⟩
    refine ⟨hI, fun k => ?_⟩
    cases k with
    | zero =>
      rw [padeMoment_zero_right]
      simpa using hI.mul_int 2
    | succ k =>
      rw [padeMoment_base _ (by omega), Nat.zero_add]
      have hd : k + 1 ∣ Nat.lcmUpto (k + 1) :=
        Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      obtain ⟨d, hd⟩ := hd
      have hp : 0 < d := by
        have := Nat.lcmUpto_pos (k + 1)
        rw [hd] at this
        exact Nat.pos_of_mul_pos_left this
      refine ⟨0, 2 * ((3 : ℤ) ^ (k + 1) - 2 ^ (k + 1)) * (d : ℤ), ?_⟩
      rw [hd]
      push_cast
      field_simp
      simp
  | succ n ih =>
    have hI : LogForm (n + 1) (logThreeHalvesPadeIntegral (n + 1)) := by
      rw [padeI_succ]
      exact (by simpa using (ih.1.mono (Nat.le_succ n)).mul_int 5 : LogForm (n + 1)
        (5 * logThreeHalvesPadeIntegral n)).sub (ih.2 1)
    refine ⟨hI, fun k => ?_⟩
    cases k with
    | zero =>
      rw [padeMoment_zero_right]
      simpa using hI.mul_int 2
    | succ k =>
      rw [padeMoment_succ]
      have h1 := ((ih.2 (k + 1)).mono (show n + (k + 1) ≤ n + 1 + (k + 1) by omega)).mul_int 5
      have h2 := (ih.2 (k + 2)).mono (show n + (k + 2) ≤ n + 1 + (k + 1) by omega)
      have h3 := ((ih.2 k).mono (show n + k ≤ n + 1 + (k + 1) by omega)).mul_int 6
      simpa using (h1.sub h2).sub h3

/-- 積分の有理項は 1 から n までの最小公倍数で整数化できる。 -/
theorem logThreeHalvesPade_linearForm (n : ℕ) :
    ∃ a b : ℤ, logThreeHalvesPadeIntegral n =
      (a : ℝ) * Real.log (3 / 2) + (b : ℝ) / (Nat.lcmUpto n : ℝ) :=
  (padeLogForm n).1

/-- Chebyshev の上界から、十分大きい添字で使える指数評価を得る。 -/
theorem eventually_lcmUpto_le_pow {c : ℝ} (hc : 4 < c) :
    ∀ᶠ n : ℕ in atTop, (Nat.lcmUpto n : ℝ) ≤ c ^ n := by
  have hlog := ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc0 : 0 < c := by linarith
  have hc1 : 1 < c / 4 := by linarith
  have hthreshold : 0 < Real.log (c / 4) / 2 := by
    exact div_pos (Real.log_pos hc1) (by norm_num)
  filter_upwards [hlog.eventually (gt_mem_nhds hthreshold), eventually_gt_atTop (0 : ℕ)]
    with n hn hn'
  have hn0 : (0 : ℝ) < n := by positivity
  have hs := Real.sqrt_pos.2 hn0
  change Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) < _ at hn
  rw [← Real.sqrt_eq_rpow] at hn
  have hh := (div_lt_iff₀ hs).mp hn
  have hh' := mul_lt_mul_of_pos_left hh (by positivity : (0 : ℝ) < 2 * Real.sqrt n)
  have hle : 2 * Real.sqrt n * Real.log n ≤ Real.log (c / 4) * n := by
    nlinarith [Real.sq_sqrt hn0.le]
  apply (Real.log_le_log_iff (by exact_mod_cast Nat.lcmUpto_pos n) (by positivity)).mp
  rw [← Chebyshev.psi_eq_log_lcmUpto, Real.log_pow,
    show c = 4 * (c / 4) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hpsi := Chebyshev.psi_le (show (1 : ℝ) ≤ n by exact_mod_cast hn')
  linarith

theorem eventually_lcmUpto_le_six_pow :
    ∀ᶠ n : ℕ in atTop, (Nat.lcmUpto n : ℝ) ≤ 6 ^ n :=
  eventually_lcmUpto_le_pow (by norm_num)

theorem logThreeHalvesPade_scaled_tendsto :
    Tendsto (fun n : ℕ => (Nat.lcmUpto n : ℝ) * logThreeHalvesPadeIntegral n) atTop (𝓝 0) := by
  let q : ℝ := 5 - 2 * Real.sqrt 6
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hsq := Real.sqrt_nonneg (6 : ℝ)
  have hq0 : 0 ≤ q := by dsimp [q]; nlinarith
  have hq1 : 6 * q < 1 := by dsimp [q]; nlinarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (by norm_num) hq0) hq1).const_mul
    (Real.log (3 / 2))
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (by positivity) (logThreeHalvesPade_pos n).le) _ ht
  filter_upwards [eventually_lcmUpto_le_six_pow] with n hn
  rw [mul_pow, ← mul_left_comm]
  exact mul_le_mul hn (logThreeHalvesPade_bound n) (logThreeHalvesPade_pos n).le (by positivity)

theorem irrational_logThreeHalves_pade : Irrational (Real.log (3 / 2)) := by
  rw [irrational_iff_ne_rational]
  intro a b hb he
  have ht := logThreeHalvesPade_scaled_tendsto.const_mul (|(b : ℝ)|)
  rw [mul_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  obtain ⟨u, v, huv⟩ := logThreeHalvesPade_linearForm n
  have hd : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hi : ((b : ℝ) * ((Nat.lcmUpto n : ℝ) * logThreeHalvesPadeIntegral n)) =
      ((b * v + a * u * (Nat.lcmUpto n : ℤ) : ℤ) : ℝ) := by
    rw [huv, he]
    push_cast
    field_simp
    ring
  have hz : b * v + a * u * (Nat.lcmUpto n : ℤ) ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hi
    exact (mul_ne_zero hb' (mul_ne_zero hd.ne' (logThreeHalvesPade_pos n).ne')) hi
  have h1 : (1 : ℝ) ≤ |((b * v + a * u * (Nat.lcmUpto n : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hz
  rw [← hi, abs_mul, abs_of_pos (mul_pos hd (logThreeHalvesPade_pos n))] at h1
  exact (not_lt_of_ge h1) hn

theorem fiveComponent_pade_bridge (m n : ℕ) :
    ∃ a b : ℤ, (a : ℝ) *
        ((fiveLeadQ m : ℝ) + fiveLogPartialQ m - oddComponent 1 m) +
        (b : ℝ) / (Nat.lcmUpto n : ℝ) = logThreeHalvesPadeIntegral n := by
  obtain ⟨a, b, he⟩ := logThreeHalvesPade_linearForm n
  refine ⟨a, b, ?_⟩
  rw [fiveComponent_log, sub_sub_cancel, ← he]

theorem irrational_oddComponent_five (m : ℕ) : Irrational (oddComponent 1 m) := by
  rw [fiveComponent_log, ← Rat.cast_add]
  exact irrational_logThreeHalves_pade.ratCast_sub _

end DkMath.EulerGamma
