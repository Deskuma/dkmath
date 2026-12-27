/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ABCHeightFrontier
import DkMath.ABC.TailRadicalBasic
import DkMath.ABC.TailSquareBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# 分解を自由にしたときの高さ例外
一つでも例外的な正の原始分解を持つ出力 c を一度だけ数える。
自然密度 0 は無条件。全ての高さで個数が有界という強化は ABC と同値。
比較資料 https://arxiv.org/abs/2410.12234 は例外三つ組を数える。
ここでは出力だけを平方分解し、同じ c を持つ分解の個数は問わない。
-/
namespace DkMath.ABC
open Filter Topology

noncomputable def abcHeightExceptionalOutputs (η : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun c => ∃ T : Triple, 0 < T.a ∧ 0 < T.b ∧
    T.c = c ∧ T.radLog < (1 - η) * Real.log c)

private theorem square_fiber_le {X : ℕ} (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 X) (i : ℕ) :
    (((s.filter (fun c => oddPart c - 1 = i)).card : ℝ) * Real.sqrt (↑i + 1)) ≤
      Real.sqrt X := by
  let F := s.filter (fun c => oddPart c - 1 = i)
  have he (c : ℕ) (hc : c ∈ F) : c = (i + 1) * evenPart c ^ 2 := by
    obtain ⟨h, hi⟩ := Finset.mem_filter.mp hc
    have hpos := (Finset.mem_Icc.mp (hs h)).1
    have hd := decomp_oddPart_evenPart c (by omega)
    have hr : oddPart c ≠ 0 := by intro hz; rw [hz, zero_mul] at hd; omega
    rwa [show i + 1 = oddPart c by omega]
  have hc : F.card ≤ Nat.sqrt (X / (i + 1)) := by
    have h : F.card ≤ (Finset.Icc 1 (Nat.sqrt (X / (i + 1)))).card := by
      apply Finset.card_le_card_of_injOn evenPart
      · intro c hc
        obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp (hs (Finset.mem_filter.mp hc).1)
        have hd := he c hc
        apply Finset.mem_Icc.mpr
        constructor
        · by_contra! hz
          rw [show evenPart c = 0 by omega] at hd
          simp at hd
          omega
        · rw [Nat.le_sqrt', Nat.le_div_iff_mul_le (by omega), Nat.mul_comm, ← hd]
          exact hle
      · intro c h d h' heq
        exact (he c h).trans (by rw [heq, ← he d h'])
    simpa [Nat.card_Icc] using h
  have hn := (Nat.le_div_iff_mul_le (by omega : 0 < i + 1)).mp (Nat.le_sqrt'.mp hc)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact_mod_cast hn

/-- 出力の奇数指数部分だけを使う有限計数。 -/
theorem card_le_of_oddPart_le {X Y : ℕ} (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 X)
    (hy : ∀ c ∈ s, oddPart c ≤ Y) :
    (s.card : ℝ) ≤ 2 * Real.sqrt X * Real.sqrt Y := by
  have hmap : Set.MapsTo (fun c => oddPart c - 1) (s : Set ℕ) (Finset.range Y) := by
    intro c h
    have hp := (Finset.mem_Icc.mp (hs h)).1
    have hd := decomp_oddPart_evenPart c (by omega)
    have hr : oddPart c ≠ 0 := by intro hz; rw [hz, zero_mul] at hd; omega
    apply Finset.mem_range.mpr
    change oddPart c - 1 < Y
    have := hy c h
    omega
  let W (i : ℕ) := 2 * Real.sqrt X * Real.sqrt i
  rw [Finset.card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range Y, (W (i + 1) - W i) := by
      apply Finset.sum_le_sum
      intro i _
      let n := ((s.filter (fun c => oddPart c - 1 = i)).card : ℝ)
      let a := Real.sqrt (i : ℝ)
      let b := Real.sqrt ((i : ℝ) + 1)
      have hb : 0 < b := by unfold b; positivity
      have ha : 0 ≤ a := Real.sqrt_nonneg _
      have hle : a ≤ b := Real.sqrt_le_sqrt (by linarith)
      have hn : 0 ≤ n := Nat.cast_nonneg _
      have he : b ^ 2 - a ^ 2 = 1 := by
        rw [show b ^ 2 = (i : ℝ) + 1 from Real.sq_sqrt (by positivity),
          show a ^ 2 = (i : ℝ) from Real.sq_sqrt (by positivity)]
        ring
      unfold W
      rw [Nat.cast_add, Nat.cast_one]
      change n ≤ 2 * Real.sqrt X * b - 2 * Real.sqrt X * a
      apply (mul_le_mul_iff_left₀ (add_pos_of_nonneg_of_pos ha hb)).mp
      calc
        _ ≤ n * (b + b) := by gcongr
        _ = 2 * (n * b) := by ring
        _ ≤ 2 * Real.sqrt X := by exact mul_le_mul_of_nonneg_left (square_fiber_le s hs i) (by norm_num)
        _ = _ := by linear_combination -2 * Real.sqrt X * he
    _ = _ := by rw [Finset.sum_range_sub]; simp [W]

/-- 無条件の全分解版。例外出力の個数に対するべき節約。 -/
theorem abcHeightExceptionalOutputs_card_le {η : ℝ} (hη : η < 1) {X : ℕ} (hX : 0 < X) :
    ((abcHeightExceptionalOutputs η X).card : ℝ) ≤ 2 * (X : ℝ) ^ (1 - η / 2) := by
  classical
  let Y := (X : ℝ) ^ (1 - η)
  have hy (c : ℕ) (hc : c ∈ abcHeightExceptionalOutputs η X) : oddPart c ≤ ⌊Y⌋₊ := by
    obtain ⟨hc, T, ha, hb, rfl, hbad⟩ := Finset.mem_filter.mp hc
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hc
    have hp := Nat.mul_pos (Nat.mul_pos ha hb) hpos
    have hd : rad T.c ∣ rad (T.a * T.b * T.c) :=
      rad_dvd_of_dvd hp.ne' (dvd_mul_left _ _)
    apply Nat.le_floor
    apply (oddPart_le_rad T.c).trans
    apply (Nat.cast_le.mpr (Nat.le_of_dvd (rad_pos hp) hd)).trans
    apply le_trans _ (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle)
      (sub_nonneg.mpr hη.le))
    rw [Real.rpow_def_of_pos (by exact_mod_cast hpos : 0 < (T.c : ℝ)), mul_comm (Real.log _)]
    exact ((Real.log_lt_iff_lt_exp (by exact_mod_cast rad_pos hp)).mp hbad).le
  apply (card_le_of_oddPart_le (abcHeightExceptionalOutputs η X) (Finset.filter_subset _ _) hy).trans
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le
    (show 0 ≤ Y by unfold Y; positivity))) (by positivity : 0 ≤ 2 * Real.sqrt X)).trans
  unfold Y
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    mul_assoc, ← Real.rpow_add (by positivity)]
  exact le_of_eq (by congr 2; ring)

theorem abcHeightExceptionalOutputs_density_zero {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    Tendsto (fun X : ℕ => ((abcHeightExceptionalOutputs η X).card : ℝ) / X)
      atTop (𝓝 0) := by
  have h : Tendsto (fun X : ℕ => 2 * (X : ℝ) ^ (-(η / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (half_pos hη)).comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < X)]
  apply (abcHeightExceptionalOutputs_card_le hη' hX).trans
  rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
  exact le_of_eq (by ring)

/-- 各 η で X に依存しない定数まで改善することが、残っている課題。 -/
theorem abcConjecture_iff_bounded_height_count :
    ABCConjecture ↔ ∀ η : ℝ, 0 < η → η < 1 → ∃ B : ℕ, ∀ X : ℕ,
      (abcHeightExceptionalOutputs η X).card ≤ B := by
  classical
  rw [abcConjecture_iff_heightFrontier]
  constructor
  · intro h η hp hu
    obtain ⟨N, hN⟩ := h η hp hu
    refine ⟨N, fun X => ?_⟩
    rw [← Finset.card_range N]
    apply Finset.card_le_card
    intro c hc
    obtain ⟨_, T, ha, hb, rfl, hbad⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_range.mpr (lt_of_not_ge fun hle => (hN T ha hb hle).not_gt hbad)
  · intro h η hp hu
    obtain ⟨B, hB⟩ := h η hp hu
    let s := {c : ℕ | ∃ T : Triple, 0 < T.a ∧ 0 < T.b ∧ T.c = c ∧
      T.radLog < (1 - η) * Real.log c}
    have hf : s.Finite := by
      by_contra hinf
      obtain ⟨F, hs, he⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
      obtain ⟨X, hX⟩ := F.finite_toSet.bddAbove
      have hsub : F ⊆ abcHeightExceptionalOutputs η X := by
        intro c hc
        obtain ⟨T, ha, hb, rfl, hbad⟩ := hs hc
        have hpos : 1 ≤ T.c := by rw [← T.hsum]; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hX hc⟩, T, ha, hb, rfl, hbad⟩
      have := (Finset.card_le_card hsub).trans (hB X)
      omega
    obtain ⟨N, hN⟩ := hf.bddAbove
    exact ⟨N + 1, fun T ha hb hc => le_of_not_gt fun hbad =>
      Nat.not_succ_le_self N (hc.trans (hN ⟨T, ha, hb, rfl, hbad⟩))⟩

end DkMath.ABC
