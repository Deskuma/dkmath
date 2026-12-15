/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.ExpAccumulation
import Mathlib.Analysis.SpecificLimits.Basic

#print "file: DkMath.Lib.Cosmic.IntrinsicE"

/-!
# 相対成長の有理近似から作る内在的定数

正次数の有理近似の上限を取る。下側と上側の幅は E_d / d であり、
極限と各有限値の間にも誤差保証を与える。単位項 1/d^d は消えるので、
同じ上限は GN 層だけからも復元できる。
-/

noncomputable section
namespace DkMath.CosmicFormula
open Filter Topology

/-- 正次数 d = n+1 の有理数列を実数に埋め込み、その上限を取る。 -/
def intrinsicE : ℝ := sSup (Set.range fun n : ℕ => (cosmicExpQ (n + 1) : ℝ))

theorem cosmicExp_bddAbove : BddAbove (Set.range cosmicExp) :=
  ⟨3, by rintro _ ⟨d, rfl⟩; exact (cosmicExp_lt_three d).le⟩

/-- 次数 0 の項を加えても上限は変わらない。 -/
theorem intrinsicE_eq_sSup : intrinsicE = sSup (Set.range cosmicExp) := by
  simp only [intrinsicE, cosmicExpQ_cast]
  have h : Set.range (fun n => cosmicExp (n + 1)) ⊆ Set.range cosmicExp := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  refine le_antisymm (csSup_le_csSup cosmicExp_bddAbove (Set.range_nonempty _) h)
    (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨n, rfl⟩
  exact (cosmicExp_strictMono (Nat.lt_succ_self n)).le.trans
    (le_csSup (cosmicExp_bddAbove.mono h) ⟨n, rfl⟩)

theorem cosmicExp_lt_intrinsicE (d : ℕ) : cosmicExp d < intrinsicE := by
  rw [intrinsicE_eq_sSup]
  exact (cosmicExp_strictMono (Nat.lt_succ_self d)).trans_le
    (le_csSup cosmicExp_bddAbove ⟨d + 1, rfl⟩)

theorem intrinsicE_lt_upper {d : ℕ} (hd : 0 < d) : intrinsicE < cosmicExpUpper d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [intrinsicE_eq_sSup]
  refine lt_of_le_of_lt (csSup_le (Set.range_nonempty _) ?_)
    (cosmicExpUpper_strictAnti (Nat.lt_succ_self n))
  rintro _ ⟨k, rfl⟩
  exact (cosmicExp_lt_upper k (by omega)).le

theorem intrinsicE_bounds : 2 < intrinsicE ∧ intrinsicE < 3 := by
  constructor
  · have h := cosmicExp_lt_intrinsicE 1
    norm_num [cosmicExp] at h
    exact h
  · exact (intrinsicE_lt_upper (d := 5) (by decide)).trans (by norm_num [cosmicExpUpper])

theorem intrinsicE_error {d : ℕ} (hd : 0 < d) :
    0 < intrinsicE - cosmicExp d ∧ intrinsicE - cosmicExp d < 3 / d := by
  have h := intrinsicE_lt_upper hd
  rw [cosmicExpUpper_eq] at h
  refine ⟨sub_pos.mpr (cosmicExp_lt_intrinsicE d), ?_⟩
  exact (sub_lt_iff_lt_add.mpr (by rwa [add_comm])).trans
    (div_lt_div_of_pos_right (cosmicExp_lt_three d) (by positivity))

theorem tendsto_cosmicExp_intrinsicE : Tendsto cosmicExp atTop (𝓝 intrinsicE) := by
  simpa only [intrinsicE_eq_sSup, sSup_range] using
    tendsto_atTop_ciSup cosmicExp_strictMono.monotone cosmicExp_bddAbove

theorem tendsto_cosmicExpQ_intrinsicE :
    Tendsto (fun d => (cosmicExpQ d : ℝ)) atTop (𝓝 intrinsicE) := by
  simpa only [cosmicExpQ_cast] using tendsto_cosmicExp_intrinsicE

theorem tendsto_cosmicExpUpper_intrinsicE : Tendsto cosmicExpUpper atTop (𝓝 intrinsicE) := by
  have h := tendsto_cosmicExp_intrinsicE.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [add_zero, ← cosmicExpUpper_eq] using tendsto_cosmicExp_intrinsicE.add h

/-- 次数 0 では上側の式も 1 になるので、下限は正次数に限って取る。 -/
theorem intrinsicE_eq_iInf_cosmicExpUpper :
    intrinsicE = ⨅ n : ℕ, cosmicExpUpper (n + 1) := by
  have h := tendsto_cosmicExpUpper_intrinsicE.comp (tendsto_add_atTop_nat 1)
  exact (isGLB_of_tendsto_atTop cosmicExpUpper_strictAnti.antitone h).ciInf_eq.symm

/-- 単位量は各段階で変えてよい。十分大きな次数で非零なら極限は同じ。 -/
theorem tendsto_relative_power_intrinsicE {u : ℕ → ℝ} (hu : ∀ᶠ d in atTop, u d ≠ 0) :
    Tendsto (fun d : ℕ => (((d : ℝ) + 1) * u d) ^ d / ((d : ℝ) * u d) ^ d)
      atTop (𝓝 intrinsicE) := by
  apply tendsto_cosmicExp_intrinsicE.congr'
  filter_upwards [hu] with d hd
  exact (cosmicExp_unit_invariant d hd).symm

theorem tendsto_unit_gap_zero :
    Tendsto (fun d : ℕ => 1 / (d : ℝ) ^ d) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun d => by positivity) ?_
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact one_div_le_one_div_of_le (by positivity)
    (le_self_pow₀ (by exact_mod_cast hd : (1 : ℝ) ≤ d) (Nat.ne_of_gt hd))

theorem normalizedGN_error {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : u ≠ 0) :
    1 / (d : ℝ) ^ d < intrinsicE - normalizedGN d u ∧
    intrinsicE - normalizedGN d u < 3 / d + 1 / (d : ℝ) ^ d := by
  obtain ⟨hl, hupp⟩ := intrinsicE_error hd
  have he := cosmicExp_eq_gap_add_normalizedGN hd hu
  constructor <;> linarith

/-- GN のみを残した極限。単位量は次数に応じて変化してもよい。 -/
theorem tendsto_normalizedGN_intrinsicE_of_eventually_ne_zero
    {u : ℕ → ℝ} (hu : ∀ᶠ d in atTop, u d ≠ 0) :
    Tendsto (fun d => normalizedGN d (u d)) atTop (𝓝 intrinsicE) := by
  have h := tendsto_cosmicExp_intrinsicE.sub tendsto_unit_gap_zero
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hu, eventually_gt_atTop 0] with d hne hd
  exact sub_eq_of_eq_add' (cosmicExp_eq_gap_add_normalizedGN hd hne)

theorem tendsto_normalizedGN_intrinsicE {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun d => normalizedGN d u) atTop (𝓝 intrinsicE) :=
  tendsto_normalizedGN_intrinsicE_of_eventually_ne_zero
    (u := fun _ => u) (Eventually.of_forall fun _ => hu)

/-- 正規化 GN は単位の選択に依存しない。 -/
theorem normalizedGN_unit_invariant {d : ℕ} (hd : 0 < d) {u v : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) : normalizedGN d u = normalizedGN d v :=
  add_left_cancel ((cosmicExp_eq_gap_add_normalizedGN hd hu).symm.trans
    (cosmicExp_eq_gap_add_normalizedGN hd hv))

/-- 正次数では、増加する相対成長量から減少する単位項を引いた GN も狭義に増える。 -/
theorem normalizedGN_strictMono {u : ℝ} (hu : u ≠ 0) :
    StrictMono (fun n => normalizedGN (n + 1) u) := by
  intro n m h
  have hnm : n + 1 < m + 1 := Nat.succ_lt_succ h
  have hp : (1 : ℝ) ≤ ↑(n + 1) := by simp
  have hgap : 1 / (↑(m + 1) : ℝ) ^ (m + 1) ≤ 1 / (↑(n + 1) : ℝ) ^ (n + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_right₀ hp hnm.le).trans
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnm.le) _)
  have he := cosmicExp_strictMono hnm
  rw [cosmicExp_eq_gap_add_normalizedGN (Nat.succ_pos _) hu,
    cosmicExp_eq_gap_add_normalizedGN (Nat.succ_pos m) hu] at he
  exact lt_of_add_lt_add_left ((add_le_add hgap le_rfl).trans_lt he)

/-- 直進成長定数は正規化した GN 成分だけの上限としても定義できる。 -/
theorem intrinsicE_eq_sSup_normalizedGN {u : ℝ} (hu : u ≠ 0) :
    intrinsicE = sSup (Set.range fun n : ℕ => normalizedGN (n + 1) u) := by
  have h := (tendsto_normalizedGN_intrinsicE hu).comp (tendsto_add_atTop_nat 1)
  exact ((isLUB_of_tendsto_atTop (normalizedGN_strictMono hu).monotone h).csSup_eq
    (Set.range_nonempty _)).symm

/-- 有理数で計算した両端点が内在的定数を厳密に挟む。 -/
theorem intrinsicE_rational_bounds {d : ℕ} (hd : 0 < d) :
    (normalizedGNQ d : ℝ) < intrinsicE ∧ intrinsicE < (cosmicExpUpperQ d : ℝ) := by
  rw [normalizedGNQ_cast hd one_ne_zero, cosmicExpUpperQ_cast]
  exact ⟨sub_pos.mp (lt_trans (by positivity) (normalizedGN_error hd one_ne_zero).1),
    intrinsicE_lt_upper hd⟩

theorem tendsto_normalizedGNQ_intrinsicE :
    Tendsto (fun d => (normalizedGNQ d : ℝ)) atTop (𝓝 intrinsicE) := by
  apply (tendsto_normalizedGN_intrinsicE one_ne_zero).congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact (normalizedGNQ_cast hd one_ne_zero).symm

/-- 整数の冪と引き算から得た有理数列だけで上限を記述する。 -/
theorem intrinsicE_eq_iSup_normalizedGNQ :
    intrinsicE = ⨆ n : ℕ, (normalizedGNQ (n + 1) : ℝ) := by
  rw [intrinsicE_eq_sSup_normalizedGN one_ne_zero, sSup_range]
  exact congrArg iSup (funext fun n => (normalizedGNQ_cast (Nat.succ_pos n) one_ne_zero).symm)

end DkMath.CosmicFormula
