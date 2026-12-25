/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Analysis.DkReal.FareySeries
import DkMath.EulerGamma.FareyRefinement

#print "file: DkMath.EulerGamma.FareySeries"

namespace DkMath.EulerGamma
open Real Analysis Analysis.DkReal Lib.NumberTheory Lib.NumberTheory.FareyWindow Filter
local notation "γ" => eulerMascheroniConstant

/-- 深度 n の観測を一度ずつ読む。保留も一項として数える。 -/
def gammaFareyTerm (n : ℕ) : ℚ := fareyTerm gammaInterval n

theorem gamma_farey_hasSum :
    HasSum (fun n => (gammaFareyTerm n : ℝ)) (γ - 1 / 2) := by
  have h := farey_hasSum gammaDkReal (depth := id) tendsto_id
    (by rw [gammaDkReal_semantic]; exact gamma_unit_interval)
  rw [gammaDkReal_semantic] at h
  exact h

theorem gamma_irrational_iff_frequently_term :
    Irrational γ ↔ ∃ᶠ n in atTop, gammaFareyTerm n ≠ 0 := by
  have h := irrational_iff_frequently_term gammaDkReal (depth := id) tendsto_id
    (by rw [gammaDkReal_semantic]; exact gamma_unit_interval)
  rw [gammaDkReal_semantic] at h
  exact h

/-- 候補分母が最終的にすべて実効倍率を割る列では、非一致が共終なら十分。 -/
theorem gamma_irrational_iff_sparse_mismatch (f : ℕ → ℕ)
    (hl : ∀ᶠ n in atTop, 256 ≤ f n)
    (hd : ∀ b : ℕ, 0 < b → ∀ᶠ n in atTop, b ∣ reducedMultiplier (f n)) :
    Irrational γ ↔ ∃ᶠ n in atTop, Int.fract (reducedLog (f n)) ≠ reducedScaled (f n) := by
  constructor
  · intro hi
    exact (hl.mono fun n hn => (gamma_irrational_iff_all_reduced_ne.mp hi) (f n)
      (by omega)).frequently
  · intro hf
    rintro ⟨r, hr⟩
    obtain ⟨n, hm, hn, hv⟩ := (hf.and_eventually (hl.and (hd r.den r.den_pos))).exists
    exact reduced_mismatch_excludes_denominator hn hm r hr hv

/-- 階乗から 1 を引いた疎な添字だけで無限展開を判定できる。 -/
theorem gamma_farey_iff_factorial_mismatch :
    (∃ᶠ n in atTop, gammaFareyTerm n ≠ 0) ↔
      ∃ᶠ n : ℕ in atTop, Int.fract (reducedLog (n.factorial - 1)) ≠
        reducedScaled (n.factorial - 1) := by
  rw [← gamma_irrational_iff_frequently_term]
  apply gamma_irrational_iff_sparse_mismatch (fun n => n.factorial - 1)
  · filter_upwards [eventually_ge_atTop 257] with n hn
    have := Nat.le_of_dvd (Nat.factorial_pos n) (Nat.dvd_factorial (by omega : 0 < n) le_rfl)
    omega
  · intro b hb
    filter_upwards [eventually_ge_atTop b] with n hn
    apply dvd_trans _ (succ_dvd_reducedMultiplier _)
    rw [Nat.sub_add_cancel (Nat.factorial_pos n)]
    exact Nat.dvd_factorial hb hn

/-- 16 手、5 手、3 手を異なる精度の証明書で連結する。 -/
def stagedObservation (n : ℕ) : GapInterval :=
  if n < 16 then observation512 else if n < 21 then observation1024 else observation2048

theorem stagedObservation_valid (n : ℕ) :
    γ ∈ Set.Icc ((stagedObservation n).lo : ℝ) ((stagedObservation n).hi : ℝ) := by
  unfold stagedObservation
  split_ifs
  · exact gamma_mem_observation512
  · exact gamma_mem_observation1024
  · exact gamma_mem_observation2048

theorem staged_run :
    FareyState.run stagedObservation 24 = ⟨gammaFarey4468, 24⟩ := by decide +kernel

theorem gamma_eventually_follow24 :
    ∀ᶠ n in atTop, follow (gammaInterval n) initial 24 = some gammaFarey4468 := by
  have hs := FareyState.run_valid stagedObservation_valid 24
  rw [staged_run] at hs
  have h := eventually_follow_iff gammaDkReal 24
  rw [gammaDkReal_semantic] at h
  exact (h.mpr hs.2).mono fun _ he => he.trans (congrArg some hs.1.symm)

theorem gamma_common_depth_4467 :
    ∃ n, ∀ q : ℕ, 0 < q → q ≤ 4467 → gridCount gammaDkReal q n = 0 := by
  apply common_depth_of_farey gammaDkReal (w := gammaFarey4468)
  rw [gammaDkReal_semantic]
  exact gamma_inside_4468

theorem gamma_gap_balance_lower_4468 {p q : ℕ} (hp : 0 < p)
    (he : (p : ℝ) * (∑' i : ℕ, localGap (i + 1)) =
      (q : ℝ) * (∑' i : ℕ, backwardGap ((i : ℝ) + 2))) : 4468 ≤ p + q := by
  rw [localGap_hasSum.tsum_eq, backwardGap_hasSum.tsum_eq] at he
  apply gamma_denominator_lower_4468 (by omega)
  refine ⟨q, ?_⟩
  push_cast
  linarith

end DkMath.EulerGamma
