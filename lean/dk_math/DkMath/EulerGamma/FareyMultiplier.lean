/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.FareySeries
import DkMath.Analysis.DkReal.FareyReconstruction

#print "file: DkMath.EulerGamma.FareyMultiplier"

open Filter
namespace DkMath.EulerGamma
open Real Analysis.DkReal Lib.NumberTheory
local notation "γ" => eulerMascheroniConstant

/-- 各正添字で位相差は実効倍率による γ の小数部分に一致する。 -/
theorem reduced_phase_difference {k : ℕ} (hk : 0 < k) :
    Int.fract (reducedScaled k - reducedLog k) = Int.fract ((reducedMultiplier k : ℝ) * γ) := by
  obtain ⟨z, hz⟩ := reduced_form (sondowIdentity_proved k hk)
  apply Int.fract_eq_fract.mpr
  exact ⟨-z, by rw [Int.cast_neg]; linarith⟩

theorem reduced_phase_match_iff {k : ℕ} (hk : 0 < k) :
    Int.fract (reducedLog k) = Int.fract (reducedScaled k) ↔
      IntegerMultiple (reducedMultiplier k) γ := by
  rw [integerMultiple_iff_fract_zero, ← reduced_phase_difference hk,
    eq_comm, Int.fract_eq_fract, Int.fract_eq_zero_iff]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩

theorem reduced_match_iff_integerMultiple {k : ℕ} (hk : 256 ≤ k) :
    Int.fract (reducedLog k) = reducedScaled k ↔ IntegerMultiple (reducedMultiplier k) γ := by
  have hb := reducedScaled_bounds (n := k) (by omega)
  rw [← reduced_phase_match_iff (by omega),
    Int.fract_eq_self.mpr (show reducedScaled k ∈ Set.Ico (0 : ℝ) 1 from
      ⟨hb.1.le, hb.2.trans_lt (scaled_mem hk).2⟩)]

def gammaMediantDen (n : ℕ) : ℕ :=
  (FareyState.run gammaInterval n).window.denomSum

def gammaExpansion : FareyExpansion :=
  encodeFarey gammaDkReal id tendsto_id (by rw [gammaDkReal_semantic]; exact gamma_unit_interval)

theorem gammaExpansion_value : semanticValue gammaExpansion.decode = γ := by
  rw [← gammaDkReal_semantic]
  exact semanticValue_eq_of_equiv (decode_encodeFarey gammaDkReal id tendsto_id
    (by rw [gammaDkReal_semantic]; exact gamma_unit_interval))

/-- 任意の切断位置で成立する部分和と残りの級数の分解。 -/
theorem gamma_split (n : ℕ) :
    (partialCenter gammaFareyTerm n : ℝ) + (∑' i : ℕ, (gammaFareyTerm (i + n) : ℝ)) = γ := by
  have h := ((hasSum_nat_add_iff' n).mpr gamma_farey_hasSum).tsum_eq
  rw [h, partialCenter]
  push_cast
  ring

/-- 媒介分母が実効倍率を割ると、位相差から有限部分和が消える。 -/
theorem reduced_phase_eq_farey_tail {k n : ℕ} (hk : 0 < k)
    (hd : gammaMediantDen n ∣ reducedMultiplier k) :
    Int.fract (reducedScaled k - reducedLog k) =
      Int.fract ((reducedMultiplier k : ℝ) * ∑' i : ℕ, (gammaFareyTerm (i + n) : ℝ)) := by
  have hm : IntegerMultiple (reducedMultiplier k) (partialCenter gammaFareyTerm n : ℝ) := by
    unfold gammaFareyTerm
    rw [partialCenter_eq_mediant, cast_mediantQ, FareyWindow.mediant_integerMultiple_iff]
    exact hd
  obtain ⟨z, hz⟩ := hm
  rw [reduced_phase_difference hk, ← gamma_split n, mul_add, hz, Int.fract_intCast_add]

theorem eventual_farey_sondow {k : ℕ} (hk : 256 ≤ k) :
    ∀ᶠ n in atTop, gammaMediantDen n ∣ reducedMultiplier k ↔
      Int.fract (reducedLog k) = reducedScaled k := by
  have h := eventual_mediant_dvd gammaDkReal (depth := id) tendsto_id
    (by rw [gammaDkReal_semantic]; exact gamma_unit_interval) (reducedMultiplier k)
  rw [gammaDkReal_semantic, ← reduced_match_iff_integerMultiple hk] at h
  exact h

/-- 実効倍率を固定すれば、非一致の証明書は復号区間による有限の有理判定になる。 -/
theorem reduced_mismatch_iff_finite_certificate {k : ℕ} (hk : 256 ≤ k) :
    Int.fract (reducedLog k) ≠ reducedScaled k ↔
      ∃ n : ℕ, gridCount gammaExpansion.decode (reducedMultiplier k) n = 0 := by
  simp only [gridCount_zero_iff, ← not_integerMultiple_iff_rational_window, gammaExpansion_value,
    ne_eq, reduced_match_iff_integerMultiple hk]

/-- 観測 n だけで確認する分母排除証明書。S が大きい場合と、
    S が倍率を割らず部分和からの誤差が格子間隔より小さい場合を許す。 -/
def fareyExcludes (M n : ℕ) : Bool :=
  decide (M < gammaMediantDen n ∨
    (¬ gammaMediantDen n ∣ M) ∧ (M : ℚ) * gammaMediantDen n * gammaExpansion.error n < 1)

theorem gammaMediantDen_pos (n : ℕ) : 0 < gammaMediantDen n :=
  FareyWindow.denomSum_pos _

theorem gammaMediantDen_le {M : ℕ} (hM : 0 < M) (hm : IntegerMultiple M γ) (n : ℕ) :
    gammaMediantDen n ≤ M := by
  have hv := adaptive_valid gammaDkReal id n
  rw [gammaDkReal_semantic] at hv
  exact (hv.denominator_bound gamma_unit_interval hM hm).2

theorem fareyExcludes_sound {M n : ℕ} (hM : 0 < M) (he : fareyExcludes M n = true) :
    ¬ IntegerMultiple M γ := by
  intro hm
  rw [fareyExcludes, decide_eq_true_eq] at he
  rcases he with h | ⟨hd, hl⟩
  · exact h.not_ge (gammaMediantDen_le hM hm n)
  let w := (FareyState.run gammaInterval n).window
  obtain ⟨z, hz⟩ := hm
  have hne : (M : ℝ) * w.mediant - z ≠ 0 := by
    intro he
    exact hd ((w.mediant_integerMultiple_iff M).mp ⟨z, sub_eq_zero.mp he⟩)
  have hs : (0 : ℝ) < w.denomSum := by exact_mod_cast w.denomSum_pos
  have hm' : (w.denomSum : ℝ) * w.mediant = w.a + (w.c : ℝ) := by
    have hb := w.hb
    rw [FareyWindow.denomSum, Nat.cast_add, FareyWindow.mediant, mul_div_cancel₀ _ (by positivity)]
  have hi : 1 ≤ |(w.denomSum : ℝ) * ((M : ℝ) * w.mediant - z)| := by
    have hn := mul_ne_zero hs.ne' hne
    rw [mul_sub, mul_left_comm, hm'] at hn ⊢
    have hi : (M : ℤ) * (w.a + w.c) - w.denomSum * z ≠ 0 := by exact_mod_cast hn
    exact_mod_cast Int.one_le_abs hi
  have herr : |w.mediant - γ| ≤ (gammaExpansion.error n : ℝ) := by
    have h := adaptiveError_bound gammaDkReal id
      (by rw [gammaDkReal_semantic]; exact gamma_unit_interval) n
    rw [partialCenter_eq_mediant, cast_mediantQ, gammaDkReal_semantic] at h
    exact h
  have hl' : (M : ℝ) * w.denomSum * gammaExpansion.error n < 1 := by exact_mod_cast hl
  rw [← hz, ← mul_sub, abs_mul, abs_mul, abs_of_pos hs, Nat.abs_cast] at hi
  linarith only [hi, hl', mul_le_mul_of_nonneg_left herr
    (mul_nonneg (Nat.cast_nonneg M) hs.le)]

/-- 固定倍率ごとに、この有限証明書は非整数化の必要十分条件になる。 -/
theorem fareyExcludes_complete {M : ℕ} (hm : ¬ IntegerMultiple M γ) :
    ∀ᶠ n in atTop, fareyExcludes M n = true := by
  have hv := eventual_mediant_dvd gammaDkReal (depth := id) tendsto_id
    (by rw [gammaDkReal_semantic]; exact gamma_unit_interval) M
  rw [gammaDkReal_semantic] at hv
  have ht := gammaExpansion.tends.const_mul ((M : ℚ) * M)
  rw [mul_zero] at ht
  filter_upwards [hv, ht.eventually (gt_mem_nhds zero_lt_one)] with n hn he
  rw [fareyExcludes, decide_eq_true_eq]
  rcases lt_or_ge M (gammaMediantDen n) with h | h
  · exact Or.inl h
  refine Or.inr ⟨fun hd => hm (hn.mp hd), ?_⟩
  obtain ⟨y, hy⟩ := gammaExpansion.valid
  have hp : 0 ≤ gammaExpansion.error n := by exact_mod_cast (abs_nonneg _).trans (hy n)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Nat.cast_nonneg M)) hp) he

theorem reduced_mismatch_iff_fareyExcludes {k : ℕ} (hk : 256 ≤ k) :
    Int.fract (reducedLog k) ≠ reducedScaled k ↔
      ∃ n, fareyExcludes (reducedMultiplier k) n = true := by
  have hp : 0 < reducedMultiplier k := Nat.mul_pos (reducedScale_pos k) (Nat.centralBinom_pos k)
  rw [ne_eq, reduced_match_iff_integerMultiple hk]
  exact ⟨fun h => (fareyExcludes_complete h).exists,
    fun ⟨_, h⟩ => fareyExcludes_sound hp h⟩

/-- Farey 分母が実効倍率を割らないことを、素数ごとの Pascal の桁上がりで読む。 -/
theorem farey_not_dvd_iff_carry_deficit (n k : ℕ) :
    (¬ gammaMediantDen n ∣ reducedMultiplier k) ↔
      ∃ p : ℕ, p.Prime ∧ padicValNat p (reducedScale k) +
        Lib.Cosmic.Gap.pascalCarries p (2 * k) k < padicValNat p (gammaMediantDen n) := by
  have hp : 0 < reducedMultiplier k := Nat.mul_pos (reducedScale_pos k) (Nat.centralBinom_pos k)
  rw [← Nat.factorization_prime_le_iff_dvd (gammaMediantDen_pos n).ne' hp.ne']
  push Not
  apply exists_congr
  intro p
  apply and_congr_right
  intro h
  rw [Nat.factorization_def _ h, Nat.factorization_def _ h,
    ← Nat.padicValNat_def, ← Nat.padicValNat_def, reducedMultiplier_valuation k p h]

/-- 固定添字では、十分深い各観測で位相の不一致と付値の不足が一致する。 -/
theorem eventual_mismatch_iff_carry_deficit {k : ℕ} (hk : 256 ≤ k) :
    ∀ᶠ n in atTop, Int.fract (reducedLog k) ≠ reducedScaled k ↔
      ∃ p : ℕ, p.Prime ∧ padicValNat p (reducedScale k) +
        Lib.Cosmic.Gap.pascalCarries p (2 * k) k < padicValNat p (gammaMediantDen n) := by
  filter_upwards [eventual_farey_sondow hk] with n hn
  rw [← farey_not_dvd_iff_carry_deficit, hn]

/-- 各倍率で一度だけの不整除でも、階乗添字上で共終に得られれば十分。
有理な場合は全観測の媒介分母が一つの分母上限に収まる。 -/
theorem gamma_irrational_iff_factorial_escape :
    Irrational γ ↔ ∃ᶠ j : ℕ in atTop, ∃ n : ℕ,
      ¬ gammaMediantDen n ∣ reducedMultiplier (j.factorial - 1) := by
  constructor
  · intro hi
    have ht := adaptive_denomSum_atTop gammaDkReal (depth := id) tendsto_id
      (by rw [gammaDkReal_semantic]; exact gamma_unit_interval)
      (by rwa [gammaDkReal_semantic])
    apply Eventually.frequently
    refine Eventually.of_forall fun j => ?_
    let k := j.factorial - 1
    obtain ⟨n, hn⟩ := (ht.eventually (eventually_gt_atTop (reducedMultiplier k))).exists
    exact ⟨n, fun hd => hn.not_ge (Nat.le_of_dvd
      (Nat.mul_pos (reducedScale_pos k) (Nat.centralBinom_pos k)) hd)⟩
  · intro hf
    apply (irrational_iff_no_integer_multiple γ).mpr
    intro q hq hm
    obtain ⟨j, ⟨n, hn⟩, hj⟩ := (hf.and_eventually (eventually_ge_atTop q)).exists
    apply hn
    apply dvd_trans _ (succ_dvd_reducedMultiplier _)
    rw [Nat.sub_add_cancel (Nat.factorial_pos j)]
    exact Nat.dvd_factorial (gammaMediantDen_pos n) ((gammaMediantDen_le hq hm n).trans hj)

theorem gamma_irrational_iff_carry_deficit :
    Irrational γ ↔ ∃ᶠ j : ℕ in atTop, ∃ n p : ℕ, p.Prime ∧
      padicValNat p (reducedScale (j.factorial - 1)) +
        Lib.Cosmic.Gap.pascalCarries p (2 * (j.factorial - 1)) (j.factorial - 1) <
          padicValNat p (gammaMediantDen n) := by
  simp only [gamma_irrational_iff_factorial_escape, farey_not_dvd_iff_carry_deficit]

/-- 階乗添字で不整除を検出できる観測には、少なくとも j を超える媒介分母が必要。 -/
theorem factorial_escape_lower {j n : ℕ}
    (h : ¬ gammaMediantDen n ∣ reducedMultiplier (j.factorial - 1)) :
    j < gammaMediantDen n := by
  by_contra! he
  apply h
  apply dvd_trans _ (succ_dvd_reducedMultiplier _)
  rw [Nat.sub_add_cancel (Nat.factorial_pos j)]
  exact Nat.dvd_factorial (gammaMediantDen_pos n) he

/-- 有理区間で実効倍率を掛けた値を整数から分離し、位相差にも同じ下限を渡す。 -/
theorem reduced_gap_lower {k : ℕ} (hk : 0 < k) (z : ℤ) (δ : ℝ)
    (hl : (z : ℝ) + δ < (reducedMultiplier k : ℝ) * γ)
    (hu : (reducedMultiplier k : ℝ) * γ < (z : ℝ) + 1 - δ) :
    δ < |Int.fract (reducedLog k) - reducedScaled k| := by
  obtain ⟨a, ha⟩ := reduced_form (sondowIdentity_proved k hk)
  rw [Int.fract, lt_abs]
  rcases le_or_gt (a - ⌊reducedLog k⌋) z with h | h
  · have h' : (a : ℝ) - ⌊reducedLog k⌋ ≤ z := by exact_mod_cast h
    right
    linarith
  · have h' : (z : ℝ) + 1 ≤ a - (⌊reducedLog k⌋ : ℝ) := by
      exact_mod_cast (show z + 1 ≤ a - ⌊reducedLog k⌋ by omega)
    left
    linarith

/-- 添字 5 の倍率 317520 では、第 24 窓の観測証明書で位相差を直接評価できる。 -/
theorem reduced_gap_five :
    2 / 5 < |Int.fract (reducedLog 5) - reducedScaled 5| := by
  have hm : reducedMultiplier 5 = 317520 := by decide +kernel
  obtain ⟨hl, hu⟩ := gamma_mem_observation2048
  norm_num [observation2048, observation1024, observation512] at hl hu
  apply reduced_gap_lower (by decide) 183277
  all_goals
    rw [hm]
    norm_num
    linarith

theorem reduced_mismatch_of_noninteger {k : ℕ} (hk : 0 < k)
    (h : ¬ IntegerMultiple (reducedMultiplier k) γ) :
    Int.fract (reducedLog k) ≠ reducedScaled k := by
  intro he
  apply h
  rw [← reduced_phase_match_iff hk, ← he, Int.fract_fract]

theorem reduced_mismatch_of_fareyExcludes {k n : ℕ} (hk : 0 < k)
    (h : fareyExcludes (reducedMultiplier k) n = true) :
    Int.fract (reducedLog k) ≠ reducedScaled k :=
  reduced_mismatch_of_noninteger hk
    (fareyExcludes_sound (Nat.mul_pos (reducedScale_pos k) (Nat.centralBinom_pos k)) h)

theorem reduced_mismatch_of_small_multiplier {k : ℕ} (hk : 0 < k)
    (hm : reducedMultiplier k < 4468) :
    Int.fract (reducedLog k) ≠ reducedScaled k :=
  reduced_mismatch_of_noninteger hk fun h => hm.not_ge
    (gamma_denominator_lower_4468 (Nat.mul_pos (reducedScale_pos k) (Nat.centralBinom_pos k)) h)

/-- n = 2 で Farey は保留だが、階乗添字 2!−1 = 1 の Sondow 判定は不一致。 -/
theorem factorial_pointwise_counterexample :
    gammaFareyTerm 2 = 0 ∧
      Int.fract (reducedLog (Nat.factorial 2 - 1)) ≠ reducedScaled (Nat.factorial 2 - 1) := by
  exact ⟨by decide +kernel, reduced_mismatch_of_small_multiplier (by decide) (by decide +kernel)⟩

/-- n = 3 でも Farey の零項と、位相差が正の下限を持つ階乗添字が共存する。 -/
theorem factorial_pointwise_gap :
    gammaFareyTerm 3 = 0 ∧
      2 / 5 < |Int.fract (reducedLog (Nat.factorial 3 - 1)) -
        reducedScaled (Nat.factorial 3 - 1)| :=
  ⟨by decide +kernel, reduced_gap_five⟩

end DkMath.EulerGamma
