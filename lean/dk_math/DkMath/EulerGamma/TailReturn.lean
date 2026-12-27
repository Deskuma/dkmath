/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.FareyMultiplier
import DkMath.EulerGamma.LayerGenerating

#print "file: DkMath.EulerGamma.TailReturn"

/-! # Sondow 積分残差と Farey 尾部の比較、正の層残余による整数帰還判定 -/
noncomputable section
namespace DkMath.EulerGamma
open Real Analysis.DkReal Lib.NumberTheory Filter Topology
local notation "γ" => eulerMascheroniConstant

def scaledFareyTail (k n : ℕ) : ℝ :=
  (reducedMultiplier k : ℝ) * ∑' i : ℕ, (gammaFareyTerm (i + n) : ℝ)

theorem scaledFareyTail_eq (k n : ℕ) :
    scaledFareyTail k n = reducedMultiplier k * (γ - partialCenter gammaFareyTerm n) := by
  rw [scaledFareyTail, ← gamma_split n, add_sub_cancel_left]

/-- 部分和の整数化後、積分残差と尾部の差が対数項の位相を与える。 -/
theorem reducedLog_fract_tail {k n : ℕ} (hk : 0 < k)
    (hd : gammaMediantDen n ∣ reducedMultiplier k) :
    Int.fract (reducedLog k) = Int.fract (reducedScaled k - scaledFareyTail k n) := by
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp (reduced_phase_eq_farey_tail hk hd)
  apply Int.fract_eq_fract.mpr
  refine ⟨-z, ?_⟩
  rw [Int.cast_neg, scaledFareyTail]
  linarith only [hz]

/-- 位相の折り返しが起きる境界は積分残差そのもの。等号は小数部分 0 側に入る。 -/
theorem reducedLog_tail_branches {k n : ℕ} (hk : 0 < k)
    (hd : gammaMediantDen n ∣ reducedMultiplier k)
    (hl : reducedScaled k - 1 < scaledFareyTail k n)
    (hu : scaledFareyTail k n < reducedScaled k + 1) :
    Int.fract (reducedLog k) - reducedScaled k =
      if scaledFareyTail k n ≤ reducedScaled k then -scaledFareyTail k n
      else 1 - scaledFareyTail k n := by
  rw [reducedLog_fract_tail hk hd]
  split
  · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    ring
  · rw [← Int.fract_add_one, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    ring

theorem mismatch_of_short_tail {k n : ℕ} (hk : 0 < k)
    (hd : gammaMediantDen n ∣ reducedMultiplier k)
    (ht : 0 < |scaledFareyTail k n|) (hu : |scaledFareyTail k n| < 1) :
    Int.fract (reducedLog k) ≠ reducedScaled k := by
  intro he
  have hf : Int.fract (scaledFareyTail k n) = 0 := by
    rw [scaledFareyTail, ← reduced_phase_eq_farey_tail hk hd, ← he, Int.fract, Int.fract]
    simp
  obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp hf
  rw [← hz] at ht hu
  have h : |z| < 1 := by exact_mod_cast hu
  rw [Int.abs_lt_one_iff.mp h] at ht
  simp at ht

/-- 最初の窓では実際に折り返しが必要。 -/
theorem first_tail_wrap :
    reducedScaled 1 < scaledFareyTail 1 0 ∧ scaledFareyTail 1 0 < 1 ∧
    Int.fract (reducedLog 1) - reducedScaled 1 = 1 - scaledFareyTail 1 0 := by
  have hM : reducedMultiplier 1 = 4 := by decide +kernel
  have hE : reducedScale 1 = 2 := by decide +kernel
  have ht : scaledFareyTail 1 0 = 4 * (γ - 1 / 2) := by
    rw [scaledFareyTail_eq, hM]
    norm_num [partialCenter]
  have hl : reducedScaled 1 < scaledFareyTail 1 0 := by
    rw [reducedScaled, hE, sondow_one, ht]
    norm_num
    linarith [log_two_lt_d9]
  have hu : scaledFareyTail 1 0 < 1 := by rw [ht]; linarith [gamma_farey_bounds.2]
  refine ⟨hl, hu, ?_⟩
  rw [reducedLog_tail_branches (n := 0) (by decide) (by decide +kernel)
    (by linarith) (by linarith [(reducedScaled_bounds (n := 1) (by decide)).1]),
    ite_eq_right hl.not_ge]

/-- 重み付き有限和から Farey 部分和を引く。残余の符号は常に正になる。 -/
def momentOffset (k n m : ℕ) : ℝ :=
  (reducedMultiplier k : ℝ) *
    ((∑ i ∈ Finset.range m, ((i : ℝ) + 1) * layerDrop i) - partialCenter gammaFareyTerm n)

def momentBound (k m : ℕ) : ℝ :=
  (reducedMultiplier k : ℝ) * (9 / 4 * (oddZeta 2 + oddZeta 3)) / 9 ^ m

theorem momentOffset_bounds (k n m : ℕ) :
    0 < scaledFareyTail k n - momentOffset k n m ∧
    scaledFareyTail k n - momentOffset k n m ≤ momentBound k m := by
  have he : scaledFareyTail k n - momentOffset k n m =
      (reducedMultiplier k : ℝ) * momentTail m := by
    rw [scaledFareyTail_eq, momentOffset, momentTail]
    ring
  rw [he]
  have hp : 0 < (reducedMultiplier k : ℝ) := by
    exact_mod_cast Nat.mul_pos (reducedScale_pos k) (Nat.centralBinom_pos k)
  constructor
  · apply mul_pos hp
    rw [momentTail_eq]
    exact add_pos_of_pos_of_nonneg (remainder_bounds m).1
      (mul_nonneg (Nat.cast_nonneg _) (coefficient_nonneg _))
  · rw [momentBound, le_div_iff₀ (by positivity), mul_assoc, mul_comm (momentTail m)]
    exact mul_le_mul_of_nonneg_left (momentTail_bounds m).2 hp.le

/-- 非整数なら、十分深い全ての層で次の整数までの余裕が残余上界を超える。 -/
theorem momentOffset_eventually {k n : ℕ} (h : Int.fract (scaledFareyTail k n) ≠ 0) :
    ∀ᶠ m in atTop, Int.fract (momentOffset k n m) + momentBound k m < 1 := by
  have hb : Tendsto (momentBound k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have he := squeeze_zero (fun m => (momentOffset_bounds k n m).1.le)
    (fun m => (momentOffset_bounds k n m).2) hb
  have ht : Tendsto (momentOffset k n) atTop (𝓝 (scaledFareyTail k n)) := by
    simpa using (tendsto_const_nhds (x := scaledFareyTail k n)).sub he
  have hc : ContinuousAt Int.fract (scaledFareyTail k n) :=
    continuousAt_fract (fun eq => h (by rw [Int.fract, sub_eq_zero.mpr eq]))
  have hh := (hc.tendsto.comp ht).add hb
  rw [add_zero] at hh
  exact hh.eventually (gt_mem_nhds (Int.fract_lt_one _))

/-- 一段でも上界が次の整数に届かなければ、尾部は整数に帰還しない。 -/
theorem momentOffset_avoids_integer {k n m : ℕ}
    (h : Int.fract (momentOffset k n m) + momentBound k m < 1) :
    Int.fract (scaledFareyTail k n) ≠ 0 := by
  obtain ⟨hl, hu⟩ := momentOffset_bounds k n m
  rw [Int.fract] at h
  have hf : Int.fract (scaledFareyTail k n) =
      scaledFareyTail k n - ⌊momentOffset k n m⌋ := by
    apply Int.fract_eq_iff.mpr
    exact ⟨by linarith [Int.floor_le (momentOffset k n m)], by linarith,
      ⌊momentOffset k n m⌋, by ring⟩
  rw [hf]
  linarith [Int.floor_le (momentOffset k n m)]

/-- Sondow の不一致を、正の層残余と有限和の位相の比較へ還元する。 -/
theorem reduced_mismatch_iff_momentOffset {k n : ℕ} (hk : 256 ≤ k)
    (hd : gammaMediantDen n ∣ reducedMultiplier k) :
    Int.fract (reducedLog k) ≠ reducedScaled k ↔
      ∃ m, Int.fract (momentOffset k n m) + momentBound k m < 1 := by
  rw [ne_eq, reduced_match_iff_integerMultiple hk, integerMultiple_iff_fract_zero,
    ← reduced_phase_difference (by omega), reduced_phase_eq_farey_tail (by omega) hd,
    ← scaledFareyTail]
  exact ⟨fun h => (momentOffset_eventually h).exists,
    fun ⟨_, h⟩ => momentOffset_avoids_integer h⟩

/-- 分母対角線では初期の媒介分母 2 が常に実効倍率を割る。 -/
theorem gamma_irrational_iff_momentOffset :
    Irrational γ ↔ ∀ b : ℕ, 0 < b → ∃ m,
      Int.fract (momentOffset (257 * b - 1) 0 m) + momentBound (257 * b - 1) m < 1 := by
  rw [gamma_irrational_iff_denominator_diagonal]
  refine forall_congr' fun b => forall_congr' fun hb => ?_
  apply reduced_mismatch_iff_momentOffset (by omega)
  exact dvd_mul_of_dvd_right (Nat.two_dvd_centralBinom_of_one_le (by omega))
    (reducedScale _)

end DkMath.EulerGamma
