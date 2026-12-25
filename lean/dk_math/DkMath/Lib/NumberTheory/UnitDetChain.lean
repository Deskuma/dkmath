/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Lib.NumberTheory.IntegerGap
import DkMath.Lib.NumberTheory.FareyGap

#print "file: DkMath.Lib.NumberTheory.UnitDetChain"

/-! # 行列式 1 の有理近似列と分母の増分 -/
noncomputable section
namespace DkMath.Lib.NumberTheory
open Filter Topology

/-- 向きが一定で分母が狭義単調増加する隣接分数列。 -/
structure UnitDetChain where
  A : ℕ → ℤ
  B : ℕ → ℕ
  pos : ∀ n, 0 < B n
  mono : StrictMono B
  det : ∀ n, (B n : ℤ) * A (n + 1) - A n * B (n + 1) = 1

namespace UnitDetChain
variable (c : UnitDetChain) {x : ℝ}

def value (n : ℕ) : ℝ := (c.A n : ℝ) / c.B n
def step (n : ℕ) : ℕ := c.B (n + 1) - c.B n

theorem delta (n : ℕ) : c.value (n + 1) - c.value n =
    1 / ((c.B n : ℝ) * c.B (n + 1)) :=
  FareyWindow.width ⟨_, _, _, _, c.pos n, c.pos (n + 1), c.det n⟩

theorem step_pos (n : ℕ) : 0 < c.step n :=
  Nat.sub_pos_of_lt (c.mono (Nat.lt_succ_self n))

/-- 前後の分母の和は中央の分母の整数倍。狭義増加性から倍率は少なくとも 2。 -/
theorem step_mono : Monotone c.step := by
  apply monotone_nat_of_le_succ
  intro n
  let m := c.B n * c.A (n + 1 + 1) - c.A n * c.B (n + 1 + 1)
  have he : (c.B n : ℤ) + c.B (n + 1 + 1) = m * c.B (n + 1) := by
    unfold m
    linarith only [congrArg (fun z : ℤ => c.B (n + 1 + 1) * z) (c.det n),
      congrArg (fun z : ℤ => c.B n * z) (c.det (n + 1))]
  have hp := c.pos n
  have hq := c.pos (n + 1)
  have hr : c.B (n + 1) < c.B (n + 1 + 1) := c.mono (Nat.lt_succ_self (n + 1))
  have hm : 2 ≤ m := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right (show m ≤ 1 by omega) (Int.natCast_nonneg (c.B (n + 1)))
    omega
  have := mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg (c.B (n + 1)))
  unfold step
  omega

private theorem telescope {f : ℕ → ℝ} {y : ℝ} (ht : Tendsto f atTop (𝓝 y))
    (hf : ∀ i, 0 ≤ f (i + 1) - f i) (n : ℕ) :
    HasSum (fun i => f (n + i + 1) - f (n + i)) (y - f n) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => hf (n + i)) _).mpr
  have hn : Tendsto (fun i => n + i) atTop atTop := by
    simpa only [Nat.add_comm n] using tendsto_add_atTop_nat n
  have h := (ht.comp hn).sub_const (f n)
  apply h.congr'
  filter_upwards with m
  simpa [Function.comp_def, Nat.add_assoc] using
    (Finset.sum_range_sub (fun i => f (n + i)) m).symm

theorem tail (ht : Tendsto c.value atTop (𝓝 x)) (n : ℕ) :
    HasSum (fun i : ℕ => 1 / ((c.B (n + i) : ℝ) * c.B (n + i + 1))) (x - c.value n) := by
  have h := telescope ht (fun i => by rw [c.delta]; positivity) n
  simpa only [c.delta] using h

/-- 分母増分で重み付けした尾部はちょうど分母の逆数。 -/
theorem weighted_tail (n : ℕ) :
    HasSum (fun i : ℕ => (c.step (n + i) : ℝ) * (1 / ((c.B (n + i) : ℝ) * c.B (n + i + 1))))
      (1 / (c.B n : ℝ)) := by
  have ht : Tendsto (fun i => -(1 / (c.B i : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop
      (tendsto_natCast_atTop_atTop.comp c.mono.tendsto_atTop)).neg
  have he (i : ℕ) : -(1 / (c.B (i + 1) : ℝ)) - -(1 / (c.B i : ℝ)) =
      (c.step i : ℝ) * (1 / ((c.B i : ℝ) * c.B (i + 1))) := by
    have := c.pos i
    have := c.pos (i + 1)
    rw [step, Nat.cast_sub (c.mono.monotone (Nat.le_succ _))]
    field_simp
    ring
  simpa only [he, sub_neg_eq_add, zero_add] using
    telescope ht (fun i => by rw [he]; positivity) n

theorem error_bound (ht : Tendsto c.value atTop (𝓝 x)) (n : ℕ) :
    0 < (c.B n : ℝ) * x - c.A n ∧
      (c.B n : ℝ) * x - c.A n ≤ 1 / (c.step n : ℝ) := by
  have hb := c.pos n
  have hs := c.step_pos n
  have he : (c.B n : ℝ) * x - c.A n = c.B n * (x - c.value n) := by
    rw [value, mul_sub, mul_div_cancel₀ _ (by positivity)]
  rw [he]
  constructor
  · have hm : StrictMono c.value := strictMono_nat_of_lt_succ fun i => by
      have := c.pos i
      have := c.pos (i + 1)
      rw [← sub_pos, delta]
      positivity
    exact mul_pos (by positivity) (sub_pos.mpr ((hm (Nat.lt_succ_self n)).trans_le
      (hm.monotone.ge_of_tendsto ht _)))
  · have h := hasSum_le
      (fun i => mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (c.step_mono (Nat.le_add_right n i))) (by positivity))
      ((c.tail ht n).mul_left (c.step n : ℝ)) (c.weighted_tail n)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < c.B n)] at h
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < c.step n)]
    linarith only [h]

/-- 増分が一定になれば極限の分母と整数化残余を同時に決められる。 -/
theorem stable_error (ht : Tendsto c.value atTop (𝓝 x)) {n : ℕ}
    (hs : ∀ i, c.step (n + i) = c.step n) :
    (c.B n : ℝ) * x - c.A n = 1 / (c.step n : ℝ) := by
  have hw := c.weighted_tail n
  simp only [hs] at hw
  have he := ((c.tail ht n).mul_left (c.step n : ℝ)).unique hw
  have := c.pos n
  have := c.step_pos n
  unfold value at he
  field_simp at he ⊢
  linarith

theorem irrational_iff_step_atTop (ht : Tendsto c.value atTop (𝓝 x)) :
    Irrational x ↔ Tendsto c.step atTop atTop := by
  constructor
  · intro hi
    apply tendsto_atTop_atTop_of_monotone' c.step_mono
    intro hb
    obtain ⟨n, hn⟩ := Nat.sSup_mem (Set.range_nonempty c.step) hb
    have hs (i : ℕ) : c.step (n + i) = c.step n :=
      le_antisymm (hn.symm ▸ show c.step (n + i) ≤ sSup (Set.range c.step) from
        le_csSup hb (Set.mem_range_self _)) (c.step_mono (Nat.le_add_right _ _))
    have he := c.stable_error ht hs
    have hp := c.pos n
    apply hi
    refine ⟨((c.A n : ℚ) + 1 / c.step n) / c.B n, ?_⟩
    push_cast
    rw [div_eq_iff (by positivity)]
    linarith
  · intro hd
    apply irrational_of_integer_gap x c.A (fun i => c.B i)
    · intro i
      simpa using (c.error_bound ht i).1.ne'
    · simp only [Int.cast_natCast]
      exact squeeze_zero (fun i => (c.error_bound ht i).1.le) (fun i => (c.error_bound ht i).2)
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd))

theorem irrational_of_geometric (ht : Tendsto c.value atTop (𝓝 x))
    {r : ℝ} (hr : 1 < r) (hg : ∀ n, r * c.B n ≤ (c.B (n + 1) : ℝ)) : Irrational x := by
  apply (c.irrational_iff_step_atTop ht).mpr
  have h := (tendsto_natCast_atTop_atTop.comp c.mono.tendsto_atTop :
    Tendsto (fun n => (c.B n : ℝ)) atTop atTop).const_mul_atTop (sub_pos.mpr hr)
  apply c.step_mono.tendsto_atTop_atTop
  intro b
  obtain ⟨n, hn⟩ := (h.eventually (eventually_ge_atTop (b : ℝ))).exists
  refine ⟨n, Nat.cast_le (α := ℝ) |>.mp ?_⟩
  rw [step, Nat.cast_sub (c.mono.monotone (Nat.le_succ _))]
  simp only [Function.comp_apply] at hn
  linarith [hg n]

end UnitDetChain
end DkMath.Lib.NumberTheory
