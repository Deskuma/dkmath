/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.Gap.Generation
import Mathlib.Analysis.SpecificLimits.Normed

#print "file: DkMath.Lib.Cosmic.Gap.Closure"

/-! # 有限保存と極限で残る項 -/
namespace DkMath.Lib.Cosmic.Gap
open Filter Topology CosmicFormula

/-- 残りの底の極限が b∞ のとき、部分和の極限には b∞^d が残る。 -/
theorem nested_body_limit (d : ℕ) (a b : ℕ → ℝ)
    (h : ∀ n, b n = a n + b (n + 1)) {l : ℝ} (hl : Tendsto b atTop (𝓝 l)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, a n * GTail d 1 (a n) (b (n + 1)))
      atTop (𝓝 (b 0 ^ d - l ^ d)) := by
  apply (tendsto_const_nhds.sub (hl.pow d)).congr'
  exact Eventually.of_forall fun N => (eq_sub_of_add_eq (nested_gap_conservation d a b h N)).symm

/-- 底が 0 に近づいても、次数 0 には残余 1 がある。 -/
theorem nested_body_hasSum (d : ℕ) (a b : ℕ → ℝ)
    (h : ∀ n, b n = a n + b (n + 1)) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    {l : ℝ} (hl : Tendsto b atTop (𝓝 l)) :
    HasSum (fun n => a n * GTail d 1 (a n) (b (n + 1))) (b 0 ^ d - l ^ d) := by
  have hn (n : ℕ) : 0 ≤ a n * GTail d 1 (a n) (b (n + 1)) := by
    apply mul_nonneg (ha n)
    unfold GTail
    exact Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (ha n) _)) (pow_nonneg (hb _) _)
  exact (hasSum_iff_tendsto_nat_of_nonneg hn _).mpr (nested_body_limit d a b h hl)

/-- 二分分割の有限段の和と未展開部分。 -/
theorem halves_closure (N : ℕ) :
    (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1)) + (1 / 2 : ℝ) ^ N = 1 := by
  have h := nested_gap_conservation 1 (fun i => (1 / 2 : ℝ) ^ (i + 1))
    (fun i => (1 / 2 : ℝ) ^ i) (fun n => by rw [pow_succ]; ring) N
  simpa only [GTail_self_eq_one, mul_one, pow_one, pow_zero] using h

end DkMath.Lib.Cosmic.Gap
