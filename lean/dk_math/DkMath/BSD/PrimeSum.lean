/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.BSD.Window
import DkMath.BSD.Rank
import DkMath.BSD.Local
import Mathlib.Analysis.Asymptotics.Lemmas

#print "file: DkMath.BSD.PrimeSum"

/-! # 三角形の重みを持つ有限素数冪和

係数 a(p) と除外する素数を指定する N は外部データ。
会話に現れる誤差評価は仮定として明示する。
-/
noncomputable section
namespace DkMath.BSD
open Filter Topology Asymptotics

open Classical in
def primePowers (N : ℕ) (L : ℝ) : Finset (ℕ × ℕ) :=
  let s := Finset.range ⌈Real.exp L⌉₊
  (s ×ˢ s).filter fun t => t.1.Prime ∧ ¬ t.1 ∣ N ∧ 0 < t.2 ∧ (t.1 : ℝ) ^ t.2 < Real.exp L

theorem mem_primePowers {N p j : ℕ} {L : ℝ} :
    (p, j) ∈ primePowers N L ↔
      p.Prime ∧ ¬ p ∣ N ∧ 0 < j ∧ (p : ℝ) ^ j < Real.exp L := by
  simp only [primePowers, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hb : p ^ j < ⌈Real.exp L⌉₊ := Nat.lt_ceil.mpr (by simpa using h.2.2.2)
  exact ⟨(Nat.le_pow h.2.2.1).trans_lt hb,
    ((Nat.lt_two_pow_self (n := j)).trans_le (Nat.pow_le_pow_left h.1.two_le j)).trans hb⟩

theorem weight_of_mem {N p j : ℕ} {L : ℝ} (h : (p, j) ∈ primePowers N L) :
    triangle L (j * Real.log p) = L - j * Real.log p := by
  obtain ⟨hp, _, _, hlt⟩ := mem_primePowers.mp h
  have hlog := (Real.log_lt_iff_lt_exp (pow_pos (Nat.cast_pos.mpr hp.pos) j)).mpr hlt
  rw [Real.log_pow] at hlog
  rw [prime_weight hp, max_eq_left (sub_nonneg.mpr hlog.le)]

def primeSum (N : ℕ) (a : ℕ → ℤ) (L : ℝ) : ℝ :=
  -2 / L ^ 2 * ∑ t ∈ primePowers N L,
    (L - t.2 * Real.log t.1) * tracePower t.1 (a t.1) t.2 * Real.log t.1 / (t.1 : ℝ) ^ t.2

theorem primeSum_triangle (N : ℕ) (a : ℕ → ℤ) (L : ℝ) :
    primeSum N a L = -2 / L ^ 2 * ∑ t ∈ primePowers N L,
      triangle L (t.2 * Real.log t.1) * tracePower t.1 (a t.1) t.2 *
        Real.log t.1 / (t.1 : ℝ) ^ t.2 := by
  unfold primeSum
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨p, j⟩ h
  rw [weight_of_mem h]

variable {E : WeierstrassCurve ℚ} (F : Continuation E) (N : ℕ) (a : ℕ → ℤ)

/-- 仮定 O(1/L) の定式化。データと曲線の一致を含め、評価の成立は別問題。 -/
def PrimeEstimate : Prop :=
  (fun L => primeSum N a L - ((analyticOrderAt F.L 1).toNat : ℝ)) =O[atTop]
    (fun L : ℝ => L⁻¹)

theorem primeSum_limit (h : PrimeEstimate F N a) :
    Tendsto (primeSum N a) atTop (𝓝 ((analyticOrderAt F.L 1).toNat : ℝ)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact Asymptotics.IsBigO.trans_tendsto h tendsto_inv_atTop_zero

theorem rankFormula_iff_primeSum [E.IsElliptic] [Module.Finite ℤ E.toAffine.Point]
    (h : PrimeEstimate F N a) :
    RankFormula F ↔ Tendsto (primeSum N a) atTop (𝓝 (algebraicRank E : ℝ)) := by
  have ht := primeSum_limit F N a h
  constructor
  · intro hr
    unfold RankFormula at hr
    simpa only [hr, ENat.toNat_natCast] using ht
  · intro hl
    have he := Nat.cast_injective (R := ℝ) (tendsto_nhds_unique ht hl)
    unfold RankFormula
    rw [← he, ENat.natCast_toNat_eq_self.mpr (F.order_finite 1)]

end DkMath.BSD
