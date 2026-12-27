/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.MomentAsymptotic

#print "file: DkMath.EulerGamma.OddComponent"

noncomputable section
namespace DkMath.EulerGamma
open Filter Topology

/-- j = 0,1,... に奇数 3,5,... を対応させる。 -/
def oddBase (j : ℕ) : ℝ := 2 * ((j : ℝ) + 1) + 1

def oddAtom (j k : ℕ) : ℝ := ((k : ℝ) + 1) * layerDifference (j + 1) k

def oddComponent (j m : ℕ) := ∑' i : ℕ, oddAtom j (i + m)

def oddRest (j m : ℕ) := ∑' i : ℕ, oddComponent (i + j) m

theorem oddBase_gt (j : ℕ) : 1 < oddBase j := by
  unfold oddBase
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem oddAtom_pos (j k : ℕ) : 0 < oddAtom j k := by
  unfold oddAtom layerDifference
  positivity

theorem oddAtom_eq (j k : ℕ) :
    let a := oddBase j
    oddAtom j k = (1 / a ^ 2) ^ k *
      (2 / a ^ 2 + 2 / a ^ 3 - 2 / a ^ 3 / (2 * k + 3)) := by
  have ha : 0 < oddBase j := lt_trans zero_lt_one (oddBase_gt j)
  unfold oddAtom layerDifference
  simp only [div_pow, one_pow, pow_add, pow_mul]
  rw [show 2 * ((j : ℝ) + 1) + 1 = oddBase j from rfl]
  field_simp
  ring

private theorem atom_sum (k : ℕ) :
    HasSum (fun j => oddAtom j k) (((k : ℝ) + 1) * layerDrop k) :=
  (layerDrop_hasSum k).mul_left _

private theorem atom_prod (m : ℕ) :
    Summable (fun z : ℕ × ℕ => oddAtom z.2 (z.1 + m)) := by
  refine (summable_prod_of_nonneg (f := fun z : ℕ × ℕ => oddAtom z.2 (z.1 + m))
    (fun z => (oddAtom_pos z.2 (z.1 + m)).le)).mpr
    ⟨fun k => (atom_sum (k + m)).summable, ?_⟩
  simp_rw [fun k => (atom_sum k).tsum_eq]
  exact ((hasSum_nat_add_iff' m).mpr hasSum_weightedDrop).summable

theorem component_summable (j m : ℕ) : Summable (fun i => oddAtom j (i + m)) :=
  (atom_prod m).prod_symm.prod_factor j

theorem component_pos (j m : ℕ) : 0 < oddComponent j m :=
  (component_summable j m).tsum_pos (fun _ => (oddAtom_pos _ _).le) 0 (oddAtom_pos _ _)

theorem components_sum (m : ℕ) :
    HasSum (fun j => oddComponent j m) (momentTail m) := by
  have hs := ((hasSum_nat_add_iff' m).mpr hasSum_weightedDrop)
  have ht := Summable.tsum_comm (f := fun i j : ℕ => oddAtom j (i + m)) (atom_prod m)
  simp_rw [fun k => (atom_sum k).tsum_eq] at ht
  have he : (∑' j, oddComponent j m) = momentTail m := ht.trans hs.tsum_eq
  rw [← he]
  exact (atom_prod m).prod_symm.prod.hasSum

theorem rest_summable (j m : ℕ) : Summable (fun i => oddComponent (i + j) m) :=
  (summable_nat_add_iff j).mpr (components_sum m).summable

theorem rest_zero (m : ℕ) : oddRest 0 m = momentTail m := (components_sum m).tsum_eq

theorem oddRest_step (j m : ℕ) :
    oddRest j m = oddComponent j m + oddRest (j + 1) m := by
  simpa only [oddRest, zero_add, Nat.add_assoc, Nat.add_comm 1 j] using
    (rest_summable j m).tsum_eq_zero_add

theorem rest_pos (j m : ℕ) : 0 < oddRest j m :=
  (rest_summable j m).tsum_pos (fun _ => (component_pos _ _).le) 0 (component_pos _ _)

private theorem ratio_lt (j : ℕ) : 1 / oddBase j ^ 2 < 1 := by
  have h := oddBase_gt j
  rw [div_lt_one (by positivity)]
  nlinarith

def oddLead (j : ℕ) : ℝ := 2 / (oddBase j * (oddBase j - 1))

/-- 各奇数成分の幾何主項からの不足。 -/
theorem component_defect (j m : ℕ) :
    let a := oddBase j
    HasSum (fun i : ℕ => (1 / a ^ 2) ^ i * (2 / a ^ 3 / (2 * ((i : ℝ) + m) + 3)))
      (oddLead j - (a ^ 2) ^ m * oddComponent j m) := by
  have ha := oddBase_gt j
  have h := (hasSum_geometric_of_lt_one (by positivity) (ratio_lt j)).mul_right
    (2 / oddBase j ^ 2 + 2 / oddBase j ^ 3)
  have he : oddLead j = (1 - 1 / oddBase j ^ 2)⁻¹ *
      (2 / oddBase j ^ 2 + 2 / oddBase j ^ 3) := by
    have hp : 0 < oddBase j - 1 := by linarith
    have hh : 0 < oddBase j ^ 2 - 1 := by nlinarith
    unfold oddLead
    field_simp
    ring
  dsimp only
  rw [he]
  apply (h.sub ((component_summable j m).hasSum.mul_left ((oddBase j ^ 2) ^ m))).congr_fun
  intro i
  rw [oddAtom_eq]
  simp only [Nat.cast_add, pow_add, div_pow, one_pow]
  field_simp
  ring

theorem component_lt (j m : ℕ) :
    (oddBase j ^ 2) ^ m * oddComponent j m < oddLead j := by
  have ha := oddBase_gt j
  have h := component_defect j m
  rw [← sub_pos, ← h.tsum_eq]
  exact h.summable.tsum_pos (fun _ => by positivity) 0 (by positivity)

theorem component_defect_limit (j : ℕ) :
    let a := oddBase j
    Tendsto (fun m : ℕ => (m : ℝ) * (oddLead j - (a ^ 2) ^ m * oddComponent j m))
      atTop (𝓝 (1 / (a * (a ^ 2 - 1)))) := by
  have ha := oddBase_gt j
  let a := oddBase j
  have hp : 1 < a := ha
  let f := fun m i : ℕ => (m : ℝ) * ((1 / a ^ 2) ^ i *
    (2 / a ^ 3 / (2 * ((i : ℝ) + m) + 3)))
  have hg := hasSum_geometric_of_lt_one (by positivity) (ratio_lt j)
  have hlim : (∑' i : ℕ, (1 / a ^ 2) ^ i * (1 / a ^ 3)) = 1 / (a * (a ^ 2 - 1)) := by
    rw [(hg.mul_right (1 / a ^ 3)).tsum_eq]
    change (1 - 1 / a ^ 2)⁻¹ * _ = _
    have hh : 0 < a ^ 2 - 1 := by nlinarith
    field_simp
  have he (m : ℕ) : (m : ℝ) * (oddLead j - (a ^ 2) ^ m * oddComponent j m) =
      ∑' i, f m i := ((component_defect j m).mul_left (m : ℝ)).tsum_eq.symm
  change Tendsto (fun m : ℕ => (m : ℝ) * (oddLead j - (a ^ 2) ^ m * oddComponent j m))
    atTop (𝓝 (1 / (a * (a ^ 2 - 1))))
  simp_rw [he, ← hlim]
  apply tendsto_tsum_of_dominated_convergence (hg.summable.mul_right (1 / a ^ 3))
  · intro i
    have ht := (tendsto_add_mul_div_add_mul_atTop_nhds (0 : ℝ) (2 * i + 3) 2
      (d := 2) (by norm_num)).const_mul ((1 / a ^ 2) ^ i * (1 / a ^ 3))
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0), mul_one] at ht
    apply ht.congr'
    filter_upwards with m
    unfold f
    rw [show 2 * ((i : ℝ) + m) + 3 = 2 * i + 3 + 2 * m by ring]
    ring
  · filter_upwards with m i
    change ‖f m i‖ ≤ (1 / a ^ 2) ^ i * (1 / a ^ 3)
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) i]


private theorem rest_bound (j m : ℕ) :
    oddRest j m ≤ (1 / oddBase j ^ 2) ^ m * (4 * oddZeta 2) := by
  have h := ((oddZeta_summable 2 (by decide)).hasSum.mul_left 4).mul_left
    ((1 / oddBase j ^ 2) ^ m)
  apply hasSum_le _ (rest_summable j m).hasSum h
  intro i
  have ha := oddBase_gt (i + j)
  have hb := oddBase_gt i
  have hc := oddBase_gt j
  have h1 : oddBase i ≤ oddBase (i + j) := by
    simp only [oddBase, Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have h2 : oddBase j ≤ oddBase (i + j) := by
    simp only [oddBase, Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hp : 0 < oddBase (i + j) - 1 := by linarith
  calc
    _ ≤ (1 / oddBase (i + j) ^ 2) ^ m * oddLead (i + j) := by
      rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
      exact (component_lt _ _).le
    _ ≤ (1 / oddBase j ^ 2) ^ m * (4 * (1 / oddBase i ^ 2)) := by
      apply mul_le_mul _ _ (by unfold oddLead; positivity) (by positivity)
      · gcongr
      · unfold oddLead
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show 2 ≤ oddBase i by unfold oddBase; linarith [Nat.cast_nonneg (α := ℝ) i]]

/-- 先頭以外は隣の基底との比で指数的に消える。 -/
theorem later_bases_limit (j : ℕ) :
    Tendsto (fun m : ℕ => m * ((oddBase j ^ 2) ^ m * oddRest (j + 1) m)) atTop (𝓝 0) := by
  have ha := oddBase_gt j
  have hb := oddBase_gt (j + 1)
  have hr : oddBase j < oddBase (j + 1) := by
    simp only [oddBase, Nat.cast_add, Nat.cast_one]
    linarith
  have h := (tendsto_self_mul_const_pow_of_lt_one
    (r := oddBase j ^ 2 * (1 / oddBase (j + 1) ^ 2)) (by positivity)
    (by rw [← mul_div_assoc, mul_one, div_lt_one (by positivity)]; nlinarith)).mul_const
      (4 * oddZeta 2)
  rw [zero_mul] at h
  apply squeeze_zero _ _ h
  · intro m
    have := rest_pos (j + 1) m
    positivity
  · intro m
    rw [mul_pow, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (rest_bound _ _) (by positivity)) (by positivity)

theorem oddRest_defect_limit (j : ℕ) :
    let a := oddBase j
    Tendsto (fun m : ℕ => (m : ℝ) * (oddLead j - (a ^ 2) ^ m * oddRest j m))
      atTop (𝓝 (1 / (a * (a ^ 2 - 1)))) := by
  have h := (component_defect_limit j).sub (later_bases_limit j)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with m
  rw [oddRest_step j m]
  ring

theorem oddRest_limit (j : ℕ) :
    Tendsto (fun m : ℕ => (oddBase j ^ 2) ^ m * oddRest j m) atTop (𝓝 (oddLead j)) := by
  have h := (oddRest_defect_limit j).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := (tendsto_const_nhds (x := oddLead j)).sub h
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [mul_div_cancel_left₀ _ (by positivity), sub_sub_cancel]

theorem momentTail_second :
    Tendsto (fun m : ℕ => (m : ℝ) * (9 ^ m * momentTail m - 1 / 3))
      atTop (𝓝 (-(1 / 24))) := by
  have h := oddRest_defect_limit 0
  norm_num [oddLead, oddBase, rest_zero] at h
  simpa only [← mul_neg, neg_sub] using h.neg

theorem momentTail_after_three :
    Tendsto (fun m : ℕ => 25 ^ m * (momentTail m - oddComponent 0 m)) atTop (𝓝 (1 / 10)) := by
  have he (m : ℕ) : momentTail m - oddComponent 0 m = oddRest 1 m := by
    rw [← rest_zero, oddRest_step 0, add_sub_cancel_left]
  simp_rw [he]
  have h := oddRest_limit 1
  norm_num [oddBase, oddLead] at h
  exact h

end DkMath.EulerGamma
