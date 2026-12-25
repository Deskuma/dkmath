/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Lib.NumberTheory.FareyGap

#print "file: DkMath.Lib.NumberTheory.SternBrocot"

noncomputable section
namespace DkMath.Lib.NumberTheory.FareyWindow

def initial : FareyWindow := ⟨0, 1, 1, 1, by decide, by decide, by decide⟩

/-- 等号では衝突した窓を保持する。 -/
def step (w : FareyWindow) (x : ℝ) :=
  if w.rightGap x < w.leftGap x then w.raiseLeft
  else if w.leftGap x < w.rightGap x then w.lowerRight else w

def orbit (x : ℝ) : ℕ → FareyWindow
  | 0 => initial
  | n + 1 => (orbit x n).step x

def Collision (x : ℝ) (n : ℕ) :=
  (orbit x n).leftGap x = (orbit x n).rightGap x

variable {x : ℝ}

theorem step_inside {w : FareyWindow} (hi : w.Inside x) : (w.step x).Inside x := by
  unfold step
  split
  · rename_i h
    exact ⟨by rw [raiseLeft_gap]; exact sub_pos.mpr h, hi.2⟩
  split
  · rename_i h
    exact ⟨hi.1, by rw [lowerRight_gap]; exact sub_pos.mpr h⟩
  exact hi

theorem orbit_inside (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) : (orbit x n).Inside x := by
  induction n with
  | zero => simpa [orbit, initial, inside_iff] using hx
  | succ n ih => exact step_inside ih

theorem growth (n : ℕ) (h : ∀ k < n, ¬ Collision x k) :
    n + 2 ≤ (orbit x n).b + (orbit x n).d := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hne := h n (Nat.lt_succ_self n)
    have hb := (orbit x n).hb
    have hd := (orbit x n).hd
    specialize ih (fun k hk => h k (by omega))
    unfold Collision at hne
    rw [orbit, step]
    split
    · simp only [raiseLeft]; omega
    split
    · simp only [lowerRight]; omega
    rename_i h₁ h₂
    exact (hne (le_antisymm (le_of_not_gt h₁) (le_of_not_gt h₂))).elim

theorem collision_multiple {n : ℕ} (h : Collision x n) :
    IntegerMultiple ((orbit x n).b + (orbit x n).d) x := by
  let w := orbit x n
  refine ⟨w.a + w.c, ?_⟩
  change (((w.b + w.d : ℕ) : ℝ) * x) = _
  rw [Nat.cast_add, Int.cast_add, ← sub_eq_zero, mediant_gap_eq_sub]
  exact sub_eq_zero.mpr h

/-- qx が整数なら、初期窓を第 0 段として遅くとも第 q−2 段で衝突する。 -/
theorem collision_by_denominator (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {q : ℕ} (hq : 0 < q) (hm : IntegerMultiple q x) :
    ∃ n, n + 2 ≤ q ∧ Collision x n := by
  have bound (k : ℕ) := (orbit x k).denominator_lower x hq (orbit_inside hx k) hm
  by_contra! h
  have hg := growth (x := x) (q - 1) (fun k hk => h k (by omega))
  have := bound (q - 1)
  omega

theorem irrational_iff_no_collision (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Irrational x ↔ ∀ n, ¬ Collision x n := by
  rw [irrational_iff_no_integer_multiple]
  constructor
  · intro h n he
    exact h _ (Nat.add_pos_left (orbit x n).hb _) (collision_multiple he)
  · intro h q hq hm
    obtain ⟨n, _, he⟩ := collision_by_denominator hx hq hm
    exact h n he

theorem irrational_iff_farey_enclosure (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Irrational x ↔ ∀ B : ℕ, ∃ w : FareyWindow, w.Inside x ∧ B < w.b + w.d := by
  constructor
  · intro h B
    have hg := growth B (fun k _ => (irrational_iff_no_collision hx).mp h k)
    exact ⟨orbit x B, orbit_inside hx B, by omega⟩
  · intro h
    apply (irrational_iff_no_integer_multiple x).mpr
    intro q hq hm
    obtain ⟨w, hi, hw⟩ := h q
    exact hw.not_ge (w.denominator_lower x hq hi hm)

/-- 停止時の共通残差は整数生成群の最小正元。 -/
theorem collision_least {n : ℕ} (h : Collision x n) :
    IsLeast {t : ℝ | t ∈ AddSubgroup.closure {x, (1 : ℝ)} ∧ 0 < t}
      (1 / (((orbit x n).b : ℝ) + (orbit x n).d)) := by
  let w := orbit x n
  obtain ⟨hl, hr⟩ := w.collision_unitFraction x h
  rw [← w.gap_integerSpan_invariant x, hl, hr, Set.pair_eq_singleton,
    ← AddSubgroup.zmultiples_eq_closure]
  have hb := w.hb
  have hp : 0 < 1 / ((w.b : ℝ) + w.d) := by positivity
  refine ⟨⟨AddSubgroup.mem_zmultiples _, hp⟩, ?_⟩
  rintro t ⟨ht, ht'⟩
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
  rw [zsmul_eq_mul] at ht' ⊢
  have hk : (0 : ℝ) < k := pos_of_mul_pos_left ht' hp.le
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  exact le_mul_of_one_le_left hp.le (by exact_mod_cast (show (1 : ℤ) ≤ k by omega))

/-- 非停止なら実際の減算軌道上で小さい方の正残差が 0 に近づく。 -/
theorem min_gap_bound (hx : Irrational x) (h₀ : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    min ((orbit x n).leftGap x) ((orbit x n).rightGap x) ∈
      Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 2)) := by
  let w := orbit x n
  have hi : w.Inside x := orbit_inside h₀ n
  have hg : (n : ℝ) + 2 ≤ (w.b : ℝ) + w.d := by
    exact_mod_cast growth n (fun k _ => (irrational_iff_no_collision h₀).mp hx k)
  let t := min (w.leftGap x) (w.rightGap x)
  have ht : 0 < t := lt_min hi.1 hi.2
  refine ⟨ht, (le_div_iff₀ (by positivity)).mpr ?_⟩
  calc
    t * (n + 2) ≤ t * (w.b + (w.d : ℝ)) := mul_le_mul_of_nonneg_left hg ht.le
    _ = w.d * t + w.b * t := by ring
    _ ≤ w.d * w.leftGap x + w.b * w.rightGap x := add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
    _ = 1 := w.conservation x

theorem rational_iff_least_positive (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ Irrational x ↔ ∃ u, IsLeast {t : ℝ | t ∈ AddSubgroup.closure {x, (1 : ℝ)} ∧ 0 < t} u := by
  constructor
  · intro h
    rw [irrational_iff_no_collision hx] at h
    push Not at h
    obtain ⟨n, hn⟩ := h
    exact ⟨_, collision_least hn⟩
  · rintro ⟨u, hu⟩ hi
    have hd : Dense (AddSubgroup.closure {x, (1 : ℝ)} : Set ℝ) := by
      rw [dense_addSubgroupClosure_pair_iff, div_one]
      exact hi
    obtain ⟨y, hg, hy⟩ := hd.exists_between hu.1.2
    exact hy.2.not_ge (hu.2 ⟨hg, hy.1⟩)

/-- 正の残差を任意に小さくできることが非停止の必要十分条件。 -/
theorem irrational_iff_small_gaps (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Irrational x ↔ ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
      min ((orbit x n).leftGap x) ((orbit x n).rightGap x) < ε := by
  constructor
  · intro hi ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    exact ⟨n, (min_gap_bound hi hx n).2.trans_lt
      ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ hε).mp hn]))⟩
  · intro h
    by_contra hr
    obtain ⟨u, hu⟩ := (rational_iff_least_positive hx).mp hr
    obtain ⟨n, hn⟩ := h u hu.1.2
    have hi := orbit_inside hx n
    rw [← (orbit x n).gap_integerSpan_invariant x] at hu
    exact hn.not_ge (le_min (hu.2 ⟨AddSubgroup.subset_closure (by simp), hi.1⟩)
      (hu.2 ⟨AddSubgroup.subset_closure (by simp), hi.2⟩))

end DkMath.Lib.NumberTheory.FareyWindow
