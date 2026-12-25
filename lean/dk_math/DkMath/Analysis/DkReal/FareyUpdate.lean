/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Analysis.DkReal.IntegerGrid
import DkMath.Lib.NumberTheory.SternBrocot

#print "file: DkMath.Analysis.DkReal.FareyUpdate"

namespace DkMath.Analysis.DkReal
open Lib.NumberTheory Lib.NumberTheory.FareyWindow Filter Topology

def mediantQ (w : FareyWindow) : ℚ := ((w.a : ℚ) + w.c) / (w.b + w.d)

theorem cast_mediantQ (w : FareyWindow) : (mediantQ w : ℝ) = w.mediant := by
  simp [mediantQ, mediant]

/-- 閉区間が媒介分数に触れる場合も保留する。 -/
def selectStep (I : GapInterval) (w : FareyWindow) : Option FareyWindow :=
  if I.hi < mediantQ w then some w.lowerRight
  else if mediantQ w < I.lo then some w.raiseLeft else none

theorem pending_iff (I : GapInterval) (w : FareyWindow) :
    selectStep I w = none ↔ I.lo ≤ mediantQ w ∧ mediantQ w ≤ I.hi := by
  unfold selectStep
  split <;> try split
  all_goals simp_all

theorem selectStep_sound {I : GapInterval} {w v : FareyWindow} {x : ℝ}
    (hx : x ∈ Set.Icc (I.lo : ℝ) (I.hi : ℝ)) (hs : selectStep I w = some v) :
    v = w.step x ∧ w.leftGap x ≠ w.rightGap x := by
  have hb := w.hb
  have hp : 0 < (w.b : ℝ) + w.d := by positivity
  unfold selectStep at hs
  split at hs
  · rename_i h
    have ht : x < w.mediant := hx.2.trans_lt (by rw [← cast_mediantQ]; exact_mod_cast h)
    have hg : w.leftGap x < w.rightGap x := by
      rw [← sub_neg, ← mediant_gap_eq_sub, sub_neg, mul_comm]
      exact (lt_div_iff₀ hp).mp ht
    rw [step, ite_eq_right hg.not_gt, ite_eq_left hg]
    exact ⟨(Option.some.inj hs).symm, hg.ne⟩
  split at hs
  · rename_i h
    have ht : w.mediant < x := lt_of_lt_of_le (by rw [← cast_mediantQ]; exact_mod_cast h) hx.1
    have hg : w.rightGap x < w.leftGap x := by
      rw [← sub_pos, ← mediant_gap_eq_sub, sub_pos, mul_comm]
      exact (div_lt_iff₀ hp).mp ht
    rw [step, ite_eq_left hg]
    exact ⟨(Option.some.inj hs).symm, hg.ne'⟩
  contradiction

variable (x : DkMath.Analysis.DkReal) (w : FareyWindow)

theorem always_pending_iff :
    (∀ n, selectStep (x.interval n) w = none) ↔ semanticValue x = w.mediant := by
  have he (n : ℕ) : selectStep (x.interval n) w = none ↔
      w.mediant ∈ Set.Icc (lowerReal x n) (upperReal x n) := by
    rw [pending_iff, ← cast_mediantQ, Set.mem_Icc]
    unfold lowerReal upperReal
    norm_cast
  simp only [he]
  exact ⟨fun h => (eq_semanticValue_of_mem_all_intervals x _ h).symm,
    fun h n => h ▸ semanticValue_mem_interval x n⟩

theorem eventually_step (h : semanticValue x ≠ w.mediant) :
    ∀ᶠ n in atTop, selectStep (x.interval n) w = some (w.step (semanticValue x)) := by
  have hn : ∀ᶠ n in atTop, selectStep (x.interval n) w ≠ none := by
    rcases lt_or_gt_of_ne h with hl | hr
    · filter_upwards [(tendsto_upperReal_semanticValue x).eventually (gt_mem_nhds hl)] with n hn
      intro he
      have hm := ((pending_iff _ _).mp he).2
      rw [← cast_mediantQ] at hn
      exact hn.not_ge (by unfold upperReal; exact_mod_cast hm)
    · filter_upwards [(tendsto_lowerReal_semanticValue x).eventually (lt_mem_nhds hr)] with n hn
      intro he
      have hm := ((pending_iff _ _).mp he).1
      rw [← cast_mediantQ] at hn
      exact hn.not_ge (by unfold lowerReal; exact_mod_cast hm)
  filter_upwards [hn] with n hn
  cases he : selectStep (x.interval n) w with
  | none => exact (hn he).elim
  | some v => exact congrArg some (selectStep_sound (semanticValue_mem_interval x n) he).1

/-- 同じ有理区間を再利用し、途中で保留した場合は none を返す。 -/
def follow (I : GapInterval) (start : FareyWindow) : ℕ → Option FareyWindow
  | 0 => some start
  | k + 1 => (follow I start k).bind (selectStep I)

theorem follow_inside {I : GapInterval} {y : ℝ} {start v : FareyWindow}
    (hy : y ∈ Set.Icc (I.lo : ℝ) (I.hi : ℝ)) (hi : start.Inside y)
    {k : ℕ} (hs : follow I start k = some v) : v.Inside y := by
  induction k generalizing v with
  | zero => exact (Option.some.inj hs) ▸ hi
  | succ k ih =>
    obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.mp hs
    rw [(selectStep_sound hy hv).1]
    exact step_inside (ih hu)

/-- 成功した全ての分岐は実数版の軌道と一致し、途中に衝突はない。 -/
theorem follow_sound {I : GapInterval} {y : ℝ} {v : FareyWindow}
    (hy : y ∈ Set.Icc (I.lo : ℝ) (I.hi : ℝ))
    {k : ℕ} (hs : follow I initial k = some v) :
    v = orbit y k ∧ ∀ j < k, ¬ Collision y j := by
  induction k generalizing v with
  | zero => exact ⟨(Option.some.inj hs).symm, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨rfl, hn⟩ := ih hu
    obtain ⟨he, hne⟩ := selectStep_sound hy hv
    refine ⟨he, ?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h
    · exact hne
    · exact hn j h

/-- 各有限経路が確定する必要十分条件。深度は経路長とは独立に選ぶ。 -/
theorem eventually_follow_iff (k : ℕ) :
    (∀ᶠ n in atTop, follow (x.interval n) initial k = some (orbit (semanticValue x) k)) ↔
      ∀ j < k, ¬ Collision (semanticValue x) j := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists
    exact (follow_sound (semanticValue_mem_interval x n) hn).2
  · induction k with
    | zero => exact fun _ => Eventually.of_forall fun _ => rfl
    | succ k ih =>
      intro h
      have he := eventually_step x (orbit (semanticValue x) k)
        (fun eq => h k (by omega) ((collision_iff _ _).mpr eq))
      filter_upwards [ih (fun j hj => h j (by omega)), he] with n hn hs
      rw [follow, hn]
      exact hs

theorem irrational_iff_follow (hx : semanticValue x ∈ Set.Ioo (0 : ℝ) 1) :
    Irrational (semanticValue x) ↔
      ∀ k : ℕ, ∃ n : ℕ, ∃ v, follow (x.interval n) initial k = some v := by
  rw [irrational_iff_no_collision hx]
  constructor
  · intro h k
    obtain ⟨n, hn⟩ := ((eventually_follow_iff x k).mpr (fun j _ => h j)).exists
    exact ⟨n, _, hn⟩
  · intro h j
    obtain ⟨n, v, hv⟩ := h (j + 1)
    exact (follow_sound (semanticValue_mem_interval x n) hv).2 j (by omega)

end DkMath.Analysis.DkReal
