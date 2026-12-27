/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Analysis.DkReal.FareyUpdate

#print "file: DkMath.Analysis.DkReal.AdaptiveFarey"

namespace DkMath.Analysis.DkReal
open Lib.NumberTheory Lib.NumberTheory.FareyWindow Filter

/-- 観測回数とは別に、確定した分岐の数を保持する。 -/
structure FareyState where
  window : FareyWindow
  moves : ℕ
  deriving DecidableEq

namespace FareyState

def start : FareyState := ⟨initial, 0⟩

/-- 保留した窓は次の観測にそのまま渡す。 -/
def observe (s : FareyState) (I : GapInterval) : FareyState :=
  match selectStep I s.window with
  | none => s
  | some v => ⟨v, s.moves + 1⟩

def Valid (s : FareyState) (y : ℝ) : Prop :=
  s.window = orbit y s.moves ∧ ∀ j < s.moves, ¬ Collision y j

theorem observe_valid {s : FareyState} {I : GapInterval} {y : ℝ}
    (hs : s.Valid y) (hy : y ∈ Set.Icc (I.lo : ℝ) (I.hi : ℝ)) :
    (s.observe I).Valid y := by
  unfold observe
  split
  · exact hs
  · rename_i v hv
    obtain ⟨he, hn⟩ := selectStep_sound hy hv
    rw [hs.1] at he hn
    refine ⟨he, ?_⟩
    intro j hj
    change j < s.moves + 1 at hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h
    · exact hn
    · exact hs.2 j h

/-- 任意の証明書列を有限回だけ読み、毎回一手まで進める。 -/
def run (obs : ℕ → GapInterval) : ℕ → FareyState
  | 0 => start
  | n + 1 => (run obs n).observe (obs n)

theorem run_valid {obs : ℕ → GapInterval} {y : ℝ}
    (hy : ∀ n, y ∈ Set.Icc ((obs n).lo : ℝ) ((obs n).hi : ℝ)) (n : ℕ) :
    (run obs n).Valid y := by
  induction n with
  | zero => exact ⟨rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih => exact observe_valid ih (hy n)

theorem moves_mono (obs : ℕ → GapInterval) : Monotone (fun n => (run obs n).moves) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [run, observe]
  split
  · exact le_rfl
  · exact Nat.le_succ _

theorem Valid.denominator_bound {s : FareyState} {y : ℝ} (hs : s.Valid y)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) {q : ℕ} (hq : 0 < q) (hm : IntegerMultiple q y) :
    s.moves + 2 ≤ s.window.b + s.window.d ∧ s.window.b + s.window.d ≤ q := by
  rw [hs.1]
  exact ⟨growth _ hs.2, denominator_lower _ _ hq (orbit_inside hy _) hm⟩

end FareyState

open FareyState

/-- 精度の選び方は任意。深度が無限大に向かえば各非衝突段を通過する。 -/
def adaptive (x : DkMath.Analysis.DkReal) (depth : ℕ → ℕ) :=
  run (fun n => x.interval (depth n))

variable (x : DkMath.Analysis.DkReal) {depth : ℕ → ℕ}

theorem adaptive_valid (depth : ℕ → ℕ) (n : ℕ) :
    (adaptive x depth n).Valid (semanticValue x) :=
  run_valid (fun i => semanticValue_mem_interval x (depth i)) n

theorem adaptive_reaches_iff (hd : Tendsto depth atTop atTop) (k : ℕ) :
    (∃ n, k ≤ (adaptive x depth n).moves) ↔
      ∀ j < k, ¬ Collision (semanticValue x) j := by
  constructor
  · rintro ⟨n, hn⟩ j hj
    exact (adaptive_valid x depth n).2 j (hj.trans_le hn)
  · induction k with
    | zero => exact fun _ => ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      intro h
      obtain ⟨n, hn⟩ := ih (fun j hj => h j (by omega))
      have he := eventually_step x (orbit (semanticValue x) k)
        (fun eq => h k (by omega) ((collision_iff _ _).mpr eq))
      obtain ⟨m, hm, hs⟩ := ((eventually_ge_atTop n).and (hd.eventually he)).exists
      have hkm : k ≤ (adaptive x depth m).moves :=
        hn.trans (moves_mono (fun i => x.interval (depth i)) hm)
      rcases hkm.eq_or_lt with hk | hk
      · refine ⟨m + 1, ?_⟩
        have hw := (adaptive_valid x depth m).1
        rw [← hk] at hw
        change k + 1 ≤ ((adaptive x depth m).observe (x.interval (depth m))).moves
        rw [observe, hw, hs]
        exact Nat.succ_le_succ hkm
      · exact ⟨m, hk⟩

theorem adaptive_unbounded_iff (hd : Tendsto depth atTop atTop)
    (hx : semanticValue x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (adaptive x depth n).moves) atTop atTop ↔
      Irrational (semanticValue x) := by
  rw [irrational_iff_no_collision hx]
  constructor
  · intro h j
    exact (adaptive_reaches_iff x hd (j + 1)).mp
      ((h.eventually (eventually_ge_atTop _)).exists) j (by omega)
  · intro h
    apply tendsto_atTop.2
    intro k
    obtain ⟨n, hn⟩ := (adaptive_reaches_iff x hd k).mpr (fun j _ => h j)
    exact (eventually_ge_atTop n).mono fun _ hm =>
      hn.trans (moves_mono (fun i => x.interval (depth i)) hm)

end DkMath.Analysis.DkReal
