/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.Gap.Hasse
import DkMath.KUS.Core

#print "file: DkMath.BSD.Observation"

/-! # KUS による値と多項式の同時保存 -/
noncomputable section
namespace DkMath.BSD
open DkMath.Lib.Cosmic.Gap Polynomial

def observe (u d : ℕ) : KUS.KUS ℕ (fun _ => ℤ[X]) :=
  ⟨u ^ d, u, gap d⟩

theorem observe_eval (u d : ℕ) :
    (observe u d).blueprint.eval (u : ℤ) = (observe u d).coeff := by simp [observe]

theorem observe_one (d : ℕ) : (observe 1 d).coeff = 1 := one_pow _

theorem observe_zero {d : ℕ} (hd : d ≠ 0) :
    observe 0 d = KUS.zeroState (KUS.toUS (observe 0 d)) := by
  simp [observe, hd, KUS.mkWith]

theorem observe_recover (u d : ℕ) :
    rootMultiplicity 0 (observe u d).blueprint = d := gap_order d

theorem observe_support_injective (u : ℕ) :
    Function.Injective (fun d => KUS.toUS (observe u d)) := by
  intro d e h
  exact gap_injective (R := ℤ) (congrArg (fun s : KUS.US ℕ (fun _ => ℤ[X]) => s.blueprint) h)

end DkMath.BSD
