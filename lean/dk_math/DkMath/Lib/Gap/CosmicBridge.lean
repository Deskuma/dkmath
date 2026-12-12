/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Lib.Gap.Basic
import DkMath.Lib.Cosmic.CompletionDefect
import DkMath.Lib.Cosmic.GTail

namespace DkMath.Lib.Gap
open DkMath.Lib.Cosmic DkMath.CosmicFormula

def powerGap (d X Y : ℕ) (h : Y ≤ X) : GapStructure (Y ^ d) (X ^ d) :=
  ⟨(X - Y) * GTail d 1 (X - Y) Y, by
    rw [add_comm, ← add_pow_eq_mul_GTail_one_add_gap, Nat.sub_add_cancel h],
    Nat.zero_le _⟩

def completionGap (d x y : ℕ) :
    GapStructure (powerDifferenceCofactor d x y) ((x + y) ^ (d - 1)) :=
  ⟨completionDefect d x y, by rw [add_comm, completionDefect_add_cofactor], Nat.zero_le _⟩

end DkMath.Lib.Gap
