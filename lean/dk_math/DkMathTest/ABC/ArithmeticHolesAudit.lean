/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticModularHoles
import Lean.Util.CollectAxioms

open DkMath.ABC DkMath.ABC.Arithmetic
namespace HolesRegression

private def t81 : Triple := ⟨1,80,81,rfl,by decide⟩
private def t32 : Triple := ⟨5,27,32,rfl,by decide⟩
private def t128 : Triple := ⟨3,125,128,rfl,by decide⟩
private def t2401 : Triple := ⟨1,2400,2401,rfl,by decide⟩

example : hullCount 1 0 {0} = 1 ∧ hullCount 7 14 {0} = 3 := by decide +kernel
example : hullCount 5 5 {0,20} = 6 := by decide +kernel
example : (holeGap (T := t32) (by decide) (by decide) (fun _ => 0)).gap = 0 := by
  decide +kernel

example : pivotCount t81 (fun _ => 4) 2 = 121 ∧
    (∏ _ ∈ channels t81, (4 + 1 : ℕ)) = 125 := by decide +kernel

example : Short t81 4 := by
  refine pivot_short (w := fun _ => 4) (p := 2) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · refine ⟨⟨0,?_⟩,⟨2,?_⟩,⟨3,?_⟩,.inl (.inr (.inr rfl))⟩ <;> decide +kernel
  · exact fun _ _ => le_rfl
  all_goals decide +kernel

example : pivotCount t32 (fun _ => 3) 3 = 55 ∧
    (∏ _ ∈ channels t32, (3 + 1 : ℕ)) = 64 := by decide +kernel

example : Short t32 3 := by
  refine pivot_short (w := fun _ => 3) (p := 3) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · refine ⟨⟨5,?_⟩,⟨3,?_⟩,⟨2,?_⟩,.inl (.inr (.inl ?_))⟩ <;> decide +kernel
  · exact fun _ _ => le_rfl
  all_goals decide +kernel

example : pivotCount t128 (fun _ => 6) 5 = 313 ∧
    (∏ _ ∈ channels t128, (6 + 1 : ℕ)) = 343 := by decide +kernel

example : Short t128 6 := by
  refine pivot_short (w := fun _ => 6) (p := 5) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · refine ⟨⟨3,?_⟩,⟨5,?_⟩,⟨2,?_⟩,.inl (.inr (.inl ?_))⟩ <;> decide +kernel
  · exact fun _ _ => le_rfl
  all_goals decide +kernel

private def caps (p : ℕ) := if p = 3 then 2 else if p = 5 then 4 else 20

private theorem count2401 : pivotCount t2401 caps 2 = 6551 := by decide +kernel

example : Short t2401 20 := by
  refine pivot_short (w := caps) (p := 2) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · refine ⟨⟨0,?_⟩,⟨2,?_⟩,⟨7,?_⟩,.inl (.inr (.inr rfl))⟩ <;> decide +kernel
  · intro p _
    unfold caps
    split_ifs <;> decide
  · decide +kernel
  · decide +kernel
  · rw [count2401]
    decide +kernel

-- Internal holes matter for this pivot. The modular hull misses the
-- strict threshold (181 ≥ 180), while trimming gives 165 distinct sums.
private def t64 : Triple := ⟨1,63,64,rfl,by decide⟩
private def caps64 (p : ℕ) := if p = 7 then 4 else 5

example : pivotCount t64 caps64 3 = 181 ∧
    (∏ q ∈ channels t64, (caps64 q + 1)) = 180 := by decide +kernel

example : Short t64 5 := by
  refine short_of_sums (w := caps64) (by decide) (by decide) ?_ ?_ ?_
  · refine ⟨⟨0,?_⟩,⟨3,?_⟩,⟨2,?_⟩,.inl (.inr (.inr rfl))⟩ <;> decide +kernel
  · intro p _
    unfold caps64
    split <;> decide
  · rw [exact_pivot (p := 3) (by decide +kernel) (by decide +kernel)]
    exact lt_of_eq_of_lt (b := 165) (by decide +kernel) (by decide +kernel)

end HolesRegression

open Lean Elab Command
run_cmd do
  let roots := #[
    ``Arithmetic.defect_slots, ``Arithmetic.rectangle_cover, ``Arithmetic.weightCoeff,
    ``Arithmetic.sums, ``Arithmetic.mem_sums, ``Arithmetic.defect_image,
    ``Arithmetic.slots, ``Arithmetic.sums_slots, ``Arithmetic.sum_endpoints,
    ``Arithmetic.holeGap, ``Arithmetic.short_of_sums, ``Arithmetic.short_of_holes,
    ``Arithmetic.hullCount, ``Arithmetic.hull_bound, ``Arithmetic.modular_bound,
    ``Arithmetic.pivotCount, ``Arithmetic.pivot_bound, ``Arithmetic.pivot_short,
    ``Arithmetic.runLength, ``Arithmetic.exact_pivot]
  for root in roots do
    let axs ← liftCoreM <| Lean.collectAxioms root
    logInfo m!"{root}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom in {root}: {ax}"
  logInfo m!"PASS: NOTE-013 {roots.size} arithmetic roots"
