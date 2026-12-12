/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DkMath.Lib.Gap

/-- The endpoints index the balance, and the gap is nonnegative. -/
structure GapStructure {M : Type*} [AddCommMonoid M] [LE M] (a b : M) where
  gap : M
  balance : a + gap = b
  gap_nonneg : 0 ≤ gap

namespace GapStructure
variable {M : Type*} [AddCancelCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]
variable {a b c d : M}

instance : Subsingleton (GapStructure a b) :=
  ⟨fun ⟨g, hg, _⟩ ⟨h, hh, _⟩ => by
    cases add_left_cancel (hg.trans hh.symm)
    rfl⟩

theorem improve (g : GapStructure a b) {l : M} (hl : l ≤ g.gap) : a + l ≤ b :=
  g.balance ▸ add_le_add_right hl a

theorem toLE (g : GapStructure a b) : a ≤ b := by simpa using g.improve g.gap_nonneg

theorem gap_eq_zero (g : GapStructure a b) : g.gap = 0 ↔ a = b := by
  constructor
  · intro h
    simpa [h] using g.balance
  · intro h
    exact add_left_cancel (g.balance.trans (by simpa using h.symm))

theorem gap_pos (g : GapStructure a b) : 0 < g.gap ↔ a < b :=
  (add_lt_add_iff_left a).symm.trans (by simp only [add_zero, g.balance])

def refl (a : M) : GapStructure a a := ⟨0, add_zero _, le_rfl⟩

def comp (g : GapStructure a b) (h : GapStructure b c) : GapStructure a c :=
  ⟨g.gap + h.gap, by rw [← add_assoc, g.balance, h.balance],
    add_nonneg g.gap_nonneg h.gap_nonneg⟩

theorem refl_comp (g : GapStructure a b) : (refl a).comp g = g := Subsingleton.elim ..
theorem comp_refl (g : GapStructure a b) : g.comp (refl b) = g := Subsingleton.elim ..
theorem comp_assoc (g : GapStructure a b) (h : GapStructure b c) (i : GapStructure c d) :
    (g.comp h).comp i = g.comp (h.comp i) := Subsingleton.elim ..

def ofNatLE {a b : ℕ} (h : a ≤ b) : GapStructure a b :=
  ⟨b - a, Nat.add_sub_of_le h, Nat.zero_le _⟩

noncomputable def ofRealLE {a b : ℝ} (h : a ≤ b) : GapStructure a b :=
  ⟨b - a, by rw [add_comm, sub_add_cancel], sub_nonneg.mpr h⟩

theorem nat_gap {a b : ℕ} (g : GapStructure (M := ℕ) a b) : g.gap = b - a := by
  exact congrArg GapStructure.gap (Subsingleton.elim g (ofNatLE g.toLE))

theorem real_gap {a b : ℝ} (g : GapStructure (M := ℝ) a b) : g.gap = b - a := by
  exact congrArg GapStructure.gap (Subsingleton.elim g (ofRealLE g.toLE))

theorem nat_le_iff (a b : ℕ) : a ≤ b ↔ Nonempty (GapStructure a b) :=
  ⟨fun h => ⟨ofNatLE h⟩, fun ⟨g⟩ => g.toLE⟩

theorem real_le_iff (a b : ℝ) : a ≤ b ↔ Nonempty (GapStructure a b) :=
  ⟨fun h => ⟨ofRealLE h⟩, fun ⟨g⟩ => g.toLE⟩

end GapStructure

noncomputable def signedDefect (a b : ℝ) : ℝ := a - b

theorem signedDefect_add_gap {a b : ℝ} (g : GapStructure a b) :
    signedDefect a b + g.gap = 0 := by rw [signedDefect, g.real_gap]; abel

theorem signedDefect_neg (a b : ℝ) : signedDefect a b < 0 ↔ a < b := sub_neg
theorem signedDefect_zero (a b : ℝ) : signedDefect a b = 0 ↔ a = b := sub_eq_zero
theorem signedDefect_pos (a b : ℝ) : 0 < signedDefect a b ↔ b < a := sub_pos

/-- A finite family of nonnegative contributions to the gap. -/
structure GapDecomposition {M : Type*} [AddCommMonoid M] [LE M]
    (ι : Type*) [Fintype ι] (a b : M) where
  component : ι → M
  component_nonneg : ∀ i, 0 ≤ component i
  balance : a + ∑ i, component i = b

namespace GapDecomposition
variable {M : Type*} [AddCancelCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]
variable {ι : Type*} [Fintype ι] {a b : M}

def total (g : GapDecomposition ι a b) : GapStructure a b :=
  ⟨∑ i, g.component i, g.balance, Finset.sum_nonneg fun i _ => g.component_nonneg i⟩

theorem total_unique (g : GapDecomposition ι a b) (h : GapStructure a b) :
    g.total = h := Subsingleton.elim ..

theorem total_zero (g : GapDecomposition ι a b) :
    g.total.gap = 0 ↔ ∀ i, g.component i = 0 := by
  simp [total, Finset.sum_eq_zero_iff_of_nonneg, g.component_nonneg]

theorem strict (g : GapDecomposition ι a b) (i : ι) (hi : 0 < g.component i) : a < b := by
  apply g.total.gap_pos.mp
  exact lt_of_le_of_ne g.total.gap_nonneg (fun h => hi.ne' (g.total_zero.mp h.symm i))

theorem improve (g : GapDecomposition ι a b) (lower : ι → M)
    (hl : ∀ i, lower i ≤ g.component i) : a + ∑ i, lower i ≤ b :=
  g.total.improve (Finset.sum_le_sum fun i _ => hl i)

end GapDecomposition
end DkMath.Lib.Gap
