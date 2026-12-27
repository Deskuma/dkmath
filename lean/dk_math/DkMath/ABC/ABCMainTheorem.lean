/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.ABC.Triple

#print "file: DkMath.ABC.ABCMainTheorem"

namespace DkMath.ABC

/-- 固定した指数における、正整数の ABC 一様上界。 -/
def ABCBoundAt (ε : ℝ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ a b c : ℕ, 0 < a → 0 < b →
    a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-- ABC 予想。これは証明や公理ではなく、研究対象の命題である。 -/
def ABCConjecture : Prop := ∀ ε : ℝ, 0 < ε → ABCBoundAt ε

/-- 同じ上界を既存の三つ組に対して述べる。正値性は別途要求する。 -/
def ABCTripleBoundAt (ε : ℝ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ T : Triple, 0 < T.a → 0 < T.b →
    (T.c : ℝ) ≤ K * (rad (T.a * T.b * T.c) : ℝ) ^ (1 + ε)

/-- 正整数版と既存 `Triple` 版は、同じ定数を用いて同値。 -/
theorem abcBoundAt_iff_triple (ε : ℝ) : ABCBoundAt ε ↔ ABCTripleBoundAt ε := by
  constructor
  · rintro ⟨K, hK, h⟩
    exact ⟨K, hK, fun T ha hb => h T.a T.b T.c ha hb T.hsum T.hcop⟩
  · rintro ⟨K, hK, h⟩
    exact ⟨K, hK, fun a b c ha hb hs hc => h ⟨a, b, c, hs, hc⟩ ha hb⟩

/-- 旧命題の自然数版。ゼロ座標も許す。 -/
def ABCNaturalBoundAt (ε : ℝ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ a b c : ℕ,
    a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-- `rad 0 = 1` と互いに素の条件により、ゼロ座標の例は自明。 -/
theorem abcBoundAt_iff_natural (ε : ℝ) : ABCBoundAt ε ↔ ABCNaturalBoundAt ε := by
  constructor
  · rintro ⟨K, hK, h⟩
    refine ⟨K, hK, ?_⟩
    intro a b c hs hc
    by_cases ha : a = 0
    · subst a
      have hb : b = 1 := by simpa using hc
      subst b
      simp only [zero_add] at hs
      subst c
      simpa using hK
    · by_cases hb : b = 0
      · subst b
        have ha1 : a = 1 := by simpa using hc
        subst a
        simp only [add_zero] at hs
        subst c
        simpa using hK
      · exact h a b c (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hs hc
  · rintro ⟨K, hK, h⟩
    exact ⟨K, hK, fun a b c _ _ hs hc => h a b c hs hc⟩

/-- ABC 予想を仮定した場合の固定指数での上界。 -/
theorem abc_main_of_conjecture (hABC : ABCConjecture) (ε : ℝ) (hε : 0 < ε) :
    ABCBoundAt ε := hABC ε hε

/-- 旧自然数版も ABC 予想を明示的に仮定して得られる。 -/
theorem abc_main_natural_of_conjecture (hABC : ABCConjecture) (ε : ℝ) (hε : 0 < ε) :
    ABCNaturalBoundAt ε := (abcBoundAt_iff_natural ε).1 (hABC ε hε)

end DkMath.ABC
