/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.NumberTheory.ZsigmondyCyclotomicSquarefree

#print "file: DkMath.NumberTheory.ZsigmondyCyclotomicResearch"

set_option linter.style.longLine false
set_option linter.style.emptyLine false

open DkMath.CosmicFormulaBinom

namespace DkMath.NumberTheory.GcdNext

-- Research の残骸名を「真」に修正（squarefree 仮定を追加）
lemma squarefree_implies_padic_val_le_one (d a b q : ℕ)
    (hd_prime : Nat.Prime d) (hd_ge : 3 ≤ d)
    (hab_lt : b < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hpnd : ¬ d ∣ a - b)
    (hq_prime : Nat.Prime q)
    (hq_div : q ∣ a ^ d - b ^ d) (hq_ndiv : ¬ q ∣ a - b)
    (hG_sq : Squarefree (GN d (a - b) b)) :
    padicValNat q (a ^ d - b ^ d) ≤ 1 := by
  exact
    padicValNat_primitive_prime_factor_le_one_of_squarefree_G
      (a := a) (b := b) (d := d) (q := q)
      hd_prime hd_ge hab_lt hb hab hpnd hq_prime hq_div hq_ndiv hG_sq

-- -------------- --
-- ※反例を明示化 --
-- -------------- --

/-- 反例: d=3, a=5, b=3, q=7 で `padicValNat q (a^d - b^d) ≤ 1` は成り立たない。 -/
lemma counterexample_padicValNat_diff_le_one :
    ¬ (padicValNat 7 (5 ^ 3 - 3 ^ 3) ≤ 1) := by
  have hdiff_ne0 : (5 ^ 3 - 3 ^ 3 : ℕ) ≠ 0 := by
    decide
  have hq2_dvd : (7 : ℕ) ^ 2 ∣ (5 ^ 3 - 3 ^ 3) := by
    -- 5^3 - 3^3 = 98 = 2 * 7^2
    decide
  have h2_le : 2 ≤ padicValNat 7 (5 ^ 3 - 3 ^ 3) := by
    simpa only [Nat.padicValNat_def] using
      ((@multiplicity_dvd_iff_le 7 (Fact.mk (by decide : Nat.Prime 7))
          (5 ^ 3 - 3 ^ 3) 2 hdiff_ne0).1 hq2_dvd)
  intro hle
  have : (2 : ℕ) ≤ 1 := le_trans h2_le hle
  exact (by decide : ¬ ((2 : ℕ) ≤ 1)) this

/-- よって `squarefree_implies_padic_val_le_one` の現 statement は一般には偽。 -/
lemma squarefree_implies_padic_val_le_one_is_false :
    ¬ (∀ d a b q : ℕ,
        Nat.Prime d → 0 < b → Nat.Coprime a b →
        Nat.Prime q → q ∣ a ^ d - b ^ d →
        padicValNat q (a ^ d - b ^ d) ≤ 1) := by
  intro h
  have h' :
      padicValNat 7 (5 ^ 3 - 3 ^ 3) ≤ 1 := by
    have hd : Nat.Prime 3 := by decide
    have hb : 0 < (3 : ℕ) := by decide
    have hab : Nat.Coprime 5 3 := by decide
    have hq : Nat.Prime 7 := by decide
    have hdiv : (7 : ℕ) ∣ 5 ^ 3 - 3 ^ 3 := by decide
    exact h 3 5 3 7 hd hb hab hq hdiv
  exact counterexample_padicValNat_diff_le_one h'

/--
public wrapper が最終的に寄せるべき honest target。

primitive-prime branch の valuation 上界は、
現状では `Squarefree (GN d (a - b) b)` を追加仮定として受ければ
既存 no-`so#rry` theorem によって閉じる。
-/
abbrev PrimitivePrimeFactorPadicValNatLeOneOfSquarefreeGTarget : Prop :=
  ∀ {a b d q : ℕ},
    Nat.Prime d → 3 ≤ d →
    b < a → 0 < b → Nat.Coprime a b →
    ¬ d ∣ a - b →
    Nat.Prime q → q ∣ a ^ d - b ^ d → ¬ q ∣ a - b →
    Squarefree (GN d (a - b) b) →
    padicValNat q (a ^ d - b ^ d) ≤ 1

/--
true theorem `padicValNat_primitive_prime_factor_le_one_of_squarefree_G`
から public honest target を回収する thin wrapper。
-/
theorem primitivePrimeFactorPadicValNatLeOneOfSquarefreeGTarget_of_trueTheorem :
    PrimitivePrimeFactorPadicValNatLeOneOfSquarefreeGTarget := by
  intro a b d q hd_prime hd_ge hab_lt hb hab hpnd hq_prime hq_div hq_ndiv hG_sq
  exact
    padicValNat_primitive_prime_factor_le_one_of_squarefree_G
      (a := a) (b := b) (d := d) (q := q)
      hd_prime hd_ge hab_lt hb hab hpnd hq_prime hq_div hq_ndiv hG_sq

/--
future public replacement for the false legacy theorem.

この定理が current true statement であり、
public wrapper の statement repair は最終的にこの形へ寄せる。
-/
lemma squarefree_implies_padic_val_le_one_honest (d a b q : ℕ)
    (hd_prime : Nat.Prime d) (hd_ge : 3 ≤ d)
    (hab_lt : b < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hpnd : ¬ d ∣ a - b)
    (hq_prime : Nat.Prime q)
    (hq_div : q ∣ a ^ d - b ^ d) (hq_ndiv : ¬ q ∣ a - b)
    (hG_sq : Squarefree (GN d (a - b) b)) :
    padicValNat q (a ^ d - b ^ d) ≤ 1 := by
  exact
    padicValNat_primitive_prime_factor_le_one_of_squarefree_G
      (a := a) (b := b) (d := d) (q := q)
      hd_prime hd_ge hab_lt hb hab hpnd hq_prime hq_div hq_ndiv hG_sq

/--
future public replacement for
`padicValNat_primitive_prime_factor_le_one`.

現時点の honest statement は
`Squarefree (GN d (a - b) b)`
を追加仮定として受ける形である。
-/
lemma padicValNat_primitive_prime_factor_le_one_honest {a b d q : ℕ}
    (hd_prime : Nat.Prime d) (hd_ge : 3 ≤ d)
    (hab_lt : b < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hpnd : ¬ d ∣ a - b)
    (hq_prime : Nat.Prime q)
    (hq_div : q ∣ a ^ d - b ^ d) (hq_ndiv : ¬ q ∣ a - b)
    (hG_sq : Squarefree (GN d (a - b) b)) :
    padicValNat q (a ^ d - b ^ d) ≤ 1 := by
  exact
    squarefree_implies_padic_val_le_one_honest
      d a b q hd_prime hd_ge hab_lt hb hab hpnd hq_prime hq_div hq_ndiv hG_sq

/-- 7 は `18^3 - 1` を初めて指数 3 で割り、その付値は 1 を超える。 -/
theorem primitive_prime_valuation_bound_counterexample :
    Nat.Prime 3 ∧ 1 < 18 ∧ Nat.Coprime 18 1 ∧ ¬ 3 ∣ 18 - 1 ∧
      Nat.Prime 7 ∧ 7 ∣ 18 ^ 3 - 1 ∧ ¬ 7 ∣ 18 - 1 ∧ ¬ 7 ∣ 18 ^ 2 - 1 ∧
      1 < padicValNat 7 (18 ^ 3 - 1) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_⟩
  have hp : 7 ≠ 1 := by decide
  have h2le : 2 ≤ padicValNat 7 (18 ^ 3 - 1) := by
    simpa only [Nat.padicValNat_def] using
      ((Nat.pow_dvd_iff_le_multiplicity hp (by decide : 18 ^ 3 - 1 ≠ 0)).mp
        (by decide : 7 ^ 2 ∣ 18 ^ 3 - 1))
  omega

end DkMath.NumberTheory.GcdNext
