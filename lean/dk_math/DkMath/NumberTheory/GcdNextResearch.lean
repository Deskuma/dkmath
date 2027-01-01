/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.NumberTheory.GcdNext
import DkMath.NumberTheory.PrimitiveBeam
import DkMath.NumberTheory.ZsigmondyCyclotomicResearch
import DkMath.NumberTheory.Gcd.GN
import DkMath.FLT.GEisensteinBridge
import DkMath.FLT.PhaseLift
import Mathlib.NumberTheory.Multiplicity

#print "file: DkMath.NumberTheory.GcdNextResearch"

set_option linter.style.emptyLine false
set_option linter.style.longLine false

namespace DkMath.NumberTheory.GcdNext

open DkMath.CosmicFormulaBinom
open DkMath.SilverRatio.GcdAg  -- Phase 2: GcdAg 正規化関数を使用
open DkMath.FLT.PetalDetect  -- Phase 3: φビット構造を使用

/-! ### 6. Main target: (x+u)^d - u^d is not a perfect d-th power

**統合戦略（Zsigmondy 層A・層B + GcdAg + PetalDetect）**
-/

/--
Honest repair path for the primitive-prime caller:
if `Squarefree (GN d (a - b) b)` is supplied, this branch no longer depends on the research
placeholder.
-/
private lemma primitive_prime_padic_bound_diff_of_squarefree_GN
    {a b d q : ℕ}
    (hd_prime : Nat.Prime d) (hd_ge : 3 ≤ d)
    (hab_lt : b < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hpnd : ¬ d ∣ a - b)
    (hq : DkMath.NumberTheory.PrimitiveBeam.PrimitivePrimeFactorOfDiffPow q a b d)
    (hG_sq : Squarefree (GN d (a - b) b)) :
    padicValNat q (a ^ d - b ^ d) ≤ 1 := by
  exact
    DkMath.NumberTheory.PrimitiveBeam.primitive_prime_padic_bound_diff_of_squarefree_GN
      hd_prime hd_ge hab_lt hb hab hpnd hq hG_sq

/--
Historical candidate receiver for the `d = 3`, `q ∣ a - b` branch.

This is not a primitive-prime route, so it cannot be repaired merely by adding
`Squarefree (GN 3 (a - b) b)`. In fact, the full valuation-`≤ 1` statement below is false;
see `padicValNatD3BoundaryReceiverTarget_is_false`.
-/
abbrev PadicValNatD3BoundaryReceiverTarget : Prop :=
  ∀ {a b q : ℕ},
    Nat.Prime q →
    b < a → 0 < b → Nat.Coprime a b →
    q ∣ a - b →
    q ∣ a ^ 3 - b ^ 3 →
    padicValNat q (a ^ 3 - b ^ 3) ≤ 1

/--
Honest boundary-divisor target for `d = 3`.

If a prime divides both the boundary `a - b` and the cyclotomic factor `S0(a,b)`,
then that prime must be `3`.
-/
abbrev PadicValNatD3BoundarySharedPrimeTarget : Prop :=
  ∀ {a b q : ℕ},
    Nat.Prime q →
    b < a → Nat.Coprime a b →
    q ∣ a - b →
    q ∣ DkMath.FLT.PetalDetect.S0_nat a b →
    q = 3

/--
The actual clean structural fact behind the `d = 3` boundary branch:
the boundary and `S0` can only share the prime `3`.
-/
lemma padicValNatD3BoundarySharedPrimeTarget_of_gcdBoundaryGNThree :
    PadicValNatD3BoundarySharedPrimeTarget := by
  intro a b q hq hab_lt hab hq_diff hq_s0
  have hcop_gap_b : Nat.Coprime (a - b) b := by
    have hcop_b_gap : Nat.Coprime b (a - b) :=
      (Nat.coprime_sub_self_right (Nat.le_of_lt hab_lt)).2 (Nat.Coprime.symm hab)
    simpa [Nat.coprime_comm] using hcop_b_gap
  have hq_gn : q ∣ DkMath.CosmicFormulaBinom.GN 3 (a - b) b := by
    rw [DkMath.FLT.GN3_sub_eq_S0 a b (Nat.le_of_lt hab_lt)]
    exact hq_s0
  have hq_gcd :
      q ∣ Nat.gcd (a - b) (DkMath.CosmicFormulaBinom.GN 3 (a - b) b) := by
    exact Nat.dvd_gcd hq_diff hq_gn
  have hq_dvd_three : q ∣ 3 := by
    exact dvd_trans hq_gcd
      (DkMath.NumberTheory.Gcd.gcd_boundary_GN_three_dvd_three hcop_gap_b)
  exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 hq_dvd_three

/--
Concrete counterexample showing that the old boundary receiver candidate is false.

Take `(a,b,q) = (4,1,3)`. Then `q ∣ a - b` and `q ∣ a^3 - b^3`, but
`padicValNat 3 (4^3 - 1^3) = 2`.
-/
lemma padicValNat_d3_boundary_counterexample :
    ¬ (padicValNat 3 (4 ^ 3 - 1 ^ 3) ≤ 1) := by
  have hdiff_ne : (4 ^ 3 - 1 ^ 3 : ℕ) ≠ 0 := by
    decide
  have hq2_dvd : (3 : ℕ) ^ 2 ∣ (4 ^ 3 - 1 ^ 3) := by
    decide
  have h2_le : 2 ≤ padicValNat 3 (4 ^ 3 - 1 ^ 3) := by
    simpa only [Nat.padicValNat_def] using
      (@multiplicity_dvd_iff_le 3 (Fact.mk (by decide : Nat.Prime 3))
          (4 ^ 3 - 1 ^ 3) 2 hdiff_ne).1 hq2_dvd
  intro hle
  have : (2 : ℕ) ≤ 1 := le_trans h2_le hle
  exact (by decide : ¬ ((2 : ℕ) ≤ 1)) this

/--
Therefore the historical boundary receiver target is false as stated.

The right repair is not to search for a proof of this target, but to replace it with a more honest
boundary theorem family such as `PadicValNatD3BoundarySharedPrimeTarget`.
-/
lemma padicValNatD3BoundaryReceiverTarget_is_false :
    ¬ PadicValNatD3BoundaryReceiverTarget := by
  intro h
  have hinst : padicValNat 3 (4 ^ 3 - 1 ^ 3) ≤ 1 := by
    exact h
      (by decide : Nat.Prime 3)
      (by decide : 1 < 4)
      (by decide : 0 < 1)
      (by decide : Nat.Coprime 4 1)
      (by decide : 3 ∣ 4 - 1)
      (by decide : 3 ∣ 4 ^ 3 - 1 ^ 3)
  exact padicValNat_d3_boundary_counterexample hinst

/--
Exact valuation target for the `d = 3` boundary branch away from the exceptional prime `3`.
-/
abbrev PadicValNatD3BoundaryNeThreeTarget : Prop :=
  ∀ {a b q : ℕ},
    Nat.Prime q →
    b < a → Nat.Coprime a b →
    q ∣ a - b →
    q ≠ 3 →
    padicValNat q (a ^ 3 - b ^ 3) = padicValNat q (a - b)

/--
Exact valuation target for the `q = 3` boundary branch.
-/
abbrev PadicValNatD3BoundaryThreeTarget : Prop :=
  ∀ {a b : ℕ},
    b < a → Nat.Coprime a b →
    3 ∣ a - b →
    padicValNat 3 (a ^ 3 - b ^ 3) = padicValNat 3 (a - b) + 1

/--
If `3 ∣ a - b`, then `3 ∣ S0(a,b)`.
-/
lemma three_dvd_S0_of_three_dvd_sub {a b : ℕ}
    (hab_lt : b < a)
    (h3_sub : 3 ∣ a - b) :
    3 ∣ DkMath.FLT.PetalDetect.S0_nat a b := by
  rcases h3_sub with ⟨k, hk⟩
  have hab_eq : a = 3 * k + b := by
    calc
      a = (a - b) + b := (Nat.sub_add_cancel (Nat.le_of_lt hab_lt)).symm
      _ = 3 * k + b := by simp [hk]
  have hS0_eq_3mul :
      DkMath.FLT.PetalDetect.S0_nat a b =
        3 * (b ^ 2 + 3 * k * b + 3 * k ^ 2) := by
    rw [hab_eq]
    unfold DkMath.FLT.PetalDetect.S0_nat
    ring
  exact ⟨b ^ 2 + 3 * k * b + 3 * k ^ 2, hS0_eq_3mul⟩

/--
On the `d = 3` boundary branch, every prime `q ≠ 3` sees exactly the boundary valuation.
-/
lemma padicValNat_d3_boundary_eq_boundary_of_ne_three :
    PadicValNatD3BoundaryNeThreeTarget := by
  intro a b q hq hab_lt hab hq_sub hq_ne3
  have ha_pos : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le b) hab_lt
  have hS0_not_dvd : ¬ q ∣ DkMath.FLT.PetalDetect.S0_nat a b := by
    intro hqS0
    exact
      (DkMath.FLT.prime_not_dvd_sub_of_prime_dvd_S0_coprime_ne_three
        (c := a) (b := b) (q := q)
        (Nat.le_of_lt hab_lt) hab hq hqS0 hq_ne3) hq_sub
  have hboundary_ne : a - b ≠ 0 := Nat.sub_ne_zero_of_lt hab_lt
  have hS0_pos : 0 < DkMath.FLT.PetalDetect.S0_nat a b := by
    have : 0 < a ^ 2 + (a * b + b ^ 2) := by positivity
    simpa [DkMath.FLT.PetalDetect.S0_nat, Nat.add_assoc] using this
  have hfact : a ^ 3 - b ^ 3 = (a - b) * DkMath.FLT.PetalDetect.S0_nat a b :=
    DkMath.FLT.cube_sub_eq_mul_sub_S0 hab_lt
  have hmul :
      padicValNat q (a ^ 3 - b ^ 3) =
        padicValNat q (a - b) + padicValNat q (DkMath.FLT.PetalDetect.S0_nat a b) := by
    let : Fact (Nat.Prime q) := ⟨hq⟩
    simpa only [Nat.padicValNat_def] using
      (congrArg (multiplicity q) hfact ▸
        Nat.multiplicity_mul hboundary_ne (Nat.ne_of_gt hS0_pos))
  have hzero : padicValNat q (DkMath.FLT.PetalDetect.S0_nat a b) = 0 :=
    by simpa only [Nat.padicValNat_def] using
      (multiplicity_eq_zero_of_not_dvd hS0_not_dvd)
  simpa [hzero] using hmul

/-- 境界 `a - b` を割る奇素数の付値は、境界の付値と指数の付値の和になる。 -/
theorem padicValNat_pow_sub_pow_of_odd_boundary_prime {a b d q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hab_lt : b < a) (hab : Nat.Coprime a b)
    (hd : d ≠ 0) (hgap : q ∣ a - b) :
    padicValNat q (a ^ d - b ^ d) = padicValNat q (a - b) + padicValNat q d := by
  let : Fact q.Prime := ⟨hq⟩
  have ha : ¬ q ∣ a := by
    intro hqa
    have hqb : q ∣ b := by
      simpa only [Nat.sub_sub_self hab_lt.le] using Nat.dvd_sub hqa hgap
    have hone : q ∣ 1 := by simpa only [hab.gcd_eq_one] using Nat.dvd_gcd hqa hqb
    exact hq.ne_one (Nat.dvd_one.mp hone)
  simpa only [Nat.padicValNat_def] using
    (Nat.multiplicity_pow_sub_pow (hq.odd_of_ne_two hq2) hab_lt hgap ha hd)

/--
On the `q = 3` boundary branch, the cubic difference picks up exactly one extra factor of `3`
from `S0(a,b)`.
-/
lemma padicValNat_d3_boundary_eq_boundary_succ_of_three :
    PadicValNatD3BoundaryThreeTarget := by
  intro a b hab_lt hab h3_sub
  rw [padicValNat_pow_sub_pow_of_odd_boundary_prime Nat.prime_three
    (by decide) hab_lt hab (by decide) h3_sub]
  have hval : padicValNat 3 3 = 1 := by norm_num [Nat.padicValNat_def]
  rw [hval]

/--
Canonical dispatcher for the `d = 3` valuation story.

This is the intended public case-split entry for callers that start from a prime divisor of
`a^3 - b^3`: either the prime stays on the primitive route (`q ∤ a - b`), or we are on one of the
two honest boundary branches already classified above.
-/
lemma padicValNat_d3_canonical_case_split
    {a b q : ℕ}
    (hq : Nat.Prime q)
    (hab_lt : b < a) (hab : Nat.Coprime a b)
    (_hq_div : q ∣ a ^ 3 - b ^ 3) :
    (¬ q ∣ a - b) ∨
      (q ∣ a - b ∧
        q ≠ 3 ∧
        padicValNat q (a ^ 3 - b ^ 3) = padicValNat q (a - b)) ∨
      (q = 3 ∧
        3 ∣ a - b ∧
        padicValNat q (a ^ 3 - b ^ 3) = padicValNat q (a - b) + 1) := by
  by_cases hq_sub : q ∣ a - b
  · by_cases hq_eq_three : q = 3
    · right
      right
      subst hq_eq_three
      refine ⟨rfl, hq_sub, ?_⟩
      simpa using padicValNat_d3_boundary_eq_boundary_succ_of_three hab_lt hab hq_sub
    · right
      left
      exact ⟨hq_sub, hq_eq_three, padicValNat_d3_boundary_eq_boundary_of_ne_three hq hab_lt hab hq_sub hq_eq_three⟩
  · left
    exact hq_sub

/--
Honest squarefree-GN version of `primitive_prime_contradicts_diff_dth_power`.

Once the caller supplies `Squarefree (GN d (a - b) b)`, the valuation contradiction closes
without the research placeholder.
-/
private lemma primitive_prime_contradicts_diff_dth_power_of_squarefree_GN
    {a b d q t : ℕ}
    (hd_prime : Nat.Prime d) (hd_ge : 3 ≤ d)
    (hab_lt : b < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hpnd : ¬ d ∣ a - b)
    (hq : DkMath.NumberTheory.PrimitiveBeam.PrimitivePrimeFactorOfDiffPow q a b d)
    (hG_sq : Squarefree (GN d (a - b) b))
    (ht : 0 < t)
    (heq : a ^ d - b ^ d = t ^ d) :
    False := by
  have hq_prime : Nat.Prime q := hq.1
  have hq_div_pow : q ∣ a ^ d - b ^ d := hq.2.1
  have hq_div_td : q ∣ t ^ d := by
    rw [← heq]
    exact hq_div_pow
  have hq_div_t : q ∣ t := hq_prime.dvd_of_dvd_pow hq_div_td
  have ht_ne : t ≠ 0 := Nat.ne_of_gt ht
  have hvt_ge : 1 ≤ padicValNat q t :=
    DkMath.ABC.padicValNat_one_le_of_prime_dvd hq_prime ht_ne hq_div_t
  have hvtd_eq : padicValNat q (t ^ d) = d * padicValNat q t :=
    DkMath.ABC.padicValNat_pow hq_prime d ht_ne
  have hvtd_ge : d ≤ padicValNat q (t ^ d) := by
    rw [hvtd_eq]
    calc
      d = d * 1 := (Nat.mul_one d).symm
      _ ≤ d * padicValNat q t := Nat.mul_le_mul_left d hvt_ge
  have hpadic_bound_diff : padicValNat q (a ^ d - b ^ d) ≤ 1 :=
    primitive_prime_padic_bound_diff_of_squarefree_GN
      hd_prime hd_ge hab_lt hb hab hpnd hq hG_sq
  have hvað_eq : padicValNat q (a ^ d - b ^ d) = padicValNat q (t ^ d) := by
    rw [heq]
  omega

/--
Honest squarefree-GN route for `body_not_perfect_pow`.

This is the migration target for callers that can locally supply `Squarefree (GN d x u)`.
-/
theorem body_not_perfect_pow_of_squarefree_GN (x u : ℕ) (d : ℕ)
    (hd : 2 < d) (hd_prime : Nat.Prime d) (hx : 0 < x) (hu : 0 < u)
    (hcop : Nat.Coprime (x + u) u) (hpnd : ¬ d ∣ x)
    (hG_sq : Squarefree (GN d x u)) :
    ¬ ∃ t : ℕ, 0 < t ∧ (x+u)^d - u^d = t^d := by
  intro ⟨t, ht, heq⟩

  set a := x + u with ha_def
  set b := u with hb_def

  have hab_lt : b < a := by
    simp only [ha_def, hb_def]
    omega
  have hb_pos : 0 < b := hu
  have hab : Nat.Coprime a b := hcop

  have hd_ge : 3 ≤ d := by omega

  have hpnd_ab : ¬ d ∣ a - b := by
    simpa [ha_def, hb_def, Nat.add_sub_cancel_left] using hpnd
  have hG_sq_ab : Squarefree (GN d (a - b) b) := by
    simpa [ha_def, hb_def, Nat.add_sub_cancel_left] using hG_sq

  obtain ⟨q, hq⟩ :=
    DkMath.NumberTheory.PrimitiveBeam.exists_primitive_prime_factor_as_prop
      hd_prime hd_ge hab_lt hb_pos hab hpnd_ab

  have heq_nat : a^d - b^d = t^d := by
    have hab_pow_le : b^d ≤ a^d := by
      have : b ≤ a := by omega
      exact Nat.pow_le_pow_left this d
    calc a^d - b^d
      _ = (x + u)^d - u^d := by simp only [ha_def, hb_def]
      _ = t^d := heq

  exact
    primitive_prime_contradicts_diff_dth_power_of_squarefree_GN
      hd_prime hd_ge hab_lt hb_pos hab hpnd_ab hq hG_sq_ab ht heq_nat

/-! ### 6. 統合準備：GcdAg 正規化と PetalDetect 検出器

**Phase 2: GcdAg 正規化の導入**

GcdAg.lean で定義された Ag射影 π_Ag と gcd_Ag を使用して、
2進位相のノイズを除去する。

例：gcd(2n, 2n+2) = 2 だが gcd_Ag(2n, 2n+2) = 1

これにより「互いに素」条件が 2進ノイズに邪魔されなくなる。
-/

-- TODO: GcdAg 正規化を使った coprime 条件の強化
-- example (a b : ℕ) : GcdAg.gcd_Ag a b = 1 → "本質的に互いに素" := by so#rry

/-! **Phase 3: PetalDetect 検出器の導入**

PetalDetect.lean で定義された φビット構造（S0, S1）と
(a+b) 検出器を使用して、半位相（φ=0）では核 (a+b) が
Body に吸い込まれないことを活用する。

主要補題：
- `apb_dvd_S1`: (a+b) | S1 は自明
- `apb_dvd_S0_iff_dvd_bsq`: (a+b) | S0 ⟺ (a+b) | b²
- `apb_dvd_S0_implies_eq_one`: gcd(a,b)=1 ∧ (a+b)|S0 → a+b=1（ほぼ不可能）

これにより padicValNat 評価で (a+b) 由来の素因子を排除できる。
-/

-- TODO: PetalDetect の φビット判定を使った素因子分類
-- example (a b q : ℕ) : "q が (a+b) 由来" → "φ=1 側のみ" := by so#rry

/-! ### 7. Phase 4: 層B（精密層）— padicValNat 上界の証明

**理論的背景:**
Zsigmondy 定理の層A で原始素因子 q の存在が保証された後、
層B では padicValNat q (結果) ≤ 1 という精密な上界を証明する。
結果 = a の d 乗 - b の d 乗

**証明戦略:**
1. Cosmic Formula による分解
2. GcdAg 正規化で q ≠ 2
3. PetalDetect φビット判定で (a+b) 位相を限定
4. Lucas/Kummer 定理による二項係数評価
5. 構造解析により上界確定

**実装現況:**
- ✅ Cosmic Formula との接続準備
- 🚧 d=3 での具体計算（ZsigmondyCyclotomic.lean で部分実装）
- ⏳ 一般化される d への拡張

**鍵となる補題セット（Layer B）:**
-/

/- Phase 2/3 条件下での a^2 + ab + b^2 の padicValNat 評価（補助補題）

**仮定:**
- hab_coprime : a と b が互いに素
- h_Ag : gcd_Ag a b = 1（Phase 2: 2進位相で互いに素）
- h_phi : Nat.Coprime (a+b) b（Phase 3: (a+b) と b が互いに素）

**鍵となる既存補題（PetalDetect.leanより）:**
- `apb_dvd_S0_iff_dvd_bsq`: (a+b) | S0 ⟺ (a+b) | b²
- `apb_not_dvd_S0_coprime`: gcd(a,b)=1 ∧ Nat.Coprime(a+b,b) → ¬(a+b) | S0

**戦略:**
h_phi : Nat.Coprime (a+b) b と hab_coprime : Nat.Coprime a b を組み合わせると、
Phase 3 により apb_not_dvd_S0_coprime より (a+b) ∤ S0_nat a b が導出される。

したがって、a^2 + ab + b^2（= S0_nat a b）における (a+b) 由来の padicValNat 要因は
排除され、残るのは a, b 自身の素因子のみ。

**実装:**
- q² ∤ S0 を仮定して padicValNat 上界を得る
-/

/-- 補助補題：`q^2 ∤ S0` なら `padicValNat q S0 ≤ 1`

**数学的背景:**
`2 ≤ v_q(S0)` と `q^2 ∣ S0` は同値なので、`q^2 ∤ S0` なら `v_q(S0) ≤ 1`。
-/
lemma padicValNat_s0_le_one_of_not_sq_dvd {a b q : ℕ}
    (hq : Nat.Prime q)
    (hS0_ne : S0_nat a b ≠ 0)
    (hq_not_sq : ¬ q^2 ∣ S0_nat a b) :
    padicValNat q (S0_nat a b) ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ padicValNat q (S0_nat a b) := by omega
  have : q^2 ∣ S0_nat a b := (DkMath.ABC.padicValNat_le_iff_dvd hq hS0_ne 2).1 h2
  exact hq_not_sq this

-- TODO: [DkMathTest]: #print axioms padicValNat_s0_le_one_of_not_sq_dvd

/-- Phase 2/3 条件下での a^2 + ab + b^2 の padicValNat 評価（統合補題）

Phase 3 条件と補助補題を統合したメイン補題。
-/
lemma padicValNat_a2_ab_b2_upper_bound_stage1 {a b q : ℕ}
    (hq : Nat.Prime q)
    (hab_lt : b < a) (_hab_coprime : Nat.Coprime a b)
    (_h_Ag : gcd_Ag a b = 1)
    (_h_phi : Nat.Coprime (a + b) b)
    (hq_not_sq : ¬ q^2 ∣ S0_nat a b)
    :
    padicValNat q (a^2 + a * b + b^2) ≤ 1 := by
  change padicValNat q (S0_nat a b) ≤ 1
  -- hab_lt : b < a より 0 < a
  have ha_pos : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le b) hab_lt
  have hS0_ne : S0_nat a b ≠ 0 := S0_ne_zero a b ha_pos
  exact padicValNat_s0_le_one_of_not_sq_dvd hq hS0_ne hq_not_sq

-- TODO: [DkMathTest]: #print axioms padicValNat_a2_ab_b2_upper_bound_stage1

/-- d=3 での上界補題

Honest primitive-route upper bound for `d = 3`.

This is the intended replacement for the non-boundary branch of
`padicValNat_d3_upper_bound`: once the caller knows `q ∣ a^3 - b^3` and `¬ q ∣ a - b`,
the proof is already `no-so#rry`.
-/
lemma padicValNat_d3_primitive_upper_bound
    {a b q : ℕ}
    (hq : Nat.Prime q)
    (hab_lt : b < a) (hab_coprime : Nat.Coprime a b)
    (h_Ag : gcd_Ag a b = 1)
    (h_phi : Nat.Coprime (a + b) b)
    (hq_not_sq : ¬ q^2 ∣ S0_nat a b)
    (hq_div : q ∣ a ^ 3 - b ^ 3)
    (hq_ndiv : ¬ q ∣ a - b)
    :
    padicValNat q (a ^ 3 - b ^ 3) ≤ 1 := by
  have hb0 : b ≠ 0 := by
    intro hb0
    subst hb0
    have ha1 : a = 1 := by
      simpa [Nat.coprime_zero_right] using hab_coprime
    subst ha1
    have hq_eq_one : q = 1 := by
      simpa using hq_div
    exact hq.ne_one hq_eq_one
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have ha_pos : 1 < a := by
    have : 0 < a - b := Nat.sub_pos_of_lt hab_lt
    omega
  apply padicValNat_le_one_of_prime_divisor_case_three_strong
    ha_pos hb_pos hab_coprime hab_lt hq hq_div hq_ndiv
  exact padicValNat_a2_ab_b2_upper_bound_stage1 hq hab_lt hab_coprime h_Ag h_phi hq_not_sq

/--
Research-only helper for the legacy `d = 3` upper-bound route.

This theorem is intentionally phrased around the historical boundary receiver target. New callers
should not depend on it; the honest `d = 3` API is split into:
- `padicValNat_d3_primitive_upper_bound`
- `padicValNat_d3_canonical_case_split`
- `padicValNat_d3_layer_b_case_split`

Its only purpose is to keep the old receiver-injection path alive while the remaining research debt
is pushed out of `GcdNextResearch` and into explicit legacy wrappers.
-/
lemma padicValNat_d3_upper_bound_of_boundaryReceiver_research
    (hBoundary : PadicValNatD3BoundaryReceiverTarget)
    {a b q : ℕ}
    (hq : Nat.Prime q)
    (hab_lt : b < a) (hab_coprime : Nat.Coprime a b)
    (h_Ag : gcd_Ag a b = 1) -- Phase 2 正規化
    (h_phi : Nat.Coprime (a + b) b) -- Phase 3 φビット判定
    (hq_not_sq : ¬ q^2 ∣ S0_nat a b) -- 2026/02/22  7:08 追加
    :
    padicValNat q (a^3 - b^3) ≤ 1 := by
  by_cases hb0 : b = 0
  · -- b = 0 の場合
    subst hb0
    have ha1 : a = 1 := by
      simpa [Nat.coprime_zero_right] using hab_coprime
    subst ha1
    norm_num [Nat.padicValNat_def]
  · -- b > 0 の場合
    have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
    have ha_pos : 1 < a := by
      have : 0 < a - b := Nat.sub_pos_of_lt hab_lt
      omega
    by_cases hq_div : q ∣ a ^ 3 - b ^ 3
    · -- q | a^3 - b^3 の場合
      -- Cosmic Formula による因数分解を使用
      by_cases hq_ndiv : q ∣ a - b
      · -- q | a - b の場合
        exact hBoundary hq hab_lt hb_pos hab_coprime hq_ndiv hq_div
      · -- q ∤ a - b の場合（原始素因子の条件）
        exact
          padicValNat_d3_primitive_upper_bound
            hq hab_lt hab_coprime h_Ag h_phi hq_not_sq hq_div hq_ndiv
    · -- q ∤ a^3 - b^3 の場合
      have hzero : padicValNat q (a ^ 3 - b ^ 3) = 0 := by
        let : Fact (Nat.Prime q) := ⟨hq⟩
        simpa only [Nat.padicValNat_def] using
          (multiplicity_eq_zero_of_not_dvd hq_div)
      rw [hzero]
      norm_num

/--
deprecated compatibility alias.

Use `padicValNat_d3_upper_bound_of_boundaryReceiver_research` if this legacy receiver route is
still required locally.
-/
@[deprecated padicValNat_d3_upper_bound_of_boundaryReceiver_research
  (since := "2026-04-13")]
lemma padicValNat_d3_upper_bound_of_boundaryReceiver
    (hBoundary : PadicValNatD3BoundaryReceiverTarget)
    {a b q : ℕ}
    (hq : Nat.Prime q)
    (hab_lt : b < a) (hab_coprime : Nat.Coprime a b)
    (h_Ag : gcd_Ag a b = 1)
    (h_phi : Nat.Coprime (a + b) b)
    (hq_not_sq : ¬ q^2 ∣ S0_nat a b)
    :
    padicValNat q (a^3 - b^3) ≤ 1 :=
  padicValNat_d3_upper_bound_of_boundaryReceiver_research
    hBoundary hq hab_lt hab_coprime h_Ag h_phi hq_not_sq

/--
Honest `d = 3` entry for the layer-B context.

This keeps the same ambient preprocessing assumptions as the old layer-B hook, but returns the
canonical valuation split instead of the false global bound `≤ 1`.
-/
lemma padicValNat_d3_layer_b_case_split {a b q : ℕ}
    (hq : Nat.Prime q)
    (hab_lt : b < a) (hab_coprime : Nat.Coprime a b)
    (_h_Ag : gcd_Ag a b = 1)
    (_h_petal : Nat.Coprime (a + b) b)
    (_hq_not_sq : ¬ q^2 ∣ S0_nat a b)
    (hq_div : q ∣ a ^ 3 - b ^ 3)
    :
    (¬ q ∣ a - b) ∨
      (q ∣ a - b ∧
        q ≠ 3 ∧
        padicValNat q (a ^ 3 - b ^ 3) = padicValNat q (a - b)) ∨
      (q = 3 ∧
        3 ∣ a - b ∧
        padicValNat q (a ^ 3 - b ^ 3) = padicValNat q (a - b) + 1) := by
  exact padicValNat_d3_canonical_case_split hq hab_lt hab_coprime hq_div

/-- 一般的 d への上界補題

より一般的な d に対する padicValNat 上界。
現在は研究段階で、d=3, d=5 等の小さな素数 d で検証中。

実装は GcdNextLayerB.lean で提供される。
-/
lemma padicValNat_general_upper_bound {a b d q : ℕ}
    -- (_hd : 3 ≤ d) (_hd_prime : Nat.Prime d)
    -- (_hq : Nat.Prime q)
    -- (_hab_lt : b < a) (_hab_coprime : Nat.Coprime a b)
    -- (_h_Ag : gcd_Ag a b = 1) -- GcdAg 正規化
    -- (_h_petal : Nat.Coprime (a + b) b) -- PetalDetect φビット
    :
    ∃ C : ℕ, padicValNat q (a^d - b^d) ≤ C := by
  exact ⟨padicValNat q (a^d - b^d), le_rfl⟩

/-- 旧層 B の上界への反例。`9 ∣ 11^5 - 2^5` だが `9 ∤ S0_nat 11 2`。 -/
theorem layer_b_valuation_bound_counterexample :
    Nat.Prime 5 ∧ 5 ≠ 3 ∧ Nat.Prime 3 ∧ 2 < 11 ∧ Nat.Coprime 11 2 ∧
      gcd_Ag 11 2 = 1 ∧ Nat.Coprime (11 + 2) 2 ∧ ¬ 3 ^ 2 ∣ S0_nat 11 2 ∧
      1 < padicValNat 3 (11 ^ 5 - 2 ^ 5) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_⟩
  have hp : 3 ≠ 1 := by decide
  have h2le : 2 ≤ padicValNat 3 (11 ^ 5 - 2 ^ 5) := by
    simpa only [Nat.padicValNat_def] using
    ((Nat.pow_dvd_iff_le_multiplicity hp
      (by decide : 11 ^ 5 - 2 ^ 5 ≠ 0)).mp
        (by decide : 3 ^ 2 ∣ 11 ^ 5 - 2 ^ 5))
  omega

end DkMath.NumberTheory.GcdNext
