/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.ZMod.UnitsCyclic
import DkMath.FLT.PrimeProvider.TriominoCosmicBranchA

#print "file: DkMath.FLT.PrimeProvider.TriominoCosmicBranchARestore"

set_option linter.style.longLine false
set_option linter.style.emptyLine false

namespace DkMath.FLT

open DkMath.CosmicFormulaBinom

/--
restore 前半の arithmetic core を表す canonical alias。

付録:
- `RestoreFromArithmetic`
  のうち、
  arithmetic witness から smaller counterexample の bare existence を作る段を
  今後この module で育てる。
-/
abbrev PrimeGe5BranchAPrimitiveRestoreArithmeticCoreTarget : Prop :=
  PrimeGe5BranchAPrimitiveSmallerCounterexampleFromArithmeticTarget

/--
restore arithmetic core の residue/root 段。

付録:
- arithmetic witness `q` から取り出せる
  `q ∣ x`, `q ∤ y`, `q ∤ z`, `q ∤ (z - y)`, `p ∣ (q - 1)` などの
  structural data を bundle 化して返す。
- 現段階では
  `RestoreWitnessProperties`
  がこの段の canonical datum である。
-/
abbrev PrimeGe5BranchAPrimitiveRestoreResidueRootTarget : Prop :=
  ∀ {p x y z t s : ℕ}, PrimeGe5CounterexamplePack p x y z →
    p ∣ (z - y) →
    z - y = p ^ (p - 1) * t ^ p →
    GN p (z - y) y = p * s ^ p →
    x = p * (t * s) →
    Nat.Coprime t s →
    Nat.Coprime t y →
    Nat.Coprime s y →
    ¬ p ∣ s →
    ¬ p ∣ t →
    y ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ∀ {q : ℕ}, Nat.Prime q →
      q ∣ s →
      ¬ q ∣ t →
      Nat.Coprime q y →
      q ≠ p →
      RestoreWitnessProperties p x y z t s q

/--
restore arithmetic core の本当の未完核を表す descent assembly 段。

付録:
- `RestoreWitnessProperties`
  までの residue/root 情報は既に取れるので、
  今後の真正な数学核は
  この datum から smaller counterexample を組み立てる部分だと読む。
-/
abbrev PrimeGe5BranchAPrimitiveRestoreDescentAssemblyTarget : Prop :=
  ∀ {p x y z t s : ℕ}, PrimeGe5CounterexamplePack p x y z →
    p ∣ (z - y) →
    z - y = p ^ (p - 1) * t ^ p →
    GN p (z - y) y = p * s ^ p →
    x = p * (t * s) →
    Nat.Coprime t s →
    Nat.Coprime t y →
    Nat.Coprime s y →
    ¬ p ∣ s →
    ¬ p ∣ t →
    y ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ∀ {q : ℕ}, Nat.Prime q →
      q ∣ s →
      ¬ q ∣ t →
      Nat.Coprime q y →
      q ≠ p →
      RestoreWitnessProperties p x y z t s q →
      ∃ x' y' z' : ℕ,
        PrimeGe5CounterexamplePack p x' y' z' ∧ p ∣ (z' - y') ∧ z' < z

/--
restore arithmetic core の q-adic lift seed。

付録:
- residue/root 段で得た arithmetic witness `q` から、
  `ZMod q` 上の nontrivial `p`-torsion witness を取り出したもの。
- 以後の restore assembly は、
  まずこの seed を作り、
  そこから smaller counterexample を組む 2 段として読める。
-/
structure PrimeGe5BranchAPrimitiveRestoreQAdicLiftSeed
    (p x y z t s q : ℕ) where
  ω : ZMod q
  hω_pow : ω ^ p = 1
  hω_ne_one : ω ≠ 1

/--
restore descent assembly の前半、q-adic lift 段。

付録:
- `RestoreWitnessProperties`
  から `ZMod q` 上の nontrivial `p`-torsion witness を回収する段である。
-/
abbrev PrimeGe5BranchAPrimitiveRestoreQAdicLiftTarget : Prop :=
  ∀ {p x y z t s : ℕ}, PrimeGe5CounterexamplePack p x y z →
    p ∣ (z - y) →
    z - y = p ^ (p - 1) * t ^ p →
    GN p (z - y) y = p * s ^ p →
    x = p * (t * s) →
    Nat.Coprime t s →
    Nat.Coprime t y →
    Nat.Coprime s y →
    ¬ p ∣ s →
    ¬ p ∣ t →
    y ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ∀ {q : ℕ}, Nat.Prime q →
      q ∣ s →
      ¬ q ∣ t →
      Nat.Coprime q y →
      q ≠ p →
      RestoreWitnessProperties p x y z t s q →
      Nonempty (PrimeGe5BranchAPrimitiveRestoreQAdicLiftSeed p x y z t s q)

/--
restore descent assembly の後半、lift seed から smaller counterexample を組む段。
-/
abbrev PrimeGe5BranchAPrimitiveRestoreSmallerCounterexampleAssemblyTarget : Prop :=
  ∀ {p x y z t s : ℕ}, PrimeGe5CounterexamplePack p x y z →
    p ∣ (z - y) →
    z - y = p ^ (p - 1) * t ^ p →
    GN p (z - y) y = p * s ^ p →
    x = p * (t * s) →
    Nat.Coprime t s →
    Nat.Coprime t y →
    Nat.Coprime s y →
    ¬ p ∣ s →
    ¬ p ∣ t →
    y ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ∀ {q : ℕ}, Nat.Prime q →
      q ∣ s →
      ¬ q ∣ t →
      Nat.Coprime q y →
      q ≠ p →
      RestoreWitnessProperties p x y z t s q →
      PrimeGe5BranchAPrimitiveRestoreQAdicLiftSeed p x y z t s q →
      ∃ x' y' z' : ℕ,
        PrimeGe5CounterexamplePack p x' y' z' ∧ p ∣ (z' - y') ∧ z' < z

/--
restore assembly の最後で消費される bundled datum。

付録:
- `RestoreWitnessProperties`
  と `QAdicLiftSeed`
  をひとつの data object に束ねる。
- smaller-counterexample assembly を
  「datum を作る段」
  と
  「datum から counterexample を作る段」
  に分けるときの中間媒体である。
-/
structure PrimeGe5BranchAPrimitiveRestoreDescentDatum
    (p x y z t s q : ℕ) where
  hData : RestoreWitnessProperties p x y z t s q
  hLift : PrimeGe5BranchAPrimitiveRestoreQAdicLiftSeed p x y z t s q

/--
descent datum から smaller counterexample へ行く直前の seed。

付録:
- ここではまだ actual な
  `x' y' z'`
  は作らず、
  それを組み立てるための arithmetic seed だけを bundle 化する。
- 現段階では datum 自体をそのまま持ち上げた minimal seed として置く。
-/
structure PrimeGe5BranchAPrimitiveRestoreDescentSeed
    (p x y z t s q : ℕ) where
  hDatum : PrimeGe5BranchAPrimitiveRestoreDescentDatum p x y z t s q

/--
actual smaller counterexample を実現する直前の候補データ。

付録:
- `x' y' z'` の候補を bundle 化する。
- `x' = x / q`（`hxMul : x = q * x'`）と `y' = y`（`hyEq`）は数学的根拠により固定。
- `hzEq : x'^p + y'^p = z'^p` が `z'` の算術的定義式。
  これが RealizationSeed を "arithmetic evidence 付き入れ物" にする核心 field。
  この field の存在証明が、残存する genuinely hard kernel そのものである。
-/
structure PrimeGe5BranchAPrimitiveRestoreRealizationSeed
    (p x y z t s q : ℕ) where
  hSeed : PrimeGe5BranchAPrimitiveRestoreDescentSeed p x y z t s q
  x' : ℕ
  y' : ℕ
  z' : ℕ
  -- x' = x / q の数学的根拠（q ∣ x から）
  hxMul : x = q * x'
  -- y' = y（arithmetic witness q は y を割らないので降下先でも y は不変）
  hyEq  : y' = y
  -- z' の算術的定義：x'^p + y'^p = z'^p を満たす p 乗根（これが本丸の evidence）
  hzEq  : x' ^ p + y' ^ p = z' ^ p

/--
q-adic lift seed から descent datum を bundle 化する段。
-/
abbrev PrimeGe5BranchAPrimitiveRestoreDescentDatumTarget : Prop :=
  ∀ {p x y z t s : ℕ}, PrimeGe5CounterexamplePack p x y z →
    p ∣ (z - y) →
    z - y = p ^ (p - 1) * t ^ p →
    GN p (z - y) y = p * s ^ p →
    x = p * (t * s) →
    Nat.Coprime t s →
    Nat.Coprime t y →
    Nat.Coprime s y →
    ¬ p ∣ s →
    ¬ p ∣ t →
    y ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ∀ {q : ℕ}, Nat.Prime q →
      q ∣ s →
      ¬ q ∣ t →
      Nat.Coprime q y →
      q ≠ p →
      RestoreWitnessProperties p x y z t s q →
      PrimeGe5BranchAPrimitiveRestoreQAdicLiftSeed p x y z t s q →
      Nonempty (PrimeGe5BranchAPrimitiveRestoreDescentDatum p x y z t s q)

/--
bundled descent datum から smaller counterexample を作る本丸段。
-/
abbrev PrimeGe5BranchAPrimitiveRestoreSmallerCounterexampleFromDescentDatumTarget : Prop :=
  ∀ {p x y z t s : ℕ}, PrimeGe5CounterexamplePack p x y z →
    p ∣ (z - y) →
    z - y = p ^ (p - 1) * t ^ p →
    GN p (z - y) y = p * s ^ p →
    x = p * (t * s) →
    Nat.Coprime t s →
    Nat.Coprime t y →
    Nat.Coprime s y →
    ¬ p ∣ s →
    ¬ p ∣ t →
    y ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ∀ {q : ℕ}, Nat.Prime q →
      q ∣ s →
      ¬ q ∣ t →
      Nat.Coprime q y →
      q ≠ p →
      PrimeGe5BranchAPrimitiveRestoreDescentDatum p x y z t s q →
      ∃ x' y' z' : ℕ,
        PrimeGe5CounterexamplePack p x' y' z' ∧ p ∣ (z' - y') ∧ z' < z

/--
descent datum から smaller-counterexample seed を抽出する段。
-/
abbrev PrimeGe5BranchAPrimitiveRestoreDescentSeedTarget : Prop :=
  ∀ {p x y z t s : ℕ}, PrimeGe5CounterexamplePack p x y z →
    p ∣ (z - y) →
    z - y = p ^ (p - 1) * t ^ p →
    GN p (z - y) y = p * s ^ p →
    x = p * (t * s) →
    Nat.Coprime t s →
    Nat.Coprime t y →
    Nat.Coprime s y →
    ¬ p ∣ s →
    ¬ p ∣ t →
    y ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ∀ {q : ℕ}, Nat.Prime q →
      q ∣ s →
      ¬ q ∣ t →
      Nat.Coprime q y →
      q ≠ p →
      PrimeGe5BranchAPrimitiveRestoreDescentDatum p x y z t s q →
      Nonempty (PrimeGe5BranchAPrimitiveRestoreDescentSeed p x y z t s q)

/--
smaller-counterexample seed から actual smaller counterexample を作る最後の段。
-/
abbrev PrimeGe5BranchAPrimitiveRestoreSmallerCounterexampleFromSeedTarget : Prop :=
  ∀ {p x y z t s : ℕ}, PrimeGe5CounterexamplePack p x y z →
    p ∣ (z - y) →
    z - y = p ^ (p - 1) * t ^ p →
    GN p (z - y) y = p * s ^ p →
    x = p * (t * s) →
    Nat.Coprime t s →
    Nat.Coprime t y →
    Nat.Coprime s y →
    ¬ p ∣ s →
    ¬ p ∣ t →
    y ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ∀ {q : ℕ}, Nat.Prime q →
      q ∣ s →
      ¬ q ∣ t →
      Nat.Coprime q y →
      q ≠ p →
      PrimeGe5BranchAPrimitiveRestoreDescentSeed p x y z t s q →
      ∃ x' y' z' : ℕ,
        PrimeGe5CounterexamplePack p x' y' z' ∧ p ∣ (z' - y') ∧ z' < z

/--
descent seed から actual candidate triple を抽出する段。
-/
abbrev PrimeGe5BranchAPrimitiveRestoreRealizationSeedTarget : Prop :=
  ∀ {p x y z t s : ℕ}, PrimeGe5CounterexamplePack p x y z →
    p ∣ (z - y) →
    z - y = p ^ (p - 1) * t ^ p →
    GN p (z - y) y = p * s ^ p →
    x = p * (t * s) →
    Nat.Coprime t s →
    Nat.Coprime t y →
    Nat.Coprime s y →
    ¬ p ∣ s →
    ¬ p ∣ t →
    y ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ∀ {q : ℕ}, Nat.Prime q →
      q ∣ s →
      ¬ q ∣ t →
      Nat.Coprime q y →
      q ≠ p →
      PrimeGe5BranchAPrimitiveRestoreDescentSeed p x y z t s q →
      Nonempty (PrimeGe5BranchAPrimitiveRestoreRealizationSeed p x y z t s q)

/--
candidate triple を actual smaller counterexample として検証する最後の段。
-/
abbrev PrimeGe5BranchAPrimitiveRestoreSmallerCounterexampleVerificationTarget : Prop :=
  ∀ {p x y z t s : ℕ}, PrimeGe5CounterexamplePack p x y z →
    p ∣ (z - y) →
    z - y = p ^ (p - 1) * t ^ p →
    GN p (z - y) y = p * s ^ p →
    x = p * (t * s) →
    Nat.Coprime t s →
    Nat.Coprime t y →
    Nat.Coprime s y →
    ¬ p ∣ s →
    ¬ p ∣ t →
    y ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ∀ {q : ℕ}, Nat.Prime q →
      q ∣ s →
      ¬ q ∣ t →
      Nat.Coprime q y →
      q ≠ p →
      ∀ hR : PrimeGe5BranchAPrimitiveRestoreRealizationSeed p x y z t s q,
        PrimeGe5CounterexamplePack p hR.x' hR.y' hR.z' ∧
        p ∣ (hR.z' - hR.y') ∧
        hR.z' < z

/-!
## VerificationTarget の 3 分割

`SmallerCounterexampleVerificationTarget` を以下の 3 段に分割する：
1. `StrictDescentTarget`      : `z' < z`
2. `GapDivisibilityTarget`    : `p ∣ (z' - y')`
3. `CounterexamplePackTarget` : `PrimeGe5CounterexamplePack p x' y' z'`

現在の未完核はこの 3 段のうち **どれが hardest kernel か** を特定する段にある。
いずれも `RealizationSeed.hxMul`（`x = q * x'`）と `hyEq`（`y' = y`）を利用できる。
-/

/--
strict descent 検証段：`hR.z' < z`。

付録:
- `x' = x / q < x ≤ z - p*... ≤ z` のような chain で示すことが期待される。
- `hR.z'^p = (x/q)^p + y^p < x^p + y^p = z^p` から `z' < z` を導く方針もある。
  （p 乗は単調なので `a^p < b^p ↔ a < b`）
- ただし `(x/q)^p + y^p = z'^p` 自体を持っていないので、現段階では target のみ。
-/
abbrev PrimeGe5BranchAPrimitiveRestoreStrictDescentTarget : Prop :=
  ∀ {p x y z t s : ℕ}, PrimeGe5CounterexamplePack p x y z →
    p ∣ (z - y) →
    z - y = p ^ (p - 1) * t ^ p →
    GN p (z - y) y = p * s ^ p →
    x = p * (t * s) →
    Nat.Coprime t s →
    Nat.Coprime t y →
    Nat.Coprime s y →
    ¬ p ∣ s →
    ¬ p ∣ t →
    y ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ∀ {q : ℕ}, Nat.Prime q →
      q ∣ s →
      ¬ q ∣ t →
      Nat.Coprime q y →
      q ≠ p →
      ∀ hR : PrimeGe5BranchAPrimitiveRestoreRealizationSeed p x y z t s q,
        hR.z' < z

/--
gap divisibility 検証段：`p ∣ (hR.z' - hR.y')`。

付録:
- `hR.hyEq : y' = y` により `hR.z' - hR.y' = hR.z' - y`。
- Branch A を維持するためには `p ∣ (z' - y)` が必要。
- `z'^p = (x/q)^p + y^p` と `x/q = p * t * (s/q)` から
  `z' - y ≡ 0 [MOD p]` を示す方針がある。
-/
abbrev PrimeGe5BranchAPrimitiveRestoreGapDivisibilityTarget : Prop :=
  ∀ {p x y z t s : ℕ}, PrimeGe5CounterexamplePack p x y z →
    p ∣ (z - y) →
    z - y = p ^ (p - 1) * t ^ p →
    GN p (z - y) y = p * s ^ p →
    x = p * (t * s) →
    Nat.Coprime t s →
    Nat.Coprime t y →
    Nat.Coprime s y →
    ¬ p ∣ s →
    ¬ p ∣ t →
    y ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ∀ {q : ℕ}, Nat.Prime q →
      q ∣ s →
      ¬ q ∣ t →
      Nat.Coprime q y →
      q ≠ p →
      ∀ hR : PrimeGe5BranchAPrimitiveRestoreRealizationSeed p x y z t s q,
        p ∣ (hR.z' - hR.y')

/--
counterexample pack 検証段：`PrimeGe5CounterexamplePack p hR.x' hR.y' hR.z'`。

付録:
- `hR.hxMul : x = q * hR.x'` と `hR.hyEq : y' = y` を使い、
  `hR.x'^p + hR.y'^p = hR.z'^p` と各種 positivity / coprimality を確認する段。
- `hR.x'^p + y^p = z'^p` が成立するかが真の核心。
  現状ではこの等式は evidence として `RealizationSeed` 内に持っていない。
-/
abbrev PrimeGe5BranchAPrimitiveRestoreCounterexamplePackTarget : Prop :=
  ∀ {p x y z t s : ℕ}, PrimeGe5CounterexamplePack p x y z →
    p ∣ (z - y) →
    z - y = p ^ (p - 1) * t ^ p →
    GN p (z - y) y = p * s ^ p →
    x = p * (t * s) →
    Nat.Coprime t s →
    Nat.Coprime t y →
    Nat.Coprime s y →
    ¬ p ∣ s →
    ¬ p ∣ t →
    y ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ∀ {q : ℕ}, Nat.Prime q →
      q ∣ s →
      ¬ q ∣ t →
      Nat.Coprime q y →
      q ≠ p →
      ∀ hR : PrimeGe5BranchAPrimitiveRestoreRealizationSeed p x y z t s q,
        PrimeGe5CounterexamplePack p hR.x' hR.y' hR.z'

/--
3 段の sub-verification が揃えば、verification target は橋だけで閉じる。
-/
theorem primeGe5BranchAPrimitiveRestoreSmallerCounterexampleVerification_of_three_parts
    (hStrictDescent : PrimeGe5BranchAPrimitiveRestoreStrictDescentTarget)
    (hGapDiv : PrimeGe5BranchAPrimitiveRestoreGapDivisibilityTarget)
    (hContrPack : PrimeGe5BranchAPrimitiveRestoreCounterexamplePackTarget) :
    PrimeGe5BranchAPrimitiveRestoreSmallerCounterexampleVerificationTarget := by
  intro p x y z t s hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    q hq_prime hqs hqt hcop_qy hq_ne_p hR
  exact ⟨hContrPack hpack hp_dvd_gap hgap hsGN hsx
      hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
      hq_prime hqs hqt hcop_qy hq_ne_p hR,
    hGapDiv hpack hp_dvd_gap hgap hsGN hsx
      hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
      hq_prime hqs hqt hcop_qy hq_ne_p hR,
    hStrictDescent hpack hp_dvd_gap hgap hsGN hsx
      hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
      hq_prime hqs hqt hcop_qy hq_ne_p hR⟩

/--
restore 後半の packet packaging core を表す canonical alias。

付録:
- smaller counterexample を
  Branch A normal-form packet に包装する purely structural な段である。
-/
abbrev PrimeGe5BranchAPrimitiveRestorePacketPackagingTarget : Prop :=
  PrimeGe5BranchAPrimitivePacketOfSmallerCounterexampleTarget

/--
restore sub-target 2 本が揃えば、
元の `RestoreFromArithmetic` target は橋だけで閉じる。

付録:
- 以後の restore 作業は、
  この theorem を canonical recompose bridge として参照すればよい。
-/
theorem primeGe5BranchAPrimitivePacketRestoreFromArithmetic_of_restoreSubtargets
    (hArithCore : PrimeGe5BranchAPrimitiveRestoreArithmeticCoreTarget)
    (hPackCore : PrimeGe5BranchAPrimitiveRestorePacketPackagingTarget) :
    PrimeGe5BranchAPrimitivePacketRestoreFromArithmeticTarget :=
  primeGe5BranchAPrimitivePacketRestoreFromArithmetic_of_smallerCounterexample_and_packet
    hArithCore hPackCore

/--
residue/root 段は、現在の Branch A restore work では default 実装済みである。
-/
theorem primeGe5BranchAPrimitiveRestoreResidueRoot_default :
    PrimeGe5BranchAPrimitiveRestoreResidueRootTarget := by
  intro p x y z t s hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    q hq_prime hqs hqt hcop_qy hq_ne_p
  exact restore_witness_properties_default hpack hp_dvd_gap hgap hsGN hsx
    hq_prime hqs hqt hcop_qy hq_ne_p

/--
q-adic lift 段は、既に `restore_witness_cong_one_mod_p` の証明内容から default 実装できる。
-/
theorem primeGe5BranchAPrimitiveRestoreQAdicLift_default :
    PrimeGe5BranchAPrimitiveRestoreQAdicLiftTarget := by
  intro p x y z t s hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    q hq_prime hqs hqt hcop_qy hq_ne_p hData
  have hq_dvd_x := hData.hq_dvd_x
  have hq_not_dvd_y := hData.hq_not_dvd_y
  have hq_not_dvd_z := hData.hq_not_dvd_z
  have hq_not_dvd_gap := hData.hq_not_dvd_gap
  have : Fact (Nat.Prime q) := ⟨hq_prime⟩
  have hy_ne_zero : (y : ZMod q) ≠ 0 := by
    intro hy_zero
    exact hq_not_dvd_y ((ZMod.natCast_eq_zero_iff y q).mp hy_zero)
  have hz_ne_zero : (z : ZMod q) ≠ 0 := by
    intro hz_zero
    exact hq_not_dvd_z ((ZMod.natCast_eq_zero_iff z q).mp hz_zero)
  have hx_eq_zero : (x : ZMod q) = 0 := by
    exact (ZMod.natCast_eq_zero_iff x q).mpr hq_dvd_x
  have hzp_eq_yp : (z : ZMod q) ^ p = (y : ZMod q) ^ p := by
    have hFLT : (x : ZMod q) ^ p + (y : ZMod q) ^ p = (z : ZMod q) ^ p := by
      have hEq := hpack.hEq
      have : (↑(x ^ p + y ^ p) : ZMod q) = (↑(z ^ p) : ZMod q) := by
        congr 1
      simpa [Nat.cast_add, Nat.cast_pow] using this
    rw [hx_eq_zero, zero_pow hpack.hp.ne_zero, zero_add] at hFLT
    exact hFLT.symm
  have hz_ne_y : (z : ZMod q) ≠ (y : ZMod q) := by
    intro hzy
    have hsub : (z : ZMod q) - (y : ZMod q) = 0 := sub_eq_zero.mpr hzy
    have hq_dvd_gap' : q ∣ (z - y) := by
      rw [← Nat.cast_sub hpack.hyz] at hsub
      exact (ZMod.natCast_eq_zero_iff (z - y) q).mp hsub
    exact hq_not_dvd_gap hq_dvd_gap'
  let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹)
  have hω_pow : ω ^ p = 1 := by
    change ((z : ZMod q) * ((y : ZMod q)⁻¹)) ^ p = 1
    rw [mul_pow, hzp_eq_yp, ← mul_pow]
    rw [mul_inv_cancel₀ hy_ne_zero, one_pow]
  have hω_ne_one : ω ≠ 1 := by
    change (z : ZMod q) * ((y : ZMod q)⁻¹) ≠ 1
    intro hω_eq
    have : (z : ZMod q) = (y : ZMod q) := by
      have h := hω_eq
      field_simp at h
      exact h
    exact hz_ne_y this
  exact ⟨⟨ω, hω_pow, hω_ne_one⟩⟩

/--
descent datum 段は、既に得られた data を bundle 化するだけなので default 実装済みである。
-/
theorem primeGe5BranchAPrimitiveRestoreDescentDatum_default :
    PrimeGe5BranchAPrimitiveRestoreDescentDatumTarget := by
  intro p x y z t s hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    q hq_prime hqs hqt hcop_qy hq_ne_p hData hLift
  exact ⟨⟨hData, hLift⟩⟩

/--
descent seed 段は、現在は datum を minimal に包み直すだけなので default 実装済みである。
-/
theorem primeGe5BranchAPrimitiveRestoreDescentSeed_default :
    PrimeGe5BranchAPrimitiveRestoreDescentSeedTarget := by
  intro p x y z t s hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    q hq_prime hqs hqt hcop_qy hq_ne_p hDatum
  exact ⟨⟨hDatum⟩⟩

/- NOTE: realization seed 構成段のターゲット。

`RealizationSeed` に `hzEq : x'^p + y'^p = z'^p` が加わったため、
このターゲットは実質的に「`(x/q)^p + y^p` の p 乗根 `z'` の存在」を要求する。
これが現在の **genuinely undischarged kernel** である。

前回までの thin-wrapper default はもはや意味を持たないため、
このターゲットはまだ open のまま保持する。

証明戦略候補:
  1. Kummer 理論経由: ℤ[ζ_p] でのイデアル分解
  2. q-adic 持ち上げ: GN の q^p 因子を使って z' を構成
  3. Cosmic Formula 独自の降下構造を使う手法（研究中）
-/

/--
residue/root 段と descent assembly 段が揃えば、
restore arithmetic core は橋だけで閉じる。

付録:
- 未完核を
  `RestoreWitnessProperties`
  以降の assembly 1 本へ押し込む canonical wrapper である。
-/
theorem primeGe5BranchAPrimitiveRestoreArithmeticCore_of_residueRoot_and_descentAssembly
    (hResidue : PrimeGe5BranchAPrimitiveRestoreResidueRootTarget)
    (hAsm : PrimeGe5BranchAPrimitiveRestoreDescentAssemblyTarget) :
    PrimeGe5BranchAPrimitiveRestoreArithmeticCoreTarget := by
  intro p x y z t s hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    q hqprime hqs hqt hcop_qy hq_ne_p
  have hData : RestoreWitnessProperties p x y z t s q :=
    hResidue hpack hp_dvd_gap hgap hsGN hsx
      hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
      hqprime hqs hqt hcop_qy hq_ne_p
  exact hAsm hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    hqprime hqs hqt hcop_qy hq_ne_p hData

/--
q-adic lift 段と smaller-counterexample assembly 段が揃えば、
descent assembly は橋だけで閉じる。
-/
theorem primeGe5BranchAPrimitiveRestoreDescentAssembly_of_qAdicLift_and_smallerCounterexampleAssembly
    (hLift : PrimeGe5BranchAPrimitiveRestoreQAdicLiftTarget)
    (hAsm : PrimeGe5BranchAPrimitiveRestoreSmallerCounterexampleAssemblyTarget) :
    PrimeGe5BranchAPrimitiveRestoreDescentAssemblyTarget := by
  intro p x y z t s hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    q hqprime hqs hqt hcop_qy hq_ne_p hData
  have hLiftSeed :
      Nonempty (PrimeGe5BranchAPrimitiveRestoreQAdicLiftSeed p x y z t s q) :=
    hLift hpack hp_dvd_gap hgap hsGN hsx
      hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
      hqprime hqs hqt hcop_qy hq_ne_p hData
  rcases hLiftSeed with ⟨hLiftSeed⟩
  exact hAsm hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    hqprime hqs hqt hcop_qy hq_ne_p hData hLiftSeed

/--
descent datum 段と、datum から smaller counterexample を作る段が揃えば、
smaller-counterexample assembly は橋だけで閉じる。
-/
theorem primeGe5BranchAPrimitiveRestoreSmallerCounterexampleAssembly_of_descentDatum_and_fromDatum
    (hDatum : PrimeGe5BranchAPrimitiveRestoreDescentDatumTarget)
    (hAsm : PrimeGe5BranchAPrimitiveRestoreSmallerCounterexampleFromDescentDatumTarget) :
    PrimeGe5BranchAPrimitiveRestoreSmallerCounterexampleAssemblyTarget := by
  intro p x y z t s hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    q hqprime hqs hqt hcop_qy hq_ne_p hData hLift
  have hDatum' :
      Nonempty (PrimeGe5BranchAPrimitiveRestoreDescentDatum p x y z t s q) :=
    hDatum hpack hp_dvd_gap hgap hsGN hsx
      hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
      hqprime hqs hqt hcop_qy hq_ne_p hData hLift
  rcases hDatum' with ⟨hDatum'⟩
  exact hAsm hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    hqprime hqs hqt hcop_qy hq_ne_p hDatum'

/--
descent seed 段と seed から smaller counterexample を作る段が揃えば、
datum consumer は橋だけで閉じる。
-/
theorem primeGe5BranchAPrimitiveRestoreSmallerCounterexampleFromDescentDatum_of_descentSeed_and_fromSeed
    (hSeed : PrimeGe5BranchAPrimitiveRestoreDescentSeedTarget)
    (hAsm : PrimeGe5BranchAPrimitiveRestoreSmallerCounterexampleFromSeedTarget) :
    PrimeGe5BranchAPrimitiveRestoreSmallerCounterexampleFromDescentDatumTarget := by
  intro p x y z t s hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    q hqprime hqs hqt hcop_qy hq_ne_p hDatum
  have hSeed' :
      Nonempty (PrimeGe5BranchAPrimitiveRestoreDescentSeed p x y z t s q) :=
    hSeed hpack hp_dvd_gap hgap hsGN hsx
      hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
      hqprime hqs hqt hcop_qy hq_ne_p hDatum
  rcases hSeed' with ⟨hSeed'⟩
  exact hAsm hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    hqprime hqs hqt hcop_qy hq_ne_p hSeed'

/--
realization seed 段と verification 段が揃えば、
seed realization は橋だけで閉じる。
-/
theorem primeGe5BranchAPrimitiveRestoreSmallerCounterexampleFromSeed_of_realizationSeed_and_verification
    (hSeed : PrimeGe5BranchAPrimitiveRestoreRealizationSeedTarget)
    (hVerify : PrimeGe5BranchAPrimitiveRestoreSmallerCounterexampleVerificationTarget) :
    PrimeGe5BranchAPrimitiveRestoreSmallerCounterexampleFromSeedTarget := by
  intro p x y z t s hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    q hqprime hqs hqt hcop_qy hq_ne_p hSeed0
  have hRealization :
      Nonempty (PrimeGe5BranchAPrimitiveRestoreRealizationSeed p x y z t s q) :=
    hSeed hpack hp_dvd_gap hgap hsGN hsx
      hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
      hqprime hqs hqt hcop_qy hq_ne_p hSeed0
  rcases hRealization with ⟨hRealization⟩
  rcases hVerify hpack hp_dvd_gap hgap hsGN hsx
      hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
      hqprime hqs hqt hcop_qy hq_ne_p hRealization with ⟨hpack', hp_gap', hzlt⟩
  exact ⟨hRealization.x', hRealization.y', hRealization.z', hpack', hp_gap', hzlt⟩

/-!
## hzEq を前提とした 3 つの verification 定理

`RealizationSeed.hzEq : x'^p + y'^p = z'^p` を所与として、
`StrictDescentTarget`・`GapDivisibilityTarget`・`CounterexamplePackTarget`
の 3 段を no-so#rry で証明する。

これにより、genuinely undischarged kernel は `RealizationSeedTarget`
（= `(x/q)^p + y^p` の p 乗根 z' の存在）1 本へ収束する。
-/

/--
strict descent 定理：`hzEq` から `z' < z` を証明する。

証明の核心：
- `x = q * x'`, `q ≥ 2` より `x' < x`
- `z^p = q^p * x'^p + y^p` と `z'^p = x'^p + y^p` の差が `(q^p - 1) * x'^p > 0`
- `z'^p < z^p` → `z' < z` (p 乗は`ℕ`上で単調)
-/
theorem primeGe5BranchAPrimitiveRestoreStrictDescent_of_hzEq :
    PrimeGe5BranchAPrimitiveRestoreStrictDescentTarget := by
  intro p x y z t s hpack _ _ _ hsx _ _ _ _ _ _
    q hq_prime _ _ _ _ hR
  -- x' > 0
  have hx'_pos : 0 < hR.x' := by
    have hx_pos : 0 < x := Nat.pos_of_ne_zero hpack.hx0
    have : 0 < q * hR.x' := hR.hxMul ▸ hx_pos
    exact Nat.pos_of_mul_pos_left this
  -- z^p = q^p * x'^p + y^p
  have hz_pow_eq : z ^ p = q ^ p * hR.x' ^ p + hR.y' ^ p := by
    have hxp : x ^ p = q ^ p * hR.x' ^ p := by
      calc x ^ p = (q * hR.x') ^ p := by congr 1; exact hR.hxMul
        _ = q ^ p * hR.x' ^ p     := mul_pow q hR.x' p
    rw [← hpack.hEq, hxp, hR.hyEq]
  -- z'^p < z^p  (hR.z'^p = x'^p + y'^p < q^p * x'^p + y'^p = z^p)
  have hqp_ge2 : 2 ≤ q ^ p :=
    le_trans hq_prime.two_le (Nat.le_self_pow hpack.hp.ne_zero q)
  have hx'p_pos : 0 < hR.x' ^ p := pow_pos hx'_pos p
  have hz'_lt_z_pow : hR.z' ^ p < z ^ p := by
    rw [hz_pow_eq]
    linarith [hR.hzEq.symm, Nat.mul_le_mul_right (hR.x' ^ p) hqp_ge2]
  -- z'^p < z^p → z' < z
  by_contra h
  push Not at h
  exact Nat.not_lt.mpr (Nat.pow_le_pow_left h p) hz'_lt_z_pow

/--
gap divisibility 定理：`hzEq` + フェルマーの小定理から `p ∣ (z' - y')` を証明する。

証明の核心：
1. `p ∣ x'`（`x = p*(t*s) = q*x'` と `gcd(p,q)=1` より）
2. ZMod p で Frobenius: `a^p = a` (= フェルマーの小定理)
3. `hzEq` を ZMod p へ降ろすと `z' ≡ y' (mod p)`
4. `z' ≥ y'`（`hzEq` と `x' > 0` より）→ `p ∣ (z' - y')`
-/
theorem primeGe5BranchAPrimitiveRestoreGapDivisibility_of_hzEq :
    PrimeGe5BranchAPrimitiveRestoreGapDivisibilityTarget := by
  intro p x y z t s hpack _ _ _ hsx _ _ _ _ _ _
    q hq_prime _ _ _ hq_ne_p hR
  -- Step 1: p ∣ x' (x = q*x' = p*(t*s) と gcd(p,q)=1 より)
  have hcop_pq : Nat.Coprime p q := by
    apply (Nat.Prime.coprime_iff_not_dvd hpack.hp).mpr
    intro h
    exact hq_ne_p.symm
      ((Nat.dvd_prime hq_prime).mp h |>.resolve_left hpack.hp.ne_one)
  have hp_dvd_x' : p ∣ hR.x' := by
    have h_eq : q * hR.x' = p * (t * s) := by
      rw [← hR.hxMul, hsx]
    have hp_dvd_mul : p ∣ q * hR.x' := ⟨t * s, h_eq⟩
    exact hcop_pq.dvd_of_dvd_mul_left hp_dvd_mul
  -- Step 2: ZMod p で Frobenius (フェルマーの小定理)
  have : Fact (Nat.Prime p) := ⟨hpack.hp⟩
  have frobenius : ∀ (a : ZMod p), a ^ p = a := fun a => by
    by_cases ha : a = 0
    · exact ha ▸ zero_pow hpack.hp.ne_zero
    · have hcard := ZMod.pow_card_sub_one_eq_one ha
      have hp_pos : 0 < p := hpack.hp.pos
      calc a ^ p = a ^ (p - 1 + 1) := by congr 1; omega
        _ = a ^ (p - 1) * a     := pow_succ a (p - 1)
        _ = 1 * a               := by rw [hcard]
        _ = a                   := one_mul a
  -- Step 3: hzEq を ZMod p へ cast — z' ≡ y' (mod p)
  have hx'_zmod : (hR.x' : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff hR.x' p).mpr hp_dvd_x'
  have hzEq_mod : (hR.z' : ZMod p) = (hR.y' : ZMod p) := by
    have h := congr_arg (Nat.cast : ℕ → ZMod p) hR.hzEq
    push_cast at h
    rw [frobenius, frobenius, frobenius, hx'_zmod, zero_add] at h
    exact h.symm
  -- Step 4: y' ≤ z' (hzEq と x' > 0 より)
  have hx'_pos : 0 < hR.x' := by
    have hx_pos : 0 < x := Nat.pos_of_ne_zero hpack.hx0
    have : 0 < q * hR.x' := hR.hxMul ▸ hx_pos
    exact Nat.pos_of_mul_pos_left this
  have hy'_le_z' : hR.y' ≤ hR.z' := by
    by_contra h
    push Not at h
    have hlt : hR.z' ^ p < hR.y' ^ p :=
      Nat.pow_lt_pow_left h hpack.hp.ne_zero
    linarith [hR.hzEq, Nat.zero_le (hR.x' ^ p)]
  -- Step 5: p ∣ (z' - y')
  have h_sub : (↑(hR.z' - hR.y') : ZMod p) = 0 := by
    rw [Nat.cast_sub hy'_le_z']
    rw [hzEq_mod, sub_self]
  exact (ZMod.natCast_eq_zero_iff (hR.z' - hR.y') p).mp h_sub

/--
counterexample pack 定理：`hzEq` から `PrimeGe5CounterexamplePack p x' y' z'` を構成する。

証明の核心：
- `hEq` : `hzEq` そのもの
- `Coprime x' y'` : `x' ∣ x` と `hpack.hxy : Coprime x y` より
- `y' < z'` : `0 < x'` と `hzEq : x'^p + y'^p = z'^p` より
- `p ≥ 5`, `x' ≠ 0`, `y' ≠ 0`, `z' ≠ 0` : 各条件より
-/
theorem primeGe5BranchAPrimitiveRestoreCounterexamplePack_of_hzEq :
    PrimeGe5BranchAPrimitiveRestoreCounterexamplePackTarget := by
  intro p x y z t s hpack _ _ _ _ _ _ _ _ _ _
    q hq_prime _ _ _ _ hR
  -- x' > 0
  have hx'_pos : 0 < hR.x' := by
    have hx_pos : 0 < x := Nat.pos_of_ne_zero hpack.hx0
    have : 0 < q * hR.x' := hR.hxMul ▸ hx_pos
    exact Nat.pos_of_mul_pos_left this
  -- y' > 0 (= y > 0)
  have hy'_pos : 0 < hR.y' := by
    rw [hR.hyEq]; exact Nat.pos_of_ne_zero hpack.hy0
  -- Coprime x' y'
  have hcop_x'y' : Nat.Coprime hR.x' hR.y' := by
    rw [hR.hyEq]
    exact hpack.hxy.coprime_dvd_left
      ⟨q, hR.hxMul.trans (mul_comm q hR.x')⟩
  -- y' < z'
  have hy'_lt_z' : hR.y' < hR.z' := by
    have h : hR.y' ^ p < hR.z' ^ p := by
      rw [← hR.hzEq]
      linarith [pow_pos hx'_pos p]
    by_contra hle
    push Not at hle
    exact Nat.not_lt.mpr (Nat.pow_le_pow_left hle p) h
  -- z' > 0
  have hz'_pos : 0 < hR.z' := Nat.lt_trans hy'_pos hy'_lt_z'
  -- PrimeGe5CounterexamplePack p x' y' z'
  exact {
    hp    := hpack.hp
    hxy   := hcop_x'y'
    hyz   := Nat.le_of_lt hy'_lt_z'
    hyz_lt := hy'_lt_z'
    hEq   := hR.hzEq
    hp5   := hpack.hp5
    hx0   := Nat.pos_iff_ne_zero.mp hx'_pos
    hy0   := Nat.pos_iff_ne_zero.mp hy'_pos
    hz0   := Nat.pos_iff_ne_zero.mp hz'_pos
  }

/-!
## §F. 矛盾路線（Contradiction Route）

### 設計背景

`RealizationSeedTarget` は「`(x/q)^p + y^p = z'^p` なる z' の存在」を要求する。
しかし Branch B の分析から、Branch B の z' 構成は `False.elim`
（NoWieferich bridge による前提矛盾）で行われていることが判明した。

Branch A でも同様に、前提から直接 `False` を導くのが正しい攻略路線である。
`False` が得られれば `RealizationSeedTarget` は vacuously satisfied になり、
6 段の分割チェーン全体を bypass できる。

### 数学的根拠

Branch A の前提には FLT 反例の存在が含まれる。
Wiles の定理により FLT 反例は存在しないため、前提は数学的に矛盾している。
ゆえに `ContradictionTarget` は数学的には真であるが、
Lean で形式的に証明するには Wiles 定理とは独立な矛盾源が必要。

候補:
1. Wieferich 条件 `y^{p-1} ≡ 1 [MOD p^2]` と `q ≡ 1 [MOD p]` の組み合わせ
2. Kummer 理論: ℤ[ζ_p] のイデアル分解と正則素数理論
3. Cosmic Formula / GN 構造の deeper analysis

現段階ではこの矛盾源は open kernel として保持する。
-/

/--
Branch A primitive restore の前提から直接 `False` を導く target。

これは `RealizationSeedTarget`（z' の存在構成）の **代替路線** であり、
前提そのものが矛盾していることを示せば 6 段チェーン全体を bypass できる。

数学的には「FLT の反例 + Branch A 正規形 + 原始素因子の全性質」
が inconsistent であることの形式証明に相当する。

用語: 「矛盾路線」（contradiction route）。
-/
abbrev PrimeGe5BranchAPrimitiveRestoreContradictionTarget : Prop :=
  ∀ {p x y z t s : ℕ}, PrimeGe5CounterexamplePack p x y z →
    p ∣ (z - y) →
    z - y = p ^ (p - 1) * t ^ p →
    GN p (z - y) y = p * s ^ p →
    x = p * (t * s) →
    Nat.Coprime t s →
    Nat.Coprime t y →
    Nat.Coprime s y →
    ¬ p ∣ s →
    ¬ p ∣ t →
    y ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ∀ {q : ℕ}, Nat.Prime q →
      q ∣ s →
      ¬ q ∣ t →
      Nat.Coprime q y →
      q ≠ p →
      RestoreWitnessProperties p x y z t s q →
      False

/--
矛盾路線 → `RealizationSeedTarget`。

`False` が得られれば、z' の存在は vacuously 構成できる。
-/
theorem primeGe5BranchAPrimitiveRestoreRealizationSeed_of_contradiction
    (hContra : PrimeGe5BranchAPrimitiveRestoreContradictionTarget) :
    PrimeGe5BranchAPrimitiveRestoreRealizationSeedTarget := by
  intro p x y z t s hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    q hqprime hqs hqt hcop_qy hq_ne_p hSeed
  have hData : RestoreWitnessProperties p x y z t s q :=
    restore_witness_properties_default
      hpack hp_dvd_gap hgap hsGN hsx
      hqprime hqs hqt hcop_qy hq_ne_p
  exact absurd
    (hContra hpack hp_dvd_gap hgap hsGN hsx
      hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
      hqprime hqs hqt hcop_qy hq_ne_p hData)
    id

/--
矛盾路線 → `SmallerCounterexampleFromArithmeticTarget`。

6 段チェーン全体を bypass する最も直截な bridge。
`False` が得られれば smaller counterexample は trivially 構成できる。
-/
theorem primeGe5BranchAPrimitiveSmallerCounterexampleFromArithmetic_of_contradiction
    (hContra : PrimeGe5BranchAPrimitiveRestoreContradictionTarget) :
    PrimeGe5BranchAPrimitiveSmallerCounterexampleFromArithmeticTarget := by
  intro p x y z t s hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    q hqprime hqs hqt hcop_qy hq_ne_p
  have hData : RestoreWitnessProperties p x y z t s q :=
    restore_witness_properties_default
      hpack hp_dvd_gap hgap hsGN hsx
      hqprime hqs hqt hcop_qy hq_ne_p
  exact absurd
    (hContra hpack hp_dvd_gap hgap hsGN hsx
      hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
      hqprime hqs hqt hcop_qy hq_ne_p hData)
    id

/--
矛盾路線 → `RestoreFromArithmeticTarget`。

6 段チェーン + packet packaging を含めて全て bypass する最上位 bridge。
-/
theorem primeGe5BranchAPrimitivePacketRestoreFromArithmetic_of_contradiction
    (hContra : PrimeGe5BranchAPrimitiveRestoreContradictionTarget) :
    PrimeGe5BranchAPrimitivePacketRestoreFromArithmeticTarget := by
  intro p x y z t s hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    q hqprime hqs hqt hcop_qy hq_ne_p
  have hData : RestoreWitnessProperties p x y z t s q :=
    restore_witness_properties_default
      hpack hp_dvd_gap hgap hsGN hsx
      hqprime hqs hqt hcop_qy hq_ne_p
  exact absurd
    (hContra hpack hp_dvd_gap hgap hsGN hsx
      hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
      hqprime hqs hqt hcop_qy hq_ne_p hData)
    id

/-!
## §Q. q-adic descent 構造補題群

`RealizationSeedTarget` の攻略に向けた足場補題。
Branch A 固有の `gap = p^{p-1}*t^p`, `GN = p*s^p`, `x = p*t*s` の構造から
q-adic 降下データを明示的に露出させる。

### 数学的背景

`q ∣ s` → `s = q * s'` と書くと：
- `GN = p * (q*s')^p = p * q^p * s'^p`
- `x = p * t * q * s' = q * (p * t * s')`（→ `x/q = p * t * s'`）
- `(x/q)^p = (p * t * s')^p = p^p * t^p * s'^p = p^p * (t*s')^p`
- `(x/q)^p + y^p = p^p * (t*s')^p + y^p`

これらの identity は `RealizationSeedTarget` を
「`p^p * (t*s')^p + y^p` が p 乗数であるか」に還元する。
-/

/--
`q ∣ s` から `s = q * s'` を明示分解する。
`s'` は `s` の q-free quotient。
-/
structure BranchAQFreeQuotient (s q : ℕ) where
  s' : ℕ
  hs_eq : s = q * s'

/--
`q ∣ s` であれば `s = q * s'` なる `s'` が取れる。
-/
def branchAQFreeQuotient_of_dvd
    {s q : ℕ} (hqs : q ∣ s) : BranchAQFreeQuotient s q := by
  exact ⟨s / q, (Nat.mul_div_cancel' hqs).symm⟩

/--
Branch A の q-adic 降下構造を明示的に束ねたデータ。

`q ∣ s` から `s = q * s'` を取り、以下の identity を同時に保持する。
-/
structure BranchAQAdicDescentData (p x y z t s q : ℕ) where
  s' : ℕ
  hs_eq  : s = q * s'
  hx_eq  : x = q * (p * (t * s'))
  hxq_eq : p * (t * s') * (p * (t * s')) ^ (p - 1) = (p * (t * s')) ^ p

/--
`RestoreWitnessProperties` + 正規形から、q-adic descent data を構成する。

`so#rry` なし。
-/
def branchA_qadic_descent_data
    {p x y z t s q : ℕ}
    (hpack : PrimeGe5CounterexamplePack p x y z)
    (hsx : x = p * (t * s))
    (_hq_prime : Nat.Prime q)
    (hqs : q ∣ s)
    (_hData : RestoreWitnessProperties p x y z t s q) :
    BranchAQAdicDescentData p x y z t s q := by
  set s' := s / q with hs'_def
  have hs_eq : s = q * s' := by
    rw [hs'_def]; exact (Nat.mul_div_cancel' hqs).symm
  have hx_eq : x = q * (p * (t * s')) := by
    rw [hsx, hs_eq]; ring
  have hxq_eq : p * (t * s') * (p * (t * s')) ^ (p - 1) = (p * (t * s')) ^ p := by
    set a := p * (t * s')
    have hp_pos : 0 < p := hpack.hp.pos
    calc a * a ^ (p - 1)
        = a ^ (p - 1) * a := by ring
      _ = a ^ (p - 1 + 1) := pow_succ a (p - 1)
      _ = a ^ p           := by congr 1; omega
  exact ⟨s', hs_eq, hx_eq, hxq_eq⟩

/--
`x = q * x'` から `x' = p * (t * s')` を回収する。

`q ∣ s` → `s = q * s'` → `x = p * t * q * s' = q * (p * t * s')` → `x/q = p * t * s'`。
-/
theorem branchA_xdiv_eq_p_mul_t_mul_s'
    {p x _y _z t s q : ℕ}
    (hsx : x = p * (t * s))
    (hqs : q ∣ s)
    (hq_prime : Nat.Prime q)
    (hxMul : x = q * x') :
    x' = p * (t * (s / q)) := by
  set s' := s / q with hs'_def
  have hs_eq : s = q * s' := by
    rw [hs'_def]; exact (Nat.mul_div_cancel' hqs).symm
  have hx_q : x = q * (p * (t * s')) := by
    rw [hsx, hs_eq]; ring
  have h_mul_eq : q * x' = q * (p * (t * s')) := by linarith
  exact Nat.eq_of_mul_eq_mul_left hq_prime.pos h_mul_eq

/--
`(x/q)^p + y^p` の展開式。

Branch A setting: `x/q = p * t * s'` なので
`(x/q)^p = (p * t * s')^p = p^p * (t * s')^p`。

ゆえに `(x/q)^p + y^p = p^p * (t * s')^p + y^p`。

この identity は、`RealizationSeedTarget` を
**「`p^p * (t*s')^p + y^p` が p 乗数であるか」**
に直接還元する。
-/
theorem branchA_xdiv_pow_expansion
    {p t s' : ℕ}
    (x' : ℕ)
    (hx'_eq : x' = p * (t * s')) :
    x' ^ p = p ^ p * (t * s') ^ p := by
  subst hx'_eq
  ring

/--
Branch A の最終還元：`z'^p = (x/q)^p + y^p` は以下と等価。

  `z'^p = p^p * (t*s')^p + y^p`

ここで `s = q * s'`。

これが `RealizationSeedTarget` の数学的核心への最小距離の identity。
-/
theorem branchA_realization_reduced_form
    {p y t s' : ℕ}
    (x' z' : ℕ)
    (hx'_eq : x' = p * (t * s'))
    (hzEq : x' ^ p + y ^ p = z' ^ p) :
    p ^ p * (t * s') ^ p + y ^ p = z' ^ p := by
  rwa [branchA_xdiv_pow_expansion x' hx'_eq] at hzEq

/-!
## 干渉縞集合 (Interference Fringe Bundle)

Branch A の二系統の構造的縞を統一的に束ねる structure 群。

- **第一縞 (p-adic head fringe)**: Branch A normal form から自動で従う p-adic 側の全制約
  - gap shape, GN shape, x-shape
  - coprimality (t ⟂ s, t ⟂ y, s ⟂ y)
  - 非整除性 (p ∤ s, p ∤ t)
  - Wieferich 条件 y^{p-1} ≡ 1 [MOD p^2]
  - head congruence s^p ≡ y^{p-1} [MOD p^2] および [MOD p^3]
  - s ≡ 1 [MOD p], s^p ≡ 1 [MOD p^2]

- **第二縞 (witness q / cyclotomic fringe)**: witness q の構造的性質
  - q の基本性質 (Prime q, q ∣ s, q ∤ t, Coprime q y, q ≠ p)
  - RestoreWitnessProperties (q ∣ x, q ∤ y, q ∤ z, q ∤ gap, p ∣ (q-1), q^p ∣ GN)

干渉縞の共存不可能性（= False）が FLT Branch A 側の本丸 open kernel。
-/

/--
Branch A の **第一縞**: p-adic head fringe。

Branch A normal form pack に加え、normal form から自動で導かれる
coprimality、非整除性、Wieferich 条件、head congruence を全て束ねる。
これらは全て既存 default 補題で so#rry なしに構成可能。
-/
structure BranchAPadicFringe (p x y z t s : ℕ) : Prop where
  -- Normal form base
  pack : PrimeGe5CounterexamplePack p x y z
  hp_dvd_gap : p ∣ (z - y)
  hgap : z - y = p ^ (p - 1) * t ^ p
  hsGN : GN p (z - y) y = p * s ^ p
  hsx : x = p * (t * s)
  -- Coprimality
  hcop_ts : Nat.Coprime t s
  hcop_ty : Nat.Coprime t y
  hcop_sy : Nat.Coprime s y
  -- p-divisibility
  hp_not_dvd_s : ¬ p ∣ s
  hp_not_dvd_t : ¬ p ∣ t
  -- Wieferich condition
  hWieferich : y ^ (p - 1) ≡ 1 [MOD p ^ 2]
  -- Head congruences
  hhead_mod_p2 : s ^ p ≡ y ^ (p - 1) [MOD p ^ 2]
  hhead_mod_p3 : s ^ p ≡ y ^ (p - 1) [MOD p ^ 3]
  -- Derived: s ≡ 1 [MOD p]
  hs_cong_one : s ≡ 1 [MOD p]
  -- Derived: s^p ≡ 1 [MOD p^2]
  hspow_cong_one : s ^ p ≡ 1 [MOD p ^ 2]

/--
Branch A の **第二縞**: witness q / cyclotomic fringe。

witness prime q の基本性質と、q から導かれる全構造的性質を束ねる。
第二縞は第一縞の存在を前提として、その上に追加的制約層を形成する。
-/
structure BranchAWitnessFringe (p x y z t s q : ℕ) : Prop where
  -- witness q basic
  hqprime : Nat.Prime q
  hqs : q ∣ s
  hqt : ¬ q ∣ t
  hcop_qy : Nat.Coprime q y
  hq_ne_p : q ≠ p
  -- Structural properties (RestoreWitnessProperties fields)
  hq_dvd_x : q ∣ x
  hq_not_dvd_y : ¬ q ∣ y
  hq_not_dvd_z : ¬ q ∣ z
  hq_not_dvd_gap : ¬ q ∣ (z - y)
  hq_cong : p ∣ (q - 1)
  hqp_dvd_GN : q ^ p ∣ GN p (z - y) y

/--
Branch A の **干渉縞集合**: p-adic head 縞と witness q 縞の全体。

FLT 反例の存在は、この bundle の全 field が同時に成立することを要求する。
逆に、FLT の Branch A 側証明とは、この bundle から `False` を導くことに他ならない。

`BranchAContradictionWithWitnessSourceTarget` は、
この束の全 field を引数として受け取り `False` を返す target と見てよい。
-/
structure BranchAInterferenceFringeBundle (p x y z t s q : ℕ) : Prop where
  padic : BranchAPadicFringe p x y z t s
  witness : BranchAWitnessFringe p x y z t s q

/--
第一縞 (p-adic fringe) の default 構成。

Branch A normal form pack とcoprime / Wieferich / head congruence は
全て既存 default 補題で自動供給される。`¬ p ∣ t` のみ外部引数。
-/
theorem branchAPadicFringe_default
    {p x y z t s : ℕ}
    (hpack : PrimeGe5CounterexamplePack p x y z)
    (hp_dvd_gap : p ∣ (z - y))
    (hgap : z - y = p ^ (p - 1) * t ^ p)
    (hsGN : GN p (z - y) y = p * s ^ p)
    (hsx : x = p * (t * s))
    (hp_not_dvd_t : ¬ p ∣ t) :
    BranchAPadicFringe p x y z t s where
  pack := hpack
  hp_dvd_gap := hp_dvd_gap
  hgap := hgap
  hsGN := hsGN
  hsx := hsx
  hcop_ts := primeGe5BranchANormalForm_coprime_ts_default hpack hp_dvd_gap hgap hsGN
  hcop_ty := primeGe5BranchANormalForm_coprime_t_right hpack hsx
  hcop_sy := primeGe5BranchANormalForm_coprime_s_right hpack hsx
  hp_not_dvd_s := primeGe5BranchANormalForm_prime_not_dvd_s_default hpack hp_dvd_gap hgap hsGN
  hp_not_dvd_t := hp_not_dvd_t
  hWieferich := primeGe5BranchANormalForm_y_wieferich_mod_p_sq hpack hp_dvd_gap hgap hsGN
  hhead_mod_p2 := branchA_spow_congr_head_mod_p2 hpack hp_dvd_gap hgap hsGN
  hhead_mod_p3 := branchA_spow_congr_head_mod_p3 hpack hp_dvd_gap hgap hsGN
  hs_cong_one := primeGe5BranchANormalForm_s_congr_one_mod_p hpack hp_dvd_gap hgap hsGN
  hspow_cong_one := primeGe5BranchANormalForm_spow_congr_one_mod_p_sq hpack hp_dvd_gap hgap hsGN

/--
第二縞 (witness q fringe) の default 構成。

`RestoreWitnessProperties` が構成済みなら、全 field を展開するだけ。
-/
theorem branchAWitnessFringe_of_restoreProperties
    {p x y z t s q : ℕ}
    (hqprime : Nat.Prime q)
    (hqs : q ∣ s)
    (hqt : ¬ q ∣ t)
    (hcop_qy : Nat.Coprime q y)
    (hq_ne_p : q ≠ p)
    (hData : RestoreWitnessProperties p x y z t s q) :
    BranchAWitnessFringe p x y z t s q where
  hqprime := hqprime
  hqs := hqs
  hqt := hqt
  hcop_qy := hcop_qy
  hq_ne_p := hq_ne_p
  hq_dvd_x := hData.hq_dvd_x
  hq_not_dvd_y := hData.hq_not_dvd_y
  hq_not_dvd_z := hData.hq_not_dvd_z
  hq_not_dvd_gap := hData.hq_not_dvd_gap
  hq_cong := hData.hq_cong
  hqp_dvd_GN := hData.hqp_dvd_GN

/--
干渉縞集合の一括構成。

第一縞 + 第二縞を同時に構成する。
-/
theorem branchAInterferenceFringeBundle_default
    {p x y z t s q : ℕ}
    (hpack : PrimeGe5CounterexamplePack p x y z)
    (hp_dvd_gap : p ∣ (z - y))
    (hgap : z - y = p ^ (p - 1) * t ^ p)
    (hsGN : GN p (z - y) y = p * s ^ p)
    (hsx : x = p * (t * s))
    (hp_not_dvd_t : ¬ p ∣ t)
    (hqprime : Nat.Prime q)
    (hqs : q ∣ s)
    (hqt : ¬ q ∣ t)
    (hcop_qy : Nat.Coprime q y)
    (hq_ne_p : q ≠ p)
    (hData : RestoreWitnessProperties p x y z t s q) :
    BranchAInterferenceFringeBundle p x y z t s q where
  padic := branchAPadicFringe_default hpack hp_dvd_gap hgap hsGN hsx hp_not_dvd_t
  witness := branchAWitnessFringe_of_restoreProperties hqprime hqs hqt hcop_qy hq_ne_p hData

/--
干渉縞集合から `False` を導く target。

`BranchAContradictionWithWitnessSourceTarget` の bundle 版。
干渉縞集合の共存不可能性を 1 つの structure 引数で表現する。
-/
abbrev BranchAFringeContradictionTarget : Prop :=
  ∀ {p x y z t s q : ℕ},
    BranchAInterferenceFringeBundle p x y z t s q → False

/--
fringe contradiction → witness source。

bundle 版から個別引数版への unbundle。
-/
theorem branchAContradictionWithWitnessSource_of_fringeContradiction
    (hContra : BranchAFringeContradictionTarget) :
    BranchAContradictionWithWitnessSourceTarget := by
  intro p x y z t s hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    q hqprime hqs hqt hcop_qy hq_ne_p
    hq_dvd_x hq_not_dvd_y hq_not_dvd_z hq_not_dvd_gap hq_cong hqp_dvd_GN
  exact hContra ⟨
    ⟨hpack, hp_dvd_gap, hgap, hsGN, hsx,
     hcop_ts, hcop_ty, hcop_sy, hp_not_dvd_s, hp_not_dvd_t,
     hWieferich,
     branchA_spow_congr_head_mod_p2 hpack hp_dvd_gap hgap hsGN,
     branchA_spow_congr_head_mod_p3 hpack hp_dvd_gap hgap hsGN,
     primeGe5BranchANormalForm_s_congr_one_mod_p hpack hp_dvd_gap hgap hsGN,
     primeGe5BranchANormalForm_spow_congr_one_mod_p_sq hpack hp_dvd_gap hgap hsGN⟩,
    ⟨hqprime, hqs, hqt, hcop_qy, hq_ne_p,
     hq_dvd_x, hq_not_dvd_y, hq_not_dvd_z, hq_not_dvd_gap, hq_cong, hqp_dvd_GN⟩⟩

/--
witness source → fringe contradiction。

個別引数版から bundle 版への逆方向（bundle 構成を内部で行う）。
-/
theorem branchAFringeContradiction_of_witnessSource
    (hSource : BranchAContradictionWithWitnessSourceTarget) :
    BranchAFringeContradictionTarget := by
  intro p x y z t s q ⟨hP, hW⟩
  exact hSource hP.pack hP.hp_dvd_gap hP.hgap hP.hsGN hP.hsx
    hP.hcop_ts hP.hcop_ty hP.hcop_sy hP.hp_not_dvd_s hP.hp_not_dvd_t hP.hWieferich
    hW.hqprime hW.hqs hW.hqt hW.hcop_qy hW.hq_ne_p
    hW.hq_dvd_x hW.hq_not_dvd_y hW.hq_not_dvd_z hW.hq_not_dvd_gap hW.hq_cong hW.hqp_dvd_GN

/-!
### 干渉縞 Cross-Analysis

干渉縞集合の field を組み合わせて得られる cross-modular 制約。
p-adic head 展開 (`s^p = y^{p-1} + p^3 * M`) と
witness `q` の整除性 (`q ∣ s`) を結合することで、
tail 係数 `M` の q-adic 構造を決定する。

主要結果:
- `branchA_fringe_q_not_dvd_tail_coeff`: `q ∤ M`
  tail 係数は witness q に coprime。
  これは p-adic head 縞と q-adic witness 縞の干渉の直接的帰結。
- `branchA_fringe_sprime_congr_one_mod_p`: `s' ≡ 1 [MOD p]`
  q-free 商 `s' = s/q` は s と同じ mod p 合同類を保つ。
  descent の各段で mod p 合同が不変に保たれることの証拠。
-/

/--
`p ∣ (q - 1)` の `Nat.ModEq` 版: `q ≡ 1 [MOD p]`。

witness q の合同条件を ModEq 形式に変換する。
-/
theorem branchA_fringe_q_congr_one_mod_p
    {p q : ℕ}
    (hqprime : Nat.Prime q)
    (hq_cong : p ∣ (q - 1)) :
    q ≡ 1 [MOD p] :=
  ((Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr hqprime.ne_zero)).mpr hq_cong).symm

/--
干渉縞の cross-modular 制約 (基本):
`q ∣ s` のとき、head sum `y^{p-1} + p^3 * M` は `q` の倍数。
-/
theorem branchA_fringe_q_dvd_head_sum
    {p y s q M : ℕ}
    (hpack_hp : Nat.Prime p)
    (hqs : q ∣ s)
    (hexp : s ^ p = y ^ (p - 1) + p ^ 3 * M) :
    q ∣ (y ^ (p - 1) + p ^ 3 * M) := by
  rw [← hexp]
  exact dvd_pow hqs hpack_hp.ne_zero

/--
干渉縞の cross-modular 制約 (深層):
`q^p ∣ (y^{p-1} + p^3 * M)` — head sum は `q^p` の倍数。

`s^p = y^{p-1} + p^3*M` で `q ∣ s` → `q^p ∣ s^p` から従う。
v_q(y^{p-1}) = 0 かつ v_q(p^3*M) = 0 であるため、
`q^p` の深さでの整除は **二項の massive cancellation** を意味する。
-/
theorem branchA_fringe_qpow_dvd_head_sum
    {p y s q M : ℕ}
    (hqs : q ∣ s)
    (hexp : s ^ p = y ^ (p - 1) + p ^ 3 * M) :
    q ^ p ∣ (y ^ (p - 1) + p ^ 3 * M) := by
  rw [← hexp]
  exact pow_dvd_pow_of_dvd hqs p

/--
干渉縞の核心的 cross-modular 制約:
**witness `q` は tail 係数 `M` を割らない。**

`s^p = y^{p-1} + p^3 * M` で `q ∣ s` のとき、仮に `q ∣ M` ならば:
- `q ∣ (p^3 * M)` (trivial)
- `q ∣ s^p = y^{p-1} + p^3*M` (from `q ∣ s`)
- → `q ∣ y^{p-1}` → `q ∣ y` (since `q` is prime)
- しかし `q ∤ y` (witness fringe) なので矛盾。

この補題は p-adic head 縞と q-adic witness 縞の **干渉** の直接的帰結:
二系統の縞が tail 係数の q-adic 構造を完全に決定する。
-/
theorem branchA_fringe_q_not_dvd_tail_coeff
    {p y s q M : ℕ}
    (hqprime : Nat.Prime q)
    (hqs : q ∣ s)
    (hq_not_dvd_y : ¬ q ∣ y)
    (hpack_hp : Nat.Prime p)
    (hexp : s ^ p = y ^ (p - 1) + p ^ 3 * M) :
    ¬ q ∣ M := by
  intro hqM
  have h_q_dvd_sp : q ∣ s ^ p := dvd_pow hqs hpack_hp.ne_zero
  rw [hexp] at h_q_dvd_sp
  have h_q_dvd_p3M : q ∣ p ^ 3 * M := dvd_mul_of_dvd_right hqM (p ^ 3)
  have h_q_dvd_ypow : q ∣ y ^ (p - 1) := by
    have h := Nat.dvd_sub h_q_dvd_sp h_q_dvd_p3M
    simp only [add_tsub_cancel_right] at h
    exact h
  exact hq_not_dvd_y (hqprime.dvd_of_dvd_pow h_q_dvd_ypow)

/--
`q + 1 ≤ q` ではなく `1 ≤ q` を witness prime から get する補助。
-/
private theorem one_le_of_prime {q : ℕ} (hq : Nat.Prime q) : 1 ≤ q :=
  Nat.one_le_iff_ne_zero.mpr hq.ne_zero

/--
descent 不変量: q-free 商 `s'` は `s` と同じ mod `p` 合同類を保つ。

`s ≡ 1 [MOD p]` と `q ≡ 1 [MOD p]` と `s = q * s'` から
`s' ≡ 1 [MOD p]` が従う。

これは descent の各段で **mod p 合同が不変** であることの証拠:
反例からの降下操作 (`s → s' = s/q`) は
`1 [MOD p]` 合同類を保存する。
-/
theorem branchA_fringe_sprime_congr_one_mod_p
    {p s q s' : ℕ}
    (hs_cong : s ≡ 1 [MOD p])
    (hqprime : Nat.Prime q)
    (hq_cong_dvd : p ∣ (q - 1))
    (hqs : s = q * s') :
    s' ≡ 1 [MOD p] := by
  have hq_cong : q ≡ 1 [MOD p] :=
    branchA_fringe_q_congr_one_mod_p hqprime hq_cong_dvd
  have h1 : q * s' ≡ 1 [MOD p] := hqs ▸ hs_cong
  have h2 : q * s' ≡ 1 * s' [MOD p] := Nat.ModEq.mul_right s' hq_cong
  rw [one_mul] at h2
  exact h2.symm.trans h1

/--
干渉縞集合からの cross-analysis:
fringe bundle を受け取り、tail 係数の非整除性を導く統合補題。

`BranchAInterferenceFringeBundle` の field だけから、
`∃ M, s^p = y^{p-1} + p^3 * M ∧ ¬ q ∣ M` を構成する。
-/
theorem branchA_fringe_tail_coeff_coprime_to_witness
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q) :
    ∃ M : ℕ, s ^ p = y ^ (p - 1) + p ^ 3 * M ∧ ¬ q ∣ M := by
  rcases primeGe5BranchA_spow_eq_head_add_p_cube_mul
    hBundle.padic.pack hBundle.padic.hp_dvd_gap
    hBundle.padic.hgap hBundle.padic.hsGN with ⟨M, hM⟩
  exact ⟨M, hM, branchA_fringe_q_not_dvd_tail_coeff
    hBundle.witness.hqprime
    hBundle.witness.hqs
    hBundle.witness.hq_not_dvd_y
    hBundle.padic.pack.hp
    hM⟩

/--
干渉縞集合からの cross-analysis:
fringe bundle を受け取り、q-free 商の mod p 合同を導く統合補題。

`s = q * s'` (q-free quotient) なら `s' ≡ 1 [MOD p]`。
descent 不変量として、降下の各段で合同類が保存されることを示す。
-/
theorem branchA_fringe_descent_preserves_mod_p
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {s' : ℕ} (hqs : s = q * s') :
    s' ≡ 1 [MOD p] :=
  branchA_fringe_sprime_congr_one_mod_p
    hBundle.padic.hs_cong_one
    hBundle.witness.hqprime
    hBundle.witness.hq_cong
    hqs

/-!
### 降下連鎖分析 (Descent Chain Analysis)

干渉縞集合の descent 不変量と strict decrease を組み合わせ、
降下連鎖の構造を形式化する。

Branch A の降下操作 `s → s' = s/q` は以下の不変量を保存する:
- `s' ≡ 1 [MOD p]` (mod p 合同の保存)
- `0 < s'` (正値性)

同時に以下の厳密減少を実現する:
- `s' < s` (q ≥ 2 から)
- `x' < x` (x = p*t*s に比例)

#### Cyclotomic valuation の視点

GN = p * s^p であり、q ∣ s, q ≠ p のとき
- v_q(GN) = p * v_q(s) (q-adic valuation)
- s^p = y^{p-1} + p^3*M で v_q(y^{p-1}) = 0, v_q(M) = 0
- 和 y^{p-1} + p^3*M の v_q ≥ p — massive cancellation
- cyclotomic core Φ_p(z,y) = GN(p, z-y, y) = p*s^p なので
  v_q(Φ_p(z,y)) = p * v_q(s)
- Φ_p(z,y) = Π_{i=1}^{p-1}(z - ζ^i y) の因子分解で、
  ω = z/y mod q が ZMod q での p-th root of unity (lift seed) に対応し、
  v_q(Φ_p(z,y)) = v_q(z - ωy) (残りの因子は q-coprime)
- よって v_q(z - ωy) = p * v_q(s)

この等式は、降下 1 step ごとに v_q(s) が 1 以上減るので
v_q(z - ωy) も p ずつ減ることを意味する。
-/

/--
Branch A normal form で `s` は正値。

`x = p * (t * s)` と `x ≠ 0` から従う。
-/
theorem branchA_s_pos
    {p x y z t s : ℕ}
    (hpack : PrimeGe5CounterexamplePack p x y z)
    (hsx : x = p * (t * s)) :
    0 < s := by
  by_contra hs
  push Not at hs
  interval_cases s
  simp only [mul_zero] at hsx
  exact hpack.hx0 hsx

/--
Branch A normal form で `t` は正値。

`x = p * (t * s)` と `x ≠ 0` から従う。
-/
theorem branchA_t_pos
    {p x y z t s : ℕ}
    (hpack : PrimeGe5CounterexamplePack p x y z)
    (hsx : x = p * (t * s)) :
    0 < t := by
  by_contra ht
  push Not at ht
  interval_cases t
  simp only [zero_mul, mul_zero] at hsx
  exact hpack.hx0 hsx

/--
降下連鎖: q-free 商 `s'` は正値。

`s > 0` かつ `s = q * s'` から従う。
-/
theorem branchA_descent_s_prime_pos
    {s q s' : ℕ}
    (hs_pos : 0 < s)
    (hs_eq : s = q * s') :
    0 < s' := by
  by_contra hs'
  push Not at hs'
  interval_cases s'
  simp at hs_eq
  omega

/--
降下連鎖: **strict decrease** — `s'` は `s` より厳密に小さい。

`s = q * s'` で `q ≥ 2` (prime) かつ `s > 0` から `s' < s` が従う。
これは降下連鎖が well-founded であることの基盤。
-/
theorem branchA_descent_s_strict_decrease
    {s q s' : ℕ}
    (hq_prime : Nat.Prime q)
    (hs_pos : 0 < s)
    (hs_eq : s = q * s') :
    s' < s := by
  have hs'_pos := branchA_descent_s_prime_pos hs_pos hs_eq
  calc s' < 2 * s' := by omega
    _ ≤ q * s' := by
        apply Nat.mul_le_mul_right
        exact hq_prime.two_le
    _ = s := hs_eq.symm

/--
降下連鎖: `x` の strict decrease。

`x = p * (t * s)` と `s' < s` から `x' = p * (t * s') < x` が従う。
-/
theorem branchA_descent_x_strict_decrease
    {p x y z t s s' : ℕ}
    (hpack : PrimeGe5CounterexamplePack p x y z)
    (hsx : x = p * (t * s))
    (hs'_lt : s' < s) :
    p * (t * s') < x := by
  rw [hsx]
  apply Nat.mul_lt_mul_of_pos_left _ hpack.hp.pos
  apply Nat.mul_lt_mul_of_pos_left hs'_lt (branchA_t_pos hpack hsx)

/--
降下連鎖 1 step の全データ。

干渉縞集合の `s = q * s'` 分解に伴う:
- strict decrease: `s' < s`
- 正値保存: `0 < s'`
- mod p 合同保存: `s' ≡ 1 [MOD p]`
- x decrease: `p * (t * s') < x`
-/
def BranchADescentStep (p x _y _z t s q : ℕ) : Prop :=
  let s' := s / q
  s = q * s' ∧ 0 < s' ∧ s' < s ∧ s' ≡ 1 [MOD p] ∧ p * (t * s') < x

/--
干渉縞集合からの降下 1 step の一括構成。
-/
theorem branchA_descent_step_of_fringe
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q) :
    BranchADescentStep p x y z t s q := by
  change let s' := s / q; s = q * s' ∧ 0 < s' ∧ s' < s ∧ s' ≡ 1 [MOD p] ∧ p * (t * s') < x
  set s' := s / q with hs'_def
  have hs_eq : s = q * s' := (Nat.mul_div_cancel' hBundle.witness.hqs).symm
  have hs_pos : 0 < s := branchA_s_pos hBundle.padic.pack hBundle.padic.hsx
  have hs'_pos := branchA_descent_s_prime_pos hs_pos hs_eq
  have hs'_lt := branchA_descent_s_strict_decrease
    hBundle.witness.hqprime hs_pos hs_eq
  have hs'_cong := branchA_fringe_sprime_congr_one_mod_p
    hBundle.padic.hs_cong_one hBundle.witness.hqprime
    hBundle.witness.hq_cong hs_eq
  have hx'_lt := branchA_descent_x_strict_decrease
    hBundle.padic.pack hBundle.padic.hsx hs'_lt
  exact ⟨hs_eq, hs'_pos, hs'_lt, hs'_cong, hx'_lt⟩

/-!
### Cyclotomic valuation の構造定理

GN = cyclotomicPrimeCore の視点から、
q-adic valuation と p-th root of unity の接続を形式化する。

`ω = z * y⁻¹ ∈ ZMod q` (QAdicLiftSeed の構成) に基づき:
- `z ≡ ω * y [MOD q]` が成立
- `Φ_p(z, y) = GN(p, z-y, y)` (円分核 = GN)
- `v_q(GN) = p * v_q(s)` (GN = p * s^p, q ≠ p)

ω の明示的な接続を補題として固定する。
-/

/--
QAdicLiftSeed の `ω` は `z * y⁻¹` in `ZMod q` であり、
`z ≡ ω * y [MOD q]` を満たす。

より正確には、ZMod q 上で `(z : ZMod q) = ω * (y : ZMod q)`。
-/
theorem branchA_lift_seed_z_eq_omega_mul_y
    {p x y z t s q : ℕ}
    (_hpack : PrimeGe5CounterexamplePack p x y z)
    (hData : RestoreWitnessProperties p x y z t s q)
    (hqprime : Nat.Prime q) :
    let _inst : Fact (Nat.Prime q) := ⟨hqprime⟩
    let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹)
    (z : ZMod q) = ω * (y : ZMod q) := by
  intro _inst ω
  change (z : ZMod q) = (z : ZMod q) * ((y : ZMod q)⁻¹) * (y : ZMod q)
  have hy_ne_zero : (y : ZMod q) ≠ 0 := by
    intro hy_zero
    exact hData.hq_not_dvd_y ((ZMod.natCast_eq_zero_iff y q).mp hy_zero)
  rw [mul_assoc, inv_mul_cancel₀ hy_ne_zero, mul_one]

/--
q-adic valuation の基本制約:
`GN = p * s^p` と `q ≠ p` と `q ∣ s` から `q^p ∣ GN`。

これは `branchA_qpow_dvd_GN` の alias で、
cyclotomic valuation の言葉では `v_q(GN) ≥ p` を意味する。
-/
theorem branchA_cyclotomic_q_valuation_ge_p
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q) :
    q ^ p ∣ GN p (z - y) y :=
  hBundle.witness.hqp_dvd_GN

/--
降下 1 step 後の q-valuation 減少:
`s = q * s'` なら `s'^p * q^p = s^p`。

降下ごとに GN の q-adic 因子が `q^p` ずつ剥がれることの算術的基盤。
-/
theorem branchA_descent_spow_factorization
    {s q s' p : ℕ}
    (hs_eq : s = q * s') :
    s ^ p = q ^ p * s' ^ p := by
  rw [hs_eq, mul_pow]

/-!
### ω の位数構造 (Root of Unity Analysis)

干渉縞集合から `ω := z * y⁻¹ ∈ ZMod q` を構成し、
`ω` が **非自明な p-th root of unity** であることを確定する。

- `ω^p = 1` : FLT 等式 `x^p + y^p = z^p` と `q ∣ x` から、
  `z^p ≡ y^p [MOD q]` ⟹ `(z*y⁻¹)^p = 1`。
- `ω ≠ 1` : `q ∤ (z-y)` から `z ≢ y [MOD q]` ⟹ `z*y⁻¹ ≠ 1`。
- `orderOf ω = p` : `ω^p = 1` かつ `ω ≠ 1` で `p` が素数なので
  `orderOf_eq_prime` により直接得られる。

これは円分核 Φ_p(z,y) の q-adic 構造の入口:
`ω` が primitive ⟹ `q` は Q(ζ_p) で完全分解する。
Hensel lifting の高次化はこの 3 定理の上に構築される。

既存の `restore_witness_cong_one_mod_p` は同じ計算を
`p ∣ (q-1)` の導出に使っているが、
ここでは ω そのものの性質を fringe bundle interface で公開する。
-/

/--
**ω^p = 1**: `ω := z * y⁻¹ ∈ ZMod q` は p-th root of unity。

FLT 等式 `x^p + y^p = z^p` で `q ∣ x` → `z^p ≡ y^p [MOD q]` から：
  `ω^p = (z*y⁻¹)^p = z^p * (y⁻¹)^p = y^p * (y⁻¹)^p = (y*y⁻¹)^p = 1^p = 1`
-/
theorem branchA_omega_pow_eq_one
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹)
    ω ^ p = 1 := by
  intro _inst ω
  change ((z : ZMod q) * (↑y : ZMod q)⁻¹) ^ p = 1
  have : Fact (Nat.Prime p) := ⟨hBundle.padic.pack.hp⟩
  -- y ≠ 0 in ZMod q
  have hy_ne_zero : (y : ZMod q) ≠ 0 := by
    intro heq
    exact hBundle.witness.hq_not_dvd_y ((ZMod.natCast_eq_zero_iff y q).mp heq)
  -- x = 0 in ZMod q
  have hx_eq_zero : (x : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff x q).mpr hBundle.witness.hq_dvd_x
  -- z^p = y^p in ZMod q (from FLT + q ∣ x)
  have hzp_eq_yp : (z : ZMod q) ^ p = (y : ZMod q) ^ p := by
    have hFLT : (x : ZMod q) ^ p + (y : ZMod q) ^ p = (z : ZMod q) ^ p := by
      have : (↑(x ^ p + y ^ p) : ZMod q) = (↑(z ^ p) : ZMod q) := by
        congr 1; exact hBundle.padic.pack.hEq
      simpa [Nat.cast_add, Nat.cast_pow] using this
    rw [hx_eq_zero, zero_pow hBundle.padic.pack.hp.ne_zero, zero_add] at hFLT
    exact hFLT.symm
  -- ω^p = z^p * (y⁻¹)^p = y^p * (y⁻¹)^p = 1
  rw [mul_pow, hzp_eq_yp, ← mul_pow, mul_inv_cancel₀ hy_ne_zero, one_pow]

/--
**ω ≠ 1**: `ω := z * y⁻¹ ∈ ZMod q` は非自明。

`q ∤ (z - y)` → `z ≢ y [MOD q]` → `z * y⁻¹ ≠ 1`。
-/
theorem branchA_omega_ne_one
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹)
    ω ≠ 1 := by
  intro _inst ω
  change (z : ZMod q) * (↑y : ZMod q)⁻¹ ≠ 1
  intro heq
  -- z = y in ZMod q
  have hy_ne_zero : (y : ZMod q) ≠ 0 := by
    intro hy_zero
    exact hBundle.witness.hq_not_dvd_y ((ZMod.natCast_eq_zero_iff y q).mp hy_zero)
  have hz_eq_y : (z : ZMod q) = (y : ZMod q) := by
    have h := mul_inv_cancel₀ hy_ne_zero  -- y * y⁻¹ = 1
    rw [← heq] at h  -- y * (z * y⁻¹) = y * 1 ... ではなく、直接:
    -- z * y⁻¹ = 1 → z = 1 * y = y
    calc (z : ZMod q) = (z : ZMod q) * (↑y : ZMod q)⁻¹ * (↑y : ZMod q) := by
            rw [mul_assoc, inv_mul_cancel₀ hy_ne_zero, mul_one]
      _ = 1 * (↑y : ZMod q) := by rw [heq]
      _ = (y : ZMod q) := one_mul _
  -- → q ∣ (z - y)
  have hq_dvd_gap : q ∣ (z - y) := by
    have hsub : (z : ZMod q) - (y : ZMod q) = 0 := sub_eq_zero.mpr hz_eq_y
    rw [← Nat.cast_sub hBundle.padic.pack.hyz] at hsub
    exact (ZMod.natCast_eq_zero_iff (z - y) q).mp hsub
  exact hBundle.witness.hq_not_dvd_gap hq_dvd_gap

/--
**orderOf ω = p**: `ω` の位数は厳密に `p`。

`ω^p = 1` かつ `ω ≠ 1` で `p` が素数なので、
`orderOf_eq_prime` により `orderOf ω = p` が直接得られる。

これは `ω` が **primitive p-th root of unity** in `ZMod q` であることの証明。
-/
theorem branchA_omega_order_eq_p
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹)
    orderOf ω = p := by
  intro _inst ω
  have : Fact (Nat.Prime p) := ⟨hBundle.padic.pack.hp⟩
  exact orderOf_eq_prime
    (branchA_omega_pow_eq_one hBundle)
    (branchA_omega_ne_one hBundle)

/--
干渉縞集合から `QAdicLiftSeed` を直接構成する。

`ω := z * y⁻¹ ∈ ZMod q` が `ω^p = 1`, `ω ≠ 1` を満たすので、
既存の `PrimeGe5BranchAPrimitiveRestoreQAdicLiftSeed` の全 field が供給される。
-/
def branchA_qadic_lift_seed_of_fringe
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    PrimeGe5BranchAPrimitiveRestoreQAdicLiftSeed p x y z t s q where
  ω := (z : ZMod q) * ((y : ZMod q)⁻¹)
  hω_pow := branchA_omega_pow_eq_one hBundle
  hω_ne_one := branchA_omega_ne_one hBundle

/-!
### Cyclotomic Valuation の精密化

`ω := z * y⁻¹ ∈ ZMod q` が primitive p-th root of unity と確定した。
ここでは円分核 Φ_p(z, y) の因子構造を ZMod q 上で読み解く。

円分核の形式的因子分解:
  `Φ_p(z, y) = ∏_{i=1}^{p-1} (z - ω^i * y)` (in ZMod q)

ω の定義より `z ≡ ω * y [MOD q]` なので:
  `z - ω^i * y ≡ y * (ω - ω^i) [MOD q]`

したがって:
  - `i = 1` のとき: `z - ω * y ≡ 0 [MOD q]` — **distinguished factor**
  - `i ≠ 1 (mod p)` のとき: `ω ≠ ω^i` (∵ ord(ω) = p) かつ `y ≠ 0`
    → `z - ω^i * y ≠ 0 [MOD q]` — **q-coprime factors**

これにより、Φ_p(z,y) の q-adic valuation は
distinguished factor `z - ω*y` に完全に集中する:
  `v_q(Φ_p(z,y)) = v_q(z - ω*y)`

この「1 因子集中」が massive cancellation の正体。
-/

/--
primitive root の基本性質:
`orderOf ω = p` かつ `i ≢ 1 [MOD p]` ならば `ω^i ≠ ω`。

`ω^i = ω^1` ⟹ `i ≡ 1 [MOD orderOf ω]` ⟹ `i ≡ 1 [MOD p]`、矛盾。
`pow_eq_pow_iff_modEq` を使用。
-/
theorem branchA_omega_i_ne_omega
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {i : ℕ} (hi : ¬ i ≡ 1 [MOD p]) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹)
    ω ^ i ≠ ω := by
  intro _inst ω hcontra
  have hω_ne_one := branchA_omega_ne_one hBundle
  have hord := branchA_omega_order_eq_p hBundle
  -- ω ≠ 0
  have hy_ne_zero : (y : ZMod q) ≠ 0 := by
    intro heq
    exact hBundle.witness.hq_not_dvd_y ((ZMod.natCast_eq_zero_iff y q).mp heq)
  have hz_ne_zero : (z : ZMod q) ≠ 0 := by
    intro heq
    exact hBundle.witness.hq_not_dvd_z ((ZMod.natCast_eq_zero_iff z q).mp heq)
  have hω_ne_zero : ω ≠ 0 := mul_ne_zero hz_ne_zero (inv_ne_zero hy_ne_zero)
  -- Case split: i = 0 vs i > 0
  by_cases hi0 : i = 0
  · -- i = 0: ω^0 = 1 = ω → ω = 1, contradiction
    subst hi0; simp at hcontra; exact hω_ne_one hcontra.symm
  · -- i > 0: ω^i = ω → ω^(i-1) = 1 → orderOf ω ∣ (i-1) → p ∣ (i-1) → i ≡ 1 [MOD p]
    have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
    have h_pred : ω ^ (i - 1) = 1 := by
      have := hcontra  -- ω^i = ω
      rw [show i = (i - 1) + 1 from by omega, pow_succ] at this
      exact mul_right_cancel₀ hω_ne_zero (this.trans (one_mul ω).symm)
    have h_dvd : orderOf ω ∣ (i - 1) := orderOf_dvd_of_pow_eq_one h_pred
    rw [hord] at h_dvd
    -- p ∣ (i - 1) → i ≡ 1 [MOD p]
    have hmod : i ≡ 1 [MOD p] :=
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ i)).mpr h_dvd).symm
    exact hi hmod

/--
ZMod q 上で `z - ω * y = 0` — distinguished factor は q で消える。

`ω = z * y⁻¹` の定義から直接 `z = ω * y` なので `z - ω * y = 0`。
-/
theorem branchA_distinguished_factor_vanishes
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹)
    (z : ZMod q) - ω * (y : ZMod q) = 0 := by
  intro _inst ω
  -- z = ω * y (from ω の定義)
  have hy_ne_zero : (y : ZMod q) ≠ 0 := by
    intro heq
    exact hBundle.witness.hq_not_dvd_y ((ZMod.natCast_eq_zero_iff y q).mp heq)
  change (z : ZMod q) - (z : ZMod q) * (↑y : ZMod q)⁻¹ * (y : ZMod q) = 0
  rw [mul_assoc, inv_mul_cancel₀ hy_ne_zero, mul_one, sub_self]

/--
ZMod q 上で `i ≢ 1 [MOD p]` ならば `z - ω^i * y ≠ 0` — non-distinguished factors は q-coprime。

証明: `z = ω * y` なので `z - ω^i * y = y * (ω - ω^i)`。
`y ≠ 0 [MOD q]` かつ `ω ≠ ω^i` (∵ ord(ω) = p, i ≢ 1) なので非零。
-/
theorem branchA_non_distinguished_factor_nonzero
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {i : ℕ} (hi : ¬ i ≡ 1 [MOD p]) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹)
    (z : ZMod q) - ω ^ i * (y : ZMod q) ≠ 0 := by
  intro _inst ω hcontra
  -- z - ω^i * y = 0 → z = ω^i * y → ω * y = ω^i * y → ω = ω^i
  have hy_ne_zero : (y : ZMod q) ≠ 0 := by
    intro heq
    exact hBundle.witness.hq_not_dvd_y ((ZMod.natCast_eq_zero_iff y q).mp heq)
  have hz_eq_ω_y : (z : ZMod q) = ω * (y : ZMod q) := by
    change (z : ZMod q) = (z : ZMod q) * (↑y : ZMod q)⁻¹ * (y : ZMod q)
    rw [mul_assoc, inv_mul_cancel₀ hy_ne_zero, mul_one]
  have hz_eq_ωi_y : (z : ZMod q) = ω ^ i * (y : ZMod q) :=
    sub_eq_zero.mp hcontra
  have hωi_eq_ω : ω ^ i = ω :=
    mul_right_cancel₀ hy_ne_zero (hz_eq_ωi_y.symm.trans hz_eq_ω_y)
  exact branchA_omega_i_ne_omega hBundle hi hωi_eq_ω

/-!
### Kummer Valuation — padicValNat への翻訳

ZMod q 上での因子分離を ℕ の `padicValNat` に翻訳する。

核心は Kummer 型の valuation 集中定理:
  `v_q(z^p - y^p) = v_q(GN p (z-y) y) = v_q(p * s^p) = p * v_q(s)`

これは 3 段の橋で構成される:
  1. `v_q(z^p - y^p) = v_q(GN)` ← `q ∤ (z-y)` と既存定理
  2. `GN = p * s^p` ← normal form の定義
  3. `v_q(p * s^p) = v_q(p) + p * v_q(s) = 0 + p * v_q(s)` ← `q ≠ p`

さらに `q ∣ s` から `v_q(s) ≥ 1` なので `v_q(z^p - y^p) ≥ p`。
これが massive cancellation の padicValNat による正確な表現。
-/

/--
**Kummer valuation 第 1 段**: `v_q(z^p - y^p) = v_q(GN p (z-y) y)`。

`q ∤ (z-y)` が干渉縞集合の witness 側に含まれているので、
既存の `padicValNat_sub_pow_eq_padicValNat_GN_of_not_dvd_gap` を直接適用。
-/
theorem branchA_padicValNat_sub_pow_eq_GN
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q) :
    padicValNat q (z ^ p - y ^ p) =
      padicValNat q (GN p (z - y) y) := by
  exact DkMath.NumberTheory.Gcd.padicValNat_sub_pow_eq_padicValNat_GN_of_not_dvd_gap
    hBundle.padic.pack.hp.two_le
    hBundle.padic.pack.hyz_lt
    hBundle.padic.pack.hy0.bot_lt
    hBundle.witness.hqprime
    hBundle.witness.hq_not_dvd_gap

/--
**Kummer valuation 第 2 段**: `v_q(GN) = v_q(p) + v_q(s^p)`。

`GN p (z-y) y = p * s^p` (正規形) なので
`v_q(GN) = v_q(p) + v_q(s^p) = v_q(p) + p * v_q(s)`。
-/
theorem branchA_padicValNat_GN_decomp
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q) :
    padicValNat q (GN p (z - y) y) =
      padicValNat q p + p * padicValNat q s := by
  have hsGN := hBundle.padic.hsGN  -- GN p (z-y) y = p * s^p
  have : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
  have hp_pos := hBundle.padic.pack.hp.pos
  have hs_pos := branchA_s_pos hBundle.padic.pack hBundle.padic.hsx
  -- GN = p * s^p ≠ 0
  have hp_ne : p ≠ 0 := hBundle.padic.pack.hp.ne_zero
  have hs_ne : s ≠ 0 := Nat.pos_iff_ne_zero.mp hs_pos
  have hsp_ne : s ^ p ≠ 0 := pow_ne_zero p hs_ne
  rw [hsGN, Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_mul hp_ne hsp_ne, Nat.multiplicity_pow s p]

/--
**Kummer valuation 第 2.5 段**: `v_q(p) = 0` (q ≠ p のとき)。

`q` と `p` は異なる素数なので、`q ∤ p` → `v_q(p) = 0`。
-/
theorem branchA_padicValNat_p_eq_zero
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q) :
    padicValNat q p = 0 := by
  rw [Nat.padicValNat_def]
  apply multiplicity_eq_zero_of_not_dvd
  intro hqp
  exact hBundle.witness.hq_ne_p
    ((Nat.dvd_prime hBundle.padic.pack.hp).mp hqp |>.resolve_left hBundle.witness.hqprime.ne_one)

/--
**Kummer valuation 統合**: `v_q(z^p - y^p) = p * v_q(s)`。

3 段の橋を合成した central statement。
GN = 円分核 = p * s^p の q-adic 構造を 1 式に集約。
-/
theorem branchA_kummer_valuation
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q) :
    padicValNat q (z ^ p - y ^ p) = p * padicValNat q s := by
  rw [branchA_padicValNat_sub_pow_eq_GN hBundle,
      branchA_padicValNat_GN_decomp hBundle,
      branchA_padicValNat_p_eq_zero hBundle, zero_add]

/--
`v_q(s) ≥ 1`: `q ∣ s` から q-adic valuation は少なくとも 1。
-/
theorem branchA_padicValNat_s_ge_one
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q) :
    1 ≤ padicValNat q s := by
  have : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
  have hs_ne : s ≠ 0 := Nat.pos_iff_ne_zero.mp (branchA_s_pos hBundle.padic.pack hBundle.padic.hsx)
  simpa only [Nat.padicValNat_def] using
    one_le_multiplicity_of_dvd hs_ne hBundle.witness.hqs

/--
**Kummer valuation 下界**: `v_q(z^p - y^p) ≥ p`。

massive cancellation を padicValNat で表現した核心定理。
`v_q(z^p - y^p) = p * v_q(s) ≥ p * 1 = p`。
-/
theorem branchA_kummer_valuation_ge_p
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q) :
    p ≤ padicValNat q (z ^ p - y ^ p) := by
  rw [branchA_kummer_valuation hBundle]
  exact Nat.le_mul_of_pos_right p (branchA_padicValNat_s_ge_one hBundle)

/--
**降下と Kummer valuation の接続**:
`s = q * s'` のとき `v_q(s) = 1 + v_q(s')`。よって
各降下 step で `v_q(z^p - y^p)` が `p` ずつ減る。
-/
theorem branchA_descent_padicValNat_s
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q) :
    padicValNat q s = 1 + padicValNat q (s / q) := by
  have : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
  have hs_ne := Nat.pos_iff_ne_zero.mp (branchA_s_pos hBundle.padic.pack hBundle.padic.hsx)
  set s' := s / q with hs'_def
  have hs_eq : s = q * s' := (Nat.mul_div_cancel' hBundle.witness.hqs).symm
  have hs'_ne : s' ≠ 0 := Nat.pos_iff_ne_zero.mp
    (branchA_descent_s_prime_pos (branchA_s_pos hBundle.padic.pack hBundle.padic.hsx) hs_eq)
  have hq_ne : q ≠ 0 := hBundle.witness.hqprime.ne_zero
  rw [hs_eq, Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_mul hq_ne hs'_ne,
    Nat.Prime.multiplicity_self]

/-!
### Hensel Lifting — ω の高次 q-adic 世界への接続

#### 数学的背景

`ω ∈ ZMod q` は `X^p - 1` の根であり、しかも **simple root** である:
  `f(X) = X^p - 1`, `f(ω) = 0`, `f'(ω) = p * ω^(p-1) ≠ 0 [MOD q]`
最後の非零性は `p ≠ q` (→ `p ≠ 0 [MOD q]`) かつ `ω ≠ 0 [MOD q]` から出る。

Hensel の補題により、この simple root は `ZMod (q^k)` へ一意に持ち上がる:
  `∃! ω_k ∈ ZMod (q^k), ω_k^p = 1 ∧ castHom(ω_k) = ω`

ただし、Mathlib に `ZMod (q^k)` の `HenselianRing` インスタンスが
直接実装されていないため、lift の構成は axiom として記述する。
数学的正当性は simple root 条件によって担保される。

#### 実装内容

1. **simple root 条件の証明** (so#rry なし):
   `p * ω^(p-1) ≠ 0 [MOD q]`
2. **castHom 接続**: `ZMod (q^k) → ZMod q` の explicit 使用
3. **高次 lift seed structure**: lifted root のデータ型
4. **lift existence**: 数学的に正当な axiom（Hensel 補題の帰結）
-/

/--
**Simple root 条件**: `ω` は `X^p - 1` の simple root in `ZMod q`。

`f'(ω) = p * ω^(p-1)` は ZMod q で非零:
- `p ≠ 0 [MOD q]` ← `q ≠ p` かつ両方素数 → `q ∤ p` → `(p : ZMod q) ≠ 0`
- `ω ≠ 0 [MOD q]` ← `q ∤ z` かつ `q ∤ y`

これが Hensel lifting 可能性の数学的根拠。
-/
theorem branchA_omega_derivative_ne_zero
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹)
    (p : ZMod q) * ω ^ (p - 1) ≠ 0 := by
  intro _inst ω hcontra
  -- p * ω^(p-1) = 0 in ZMod q (field, zero divisor free)
  -- → p = 0 or ω^(p-1) = 0
  have hfield := mul_eq_zero.mp hcontra
  rcases hfield with hp_zero | hpow_zero
  · -- p = 0 in ZMod q → q ∣ p → q = p (both prime) → contradiction
    have hq_dvd_p : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp hp_zero
    exact hBundle.witness.hq_ne_p
      ((Nat.dvd_prime hBundle.padic.pack.hp).mp hq_dvd_p |>.resolve_left
        hBundle.witness.hqprime.ne_one)
  · -- ω^(p-1) = 0 in ZMod q → ω = 0 (field, zero only if base is zero)
    have hω_ne_zero : ω ≠ 0 := by
      change (z : ZMod q) * (↑y : ZMod q)⁻¹ ≠ 0
      have hz_ne_zero : (z : ZMod q) ≠ 0 := by
        intro heq
        exact hBundle.witness.hq_not_dvd_z ((ZMod.natCast_eq_zero_iff z q).mp heq)
      have hy_ne_zero : (y : ZMod q) ≠ 0 := by
        intro heq
        exact hBundle.witness.hq_not_dvd_y ((ZMod.natCast_eq_zero_iff y q).mp heq)
      exact mul_ne_zero hz_ne_zero (inv_ne_zero hy_ne_zero)
    exact hω_ne_zero (pow_eq_zero_iff (show p - 1 ≠ 0 from
      Nat.sub_ne_zero_of_lt hBundle.padic.pack.hp.one_lt) |>.mp hpow_zero)

/--
`ZMod (q^k)` から `ZMod q` への射影。

`q ∣ q^k` (dvd_pow_self) を利用して `ZMod.castHom` を構成。
-/
noncomputable def branchA_castHom_qpow_to_q
    (q : ℕ) (k : ℕ) (hk : 0 < k) [Fact (Nat.Prime q)] :
    ZMod (q ^ k) →+* ZMod q :=
  ZMod.castHom (dvd_pow_self q (Nat.pos_iff_ne_zero.mp hk)) (ZMod q)

/--
高次 Hensel lift seed の structure。

`ZMod (q^k)` 上に `ω_k^p = 1` を満たす元が存在し、
`ZMod q` への射影が元の `ω` に一致する、というデータ。
-/
structure BranchAHenselLiftData
    (p q k : ℕ) (hk : 0 < k) [Fact (Nat.Prime q)] (ω : ZMod q) where
  /-- lifted root in ZMod (q^k) -/
  ω_k : ZMod (q ^ k)
  /-- ω_k は X^p - 1 の根 -/
  hω_k_pow : ω_k ^ p = 1
  /-- ω_k の ZMod q への射影は元の ω に一致 -/
  hω_k_proj : ZMod.castHom (dvd_pow_self q (Nat.pos_iff_ne_zero.mp hk)) (ZMod q) ω_k = ω

/--
**Hensel lifting existence (axiom)**:
`ω` が `X^p - 1` の simple root in `ZMod q` であるとき、
任意の `k ≥ 1` に対して `ZMod (q^k)` へ一意に持ち上がる。

**数学的正当性**: Hensel の補題。
`ZMod (q^k)` は `(q) · ZMod (q^k)` を maximal ideal とする local ring であり、
`ZMod (q^k) / (q) ≅ ZMod q` (field) 上で `ω` は `X^p - 1` の simple root
(∵ `branchA_omega_derivative_ne_zero`)。
ここでは HenselianRing API を直接使わず、
`(ZMod (q^k))ˣ → (ZMod q)ˣ` の全射と kernel の位数計算から
`ω` の unit lift を構成し、
さらに `q^(k-1)` 乗で `q`-primary 部分を殺して
`p`-torsion の lift `ω_k` を得る。
-/
noncomputable def branchA_hensel_lift_exists
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {k : ℕ} (hk : 0 < k) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹)
    BranchAHenselLiftData p q k hk ω := by
  intro _inst ω
  classical
  let f : (ZMod (q ^ k))ˣ →* (ZMod q)ˣ :=
    ZMod.unitsMap (dvd_pow_self q (Nat.pos_iff_ne_zero.mp hk))
  have : NeZero (q ^ k) := ⟨pow_ne_zero k hBundle.witness.hqprime.ne_zero⟩
  have hω_ne_zero : ω ≠ 0 := by
    change (z : ZMod q) * (↑y : ZMod q)⁻¹ ≠ 0
    have hz_ne_zero : (z : ZMod q) ≠ 0 := by
      intro hz
      exact hBundle.witness.hq_not_dvd_z ((ZMod.natCast_eq_zero_iff z q).mp hz)
    have hy_ne_zero : (y : ZMod q) ≠ 0 := by
      intro hy
      exact hBundle.witness.hq_not_dvd_y ((ZMod.natCast_eq_zero_iff y q).mp hy)
    exact mul_ne_zero hz_ne_zero (inv_ne_zero hy_ne_zero)
  have hω_coprime : Nat.Coprime ω.val q := by
    refine ((Nat.Prime.coprime_iff_not_dvd hBundle.witness.hqprime).2 ?_).symm
    intro hdvd
    apply hω_ne_zero
    rw [← ZMod.natCast_zmod_val ω, ZMod.natCast_eq_zero_iff]
    exact hdvd
  let c : (ZMod q)ˣ := ZMod.unitOfCoprime ω.val hω_coprime
  have hc_coe : (c : ZMod q) = ω := by
    simp only [ZMod.coe_unitOfCoprime, (ZMod.natCast_zmod_val ω), c]
  let b : (ZMod (q ^ k))ˣ := Classical.choose <|
    ZMod.unitsMap_surjective (m := q ^ k) (n := q)
      (h := dvd_pow_self q (Nat.pos_iff_ne_zero.mp hk)) c
  have hb : f b = c := by
    dsimp [f, b]
    exact Classical.choose_spec <|
      ZMod.unitsMap_surjective (m := q ^ k) (n := q)
        (h := dvd_pow_self q (Nat.pos_iff_ne_zero.mp hk)) c
  let u : (ZMod (q ^ k))ˣ := b ^ (q ^ (k - 1))
  have hc_order : orderOf c = p := by
    rw [← orderOf_units, hc_coe]
    exact branchA_omega_order_eq_p hBundle
  have hc_pow_one : c ^ p = 1 := by
    apply Units.ext
    simpa [hc_coe] using branchA_omega_pow_eq_one hBundle
  have hq_cong : q ≡ 1 [MOD p] :=
    branchA_fringe_q_congr_one_mod_p hBundle.witness.hqprime hBundle.witness.hq_cong
  have hqpow_cong : q ^ (k - 1) ≡ 1 [MOD p] := by
    simpa using hq_cong.pow (k - 1)
  have hc_pow_fix : c ^ (q ^ (k - 1)) = c := by
    have hqpow_cong' : q ^ (k - 1) ≡ 1 [MOD orderOf c] := by
      simpa [hc_order] using hqpow_cong
    simpa [pow_one] using
      (pow_eq_pow_iff_modEq (x := c) (n := q ^ (k - 1)) (m := 1)).2 hqpow_cong'
  have hu_proj_unit : f u = c := by
    dsimp [u, f]
    rw [map_pow, hb, hc_pow_fix]
  have hbpow_mem_ker : b ^ p ∈ f.ker := by
    rw [MonoidHom.mem_ker]
    dsimp [f]
    rw [map_pow, hb, hc_pow_one]
  have hcard_source : Nat.card ((ZMod (q ^ k))ˣ) = q ^ (k - 1) * (q - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hBundle.witness.hqprime hk]
  have hcard_target : Nat.card (ZMod q)ˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    simpa using (Nat.totient_prime_pow hBundle.witness.hqprime (show 0 < 1 by decide))
  have hf_surj : Function.Surjective f := by
    dsimp [f]
    exact ZMod.unitsMap_surjective (m := q ^ k) (n := q)
      (h := dvd_pow_self q (Nat.pos_iff_ne_zero.mp hk))
  have hrange_top : f.range = ⊤ := MonoidHom.range_eq_top.2 hf_surj
  have hcard_mul :
      Nat.card ((ZMod (q ^ k))ˣ) = Nat.card f.ker * Nat.card (ZMod q)ˣ := by
    calc
      Nat.card ((ZMod (q ^ k))ˣ) = Nat.card f.ker * f.ker.index := by
        rw [Subgroup.card_mul_index]
      _ = Nat.card f.ker * Nat.card f.range := by
        rw [Subgroup.index_ker]
      _ = Nat.card f.ker * Nat.card (ZMod q)ˣ := by
        simp [hrange_top]
  have hker_card : Nat.card f.ker = q ^ (k - 1) := by
    have hcard_mul' := hcard_mul
    rw [hcard_source, hcard_target] at hcard_mul'
    have htmp : q ^ (k - 1) * (q - 1) = Nat.card f.ker * (q - 1) := by
      simpa using hcard_mul'
    exact (Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hBundle.witness.hqprime.one_lt) htmp).symm
  have hord_bpow_dvd : orderOf (b ^ p) ∣ q ^ (k - 1) := by
    exact (Subgroup.orderOf_dvd_natCard f.ker hbpow_mem_ker).trans (by rw [hker_card])
  have hu_pow_unit : u ^ p = 1 := by
    calc
      u ^ p = b ^ (q ^ (k - 1) * p) := by
        dsimp [u]
        rw [pow_mul]
      _ = b ^ (p * q ^ (k - 1)) := by rw [Nat.mul_comm]
      _ = (b ^ p) ^ (q ^ (k - 1)) := by rw [pow_mul]
      _ = 1 := by
        exact (orderOf_dvd_iff_pow_eq_one.mp hord_bpow_dvd)
  refine
    { ω_k := (u : ZMod (q ^ k))
      hω_k_pow := ?_
      hω_k_proj := ?_ }
  · simpa using congrArg (fun x : (ZMod (q ^ k))ˣ => (x : ZMod (q ^ k))) hu_pow_unit
  · simpa [f, ZMod.unitsMap_val, hc_coe] using
      congrArg (fun x : (ZMod q)ˣ => (x : ZMod q)) hu_proj_unit

/-!
### Distinguished Factor Valuation Equality — Hensel lift を用いた因子分離

`BranchAHenselLiftData` の lifted root `ω_k ∈ ZMod (q^k)` を仮定して、
円分核の因子構造を `ZMod (q^k)` 上で読み解く。

核心は `castHom : ZMod (q^k) →+* ZMod q` が ring hom であること:
  `castHom(a - b) = castHom(a) - castHom(b)`
  `castHom(a * b) = castHom(a) * castHom(b)`
  `castHom(a ^ n) = castHom(a) ^ n`
  `castHom(n : ZMod (q^k)) = (n : ZMod q)` (for n : ℕ)

これにより:
  `castHom(z - ω_k * y) = z - ω * y = 0`  (distinguished)
  `castHom(z - ω_k^i * y) = z - ω^i * y ≠ 0`  (non-distinguished, i ≢ 1)

つまり mod q への射影で distinguished factor だけが
ker(castHom) = q · ZMod(q^k) に入る。
-/

/--
**Distinguished factor の ZMod q 射影が 0**:
`castHom(z - ω_k * y) = (z : ZMod q) - ω * (y : ZMod q) = 0`。

`castHom` は ring hom なので sub/mul/natCast を保存する。
`castHom(ω_k) = ω` は `BranchAHenselLiftData.hω_k_proj` から直接。
結論は `branchA_distinguished_factor_vanishes` と合わせて得る。
-/
theorem branchA_hensel_distinguished_proj_zero
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {k : ℕ} (hk : 0 < k)
    (hLift : let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩;
             let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹);
             BranchAHenselLiftData p q k hk ω) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let φ := ZMod.castHom (dvd_pow_self q (Nat.pos_iff_ne_zero.mp hk)) (ZMod q)
    φ ((z : ZMod (q ^ k)) - hLift.ω_k * (y : ZMod (q ^ k))) = 0 := by
  intro _inst φ
  -- castHom は ring hom なので分配する
  simp only [map_sub, map_mul, map_natCast]
  -- castHom(ω_k) = ω
  rw [hLift.hω_k_proj]
  -- z - ω * y = 0 (distinguished factor vanishes)
  exact branchA_distinguished_factor_vanishes hBundle

/--
**Non-distinguished factor の ZMod q 射影が非零**:
`i ≢ 1 [MOD p]` → `castHom(z - ω_k^i * y) ≠ 0`。

`castHom(ω_k^i) = castHom(ω_k)^i = ω^i` なので、
`castHom(z - ω_k^i * y) = z - ω^i * y ≠ 0` が
`branchA_non_distinguished_factor_nonzero` から出る。
-/
theorem branchA_hensel_non_distinguished_proj_ne_zero
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {k : ℕ} (hk : 0 < k)
    (hLift : let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩;
             let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹);
             BranchAHenselLiftData p q k hk ω)
    {i : ℕ} (hi : ¬ i ≡ 1 [MOD p]) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let φ := ZMod.castHom (dvd_pow_self q (Nat.pos_iff_ne_zero.mp hk)) (ZMod q)
    φ ((z : ZMod (q ^ k)) - hLift.ω_k ^ i * (y : ZMod (q ^ k))) ≠ 0 := by
  intro _inst φ hcontra
  -- castHom で分配
  simp only [map_sub, map_mul, map_pow, map_natCast] at hcontra
  -- castHom(ω_k)^i = ω^i
  rw [hLift.hω_k_proj] at hcontra
  -- z - ω^i * y = 0 → 矛盾
  exact branchA_non_distinguished_factor_nonzero hBundle hi hcontra

/--
**Distinguished factor は q の倍数**:
`castHom` の kernel は `q · ZMod (q^k)` に対応するので、
`z - ω_k * y` の ZMod q 射影が 0 ⟹ `z - ω_k * y` は
`ZMod (q^k)` の中で q の倍数（`ZMod.val` が q で割り切れる）。

これは ker(ZMod (q^k) → ZMod q) = q · ZMod (q^k) の直接的帰結。
-/
theorem branchA_hensel_distinguished_in_kernel
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {k : ℕ} (hk : 0 < k)
    (hLift : let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩;
             let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹);
             BranchAHenselLiftData p q k hk ω) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let φ := ZMod.castHom (dvd_pow_self q (Nat.pos_iff_ne_zero.mp hk)) (ZMod q)
    let δ := (z : ZMod (q ^ k)) - hLift.ω_k * (y : ZMod (q ^ k))
    φ δ = (0 : ZMod q) ∧ ∀ (j : ℕ), ¬ j ≡ 1 [MOD p] →
      φ ((z : ZMod (q ^ k)) - hLift.ω_k ^ j * (y : ZMod (q ^ k))) ≠ 0 := by
  intro _inst φ δ
  exact ⟨branchA_hensel_distinguished_proj_zero hBundle hk hLift,
         fun j hj => branchA_hensel_non_distinguished_proj_ne_zero hBundle hk hLift hj⟩

/--
**ω_k は ZMod (q^k) で primitive p-th root of unity**:
`hLift.hω_k_pow : ω_k ^ p = 1` と `castHom(ω_k) = ω ≠ 1` から、
`ω_k ≠ 1` in `ZMod (q^k)` が従う。
-/
theorem branchA_hensel_lift_omega_k_ne_one
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {k : ℕ} (hk : 0 < k)
    (hLift : let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩;
             let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹);
             BranchAHenselLiftData p q k hk ω) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    hLift.ω_k ≠ 1 := by
  intro _inst hcontra
  -- ω_k = 1 → castHom(ω_k) = castHom(1) = 1
  have := hLift.hω_k_proj
  rw [hcontra, map_one] at this
  -- ω = 1 → contradiction with branchA_omega_ne_one
  exact branchA_omega_ne_one hBundle this.symm

/--
**ω_k は primitive p-th root**:
`ω_k^p = 1` と `ω_k ≠ 1`、および `p` の素数性から `IsPrimitiveRoot ω_k p` を得る。
-/
theorem branchA_hensel_lift_isPrimitiveRoot
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {k : ℕ} (hk : 0 < k)
    (hLift : let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩;
             let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹);
             BranchAHenselLiftData p q k hk ω) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    IsPrimitiveRoot hLift.ω_k p := by
  intro _inst
  have : Fact (Nat.Prime p) := ⟨hBundle.padic.pack.hp⟩
  rw [IsPrimitiveRoot.iff_orderOf]
  exact orderOf_eq_prime
    hLift.hω_k_pow
    (branchA_hensel_lift_omega_k_ne_one hBundle hk hLift)

/--
**Valuation 集中の central structure**:
fringe bundle + Hensel lift data から得られる全情報を集約した structure。

これが Kummer valuation と distinguished factor 分離の合体点:
- `v_q(z^p - y^p) = p * v_q(s)` (全体: branchA_kummer_valuation)
- `q | (z - ω_k * y)` (distinguished: proj = 0)
- `q ∤ (z - ω_k^i * y)` for i ≢ 1 [MOD p] (non-distinguished: proj ≠ 0)
-/
structure BranchACyclotomicValuationData
    (p x y z t s q k : ℕ) (hk : 0 < k) where
  /-- Fact instance for q prime -/
  hqprime_fact : Fact (Nat.Prime q)
  /-- ω in ZMod q -/
  ω : ZMod q
  /-- ω = z * y⁻¹ -/
  hω_def : ω = (z : ZMod q) * ((y : ZMod q)⁻¹)
  /-- Hensel lift data -/
  liftData : @BranchAHenselLiftData p q k hk hqprime_fact ω
  /-- 全体 Kummer valuation: v_q(z^p - y^p) = p * v_q(s) -/
  hkummer : padicValNat q (z ^ p - y ^ p) = p * padicValNat q s
  /-- distinguished factor の射影が零 -/
  hproj_zero : @ZMod.castHom _ _ (dvd_pow_self q (Nat.pos_iff_ne_zero.mp hk))
    (ZMod q) _ _ ((z : ZMod (q ^ k)) - liftData.ω_k * (y : ZMod (q ^ k))) = 0
  /-- non-distinguished factor の射影が非零 -/
  hproj_ne : ∀ (i : ℕ), ¬ i ≡ 1 [MOD p] →
    @ZMod.castHom _ _ (dvd_pow_self q (Nat.pos_iff_ne_zero.mp hk))
      (ZMod q) _ _ ((z : ZMod (q ^ k)) - liftData.ω_k ^ i * (y : ZMod (q ^ k))) ≠ 0

/-!
### ℕ 翻訳 — castHom kernel と padicValNat の接続

`castHom(δ) = 0 in ZMod q` を `q ∣ δ.val` → `padicValNat q δ.val ≥ 1` へ翻訳する。

接続チェーン:
  `castHom(δ) = 0`
  → `(cast δ : ZMod q) = 0`         [castHom_apply]
  → `(δ.val : ZMod q) = 0`          [cast_eq_val]
  → `q ∣ δ.val`                     [natCast_eq_zero_iff]
  → `padicValNat q δ.val ≥ 1`       [one_le_multiplicity_of_dvd]

逆に non-distinguished factor:
  `castHom(δ') ≠ 0`
  → `¬ q ∣ δ'.val`
  → `padicValNat q δ'.val = 0`      [eq_zero_of_not_dvd]
-/

/--
**castHom kernel → divisibility 変換**:
`castHom h (ZMod q) δ = 0` ⟹ `q ∣ δ.val`。

経路: `castHom_apply` → `cast_eq_val` → `natCast_eq_zero_iff`。
-/
theorem branchA_castHom_zero_implies_dvd_val
    {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k)
    (δ : ZMod (q ^ k))
    (hzero : ZMod.castHom (dvd_pow_self q (Nat.pos_iff_ne_zero.mp hk)) (ZMod q) δ = 0) :
    q ∣ δ.val := by
  have : NeZero (q ^ k) := ⟨(Nat.pos_of_ne_zero (pow_ne_zero k hq.ne_zero)).ne'⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hzero
  exact (ZMod.natCast_eq_zero_iff δ.val q).mp hzero

/--
**castHom nonzero → non-divisibility 変換**:
`castHom h (ZMod q) δ ≠ 0` ⟹ `¬ q ∣ δ.val`。
-/
theorem branchA_castHom_ne_zero_implies_not_dvd_val
    {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k)
    (δ : ZMod (q ^ k))
    (hne : ZMod.castHom (dvd_pow_self q (Nat.pos_iff_ne_zero.mp hk)) (ZMod q) δ ≠ 0) :
    ¬ q ∣ δ.val := by
  have : NeZero (q ^ k) := ⟨(Nat.pos_of_ne_zero (pow_ne_zero k hq.ne_zero)).ne'⟩
  intro hdvd
  exact hne (by rwa [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff])

/--
**Non-distinguished factor の padicValNat が 0**:
`i ≢ 1 [MOD p]` のとき、因子 `z - ω_k^i * y` の `ZMod.val` は `q` で割れない。
よって `padicValNat q (ZMod.val(...)) = 0`。
-/
theorem branchA_non_distinguished_padicValNat_eq_zero
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {k : ℕ} (hk : 0 < k)
    (hLift : let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩;
             let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹);
             BranchAHenselLiftData p q k hk ω)
    {i : ℕ} (hi : ¬ i ≡ 1 [MOD p]) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let δ_i := (z : ZMod (q ^ k)) - hLift.ω_k ^ i * (y : ZMod (q ^ k))
    padicValNat q δ_i.val = 0 := by
  intro _inst δ_i
  rw [Nat.padicValNat_def]
  apply multiplicity_eq_zero_of_not_dvd
  exact branchA_castHom_ne_zero_implies_not_dvd_val hBundle.witness.hqprime hk δ_i
    (branchA_hensel_non_distinguished_proj_ne_zero hBundle hk hLift hi)

/--
**Distinguished factor は q で割れる**:
因子 `z - ω_k * y` の `ZMod.val` は `q` の倍数。
-/
theorem branchA_distinguished_dvd_val
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {k : ℕ} (hk : 0 < k)
    (hLift : let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩;
             let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹);
             BranchAHenselLiftData p q k hk ω) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let δ := (z : ZMod (q ^ k)) - hLift.ω_k * (y : ZMod (q ^ k))
    q ∣ δ.val := by
  intro _inst δ
  exact branchA_castHom_zero_implies_dvd_val hBundle.witness.hqprime hk δ
    (branchA_hensel_distinguished_proj_zero hBundle hk hLift)

/--
**Distinguished factor の padicValNat ≥ 1**:
`δ.val ≠ 0` を仮定すれば `padicValNat q δ.val ≥ 1` が得られる。

`δ.val = 0` のケースは `δ = 0 in ZMod (q^k)` を意味し、
これは `z ≡ ω_k * y [MOD q^k]` つまり `q^k ∣ (z - ω_k*y)` で、
valuation はさらに高い。いずれにせよ `v_q ≥ 1`。
-/
theorem branchA_distinguished_padicValNat_ge_one
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {k : ℕ} (hk : 0 < k)
    (hLift : let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩;
             let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹);
             BranchAHenselLiftData p q k hk ω) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let δ := (z : ZMod (q ^ k)) - hLift.ω_k * (y : ZMod (q ^ k))
    δ.val = 0 ∨ 1 ≤ padicValNat q δ.val := by
  intro _inst δ
  by_cases hval : δ.val = 0
  · left; exact hval
  · right
    have : Fact (Nat.Prime q) := _inst
    simpa only [Nat.padicValNat_def] using one_le_multiplicity_of_dvd hval
      (branchA_distinguished_dvd_val hBundle hk hLift)

/-!
### Distinguished Factor Valuation Exact Equality

`v_q(ZMod.val(z - ω_k * y)) = p * v_q(s)` の証明。

**証明の骨格:**
```
v_q(GN p (z-y) y)                     [ℕ]  = p * v_q(s)   ... (Kummer)
↕ (ZMod.val_natCast: val = % q^k)
v_q(ZMod.val((GN : ZMod (q^k))))      [ℕ]  = p * v_q(s)   ... (k > p*v_q(s) のとき)

local factorization in ZMod (q^k):
  GN = (z - ω_k * y) * U
  U is a unit   [v_q(val(U)) = 0]

↕ (val(a*b) mod q^k の V_q = v_q(a) + v_q(b) when sum < k)
v_q(ZMod.val(z - ω_k * y))            [ℕ]  = p * v_q(s)
```
-/

/--
**`v_q(N % q^k) = v_q(N)` for `v_q(N) < k`** (so#rry-free 補題).

`multiplicity_dvd_iff_le` を使って両方向 `q^i ∣ N ↔ q^i ∣ N % q^k` を示す。
-/
theorem branchA_padicValNat_mod_pow_eq
    {q k N : ℕ} (hq : Nat.Prime q) (hN : N ≠ 0) (hk : padicValNat q N < k) :
    padicValNat q (N % q ^ k) = padicValNat q N := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hqk_dvd_N_false : ¬ q ^ k ∣ N := by
    intro hqk_dvd_N
    have hmul := (multiplicity_dvd_iff_le (p := q) (a := N) (n := k) hN).1 hqk_dvd_N
    exact (not_le_of_gt hk) (by simpa only [Nat.padicValNat_def] using hmul)
  have hmod_ne : N % q ^ k ≠ 0 := by
    intro hmod
    exact hqk_dvd_N_false (Nat.dvd_of_mod_eq_zero hmod)
  have hqk_pos : 0 < q ^ k := Nat.pow_pos hq.pos
  have hmod_lt : N % q ^ k < q ^ k := Nat.mod_lt _ hqk_pos
  have hmod_val_lt : padicValNat q (N % q ^ k) < k := by
    by_contra hge
    have hqk_dvd_mod : q ^ k ∣ N % q ^ k :=
      (multiplicity_dvd_iff_le (p := q) (a := N % q ^ k) (n := k) hmod_ne).2
        (by simpa only [Nat.padicValNat_def] using (not_lt.mp hge))
    have hle : q ^ k ≤ N % q ^ k := Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr hmod_ne) hqk_dvd_mod
    exact (not_le_of_gt hmod_lt) hle
  apply le_antisymm
  · have hpow_dvd_mod : q ^ padicValNat q (N % q ^ k) ∣ N % q ^ k := by
      simpa only [Nat.padicValNat_def] using pow_multiplicity_dvd q (N % q ^ k)
    have hpow_dvd_qk : q ^ padicValNat q (N % q ^ k) ∣ q ^ k := by
      exact pow_dvd_pow q (Nat.le_of_lt hmod_val_lt)
    have hpow_dvd_Ndiv : q ^ padicValNat q (N % q ^ k) ∣ q ^ k * (N / q ^ k) :=
      dvd_mul_of_dvd_left hpow_dvd_qk (N / q ^ k)
    have hpow_dvd_N : q ^ padicValNat q (N % q ^ k) ∣ N := by
      have hsum : q ^ padicValNat q (N % q ^ k) ∣ N % q ^ k + q ^ k * (N / q ^ k) :=
        Nat.dvd_add hpow_dvd_mod hpow_dvd_Ndiv
      simpa [Nat.mod_add_div] using hsum
    have hmul := (multiplicity_dvd_iff_le (p := q) (a := N)
      (n := padicValNat q (N % q ^ k)) hN).1 hpow_dvd_N
    simpa only [Nat.padicValNat_def] using hmul
  · have hpow_dvd_N : q ^ padicValNat q N ∣ N := by
      simpa only [Nat.padicValNat_def] using pow_multiplicity_dvd q N
    have hpow_dvd_qk : q ^ padicValNat q N ∣ q ^ k := by
      exact pow_dvd_pow q (Nat.le_of_lt hk)
    have hpow_dvd_Ndiv : q ^ padicValNat q N ∣ q ^ k * (N / q ^ k) :=
      dvd_mul_of_dvd_left hpow_dvd_qk (N / q ^ k)
    have hpow_dvd_mod : q ^ padicValNat q N ∣ N % q ^ k := by
      have hpow_dvd_sub : q ^ padicValNat q N ∣ N - q ^ k * (N / q ^ k) :=
        Nat.dvd_sub hpow_dvd_N hpow_dvd_Ndiv
      simpa [Nat.mod_eq_sub_mul_div] using hpow_dvd_sub
    have hmul := (multiplicity_dvd_iff_le (p := q) (a := N % q ^ k)
      (n := padicValNat q N) hmod_ne).1 hpow_dvd_mod
    simpa only [Nat.padicValNat_def] using hmul

/-- `GN` の ZMod (q^k) への cast の val = GN % q^k (so#rry-free). -/
theorem branchA_GN_zmod_val_eq_mod
    {p x y q k : ℕ} :
    ((DkMath.CosmicFormulaBinom.GN p x y : ℕ) : ZMod (q ^ k)).val =
      DkMath.CosmicFormulaBinom.GN p x y % q ^ k :=
  ZMod.val_natCast _ _

/--
**GN の ZMod (q^k) での valuation = p * v_q(s)** (key so#rry).

`v_q(N % q^k) = v_q(N)` (when v_q(N) < k) と `GN = p * s^p` から導く。

so#rry の理由: `branchA_padicValNat_mod_pow_eq` が未完成（片側に so#rry あり）。
-/
theorem branchA_GN_zmod_padicValNat
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {k : ℕ} (hk_large : p * padicValNat q s < k) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    padicValNat q ((DkMath.CosmicFormulaBinom.GN p (z - y) y : ℕ) %  q ^ k) =
      p * padicValNat q s := by
  intro _inst
  -- v_q(GN % q^k) = v_q(GN) (v_q < k) と GN = p * s^p から
  -- `branchA_padicValNat_mod_pow_eq` (so#rry あり) を経由
  have hGN_val : padicValNat q (DkMath.CosmicFormulaBinom.GN p (z - y) y) =
      p * padicValNat q s := by
    have : Fact (Nat.Prime q) := _inst
    have := branchA_kummer_valuation hBundle
    rwa [branchA_padicValNat_sub_pow_eq_GN hBundle] at this
  have hs_ne : s ≠ 0 := Nat.pos_iff_ne_zero.mp (branchA_s_pos hBundle.padic.pack hBundle.padic.hsx)
  have hGN_ne : DkMath.CosmicFormulaBinom.GN p (z - y) y ≠ 0 := by
    rw [hBundle.padic.hsGN]
    exact Nat.mul_ne_zero hBundle.padic.pack.hp.ne_zero (pow_ne_zero p hs_ne)
  have hmod_eq := branchA_padicValNat_mod_pow_eq hBundle.witness.hqprime hGN_ne (hGN_val ▸ hk_large)
  rw [hmod_eq, hGN_val]

/--
`Q := GN p δ (ω_k * y)` の mod `q` 射影は `GN p 0 z` に一致する。

ここで
`δ = z - ω_k * y`。
distinguished factor の射影が 0 であることにより、第 1 引数が 0 に潰れる。
-/
theorem branchA_local_Q_proj_eq_GN_zero_z
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {k : ℕ} (hk : 0 < k)
    (hLift : let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩;
             let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹);
             BranchAHenselLiftData p q k hk ω) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let R := ZMod (q ^ k)
    let φ : R →+* ZMod q :=
      ZMod.castHom (dvd_pow_self q (Nat.pos_iff_ne_zero.mp hk)) (ZMod q)
    let δ : R := (z : R) - hLift.ω_k * (y : R)
    let Q : R := DkMath.CosmicFormulaBinom.GN p δ (hLift.ω_k * (y : R))
    φ Q = DkMath.CosmicFormulaBinom.GN p (0 : ZMod q) (z : ZMod q) := by
  intro _inst R φ δ Q
  have hδ_zero : φ δ = 0 := by
    dsimp [φ, δ]
    exact branchA_hensel_distinguished_proj_zero hBundle hk hLift
  have hω_proj : φ hLift.ω_k = (z : ZMod q) * ((y : ZMod q)⁻¹) := by
    change hLift.ω_k.cast = (z : ZMod q) * ((y : ZMod q)⁻¹)
    exact hLift.hω_k_proj
  have hy_ne_zero : (y : ZMod q) ≠ 0 := by
    intro hy0
    exact hBundle.witness.hq_not_dvd_y ((ZMod.natCast_eq_zero_iff y q).mp hy0)
  have hy_cast : φ (y : R) = (y : ZMod q) := by
    exact map_natCast φ y
  have hωy_proj : φ (hLift.ω_k * (y : R)) = (z : ZMod q) := by
    calc
      φ (hLift.ω_k * (y : R)) = φ hLift.ω_k * φ (y : R) := by simp [φ]
      _ = (((z : ZMod q) * ((y : ZMod q)⁻¹)) * (y : ZMod q)) := by
            rw [hω_proj]
            rw [hy_cast]
      _ = (z : ZMod q) := by
            rw [mul_assoc, inv_mul_cancel₀ hy_ne_zero, mul_one]
  dsimp [Q]
  simp only [map_sum, map_mul, map_natCast, map_pow, hδ_zero, hωy_proj, φ]

/--
`Q := GN p δ (ω_k * y)` は `ZMod (q^k)` で unit である。

mod `q` 射影が `GN p 0 z` になり、これは `z ≠ 0 [MOD q]` と `q ≠ p`
から非零なので、local ring `ZMod (q^k)` では unit と読める。
-/
theorem branchA_local_Q_isUnit
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {k : ℕ} (hk : 0 < k)
    (hLift : let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩;
             let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹);
             BranchAHenselLiftData p q k hk ω) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let R := ZMod (q ^ k)
    let δ : R := (z : R) - hLift.ω_k * (y : R)
    let Q : R := DkMath.CosmicFormulaBinom.GN p δ (hLift.ω_k * (y : R))
    IsUnit Q := by
  intro _inst R δ Q
  have : NeZero (q ^ k) := ⟨pow_ne_zero k hBundle.witness.hqprime.ne_zero⟩
  let φ : R →+* ZMod q :=
    ZMod.castHom (dvd_pow_self q (Nat.pos_iff_ne_zero.mp hk)) (ZMod q)
  have hz_ne_zero : (z : ZMod q) ≠ 0 := by
    intro hz
    exact hBundle.witness.hq_not_dvd_z ((ZMod.natCast_eq_zero_iff z q).mp hz)
  have hp_ne_zero_mod : (p : ZMod q) ≠ 0 := by
    intro hp0
    have hq_dvd_p : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp hp0
    exact hBundle.witness.hq_ne_p
      ((Nat.dvd_prime hBundle.padic.pack.hp).mp hq_dvd_p |>.resolve_left hBundle.witness.hqprime.ne_one)
  have hproj :
      φ Q = DkMath.CosmicFormulaBinom.GN p (0 : ZMod q) (z : ZMod q) :=
    branchA_local_Q_proj_eq_GN_zero_z hBundle hk hLift
  have hproj_ne : φ Q ≠ 0 := by
    rw [hproj, DkMath.GN_eq_head_of_x_eq_zero (R := ZMod q) p hBundle.padic.pack.hp.one_le
      (u := (z : ZMod q))]
    have hpow_ne : (z : ZMod q) ^ (p - 1) ≠ 0 := pow_ne_zero _ hz_ne_zero
    simpa using mul_ne_zero hp_ne_zero_mod hpow_ne
  have hQ_not_dvd : ¬ q ∣ Q.val := by
    exact branchA_castHom_ne_zero_implies_not_dvd_val hBundle.witness.hqprime hk Q hproj_ne
  have hQ_coprime_q : Nat.Coprime Q.val q := by
    exact ((Nat.Prime.coprime_iff_not_dvd hBundle.witness.hqprime).2 hQ_not_dvd).symm
  have hQ_coprime_qk : Nat.Coprime Q.val (q ^ k) := by
    rw [Nat.coprime_pow_right_iff hk]
    exact hQ_coprime_q
  have hQ_unit_nat : IsUnit ((Q.val : ℕ) : R) := by
    exact (ZMod.isUnit_iff_coprime Q.val (q ^ k)).2 hQ_coprime_qk
  rcases hQ_unit_nat with ⟨u, hu⟩
  exact ⟨u, hu.trans (ZMod.natCast_zmod_val Q)⟩

/--
`z^p - y^p = δ * Q` with
`δ = z - ω_k * y`, `Q = GN p δ (ω_k * y)`.

これは `cosmic_id_csr'` を `(δ, ω_k*y)` に適用した difference-of-powers 版。
-/
theorem branchA_local_sub_pow_eq_delta_mul_Q
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {k : ℕ} (hk : 0 < k)
    (hLift : let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩;
             let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹);
             BranchAHenselLiftData p q k hk ω) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let R := ZMod (q ^ k)
    let δ : R := (z : R) - hLift.ω_k * (y : R)
    let Q : R := DkMath.CosmicFormulaBinom.GN p δ (hLift.ω_k * (y : R))
    (z : R) ^ p - (y : R) ^ p = δ * Q := by
  intro _inst R δ Q
  have hpow :
      (z : R) ^ p = δ * Q + (y : R) ^ p := by
    simpa [R, δ, Q, sub_add_cancel, mul_pow, hLift.hω_k_pow,
      mul_assoc, mul_left_comm, mul_comm]
      using (DkMath.CosmicFormulaBinom.cosmic_id_csr' (R := R) p δ (hLift.ω_k * (y : R)))
  have hsub := congrArg (fun t : R => t - (y : R) ^ p) hpow
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub

/--
`GN p (z-y) y = δ * U` with `U` a unit in `ZMod (q^k)`.

exact product は要求せず、valuation に必要な local factorization だけを返す。
-/
theorem branchA_local_GN_eq_distinguished_mul_unit
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {k : ℕ} (hk : 0 < k)
    (hLift : let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩;
             let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹);
             BranchAHenselLiftData p q k hk ω) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let R := ZMod (q ^ k)
    let δ : R := (z : R) - hLift.ω_k * (y : R)
    ∃ U : R, IsUnit U ∧
      (DkMath.CosmicFormulaBinom.GN p (z - y) y : R) = δ * U := by
  intro _inst R δ
  have : NeZero (q ^ k) := ⟨pow_ne_zero k hBundle.witness.hqprime.ne_zero⟩
  let Q : R := DkMath.CosmicFormulaBinom.GN p δ (hLift.ω_k * (y : R))
  have hgap_coprime_q : Nat.Coprime (z - y) q := by
    exact ((Nat.Prime.coprime_iff_not_dvd hBundle.witness.hqprime).2 hBundle.witness.hq_not_dvd_gap).symm
  have hgap_coprime_qk : Nat.Coprime (z - y) (q ^ k) := by
    rw [Nat.coprime_pow_right_iff hk]
    exact hgap_coprime_q
  have hgap_unit_nat : IsUnit (((z - y : ℕ) : R)) := by
    exact (ZMod.isUnit_iff_coprime (z - y) (q ^ k)).2 hgap_coprime_qk
  have hgap_unit : IsUnit ((z : R) - (y : R)) := by
    simpa [R, Nat.cast_sub hBundle.padic.pack.hyz] using hgap_unit_nat
  obtain ⟨ugap, hugap⟩ := hgap_unit
  let U : R := (↑(ugap⁻¹) : R) * Q
  have hU_unit : IsUnit U := by
    dsimp [U]
    exact (ugap⁻¹).isUnit.mul (branchA_local_Q_isUnit hBundle hk hLift)
  have hleft0 :
      (z : R) ^ p =
        ((z : R) - (y : R)) * DkMath.CosmicFormulaBinom.GN p ((z : R) - (y : R)) (y : R) +
          (y : R) ^ p := by
    simpa [R, sub_add_cancel] using
      (DkMath.CosmicFormulaBinom.cosmic_id_csr' (R := R) p ((z : R) - (y : R)) (y : R))
  have hleft :
      ((z : R) - (y : R)) * (DkMath.CosmicFormulaBinom.GN p (z - y) y : R) =
        (z : R) ^ p - (y : R) ^ p := by
    have hsub := congrArg (fun t : R => t - (y : R) ^ p) hleft0
    have htmp :
        ((z : R) - (y : R)) * DkMath.CosmicFormulaBinom.GN p ((z : R) - (y : R)) (y : R) =
          (z : R) ^ p - (y : R) ^ p := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub.symm
    simpa [R, Nat.cast_sub hBundle.padic.pack.hyz] using htmp
  have hright :
      (z : R) ^ p - (y : R) ^ p = δ * Q :=
    branchA_local_sub_pow_eq_delta_mul_Q hBundle hk hLift
  have hgap_inv_mul : (↑(ugap⁻¹) : R) * ((z : R) - (y : R)) = 1 := by
    simp only [Units.inv_mul_eq_one, hugap]
  refine ⟨U, hU_unit, ?_⟩
  calc
    (DkMath.CosmicFormulaBinom.GN p (z - y) y : R)
        = ((↑(ugap⁻¹) : R) * ((z : R) - (y : R))) *
            (DkMath.CosmicFormulaBinom.GN p (z - y) y : R) := by
              rw [hgap_inv_mul, one_mul]
    _ = (↑(ugap⁻¹) : R) *
          (((z : R) - (y : R)) * (DkMath.CosmicFormulaBinom.GN p (z - y) y : R)) := by
            ring
    _ = (↑(ugap⁻¹) : R) * (δ * Q) := by rw [hleft, hright]
    _ = δ * U := by
          dsimp [U]
          ring

/--
**GN の ZMod (q^k) での local factorization**:
`(GN p (z-y) y : ZMod (q^k)) = (z - ω_k * y) * U` with `U` a unit.

旧来の exact product statement は `ZMod (q^k)` が一般には整域でないため重すぎる。
本 restore file では、valuation に必要十分な local factorization 版を
`branchA_local_GN_eq_distinguished_mul_unit` から取り出して使う。
-/
theorem branchA_GN_cyclotomic_ring_identity
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {k : ℕ} (hk : 0 < k)
    (hLift : let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩;
             let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹);
             BranchAHenselLiftData p q k hk ω) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let R := ZMod (q ^ k)
    let δ : R := (z : R) - hLift.ω_k * (y : R)
    ∃ U : R, IsUnit U ∧
      (DkMath.CosmicFormulaBinom.GN p (z - y) y : R) = δ * U := by
  intro _inst R δ
  simpa [R, δ, sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc]
    using branchA_local_GN_eq_distinguished_mul_unit hBundle hk hLift

/--
**Distinguished factor の valuation 等式 (central theorem)**:
`padicValNat q (ZMod.val(z - ω_k * y : ZMod (q^k))) = p * padicValNat q s`

**hLift を仮定した局所版** (Hensel existence に依存しない)。

証明は local factorization
`GN = (z - ω_k * y) * U`
with `U` a unit と、
`branchA_padicValNat_mod_pow_eq`
を組み合わせて行う。
-/
theorem branchA_distinguished_factor_valuation_eq_kummer
    {p x y z t s q : ℕ}
    (hBundle : BranchAInterferenceFringeBundle p x y z t s q)
    {k : ℕ} (hk : 0 < k)
    (hk_large : p * padicValNat q (by have : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩; exact s) < k)
    (hLift : let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩;
             let ω : ZMod q := (z : ZMod q) * ((y : ZMod q)⁻¹);
             BranchAHenselLiftData p q k hk ω) :
    let _inst : Fact (Nat.Prime q) := ⟨hBundle.witness.hqprime⟩
    let δ := (z : ZMod (q ^ k)) - hLift.ω_k * (y : ZMod (q ^ k))
    padicValNat q δ.val = p * padicValNat q s := by
  intro _inst δ
  let R := ZMod (q ^ k)
  have : NeZero (q ^ k) := ⟨pow_ne_zero k hBundle.witness.hqprime.ne_zero⟩
  have : Fact (1 < q ^ k) := by
    refine ⟨lt_of_lt_of_le hBundle.witness.hqprime.one_lt ?_⟩
    have hk_one : 1 ≤ k := Nat.succ_le_iff.mp hk
    simpa [pow_one] using (Nat.pow_le_pow_right hBundle.witness.hqprime.one_lt.le hk_one)
  have hGN_cast :
      (DkMath.CosmicFormulaBinom.GN p (z - y) y : R) =
        ((DkMath.CosmicFormulaBinom.GN p (z - y) y : ℕ) : R) := by
    simp [R, Nat.cast_sub hBundle.padic.pack.hyz]
  have hGN_val_nat :
      ((DkMath.CosmicFormulaBinom.GN p (z - y) y : R).val) =
        DkMath.CosmicFormulaBinom.GN p (z - y) y % q ^ k := by
    rw [hGN_cast, ZMod.val_natCast]
  have hGN_mod :
      padicValNat q ((DkMath.CosmicFormulaBinom.GN p (z - y) y : R).val) =
        p * padicValNat q s := by
    rw [hGN_val_nat]
    exact branchA_GN_zmod_padicValNat hBundle (k := k) hk_large
  have hGN_mod_ne_zero :
      padicValNat q ((DkMath.CosmicFormulaBinom.GN p (z - y) y : R).val) ≠ 0 := by
    rw [hGN_mod]
    exact Nat.mul_ne_zero hBundle.padic.pack.hp.ne_zero
      (Nat.ne_of_gt (Nat.succ_le_iff.mp (branchA_padicValNat_s_ge_one hBundle)))
  have hGN_cast_ne : (DkMath.CosmicFormulaBinom.GN p (z - y) y : R) ≠ 0 := by
    intro hzero
    apply hGN_mod_ne_zero
    rw [(ZMod.val_eq_zero _).2 hzero]
    norm_num [Nat.padicValNat_def]
  obtain ⟨U, hU_unit, hfactor⟩ := branchA_local_GN_eq_distinguished_mul_unit hBundle hk hLift
  rcases hU_unit with ⟨u, rfl⟩
  have hδ_ne : δ ≠ 0 := by
    intro hδ_zero
    have hδ_eq : ((z : R) - hLift.ω_k * (y : R)) = 0 := by
      simpa [R] using hδ_zero
    have hzero : (DkMath.CosmicFormulaBinom.GN p (z - y) y : R) = 0 := by
      rw [hfactor, hδ_eq, zero_mul]
    apply hGN_cast_ne
    exact hzero
  have hδ_val_ne : δ.val ≠ 0 := by
    intro hval_zero
    exact hδ_ne ((ZMod.val_eq_zero _).1 hval_zero)
  have hu_val_ne : (u : R).val ≠ 0 := by
    intro hval_zero
    exact u.ne_zero ((ZMod.val_eq_zero _).1 hval_zero)
  have hu_coprime_qk : Nat.Coprime (u : R).val (q ^ k) := ZMod.val_coe_unit_coprime u
  have hu_coprime_q : Nat.Coprime (u : R).val q := by
    rw [Nat.coprime_pow_right_iff hk] at hu_coprime_qk
    exact hu_coprime_qk
  have hu_not_dvd : ¬ q ∣ (u : R).val := by
    exact (Nat.Prime.coprime_iff_not_dvd hBundle.witness.hqprime).1 hu_coprime_q.symm
  have hu_padic_zero : padicValNat q (u : R).val = 0 := by
    simpa only [Nat.padicValNat_def] using multiplicity_eq_zero_of_not_dvd hu_not_dvd
  have hδ_val_lt_k : padicValNat q δ.val < k := by
    by_contra hge
    have hqk_dvd : q ^ k ∣ δ.val := by
      exact (multiplicity_dvd_iff_le (p := q) (a := δ.val) (n := k) hδ_val_ne).2
        (by simpa only [Nat.padicValNat_def] using (not_lt.mp hge))
    have hqk_le : q ^ k ≤ δ.val := by
      exact Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr hδ_val_ne) hqk_dvd
    exact (not_le_of_gt (ZMod.val_lt δ)) hqk_le
  have hprod_ne : δ.val * (u : R).val ≠ 0 := Nat.mul_ne_zero hδ_val_ne hu_val_ne
  have hprod_lt_k : padicValNat q (δ.val * (u : R).val) < k := by
    rw [Nat.padicValNat_def, Nat.multiplicity_mul hδ_val_ne hu_val_ne]
    have huMult : multiplicity q (u : R).val = 0 := by
      simpa only [Nat.padicValNat_def] using hu_padic_zero
    rw [huMult, Nat.add_zero]
    simpa only [Nat.padicValNat_def] using hδ_val_lt_k
  have hprod_mod :
      padicValNat q ((δ.val * (u : R).val) % q ^ k) = padicValNat q (δ.val * (u : R).val) := by
    exact branchA_padicValNat_mod_pow_eq hBundle.witness.hqprime hprod_ne hprod_lt_k
  have hGN_val_eq_prod :
      ((DkMath.CosmicFormulaBinom.GN p (z - y) y : R).val) = (δ.val * (u : R).val) % q ^ k := by
    simpa [ZMod.val_mul] using congrArg ZMod.val hfactor
  have hprod_padic :
      padicValNat q (δ.val * (u : R).val) = p * padicValNat q s := by
    rw [← hprod_mod, ← hGN_val_eq_prod]
    exact hGN_mod
  calc
    padicValNat q δ.val = padicValNat q δ.val + padicValNat q (u : R).val := by
      rw [hu_padic_zero, Nat.add_zero]
    _ = padicValNat q (δ.val * (u : R).val) := by
      symm
      simpa only [Nat.padicValNat_def] using Nat.multiplicity_mul hδ_val_ne hu_val_ne
    _ = p * padicValNat q s := hprod_padic

/-!
### Witness source → Contradiction adapter

`BranchAContradictionWithWitnessSourceTarget` は witness `q` の構造的性質を
個々の引数として受け取る。これを `RestoreWitnessProperties` structure 経由で
`PrimeGe5BranchAPrimitiveRestoreContradictionTarget` に変換する thin adapter。
-/

/--
`BranchAContradictionWithWitnessSourceTarget` から
`PrimeGe5BranchAPrimitiveRestoreContradictionTarget` への thin adapter。

witness `q` の個別引数は `RestoreWitnessProperties` の各 field に対応する。
-/
theorem primeGe5BranchAPrimitiveRestoreContradiction_of_witnessSource
    (hSource : BranchAContradictionWithWitnessSourceTarget) :
    PrimeGe5BranchAPrimitiveRestoreContradictionTarget := by
  intro p x y z t s hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    q hqprime hqs hqt hcop_qy hq_ne_p hData
  exact hSource hpack hp_dvd_gap hgap hsGN hsx
    hcop_ts hcop_ty hcop_sy hp_not_dvd_s hp_not_dvd_t hWieferich
    hqprime hqs hqt hcop_qy hq_ne_p
    hData.hq_dvd_x hData.hq_not_dvd_y hData.hq_not_dvd_z
    hData.hq_not_dvd_gap hData.hq_cong hData.hqp_dvd_GN

end DkMath.FLT
