/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.FLT.FreyHnoSmallGoodPrime
import DkMath.FLT.SmallExponents

#print "file: DkMath.FLT.FreyHnoSmallIndex"

/-!
# 小指数を既存の FLT から除く

この章の論理の向きは **既存 FLT → Source の不存在 → hno** である。
残余表現の既約性からこれらの FLT を証明する経路へ、この章を戻してはならない。
低層の Frey・Kummer・FLT5 の証明は本章を import しない。

`SmallExponents` の標準 FLT 述語を整数版へ移し、小指数の Source を排除する。
整数版同値が符号を処理するので、Source の座標に正値条件を加える必要はない。
-/

namespace DkMath.FLT.Frey.Source

open DkMath.Lib.RepresentationTheory

/-- 同じ指数の標準 FLT が成立すれば、非零整数解を持つ Source は存在しない。
原始性や向き付けを弱めず、Source の既存方程式に整数版 FLT を適用する。 -/
theorem false_of_fermatLastTheoremFor {p : ℕ} (S : Source p)
    (hFLT : FermatLastTheoremFor p) : False :=
  (fermatLastTheoremFor_iff_int.mp hFLT) S.a S.b S.c S.a_ne S.b_ne S.c_ne S.equation

/-- 完成済み FLT5/7/11/13 による小指数 Source の排除。 -/
theorem false_of_small_prime_index {p : ℕ} (S : Source p)
    (hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13) : False := by
  apply S.false_of_fermatLastTheoremFor
  apply fermatLastTheoremFor_of_small_exponent_dvd
  rcases hp with rfl | rfl | rfl | rfl <;> decide

/-- 素数指数が5以上なら、小指数の既存 FLT により残る Source は17以上。
これは Source が与えられた場合の必要条件であり、Source の存在を主張しない。 -/
theorem seventeen_le_of_five_le {p : ℕ} [Fact p.Prime] (S : Source p)
    (hp5 : 5 ≤ p) : 17 ≤ p := by
  by_contra hp17
  have hp : p.Prime := Fact.out
  interval_cases p <;> norm_num at hp <;>
    exact S.false_of_small_prime_index (by simp)

/-- 小指数の `hno`。証明は残余表現の算術ではなく Source の不存在による。 -/
theorem residual_hno_of_small_prime_index {p : ℕ} [Fact p.Prime] (S : Source p)
    (hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13) :
    ¬ ∃ L : Submodule (ZMod p) S.ResidualSpace,
      Module.finrank (ZMod p) L = 1 ∧ S.IsGaloisStable L ∧
        IsCofixedOn S.residualRepresentation L := by
  exact (S.false_of_small_prime_index hp).elim

end DkMath.FLT.Frey.Source
