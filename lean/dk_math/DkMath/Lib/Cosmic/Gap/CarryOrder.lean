/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.Gap.PascalTail
import Mathlib.Data.Finset.Max

#print "file: DkMath.Lib.Cosmic.Gap.CarryOrder"

/-!
# GTail の消失次数を桁上がりだけから計算する

定義の計算部分では多項式も二項係数も生成しない。r ≤ d、s > 0 の下で
法 p^s に残る最初の列を有限探索し、重複度との一致を Kummer の定理で証明する。
-/
namespace DkMath.Lib.Cosmic.Gap
open Polynomial DkMath.CosmicFormula DkMath.Lib.NumberTheory
variable {p d r s k : ℕ}

/-- k と d-k の p 進加算で桁境界を越える回数。使用域は p が素数、k ≤ d。 -/
def pascalCarries (p d k : ℕ) : ℕ :=
  ((Finset.Ico 1 (Nat.log p d + 1)).filter
    fun i => p ^ i ≤ k % p ^ i + (d - k) % p ^ i).card

theorem pascalCarries_eq (hp : p.Prime) (hk : k ≤ d) :
    pascalCarries p d k = padicValNat p (d.choose k) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact (multiplicity_choose (p := p) hk (Nat.lt_succ_self _)).symm

/-- r 以降の列のうち、精度 s で観測できる候補。 -/
def survivingColumns (p d r s : ℕ) : Finset ℕ :=
  (Finset.Icc r d).filter fun k => pascalCarries p d k < s

theorem mem_survivingColumns (hp : p.Prime) :
    k ∈ survivingColumns p d r s ↔ r ≤ k ∧ k ≤ d ∧ ¬ p ^ s ∣ d.choose k := by
  rw [survivingColumns, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hk => ?_
  rw [pascalCarries_eq hp hk, ← padicValNat_le_iff_dvd hp (Nat.choose_ne_zero hk), not_le]

theorem survivingColumns_nonempty (hp : p.Prime) (hr : r ≤ d) (hs : 0 < s) :
    (survivingColumns p d r s).Nonempty :=
  ⟨d, (mem_survivingColumns hp).mpr ⟨hr, le_rfl, by
    rw [Nat.choose_self]
    exact Nat.not_dvd_of_pos_of_lt Nat.one_pos (one_lt_pow₀ hp.one_lt hs.ne')⟩⟩

/-- 添字を r だけ戻して正規化された多項式の次数を返す。 -/
def carryOrder (hp : p.Prime) (hr : r ≤ d) (hs : 0 < s) : ℕ :=
  (survivingColumns p d r s).min' (survivingColumns_nonempty hp hr hs) - r

theorem tail_order_eq_carryOrder (hp : p.Prime) (hr : r ≤ d) (hs : 0 < s)
    {u : ZMod (p ^ s)} (hu : IsUnit u) :
    rootMultiplicity 0 (GTail d r X (C u)) = carryOrder hp hr hs := by
  have h := survivingColumns_nonempty hp hr hs
  obtain ⟨hlo, hhi, hn⟩ := (mem_survivingColumns hp).mp (Finset.min'_mem _ h)
  refine tail_order_of_first hu hlo hhi ?_ hn
  intro i hi hij
  by_contra hc
  exact hij.not_ge (Finset.min'_le _ i ((mem_survivingColumns hp).mpr
    ⟨hi, hij.le.trans hhi, hc⟩))

/-- 初区間では有限探索の結果が倍数への切り上げに一致する。 -/
theorem carryOrder_initial (hp : p.Prime) (hd : 0 < d) (hs : 0 < s)
    (hr : 0 < r) (hrd : r ≤ p ^ padicValNat p d) :
    carryOrder hp (hrd.trans (pow_padicValNat_le hp hd)) hs =
      nextMultiple (spacing p d s) r - r := by
  rw [← tail_order_eq_carryOrder hp _ hs (u := 1) isUnit_one,
    tail_order_initial hp hd hs hr hrd isUnit_one]

end DkMath.Lib.Cosmic.Gap
