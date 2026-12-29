/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.Gap.Hasse
import DkMath.Lib.Cosmic.GTailPascal
import DkMath.Lib.Cosmic.CoreNested
import DkMath.Lib.NumberTheory.PascalInitial
import Mathlib.Data.ZMod.Basic

#print "file: DkMath.Lib.Cosmic.Gap.PascalTail"

/-!
# 法 p^s での GTail の消失次数

Pascal 行で切断位置 r から最初に残る列を j とすると、正規化後の次数は j-r。
ZMod (p^s) は一般に零因子を持つため、積の次数の加法性を仮定しない。
-/
noncomputable section
namespace DkMath.Lib.Cosmic.Gap
open Polynomial DkMath.CosmicFormula DkMath.Lib.NumberTheory

variable {d r j p s : ℕ}

/-- 単元を基点にすると、Hasse 微分が消える条件は Pascal 係数の可除性に等しい。 -/
theorem hasse_gap_zero_iff {m : ℕ} {u : ZMod m} (hu : IsUnit u) (d j : ℕ) :
    (hasseDeriv j (gap d)).eval u = 0 ↔ m ∣ d.choose j := by
  rw [hasse_gap, eval_mul, eval_C, eval_gap, ← ZMod.natCast_eq_zero_iff]
  simpa only [zero_mul] using
    (hu.pow (d - j)).mul_left_inj (b := (d.choose j : ZMod m)) (c := 0)

/-- 先頭から j 番の直前まで消えれば、X^(j-r) が括り出せる。 -/
theorem tail_shift {R : Type*} [CommRing R] [CharP R p] (u : R)
    (hrj : r ≤ j) (hjd : j ≤ d)
    (hz : ∀ i, r ≤ i → i < j → p ∣ d.choose i) :
    GTail d r X (C u) = X ^ (j - r) * GTail d j X (C u) := by
  rw [GTail_split_at d r j _ _ hrj hjd]
  refine (congrArg (· + _) (Finset.sum_eq_zero ?_)).trans (zero_add _)
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h := (CharP.cast_eq_zero_iff R p (d.choose (r + i))).mpr (hz _ (by omega) (by omega))
  rw [← map_natCast C, h, map_zero, zero_mul, zero_mul]

theorem tail_head {R : Type*} [CommRing R] (d r : ℕ) (u : R) :
    (GTail d r X (C u)).eval 0 = (hasseDeriv r (gap d)).eval u := by
  rw [hasse_gap, eval_mul, eval_C, eval_gap, ← GTail_eval_zero]
  simp only [GTail, eval_finsetSum, eval_mul, eval_natCast, eval_pow, eval_X, eval_C]

/-- 任意の法、任意の切断で利用できる最初の非零列による重複度の証明書。 -/
theorem tail_order_of_first {m : ℕ} {u : ZMod m} (hu : IsUnit u)
    (hrj : r ≤ j) (hjd : j ≤ d) (hz : ∀ i, r ≤ i → i < j → m ∣ d.choose i)
    (hne : ¬ m ∣ d.choose j) :
    rootMultiplicity 0 (GTail d r X (C u)) = j - r := by
  have h : (GTail d j X (C u)).eval 0 ≠ 0 := by
    rw [tail_head, Ne, hasse_gap_zero_iff hu]
    exact hne
  rw [tail_shift u hrj hjd hz]
  simpa only [map_zero, sub_zero] using order_of_factor h (j - r)

/-- r 以上で最初の b の倍数。使用域は b,r > 0。 -/
def nextMultiple (b r : ℕ) := ((r - 1) / b + 1) * b

theorem nextMultiple_spec {b : ℕ} (hb : 0 < b) (hr : 0 < r) :
    r ≤ nextMultiple b r ∧ b ∣ nextMultiple b r ∧
      ∀ i, r ≤ i → b ∣ i → nextMultiple b r ≤ i := by
  unfold nextMultiple
  refine ⟨?_, dvd_mul_left _ _, ?_⟩
  · have h := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self ((r - 1) / b))
    rw [Nat.succ_eq_add_one] at h
    omega
  · rintro _ hi ⟨k, rfl⟩
    rw [mul_comm b k] at hi ⊢
    exact Nat.mul_le_mul_right b ((Nat.div_lt_iff_lt_mul hb).mpr (by omega))

/-- 精度 s での初区間の生存間隔。自然数の引き算なので高精度では 1。 -/
def spacing (p d s : ℕ) := p ^ (padicValNat p d + 1 - s)

theorem spacing_dvd (hs : 0 < s) : spacing p d s ∣ p ^ padicValNat p d :=
  pow_dvd_pow p (by omega)

theorem tail_order_initial (hp : p.Prime) (hd : 0 < d) (hs : 0 < s)
    (hr : 0 < r) (hrd : r ≤ p ^ padicValNat p d)
    {u : ZMod (p ^ s)} (hu : IsUnit u) :
    rootMultiplicity 0 (GTail d r X (C u)) = nextMultiple (spacing p d s) r - r := by
  obtain ⟨hlo, hm, hmin⟩ := nextMultiple_spec
    (show 0 < spacing p d s from pow_pos hp.pos _) hr
  have hhi := hmin _ hrd (spacing_dvd hs)
  refine tail_order_of_first hu hlo (hhi.trans (pow_padicValNat_le hp hd)) ?_
    ((choose_visible_iff hp hd (hr.trans_le hlo) hhi).mpr hm)
  intro i hi hij
  by_contra h
  exact hij.not_ge (hmin i hi ((choose_visible_iff hp hd (hr.trans_le hi)
    (hij.le.trans hhi)).mp h))

theorem gn_order (hp : p.Prime) (hd : 0 < d) (hs : 0 < s)
    {u : ZMod (p ^ s)} (hu : IsUnit u) :
    rootMultiplicity 0 (GTail d 1 X (C u)) = spacing p d s - 1 := by
  simpa only [nextMultiple, Nat.sub_self, Nat.zero_div, zero_add, one_mul] using
    tail_order_initial hp hd hs Nat.one_pos (Nat.one_le_pow _ _ hp.pos) hu

/-- 正規化で添字が r 個ずれ、残った係数はそのまま Hasse 微分値になる。 -/
theorem tail_coeff {R : Type*} [CommRing R] (u : R) (d r k : ℕ) (hk : r + k ≤ d) :
    (GTail d r X (C u)).coeff k = (hasseDeriv (r + k) (gap d)).eval u := by
  induction k generalizing r with
  | zero => rw [coeff_zero_eq_eval_zero, tail_head, add_zero]
  | succ k ih =>
    rw [GTail_rec d r _ _ (by omega), coeff_add, ← map_natCast C, ← map_pow,
      ← map_mul, coeff_C, ite_eq_right (Nat.succ_ne_zero k), zero_add, coeff_X_mul,
      ih (r + 1) (by omega), show r + 1 + k = r + (k + 1) by omega]

theorem tail_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (u : R) (hr : r ≤ d) :
    GTail d r X (C u) ≠ 0 := by
  have h := tail_coeff u d r (d - r) (by omega)
  rw [Nat.add_sub_of_le hr, hasse_gap_top, eval_one] at h
  intro hz
  rw [hz, coeff_zero] at h
  exact zero_ne_one h

theorem powerCore_order (hp : p.Prime) (hd : 0 < d) (hs : 0 < s)
    {u : ZMod (p ^ s)} (hu : IsUnit u) :
    rootMultiplicity 0 (powerCore d (C u) X) = spacing p d s := by
  have hb : 0 < spacing p d s := pow_pos hp.pos _
  have hnt : Nontrivial (ZMod (p ^ s)) := ZMod.nontrivial_iff.mpr (ne_of_gt (one_lt_pow₀ hp.one_lt hs.ne'))
  have h := rootMultiplicity_mul_X_sub_C_pow (a := 0) (n := 1) (tail_ne_zero u (r := 1) hd)
  rw [map_zero, sub_zero, pow_one, gn_order hp hd hs hu, Nat.sub_add_cancel hb] at h
  rw [powerCore_eq_gtail_one, mul_comm]
  exact h

/-- 初区間の外でも、任意の法 m > 1 に対して最初の非零列が次数を決める。
末項の係数は 1 なので、探索は d で必ず停止する。 -/
theorem tail_order_iff_first {m : ℕ} (hm : 1 < m) {u : ZMod m} (hu : IsUnit u)
    (hr : r ≤ d) (k : ℕ) :
    rootMultiplicity 0 (GTail d r X (C u)) = k ↔
      r + k ≤ d ∧ ¬ m ∣ d.choose (r + k) ∧
        ∀ i, r ≤ i → i < r + k → m ∣ d.choose i := by
  constructor
  · intro h
    have hex : ∃ j, r ≤ j ∧ j ≤ d ∧ ¬ m ∣ d.choose j :=
      ⟨d, hr, le_rfl, by rw [Nat.choose_self]; exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hm⟩
    obtain ⟨hl, hh, hn⟩ := Nat.find_spec hex
    have hz (i : ℕ) (hi : r ≤ i) (hi' : i < Nat.find hex) : m ∣ d.choose i := by
      by_contra hc
      exact hi'.not_ge (Nat.find_min' hex ⟨hi, hi'.le.trans hh, hc⟩)
    rw [tail_order_of_first hu hl hh hz hn] at h
    rw [← h, Nat.add_sub_of_le hl]
    exact ⟨hh, hn, hz⟩
  · rintro ⟨hh, hn, hz⟩
    simpa using tail_order_of_first hu (Nat.le_add_right r k) hh hz hn

/-- 素数冪行の場合、初区間が行全体を覆う。 -/
theorem tail_order_prime_pow (hp : p.Prime) (n : ℕ) (hs : 0 < s)
    (hr : 0 < r) (hrd : r ≤ p ^ n) {u : ZMod (p ^ s)} (hu : IsUnit u) :
    rootMultiplicity 0 (GTail (p ^ n) r X (C u)) =
      nextMultiple (p ^ (n + 1 - s)) r - r := by
  let : Fact p.Prime := ⟨hp⟩
  have hval : padicValNat p (p ^ n) = n := by
    rw [Nat.padicValNat_def]
    exact multiplicity_base_pow hp.one_lt n
  simpa only [spacing, hval] using
    tail_order_initial hp (pow_pos hp.pos n) hs hr (by simpa [hval] using hrd) hu

end DkMath.Lib.Cosmic.Gap
