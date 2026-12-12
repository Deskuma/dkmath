/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticAddress
import DkMath.ABC.ArithmeticSlope

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

/-! A rectangle with at most one free pivot per block. Thin coordinates
force equality, even in a fibre with nonzero defect. -/

def cost (w : ℕ → ℕ) (n : ℕ) := ∑ p ∈ n.primeFactors, coeff n p * w p

def spanCost (T : Triple) (w : ℕ → ℕ) := cost w T.a + cost w T.b + cost w T.c

def stride (T : Triple) := gcd3 (block T.a) (block T.b) (block T.c)

def onePivot (T : Triple) (w : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ i : ℕ, ∀ p ∈ n.primeFactors, p ≠ i → w p < modulus T p

def pinned (T : Triple) (w : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ p ∈ n.primeFactors, w p < modulus T p) ∨ cost w n < J T * n ∨ n = 1

def separated (T : Triple) (w : ℕ → ℕ) : Prop :=
  onePivot T w T.a ∧ onePivot T w T.b ∧ onePivot T w T.c ∧
    (pinned T w T.a ∨ pinned T w T.b ∨ pinned T w T.c)

def Short (T : Triple) (H : ℕ) : Prop :=
  ∃ ξ, Supported T ξ ∧ defect T ξ = 0 ∧ W T ξ ≠ 0 ∧ height T ξ ≤ H

variable {w : ℕ → ℕ} {n : ℕ}

theorem eval_cost (h : ∀ p ∈ n.primeFactors, (ξ p).natAbs ≤ w p) :
    (deriv ξ n).natAbs ≤ cost w n := by
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro p hp
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (h p hp)

private theorem pin_zero {t : ℤ} (hn : 0 < n) (hs : n.primeFactors ⊆ channels T)
    (hd : (J T : ℤ) ∣ t) (he : deriv ξ n = t * n) (hw : ∀ p ∈ channels T, (ξ p).natAbs ≤ w p)
    (hz : ∀ p ∈ channels T, w p < modulus T p → ξ p = 0)
    (hp : pinned T w n) : t = 0 := by
  have aux : deriv ξ n = 0 → t = 0 := by
    rw [he]
    exact fun hh => (mul_eq_zero.mp hh).resolve_right (by positivity)
  rcases hp with h|h|rfl
  · apply aux
    exact Finset.sum_eq_zero fun p hq => by rw [hz _ (hs hq) (h _ hq), mul_zero]
  · by_contra ht
    have hh := eval_cost (ξ := ξ) (n := n) (w := w) (fun p hq => hw p (hs hq))
    rw [he,Int.natAbs_mul,Int.natAbs_natCast] at hh
    exact h.not_ge ((Nat.mul_le_mul_right n (Nat.le_of_dvd
      (Int.natAbs_pos.mpr ht) (Int.natCast_dvd.mp hd))).trans hh)
  · exact aux (deriv_one _)

private theorem pivot_zero (hs : n.primeFactors ⊆ channels T) (he : deriv ξ n = 0)
    (hz : ∀ p ∈ channels T, w p < modulus T p → ξ p = 0)
    (hp : onePivot T w n) : ∀ p ∈ n.primeFactors, ξ p = 0 := by
  obtain ⟨i,hi⟩ := hp
  intro p hq
  by_cases heq : p = i
  · subst i
    unfold deriv at he
    rw [Finset.sum_eq_single_of_mem p hq (by
      intro q hq' hne
      rw [hz q (hs hq') (hi q hq' hne),mul_zero])] at he
    have hf := hq
    rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hf
    have hc : coeff n p ≠ 0 := by
      intro h
      have e := coeff_mul_prime n p
      rw [h,zero_mul] at e
      exact mul_ne_zero (Nat.mem_primeFactors.mp hq).2.2 hf e.symm
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hc)
  exact hz p (hs hq) (hi p hq heq)

/-- No nonzero difference in this rectangle lies in the degenerate lattice. -/
theorem separated_zero (ha : 0 < T.a) (hb : 0 < T.b) (hs : separated T w)
    (hx : Supported T ξ) (hw : ∀ p ∈ channels T, (ξ p).natAbs ≤ w p)
    (h : defect T ξ = 0) (hW : W T ξ = 0) : ξ = 0 := by
  obtain ⟨t,ht⟩ := (common_slope h).mp hW
  have hd := (slopes ha hb t).mpr ⟨ξ,hx,ht⟩
  obtain ⟨ea,eb,ec⟩ := ht
  have sa : T.a.primeFactors ⊆ channels T := fun _ hp =>
    Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl hp)))
  have sb : T.b.primeFactors ⊆ channels T := fun _ hp =>
    Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr hp)))
  have sc : T.c.primeFactors ⊆ channels T := fun _ hp => Finset.mem_union.mpr (.inr hp)
  have hz : ∀ p ∈ channels T, w p < modulus T p → ξ p = 0 := by
    intro p hp hl
    have hm := (address_dvd ha hb h hp).mp (by simp [address,hW])
    by_contra hn
    exact hl.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hm).trans (hw p hp))
  obtain ⟨pa,pb,pc,hh⟩ := hs
  have ht : t = 0 := by
    rcases hh with hh|hh|hh
    · exact pin_zero ha sa hd ea hw hz hh
    · exact pin_zero hb sb hd eb hw hz hh
    · exact pin_zero (by rw [← T.hsum];omega) sc hd ec hw hz hh
  simp only [ht,zero_mul] at ea eb ec
  funext p
  by_cases hp : p ∈ channels T
  · simp only [channels,Finset.mem_union] at hp
    rcases hp with (hp|hp)|hp
    · exact pivot_zero sa ea hz pa p hp
    · exact pivot_zero sb eb hz pb p hp
    · exact pivot_zero sc ec hz pc p hp
  exact hx p hp

theorem defect_slots (ha : 0 < T.a) (hb : 0 < T.b)
    (hw : ∀ p, 0 ≤ ξ p ∧ ξ p ≤ w p) :
    defect T ξ ∈ (Finset.range (spanCost T w / stride T + 1)).image
      (fun i : ℕ => (stride T : ℤ) * i - cost w T.c) := by
  have he (n : ℕ) : 0 ≤ deriv ξ n ∧ deriv ξ n ≤ cost w n := by
    rw [deriv,cost,Nat.cast_sum]
    exact ⟨Finset.sum_nonneg fun p _ => mul_nonneg (Int.natCast_nonneg _) (hw p).1,
      Finset.sum_le_sum fun p _ => by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (hw p).2 (Int.natCast_nonneg _)⟩
  have hd (n : ℕ) (hn : stride T ∣ block n) (η : ℕ → ℤ) :
      (stride T : ℤ) ∣ deriv η n :=
    (Int.natCast_dvd_natCast.mpr hn).trans (block_dvd η n)
  have hc : stride T ∣ block T.c := Nat.gcd_dvd_right ..
  have hd' := hd T.c hc (fun p => w p)
  have hcost : deriv (fun p => w p) T.c = cost w T.c := by simp [deriv,cost]
  rw [hcost] at hd'
  have hdv : (stride T : ℤ) ∣ defect T ξ + cost w T.c :=
    dvd_add (dvd_sub (dvd_add
      (hd T.a ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)) ξ)
      (hd T.b ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)) ξ))
      (hd T.c hc ξ)) hd'
  have hp : 0 < stride T := Nat.gcd_pos_of_pos_right _
    (block_pos (by rw [← T.hsum]; omega))
  obtain ⟨k,hk⟩ := hdv
  have e1 := he T.a
  have e2 := he T.b
  have e3 := he T.c
  unfold defect at hk
  have hk0 : 0 ≤ k := nonneg_of_mul_nonneg_right (by rw [← hk];omega)
    (by exact_mod_cast hp : (0 : ℤ) < stride T)
  apply Finset.mem_image.mpr
  refine ⟨k.toNat,Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),?_⟩
  · rw [Nat.le_div_iff_mul_le hp,mul_comm]
    zify
    rw [Int.toNat_of_nonneg hk0,← hk,spanCost]
    omega
  · rw [Int.toNat_of_nonneg hk0,← hk,add_sub_cancel_right]
    rfl

/-- Any certified finite cover of the defect image suffices for the collision. -/
theorem rectangle_cover (ha : 0 < T.a) (hb : 0 < T.b) (hs : separated T w)
    {H : ℕ} (hH : ∀ p ∈ channels T, w p ≤ H)
    {Y : Finset ℤ} (cover : ∀ η : ℕ → ℤ, (∀ p, 0 ≤ η p ∧ η p ≤ w p) → defect T η ∈ Y)
    (hsize : Y.card < ∏ p ∈ channels T, (w p + 1)) : Short T H := by
  let X := (channels T).pi (fun p => Finset.range (w p + 1))
  let v := fun (x : ∀ p ∈ channels T, ℕ) (p : ℕ) =>
    if hp : p ∈ channels T then (x p hp : ℤ) else 0
  have hv : ∀ x ∈ X, ∀ p, 0 ≤ v x p ∧ v x p ≤ w p := by
    intro x hx p
    by_cases hp : p ∈ channels T
    · have he := Finset.mem_range.mp (Finset.mem_pi.mp hx p hp)
      simp [v,hp,show x p hp ≤ w p by omega]
    simp [v,hp]
  have hc : Y.card < X.card := by
    simpa [X,Finset.card_pi] using hsize
  obtain ⟨x,hx,y,hy,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun x => defect T (v x)) (fun x hx => cover _ (hv x hx))
  have hw : ∀ p ∈ channels T, ((v x - v y) p).natAbs ≤ w p := by
    intro p _
    rw [Pi.sub_apply]
    have := hv x hx p
    have := hv y hy p
    omega
  have hsupp : Supported T (v x - v y) := fun p hp => by simp [v,hp]
  have hd : defect T (v x - v y) = 0 := by rw [defect_sub,he,sub_self]
  refine ⟨v x - v y,hsupp,hd,?_,Finset.sup_le fun p hp => (hw p hp).trans (hH p hp)⟩
  intro hz
  have hv' := sub_eq_zero.mp (separated_zero ha hb hs hsupp hw hd hz)
  apply hne
  funext p hp
  simpa [v,hp] using congrFun hv' p

/-- A clipped box beats the exact interval count for the defect. Its
differences avoid the kernel by construction, so the collision has W ≠ 0. -/
theorem rectangle (ha : 0 < T.a) (hb : 0 < T.b) (hs : separated T w)
    {H : ℕ} (hH : ∀ p ∈ channels T, w p ≤ H)
    (hsize : spanCost T w / stride T + 1 < ∏ p ∈ channels T, (w p + 1)) : Short T H := by
  exact rectangle_cover ha hb hs hH (fun _ => defect_slots ha hb)
    (lt_of_le_of_lt Finset.card_image_le (by simpa using hsize))

end DkMath.ABC.Arithmetic
