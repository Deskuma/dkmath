/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticPacking

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

open DkMath.Lib.Gap

variable {w : ℕ → ℕ}

/-- Positive coefficient after reflecting the output block. -/
def weightCoeff (T : Triple) (p : ℕ) :=
  if p ∈ T.a.primeFactors then coeff T.a p
  else if p ∈ T.b.primeFactors then coeff T.b p else coeff T.c p

/-- The finite sumset on any subcollection of prime channels. -/
def sums (T : Triple) (w : ℕ → ℕ) (s : Finset ℕ) : Finset ℕ :=
  (s.pi (fun p => Finset.range (w p + 1))).image fun x =>
    ∑ p ∈ s, weightCoeff T p * (if hp : p ∈ s then x p hp else 0)

theorem mem_sums {s : Finset ℕ} {u : ℕ} :
    u ∈ sums T w s ↔ ∃ z : ℕ → ℕ, (∀ p, z p ≤ w p) ∧
      ∑ p ∈ s, weightCoeff T p * z p = u := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    refine ⟨fun p => if hp : p ∈ s then x p hp else 0,?_,rfl⟩
    intro p
    dsimp only
    split
    · rename_i hp
      exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_pi.mp hx p hp))
    exact Nat.zero_le _
  · rintro ⟨z,hz,rfl⟩
    refine Finset.mem_image.mpr ⟨fun p _ => z p,Finset.mem_pi.mpr
      (fun p _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hz p))),?_⟩
    exact Finset.sum_congr rfl fun p hp => by simp [hp]

private theorem blocks_sum (T : Triple) (z : ℕ → ℕ) :
    ∑ p ∈ channels T, weightCoeff T p * z p = spanCost T z := by
  have ab := T.hcop.disjoint_primeFactors
  have ac := T.coprime_a_c.disjoint_primeFactors
  have bc := T.coprime_b_c.disjoint_primeFactors
  rw [channels,Finset.sum_union (Finset.disjoint_union_left.mpr ⟨ac,bc⟩),
    Finset.sum_union ab,spanCost]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun p hp => by simp only [weightCoeff,hp,↓reduceIte]
    · exact Finset.sum_congr rfl fun p hp => by
        simp only [weightCoeff,hp,Finset.disjoint_left.mp ab.symm hp,↓reduceIte]
  · exact Finset.sum_congr rfl fun p hp => by
      simp only [weightCoeff,Finset.disjoint_left.mp ac.symm hp,
        Finset.disjoint_left.mp bc.symm hp,↓reduceIte]

private def reflect (T : Triple) (w : ℕ → ℕ) (x : ℕ → ℤ) (p : ℕ) :=
  if p ∈ T.c.primeFactors then (w p : ℤ) - x p else x p

private theorem reflection (T : Triple) (w z : ℕ → ℕ) :
    defect T (reflect T w (fun p => z p)) =
      ((∑ p ∈ channels T, weightCoeff T p * z p : ℕ) : ℤ) - cost w T.c := by
  have he (n : ℕ) (hs : Disjoint n.primeFactors T.c.primeFactors) :
      deriv (reflect T w (fun p => z p)) n = cost z n := by
    rw [deriv,cost,Nat.cast_sum]
    exact Finset.sum_congr rfl fun p hp => by
      simp only [reflect,Finset.disjoint_left.mp hs hp,↓reduceIte,Nat.cast_mul]
  have hc : deriv (reflect T w (fun p => z p)) T.c = (cost w T.c : ℤ) - cost z T.c := by
    rw [deriv,cost,cost,Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p hp => by
      simp only [reflect,hp,↓reduceIte,Nat.cast_mul,mul_sub]
  rw [defect,he _ T.coprime_a_c.disjoint_primeFactors,
    he _ T.coprime_b_c.disjoint_primeFactors,hc,blocks_sum,spanCost]
  push_cast
  ring

/-- The equality describes the entire defect image, including both endpoints. -/
theorem defect_image {u : ℕ} :
    u ∈ sums T w (channels T) ↔ ∃ η : ℕ → ℤ, (∀ p, 0 ≤ η p ∧ η p ≤ w p) ∧
      defect T η = (u : ℤ) - cost w T.c := by
  rw [mem_sums]
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨reflect T w (fun p => z p),?_,reflection ..⟩
    intro p
    have := hz p
    simp only [reflect]
    split <;> omega
  · rintro ⟨η,hη,he⟩
    let z := fun p => (reflect T w η p).toNat
    have hz (p : ℕ) : z p ≤ w p ∧ reflect T w (fun p => z p) p = η p := by
      have := hη p
      simp only [reflect,z]
      split_ifs <;> omega
    refine ⟨z,fun p => (hz p).1,?_⟩
    have hh := reflection T w z
    rw [show reflect T w (fun p => z p) = η from funext fun p => (hz p).2,he] at hh
    exact_mod_cast (sub_left_inj.mp hh).symm

def slots (T : Triple) (w : ℕ → ℕ) :=
  (Finset.range (spanCost T w / stride T + 1)).image (fun i => stride T * i)

theorem sums_slots (ha : 0 < T.a) (hb : 0 < T.b) :
    sums T w (channels T) ⊆ slots T w := by
  intro u hu
  obtain ⟨η,hη,he⟩ := defect_image.mp hu
  obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp (defect_slots ha hb hη)
  rw [he] at hi'
  exact Finset.mem_image.mpr ⟨i,hi,by exact_mod_cast sub_left_inj.mp hi'⟩

theorem sum_endpoints (ha : 0 < T.a) (hb : 0 < T.b) (w : ℕ → ℕ) :
    0 ∈ sums T w (channels T) ∧ spanCost T w ∈ sums T w (channels T) ∧
      stride T ∣ spanCost T w := by
  have h := (mem_sums (T := T) (w := w) (s := channels T)).mpr
    ⟨w,fun _ => le_rfl,blocks_sum ..⟩
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (sums_slots ha hb h)
  exact ⟨mem_sums.mpr ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp⟩,h,k,hk.symm⟩

def holeGap (ha : 0 < T.a) (hb : 0 < T.b) (w : ℕ → ℕ) :
    GapStructure (sums T w (channels T)).card (spanCost T w / stride T + 1) where
  gap := (slots T w \ sums T w (channels T)).card
  gap_nonneg := Nat.zero_le _
  balance := by
    have hd : 0 < stride T := Nat.gcd_pos_of_pos_right _ (block_pos (by rw [← T.hsum];omega))
    rw [add_comm,Finset.card_sdiff_add_card_eq_card (sums_slots ha hb),slots,
      Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h),
      Finset.card_range]

theorem short_of_sums (ha : 0 < T.a) (hb : 0 < T.b) (hs : separated T w)
    {H : ℕ} (hH : ∀ p ∈ channels T, w p ≤ H)
    (hv : (sums T w (channels T)).card < ∏ p ∈ channels T, (w p + 1)) : Short T H := by
  apply rectangle_cover ha hb hs hH (Y := (sums T w (channels T)).image
    (fun u : ℕ => (u : ℤ) - cost w T.c)) _ (lt_of_le_of_lt Finset.card_image_le hv)
  intro η hη
  have hz : -(cost w T.c : ℤ) ≤ defect T η := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (defect_slots ha hb hη)
    rw [← hi]
    have : (0 : ℤ) ≤ stride T * (i : ℤ) := by positivity
    omega
  have he : defect T η = ((defect T η + cost w T.c).toNat : ℤ) - cost w T.c := by omega
  exact Finset.mem_image.mpr ⟨_,defect_image.mpr ⟨η,hη,he⟩,he.symm⟩

theorem short_of_holes (ha : 0 < T.a) (hb : 0 < T.b) (hs : separated T w)
    {H : ℕ} (hH : ∀ p ∈ channels T, w p ≤ H)
    (hv : spanCost T w / stride T + 1 <
      (∏ p ∈ channels T, (w p + 1)) + (holeGap ha hb w).gap) : Short T H := by
  apply short_of_sums ha hb hs hH
  have := (holeGap ha hb w).balance
  omega

end DkMath.ABC.Arithmetic
