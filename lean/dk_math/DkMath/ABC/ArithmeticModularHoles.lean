/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticDefectHoles

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

/-- Hull size in each *occupied* residue of the complementary sumset.
No enumeration of the pivot box is involved. -/
def hullCount (g Q : ℕ) (B : Finset ℕ) :=
  ∑ r ∈ B.image (fun b => b % g),
    let F := B.filter (fun b => b % g = r)
    if h : F.Nonempty then (Q + F.max' h - F.min' h) / g + 1 else 0

/-- The part inside the pivot set need only lie on a bounded progression. -/
theorem hull_bound {S B : Finset ℕ} {g Q : ℕ} (hg : 0 < g)
    (splitSum : ∀ u ∈ S, ∃ b ∈ B, ∃ a ≤ Q, g ∣ a ∧ b + a = u) :
    S.card ≤ hullCount g Q B := by
  let R := B.image (fun b => b % g)
  let F := fun r => B.filter (fun b => b % g = r)
  let Y := fun r => if h : (F r).Nonempty then
    (Finset.range ((Q + (F r).max' h - (F r).min' h) / g + 1)).image
      (fun k => (F r).min' h + g * k) else ∅
  have hsub : S ⊆ R.biUnion Y := by
    intro u hu
    obtain ⟨b,hb,a,ha,hd,rfl⟩ := splitSum u hu
    let r := b % g
    have hf : b ∈ F r := Finset.mem_filter.mpr ⟨hb,rfl⟩
    have hne : (F r).Nonempty := ⟨b,hf⟩
    have hlo := Finset.min'_le (F r) b hf
    have hhi := Finset.le_max' (F r) b hf
    have he : (F r).min' hne ≡ b [MOD g] :=
      (Finset.mem_filter.mp ((F r).min'_mem hne)).2
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hlo).mp he
    obtain ⟨l,hl⟩ := hd
    refine Finset.mem_biUnion.mpr ⟨r,Finset.mem_image.mpr ⟨b,hb,rfl⟩,?_⟩
    simp only [Y,hne,↓reduceDIte]
    refine Finset.mem_image.mpr ⟨k+l,Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),?_⟩
    · rw [Nat.le_div_iff_mul_le hg,mul_comm,mul_add]
      omega
    · rw [mul_add]
      omega
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  unfold hullCount
  refine Finset.sum_le_sum fun r hr => ?_
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hr
  have hne : (F (b%g)).Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hb,rfl⟩⟩
  simp only [Y,hne,↓reduceDIte]
  exact Finset.card_image_le.trans (by simp [F,hne])

variable {w : ℕ → ℕ}

/-- Any subcollection can serve as pivot. A common divisor is sufficient. -/
theorem modular_bound {A : Finset ℕ} (hs : A ⊆ channels T) {g : ℕ} (hg : 0 < g)
    (hd : ∀ p ∈ A, g ∣ weightCoeff T p) :
    (sums T w (channels T)).card ≤
      hullCount g (∑ p ∈ A, weightCoeff T p * w p) (sums T w (channels T \ A)) := by
  apply hull_bound hg
  intro u hu
  obtain ⟨z,hz,rfl⟩ := mem_sums.mp hu
  exact ⟨_,mem_sums.mpr ⟨z,hz,rfl⟩,∑ p ∈ A, weightCoeff T p * z p,
    Finset.sum_le_sum fun p _ => Nat.mul_le_mul_left _ (hz p),
    Finset.dvd_sum fun p hp => dvd_mul_of_dvd_left (hd p hp) _,Finset.sum_sdiff hs⟩

def pivotCount (T : Triple) (w : ℕ → ℕ) (p : ℕ) :=
  hullCount (weightCoeff T p) (weightCoeff T p * w p) (sums T w ((channels T).erase p))

theorem pivot_bound {p : ℕ} (hp : p ∈ channels T) (hg : 0 < weightCoeff T p) :
    (sums T w (channels T)).card ≤ pivotCount T w p := by
  have h := modular_bound (w := w) (Finset.singleton_subset_iff.mpr hp) hg
    (by intro q hq;rw [Finset.mem_singleton.mp hq])
  simpa only [Finset.sum_singleton,Finset.sdiff_singleton_eq_erase,pivotCount] using h

theorem pivot_short (ha : 0 < T.a) (hb : 0 < T.b) (hs : separated T w)
    {H : ℕ} (hH : ∀ q ∈ channels T, w q ≤ H)
    {p : ℕ} (hp : p ∈ channels T) (hg : 0 < weightCoeff T p)
    (h : pivotCount T w p < ∏ q ∈ channels T, (w q + 1)) : Short T H :=
  short_of_sums ha hb hs hH ((pivot_bound hp hg).trans_lt h)

/-- Keep each progression only up to the next base in its residue.
The sentinel h+1 also handles the last base and singletons. -/
def runLength (g h : ℕ) (B : Finset ℕ) (b : ℕ) : ℕ :=
  (insert (h+1) (((B.filter fun c => b < c ∧ g ∣ c-b)).image
    fun c => (c-b)/g)).min' (Finset.insert_nonempty ..)

private theorem run_iff {g h b k : ℕ} {B : Finset ℕ} (hg : 0 < g) :
    k < runLength g h B b ↔ k ≤ h ∧
      ∀ c ∈ B, b < c → g ∣ c-b → b + g*k < c := by
  unfold runLength
  rw [Finset.lt_min'_iff]
  simp only [Finset.forall_mem_insert,Finset.forall_mem_image,Finset.mem_filter,
    and_imp,Nat.lt_succ_iff]
  refine and_congr_right fun _ => ?_
  apply forall_congr'
  intro c
  apply forall_congr'
  intro _
  apply forall_congr'
  intro hbc
  apply forall_congr'
  intro hd
  rw [← Nat.mul_lt_mul_left hg,Nat.mul_div_cancel' hd]
  omega

/-- Exact cardinal without traversing the pivot coordinate. Each sum
belongs to the last admissible base at or below it, in its own residue. -/
theorem exact_pivot {p : ℕ} (hp : p ∈ channels T) (hg : 0 < weightCoeff T p) :
    (sums T w (channels T)).card =
      let B := sums T w ((channels T).erase p)
      ∑ b ∈ B, runLength (weightCoeff T p) (w p) B b := by
  let B := sums T w ((channels T).erase p)
  let g := weightCoeff T p
  let Y := fun b => (Finset.range (runLength g (w p) B b)).image (fun k => b + g*k)
  have full : sums T w (channels T) = B.biUnion Y := by
    ext u
    constructor
    · intro hu
      obtain ⟨z,hz,rfl⟩ := mem_sums.mp hu
      rw [← Finset.sum_erase_add _ _ hp]
      let b := ∑ q ∈ (channels T).erase p, weightCoeff T q * z q
      have hb : b ∈ B := mem_sums.mpr ⟨z,hz,rfl⟩
      let s := B.filter fun c => b ≤ c ∧ g ∣ c-b ∧ c ≤ b + g*z p
      have hn : s.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hb,le_rfl,by simp,by omega⟩⟩
      let c := s.max' hn
      obtain ⟨hc,hbc,hd,hc'⟩ := Finset.mem_filter.mp (s.max'_mem hn)
      change c ∈ B at hc
      change b ≤ c at hbc
      change g ∣ c-b at hd
      change c ≤ b + g*z p at hc'
      obtain ⟨l,hl⟩ := hd
      have hle : l ≤ z p := Nat.le_of_mul_le_mul_left (by omega : g*l ≤ g*z p) hg
      have he : c + g*(z p-l) = b + g*z p := by rw [Nat.mul_sub]; omega
      refine Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_image.mpr ⟨z p-l,
        Finset.mem_range.mpr ((run_iff hg).mpr ⟨(Nat.sub_le ..).trans (hz p),?_⟩),he⟩⟩
      intro d hd hcd hdiv
      rw [he]
      by_contra! hle'
      have hs : d ∈ s := Finset.mem_filter.mpr ⟨hd,by omega,
        by rw [show d-b = d-c + (c-b) by omega,hl]; exact dvd_add hdiv (dvd_mul_right ..),hle'⟩
      exact hcd.not_ge (Finset.le_max' _ _ hs)
    · intro hu
      obtain ⟨b,hb,hy⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨z,hz,rfl⟩ := mem_sums.mp hb
      refine mem_sums.mpr ⟨Function.update z p k,?_,?_⟩
      · intro q
        by_cases hq : q = p
        · subst q
          rw [Function.update_self]
          exact ((run_iff hg).mp (Finset.mem_range.mp hk)).1
        rw [Function.update_of_ne hq]
        exact hz q
      rw [← Finset.sum_erase_add _ _ hp,Function.update_self]
      exact congrArg (fun v => v + g*k) (Finset.sum_congr rfl fun q hq => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hq).1])
  have before {b c u : ℕ} (hc : c ∈ B) (hu : u ∈ Y b) (hv : u ∈ Y c) (hlt : b < c) :
      False := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hv
    have hd : g ∣ c-b := by
      rw [show c-b = g*k-g*l by omega]
      exact Nat.dvd_sub (dvd_mul_right ..) (dvd_mul_right ..)
    have := ((run_iff hg).mp (Finset.mem_range.mp hk)).2 c hc hlt hd
    change b + g*k < c at this
    omega
  have hd : (B : Set ℕ).PairwiseDisjoint Y := by
    intro b hb c hc hne
    exact Finset.disjoint_left.mpr fun _ hu hv =>
      (lt_or_gt_of_ne hne).elim (before hc hu hv) (before hb hv hu)
  rw [full,Finset.card_biUnion hd]
  exact Finset.sum_congr rfl fun b _ => by
    unfold Y
    rw [Finset.card_image_of_injective _ (fun _ _ e =>
      Nat.eq_of_mul_eq_mul_left hg (Nat.add_left_cancel e)),Finset.card_range]

end DkMath.ABC.Arithmetic
