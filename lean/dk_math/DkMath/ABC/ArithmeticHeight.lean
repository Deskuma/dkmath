/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticPacking

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

/-- Two unrestricted axes in different blocks. Orient the pair in block order. -/
def Apart (T : Triple) (i j : ℕ) : Prop :=
  (i ∈ T.a.primeFactors ∧ j ∈ T.b.primeFactors) ∨
  (i ∈ T.a.primeFactors ∧ j ∈ T.c.primeFactors) ∨
  (i ∈ T.b.primeFactors ∧ j ∈ T.c.primeFactors)

def clip (T : Triple) (i j H p : ℕ) :=
  if p = i ∨ p = j then H else min H (modulus T p - 1)

def remaining (T : Triple) (i j : ℕ) :=
  ∏ p ∈ ((channels T).erase i).erase j, modulus T p

def totalMass (T : Triple) := mass T.a + mass T.b + mass T.c

variable {i j H : ℕ}

private theorem clip_thin {p : ℕ} (hp : p ∈ channels T) (hi : p ≠ i) (hj : p ≠ j) :
    clip T i j H p < modulus T p := by
  have := (channel_prime hp).pos
  simp only [clip,hi,hj,or_self,↓reduceIte,modulus]
  split <;> omega

private theorem clip_separated (h : Apart T i j) (H : ℕ) :
    separated T (clip T i j H) := by
  have sa : T.a.primeFactors ⊆ channels T := fun _ hp =>
    Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl hp)))
  have sb : T.b.primeFactors ⊆ channels T := fun _ hp =>
    Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr hp)))
  have sc : T.c.primeFactors ⊆ channels T := fun _ hp => Finset.mem_union.mpr (.inr hp)
  have aux {n : ℕ} (s : n.primeFactors ⊆ channels T) :
      (i ∉ n.primeFactors ∨ j ∉ n.primeFactors) → onePivot T (clip T i j H) n := by
    rintro (hi|hj)
    · exact ⟨j,fun p hp he => clip_thin (s hp) (fun e => hi (e ▸ hp)) he⟩
    · exact ⟨i,fun p hp he => clip_thin (s hp) he (fun e => hj (e ▸ hp))⟩
  have pin {n : ℕ} (s : n.primeFactors ⊆ channels T) (hi : i ∉ n.primeFactors)
      (hj : j ∉ n.primeFactors) : pinned T (clip T i j H) n :=
    .inl fun p hp => clip_thin (s hp) (fun e => hi (e ▸ hp)) (fun e => hj (e ▸ hp))
  have ab := Finset.disjoint_left.mp T.hcop.disjoint_primeFactors
  have ac := Finset.disjoint_left.mp T.coprime_a_c.disjoint_primeFactors
  have bc := Finset.disjoint_left.mp T.coprime_b_c.disjoint_primeFactors
  have ba := Finset.disjoint_left.mp T.hcop.symm.disjoint_primeFactors
  have ca := Finset.disjoint_left.mp T.coprime_a_c.symm.disjoint_primeFactors
  have cb := Finset.disjoint_left.mp T.coprime_b_c.symm.disjoint_primeFactors
  rcases h with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact ⟨aux sa (.inr (ba y)),aux sb (.inl (ab x)),aux sc (.inl (ac x)),
      .inr (.inr (pin sc (ac x) (bc y)))⟩
  · exact ⟨aux sa (.inr (ca y)),aux sb (.inl (ab x)),aux sc (.inl (ac x)),
      .inr (.inl (pin sb (ab x) (cb y)))⟩
  · exact ⟨aux sa (.inl (ba x)),aux sb (.inr (cb y)),aux sc (.inl (bc x)),
      .inl (pin sa (ba x) (ca y))⟩

private theorem clip_le (T : Triple) (i j H p : ℕ) : clip T i j H p ≤ H := by
  unfold clip
  split <;> omega

private theorem clip_cost (T : Triple) (i j H : ℕ) :
    spanCost T (clip T i j H) ≤ H * totalMass T := by
  have he (n : ℕ) : cost (clip T i j H) n ≤ H * mass n := by
    rw [mass,Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => by
      rw [mul_comm H]
      exact Nat.mul_le_mul_left _ (clip_le ..)
  rw [totalMass,mul_add,mul_add]
  exact Nat.add_le_add (Nat.add_le_add (he _) (he _)) (he _)

theorem two_pivot_height (ha : 0 < T.a) (hb : 0 < T.b) (h : Apart T i j)
    (hs : totalMass T ≤ H * H) (hr : totalMass T ≤ H * remaining T i j)
    (hh : 0 < H) : Short T H := by
  apply rectangle ha hb (clip_separated h H) (fun p _ => clip_le ..)
  have e : i ∈ channels T ∧ j ∈ channels T ∧ j ≠ i := by
    simp only [channels,Finset.mem_union]
    have ab := Finset.disjoint_left.mp T.hcop.disjoint_primeFactors
    have ac := Finset.disjoint_left.mp T.coprime_a_c.disjoint_primeFactors
    have bc := Finset.disjoint_left.mp T.coprime_b_c.disjoint_primeFactors
    rcases h with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
    · exact ⟨.inl (.inl x),.inl (.inr y),fun z => ab x (z ▸ y)⟩
    · exact ⟨.inl (.inl x),.inr y,fun z => ac x (z ▸ y)⟩
    · exact ⟨.inl (.inr x),.inr y,fun z => bc x (z ▸ y)⟩
  let S := ((channels T).erase i).erase j
  let f := fun p => clip T i j H p + 1
  let V := ∏ p ∈ S, f p
  have hv : 1 ≤ V := Finset.one_le_prod fun p _ => Nat.succ_pos _
  have he : totalMass T ≤ H * V := by
    by_cases hall : ∀ p ∈ S, modulus T p ≤ H + 1
    · apply hr.trans
      apply Nat.mul_le_mul_left
      apply Finset.prod_le_prod
      intro p hp
      have := hall p hp
      unfold f clip
      split <;> omega
    · push Not at hall
      obtain ⟨p,hp,hl⟩ := hall
      have he : H ≤ f p := by unfold f clip; split <;> omega
      have hd : f p ∣ V := Finset.dvd_prod_of_mem f hp
      exact hs.trans (Nat.mul_le_mul_left H (he.trans (Nat.le_of_dvd hv hd)))
  change _ < ∏ p ∈ channels T, f p
  rw [← Finset.mul_prod_erase _ f e.1,← Finset.mul_prod_erase _ f
    (Finset.mem_erase.mpr ⟨e.2.2,e.2.1⟩),show f i = H+1 by simp [f,clip],
    show f j = H+1 by simp [f,clip]]
  change _ < (H+1)*((H+1)*V)
  have hu := (Nat.div_le_self _ (stride T)).trans ((clip_cost T i j H).trans
    (Nat.mul_le_mul_left _ he))
  nlinarith [Nat.mul_le_mul_left H hv]

end DkMath.ABC.Arithmetic
