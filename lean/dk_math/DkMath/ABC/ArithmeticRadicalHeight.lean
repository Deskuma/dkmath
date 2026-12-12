/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticHeight

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

/-- Product of the primes whose exponents kill the local address. -/
def blind (T : Triple) :=
  ∏ p ∈ channels T, if p ∣ exponentAt T p then p else 1

def multiplicities (n : ℕ) := ∑ p ∈ n.primeFactors, n.factorization p

def budget (T : Triple) :=
  T.c * (1 + multiplicities T.a + multiplicities T.b + multiplicities T.c)

theorem blind_mul (T : Triple) :
    blind T * (∏ p ∈ channels T, modulus T p) = rad (T.a * T.b * T.c) := by
  rw [blind,← Finset.prod_mul_distrib,rad,Nat.support_factorization,
    T.coprime_ab_c.primeFactors_mul,T.hcop.primeFactors_mul]
  apply Finset.prod_congr rfl
  intro p _
  unfold modulus
  split <;> simp

private theorem mass_low {n x : ℕ} (hn : n ≤ T.c) (hs : n.primeFactors ⊆ channels T)
    (hx : ∀ p ∈ channels T, x ≤ p) : mass n * x ≤ T.c * multiplicities n := by
  rw [mass,multiplicities,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  exact (Nat.mul_le_mul_left (coeff n p) (hx p (hs hp))).trans
    (by rw [coeff_mul_prime]; exact Nat.mul_le_mul_right _ hn)

/-- Integral radical bound. For three nonunit blocks, take the two smallest
of the three least prime divisors, in block order. Their maximum squared is
at most R. The factor from the smaller pivot cancels in the mass estimate. -/
theorem radical_height (ha : 0 < T.a) (hb : 0 < T.b)
    {i j H : ℕ} (hp : Apart T i j)
    (hmin : ∀ p ∈ channels T, min i j ≤ p)
    (hmax : max i j ^ 2 ≤ rad (T.a * T.b * T.c))
    (hard : rad (T.a * T.b * T.c) < T.c)
    (cap : (budget T * blind T) ^ 2 ≤ H ^ 2 * rad (T.a * T.b * T.c)) :
    Short T H := by
  let R := rad (T.a * T.b * T.c)
  have hr : 0 < R := Nat.pos_of_ne_zero (rad_ne_zero _)
  have hb' : 0 < blind T := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ (blind_mul T)) hr
  have he : i ∈ channels T ∧ j ∈ channels T ∧ j ≠ i := by
    simp only [channels,Finset.mem_union]
    rcases hp with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
    · exact ⟨.inl (.inl x),.inl (.inr y),fun z =>
        Finset.disjoint_left.mp T.hcop.disjoint_primeFactors x (z ▸ y)⟩
    · exact ⟨.inl (.inl x),.inr y,fun z =>
        Finset.disjoint_left.mp T.coprime_a_c.disjoint_primeFactors x (z ▸ y)⟩
    · exact ⟨.inl (.inr x),.inr y,fun z =>
        Finset.disjoint_left.mp T.coprime_b_c.disjoint_primeFactors x (z ▸ y)⟩
  have hi := (channel_prime he.1).pos
  have hj := (channel_prime he.2.1).pos
  have hm : totalMass T * min i j ≤ budget T := by
    have hsum := T.hsum
    have ea := mass_low (n := T.a) (by omega) (fun p h => by simp [channels,h]) hmin
    have eb := mass_low (n := T.b) (by omega) (fun p h => by simp [channels,h]) hmin
    have ec := mass_low (n := T.c) le_rfl (fun p h => by simp [channels,h]) hmin
    unfold totalMass budget
    linarith
  have hbs : R ≤ budget T * blind T := by
    apply le_trans hard.le
    exact (Nat.le_mul_of_pos_right T.c (by omega : 0 <
      1 + multiplicities T.a + multiplicities T.b + multiplicities T.c)).trans
        (Nat.le_mul_of_pos_right _ hb')
  have hu : budget T * blind T ≤ H ^ 2 := by
    apply Nat.le_of_mul_le_mul_right _ hr
    exact (Nat.mul_le_mul_left _ hbs).trans (by rw [← pow_two];exact cap)
  have hd : R ≤ blind T * (min i j * max i j * remaining T i j) := by
    unfold R
    rw [← blind_mul,← Finset.mul_prod_erase _ _ he.1,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨he.2.2,he.2.1⟩)]
    have hm' {p : ℕ} (hp' : 0 < p) : modulus T p ≤ p := by unfold modulus; split <;> omega
    have hxy : min i j * max i j = i*j := by
      rcases le_total i j with h|h
      · rw [min_eq_left h,max_eq_right h]
      rw [min_eq_right h,max_eq_left h,mul_comm]
    rw [hxy,mul_assoc i]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hm' hi) (Nat.mul_le_mul_right _ (hm' hj)))
  have limit : budget T * blind T * max i j ≤ H * R := by
    have hsq : (budget T * blind T * max i j) ^ 2 ≤ (H * R) ^ 2 := by
      rw [mul_pow,mul_pow H,pow_two R,← mul_assoc]
      exact Nat.mul_le_mul cap hmax
    by_contra! hl
    rw [pow_two,pow_two] at hsq
    exact (Nat.mul_self_lt_mul_self hl).not_ge hsq
  have hh : 0 < H := by
    have := hbs.trans hu
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at this
    simp at this
    omega
  apply two_pivot_height ha hb hp _ _ hh
  · rw [← pow_two]
    exact (Nat.le_mul_of_pos_right _ (lt_min hi hj)).trans (hm.trans
      ((Nat.le_mul_of_pos_right _ hb').trans hu))
  · apply Nat.le_of_mul_le_mul_right _ hr
    calc
      _ ≤ totalMass T * (blind T * (min i j * max i j * remaining T i j)) :=
        Nat.mul_le_mul_left _ hd
      _ = totalMass T * min i j * blind T * max i j * remaining T i j := by ring
      _ ≤ H * R * remaining T i j := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)).trans limit)
      _ = _ := by ring

end DkMath.ABC.Arithmetic
