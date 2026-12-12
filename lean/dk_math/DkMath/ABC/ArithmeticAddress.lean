/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticLocal
import DkMath.ABC.ArithmeticGap

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

/-- Signed coordinate in the relaxed image. All uses of division below are exact. -/
def address (T : Triple) (ξ : ℕ → ℤ) := W T ξ / (L T : ℤ)

theorem W_address (h : defect T ξ = 0) : W T ξ = L T * address T ξ :=
  (Int.mul_ediv_cancel' (L_dvd_W h)).symm

private theorem edge {n m l : ℕ} {j : ℤ}
    (hn : 0 < n) (hm : 0 < m)
    (he : (m : ℤ) * deriv ξ n - n * deriv ξ m =
      (sqTail n : ℤ) * sqTail m * sqTail l * j) :
    sqTail l * j = rad m * reduced ξ n - rad n * reduced ξ m := by
  have en : (n : ℤ) = sqTail n * (rad n : ℤ) := by exact_mod_cast nat_eq_sqTail_mul_rad n hn.ne'
  have em : (m : ℤ) = sqTail m * (rad m : ℤ) := by exact_mod_cast nat_eq_sqTail_mul_rad m hm.ne'
  have sn := left_ne_zero_of_mul (en ▸ (by positivity : (n : ℤ) ≠ 0) :
    (sqTail n : ℤ) * rad n ≠ 0)
  have sm := left_ne_zero_of_mul (em ▸ (by positivity : (m : ℤ) ≠ 0) :
    (sqTail m : ℤ) * rad m ≠ 0)
  apply mul_left_cancel₀ (mul_ne_zero sn sm)
  rw [en,em,deriv_reduced,deriv_reduced] at he
  linear_combination -he

theorem address_forms (ha : 0 < T.a) (hb : 0 < T.b) (h : defect T ξ = 0) :
    sqTail T.c * address T ξ = rad T.a * reduced ξ T.b - rad T.b * reduced ξ T.a ∧
    sqTail T.b * address T ξ = rad T.a * reduced ξ T.c - rad T.c * reduced ξ T.a ∧
    sqTail T.a * address T ξ = rad T.c * reduced ξ T.b - rad T.b * reduced ξ T.c := by
  have hc : 0 < T.c := by rw [← T.hsum]; omega
  have he := W_address h
  rw [L] at he
  push_cast at he
  refine ⟨edge hb ha ?_,edge hc ha ?_,edge hb hc ?_⟩
  · rw [← W,he]; ring
  · rw [← (W_forms h).1,he]; ring
  · rw [← (W_forms h).2,he]; ring

def exponentAt (T : Triple) (p : ℕ) :=
  if p ∈ T.a.primeFactors then T.a.factorization p
  else if p ∈ T.b.primeFactors then T.b.factorization p else T.c.factorization p

def modulus (T : Triple) (p : ℕ) := if p ∣ exponentAt T p then 1 else p

private theorem unit_cancel {p b : ℕ} (hc : p.Coprime b) (x : ℤ) :
    (p : ℤ) ∣ b*x ↔ (p : ℤ) ∣ x := by
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast,Int.natCast_dvd]
  exact ⟨hc.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

private theorem edge_dvd {n m l p : ℕ} {j : ℤ} (hp : p ∈ n.primeFactors)
    (hm : 0 < m) (hc : n.Coprime m) (hl : n.Coprime l)
    (he : sqTail l * j = rad m * reduced ξ n - rad n * reduced ξ m) :
    (p : ℤ) ∣ j ↔ p ∣ n.factorization p * (ξ p).natAbs := by
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hr : p ∣ rad n := by rw [rad,Nat.support_factorization]; exact Finset.dvd_prod_of_mem id hp
  have hv := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hr) (reduced ξ m)
  rw [← unit_cancel (Nat.Coprime.of_dvd hd (tail_dvd _) hl),he,dvd_sub_left hv,
    unit_cancel (Nat.Coprime.of_dvd hd (rad_dvd_nonzero _ hm.ne') hc),reduced_dvd hp]

/-- The address records precisely which local coordinates vanish after
multiplication by the exponent. The sign is retained even when W is negative. -/
theorem prime_address (ha : 0 < T.a) (hb : 0 < T.b) (h : defect T ξ = 0)
    {p : ℕ} (hp : p ∈ channels T) :
    (p : ℤ) ∣ address T ξ ↔ p ∣ exponentAt T p * (ξ p).natAbs := by
  obtain ⟨e,f,_⟩ := address_forms ha hb h
  unfold exponentAt
  split_ifs with hpa hpb
  · rw [← dvd_neg]
    apply edge_dvd (m := T.b) (l := T.c) hpa hb T.hcop T.coprime_a_c
    rw [mul_neg,e,neg_sub]
  · exact edge_dvd hpb ha T.hcop.symm T.coprime_b_c e
  · simp only [channels,Finset.mem_union,hpa,hpb,false_or] at hp
    exact edge_dvd hp ha T.coprime_a_c.symm T.coprime_b_c.symm f

theorem channel_prime {p : ℕ} (hp : p ∈ channels T) : p.Prime := by
  simp only [channels,Finset.mem_union] at hp
  rcases hp with (hp|hp)|hp <;> exact Nat.prime_of_mem_primeFactors hp

theorem address_dvd (ha : 0 < T.a) (hb : 0 < T.b) (h : defect T ξ = 0)
    {p : ℕ} (hp : p ∈ channels T) :
    (p : ℤ) ∣ address T ξ ↔ modulus T p ∣ (ξ p).natAbs := by
  rw [prime_address ha hb h hp,(channel_prime hp).dvd_mul,modulus]
  split_ifs <;> simp_all

theorem address_abs (ha : 0 < T.a) (hb : 0 < T.b) (h : defect T ξ = 0) :
    (address T ξ).natAbs = nu T * level T ξ := by
  have hc : 1 < T.c := by rw [← T.hsum]; omega
  obtain ⟨e,f⟩ := lattice_steps hc h
  apply Nat.eq_of_mul_eq_mul_left (L_pos ha hb)
  rw [← mul_assoc,e,f,W_address h,Int.natAbs_mul,Int.natAbs_natCast]

theorem address_gcd (ha : 0 < T.a) (hb : 0 < T.b) (h : defect T ξ = 0) :
    Nat.gcd (rad (T.a*T.b*T.c)) (address T ξ).natAbs =
      ∏ p ∈ (channels T).filter (fun p => p ∣ exponentAt T p * (ξ p).natAbs), p := by
  let N := T.a*T.b*T.c
  have hf : (rad N).primeFactors = channels T := by
    rw [rad,Nat.support_factorization,Nat.primeFactors_prod_primeFactors]
    exact (T.coprime_ab_c.primeFactors_mul.trans (by rw [T.hcop.primeFactors_mul]; rfl))
  have hs : Squarefree (rad N) := by
    apply squarefree_of_rad_eq_self (rad_ne_zero _)
    rw [rad,Nat.support_factorization,hf,rad,Nat.support_factorization]
    rw [show N.primeFactors = channels T by
      unfold N; rw [T.coprime_ab_c.primeFactors_mul,T.hcop.primeFactors_mul]; rfl]
  rw [← Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd
    (Nat.gcd_dvd_left (rad N) (address T ξ).natAbs))]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  have hn := rad_ne_zero N
  have hg := (Nat.gcd_pos_of_pos_left (address T ξ).natAbs (Nat.pos_of_ne_zero hn)).ne'
  rw [Finset.mem_filter,← hf,Nat.mem_primeFactors,Nat.mem_primeFactors,Nat.dvd_gcd_iff]
  by_cases hp : p ∈ channels T
  · rw [← prime_address ha hb h hp,Int.natCast_dvd]
    tauto
  · rw [← hf,Nat.mem_primeFactors] at hp
    tauto

theorem forced_prime (ha : 0 < T.a) (hb : 0 < T.b)
    {p : ℕ} (hp : p ∈ channels T) (he : p ∣ exponentAt T p) : p ∣ nu T := by
  have hc : 1 < T.c := by rw [← T.hsum]; omega
  obtain ⟨η,_,h,hw⟩ := (exact_image hc _).mp (dvd_refl (delta T : ℤ))
  have heq : address T η = (nu T : ℤ) := by
    apply mul_left_cancel₀ (by exact_mod_cast (L_pos ha hb).ne' : (L T : ℤ) ≠ 0)
    rw [← W_address h,hw,← Nat.cast_mul,(lattice_steps hc h).1]
  exact Int.natCast_dvd_natCast.mp (heq ▸
    (prime_address ha hb h hp).mpr (dvd_mul_of_dvd_left he _) : (p : ℤ) ∣ (nu T : ℤ))

theorem deriv_sub (ξ η : ℕ → ℤ) (n : ℕ) :
    deriv (ξ - η) n = deriv ξ n - deriv η n := by
  simp only [deriv,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem defect_sub (ξ η : ℕ → ℤ) (T : Triple) :
    defect T (ξ - η) = defect T ξ - defect T η := by
  simp only [defect,deriv_sub]
  ring

theorem W_sub (ξ η : ℕ → ℤ) (T : Triple) : W T (ξ - η) = W T ξ - W T η := by
  simp only [W,deriv_sub]
  ring

theorem address_diff (ha : 0 < T.a) (hb : 0 < T.b) {η : ℕ → ℤ}
    (h : defect T ξ = 0) (h' : defect T η = 0) {p : ℕ} (hp : p ∈ channels T) :
    (p : ℤ) ∣ address T ξ - address T η ↔ modulus T p ∣ (ξ p - η p).natAbs := by
  have hd : defect T (ξ - η) = 0 := by rw [defect_sub,h,h',sub_zero]
  have he : address T ξ - address T η = address T (ξ - η) := by
    apply mul_left_cancel₀ (by exact_mod_cast (L_pos ha hb).ne' : (L T : ℤ) ≠ 0)
    rw [mul_sub,← W_address h,← W_address h',← W_address hd,W_sub]
  rw [he,address_dvd ha hb hd hp,Pi.sub_apply]

end DkMath.ABC.Arithmetic
