/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticLattice
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

/-! The minimum generator and the shortest nondegenerate vector can be arbitrarily
far apart. The only prime distribution input is Dirichlet's theorem in Mathlib. -/

theorem prime_height (hc : T.c.Prime) (ξ : ℕ → ℤ) :
    (deriv ξ T.c).natAbs ≤ height T ξ := by
  rw [deriv_prime ξ hc]
  exact Finset.le_sup (f := fun p => (ξ p).natAbs) (by simp [channels, hc.primeFactors])

/-- A forbidden strip for W not divisible by a. -/
theorem forbidden_strip (h : defect T ξ = 0) (hn : ¬ (T.a : ℤ) ∣ W T ξ) :
    T.c * block T.a ≤ T.a * (deriv ξ T.c).natAbs + (W T ξ).natAbs := by
  have hu : deriv ξ T.a ≠ 0 := by
    intro e
    apply hn
    rw [W,e,mul_zero,sub_zero]
    exact dvd_mul_right ..
  have he := Nat.le_of_dvd (Int.natAbs_pos.mpr hu) (Int.natCast_dvd.mp (block_dvd ξ T.a))
  have hi := Int.natAbs_sub_le ((T.a : ℤ)*deriv ξ T.c) (W T ξ)
  rw [(W_forms h).1, sub_sub_cancel, Int.natAbs_mul, Int.natAbs_mul,
    Int.natAbs_natCast, Int.natAbs_natCast, ← (W_forms h).1] at hi
  exact (Nat.mul_le_mul_left _ he).trans hi

theorem block_prime {p : ℕ} (hp : p.Prime) : block p = 1 := by
  rw [block,hp.primeFactors,Finset.gcd_singleton, coeff, Nat.div_self hp.pos]
  simp [hp.factorization]

private theorem delta_dvd_b (ha : T.a = 2) (hc : T.c.Prime) : delta T ∣ T.b := by
  obtain ⟨η,_,hu,hv,hw⟩ := block_lift T (u := 1) (v := 0) (w := 1)
    (by rw [ha,block_prime Nat.prime_two]; simp) (dvd_zero _)
    (by rw [block_prime hc]; simp)
  have hd := delta_dvd_W hc.one_lt (ξ := η) (by rw [defect,hu,hv,hw]; norm_num)
  apply Int.natCast_dvd_natCast.mp
  simpa [W,hu,hv] using hd

/-- Every odd multiple of the generator pays this height cost, including both signs. -/
theorem odd_cost (ha : T.a = 2) (hc : T.c.Prime) (h : defect T ξ = 0)
    (ho : ¬ 2 ∣ (W T ξ).natAbs) :
    T.c ≤ 2 * height T ξ + (W T ξ).natAbs := by
  have hf := forbidden_strip h (by rw [ha, Int.natCast_dvd]; exact ho)
  rw [ha,block_prime Nat.prime_two,mul_one] at hf
  exact hf.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (prime_height hc ξ)) _)

private theorem sparse (ha : T.a = 2) (hc : T.c.Prime) {q m : ℕ}
    (hq : q.Prime) (hq2 : 2 < q) (hm : 0 < m) (hb : T.b = q * m) (hn : ¬ q ∣ m) :
    ∃ ξ, Supported T ξ ∧ defect T ξ = 0 ∧ W T ξ = 2*(m : ℤ) ∧ height T ξ ≤ m := by
  have hsum := T.hsum
  rw [ha,hb] at hsum
  have hqm := Nat.le_mul_of_pos_right q hm
  have hmc := Nat.le_mul_of_pos_left m hq.pos
  have hqc : q < T.c := by omega
  have hqmem : q ∈ channels T := Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
    (.inr (Nat.mem_primeFactors.mpr ⟨hq,by rw [hb]; exact dvd_mul_right .., by rw [hb]; positivity⟩))))
  have hcmem : T.c ∈ channels T := by simp [channels,hc.primeFactors]
  let η : ℕ → ℤ := fun p => if p = q then 1 else if p = T.c then m else 0
  have hz : deriv η m = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hne : p ≠ q := fun e => hn (e ▸ hd)
    have hle := Nat.le_of_dvd hm hd
    simp [η,hne,show p ≠ T.c by omega]
  have hu : deriv η T.a = 0 := by
    rw [ha,deriv_prime η Nat.prime_two]
    simp [η, hq2.ne, show 2 ≠ T.c by omega]
  have hv : deriv η T.b = m := by
    rw [hb,deriv_mul,hz,deriv_prime η hq]
    simp [η]
  have hw : deriv η T.c = m := by rw [deriv_prime η hc]; simp [η,hqc.ne']
  refine ⟨η,?_,by rw [defect,hu,hv,hw]; ring,by rw [W,hu,hv,ha]; norm_num,?_⟩
  · intro p hp
    simp [η,show p ≠ q from fun e => hp (e.symm ▸ hqmem),
      show p ≠ T.c from fun e => hp (e.symm ▸ hcmem)]
  · apply Finset.sup_le
    intro p _
    dsimp [η]
    split_ifs <;> simp
    omega

/-- Unbounded distortion of the generator norm. All coordinates exceed one.
For every K and cutoff N, even the best lift of ±Δ costs more than K times
the height of an explicit nondegenerate weight on the very same triple. -/
theorem unbounded_separation (K N : ℕ) :
    ∃ T : Triple, T.a = 2 ∧ 1 < T.b ∧ T.c.Prime ∧ N < T.c ∧
      ∃ ξ, Supported T ξ ∧ defect T ξ = 0 ∧ W T ξ ≠ 0 ∧
        ∀ η, defect T η = 0 → (W T η).natAbs = delta T → K * height T ξ < height T η := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (2*K+3)
  have hq2 : 2 < q := by omega
  have hco : Nat.Coprime (q+2) q := by
    rw [add_comm,Nat.coprime_add_self_left]
    exact (hp.coprime_iff_not_dvd.mpr
      (fun hd => hq2.not_ge (Nat.le_of_dvd (by decide) hd))).symm
  obtain ⟨c,hc,pc,he⟩ := Nat.forall_exists_prime_gt_and_modEq (N+q+2)
    (by positivity : q*q ≠ 0) (hco.mul_right hco)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (show q+2 ≤ c by omega)).mp he.symm
  let m := 1+q*j
  have hm : 0 < m := by unfold m; omega
  have hn : ¬ q ∣ m := by
    intro hd
    have hd' : q ∣ 1 := (Nat.dvd_add_iff_left (dvd_mul_right q j)).mpr hd
    exact hp.ne_one (Nat.eq_one_of_dvd_one hd')
  have hs : 2 + q*m = c := by
    unfold m
    rw [mul_add,mul_one,← mul_assoc]
    omega
  have hcop : Nat.Coprime 2 (q*m) := by
    apply Nat.coprime_add_self_right.mp
    rw [add_comm (q*m),hs]
    exact (pc.coprime_iff_not_dvd.mpr fun hd =>
      (show 2 < c by omega).not_ge (Nat.le_of_dvd (by decide) hd)).symm
  let T : Triple := ⟨2,q*m,c,hs,hcop⟩
  obtain ⟨ξ,hξ,h,hw,hH⟩ := sparse (T := T) rfl pc hp hq2 hm rfl hn
  have hb : 1 < q*m := lt_of_lt_of_le (by omega : 1 < q) (Nat.le_mul_of_pos_right _ hm)
  refine ⟨T,rfl,hb,pc,by change N < c; omega,ξ,hξ,h,by rw [hw]; positivity,?_⟩
  intro η he' hg
  have hd := delta_dvd_b (T := T) rfl pc
  have h2 := Nat.Coprime.of_dvd_right hd hcop
  have hodd := Nat.prime_two.coprime_iff_not_dvd.mp h2
  have hl := odd_cost (T := T) rfl pc he' (by rw [hg]; exact hodd)
  have hd' := delta_dvd_W pc.one_lt h
  rw [hw] at hd'
  have hdm : delta T ∣ m := h2.symm.dvd_of_dvd_mul_left (by exact_mod_cast hd')
  have hle := Nat.le_of_dvd hm hdm
  rw [hg] at hl
  change c ≤ _ at hl
  have hh := Nat.mul_le_mul_right m hq
  have ht := Nat.mul_le_mul_left K hH
  rw [add_mul, mul_assoc] at hh
  omega

end DkMath.ABC.Arithmetic
