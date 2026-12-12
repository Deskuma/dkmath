/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticFibre
import DkMath.ABC.ArithmeticGNLift
import DkMath.ABC.GNKummerChannels
import DkMath.NumberTheory.GNThreeQuadratic

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

open DkMath.CosmicFormulaBinom

def cubic (T : Triple) := GN 3 T.a T.b

def target (T : Triple) (ξ : ℕ → ℤ) : ℤ :=
  (2 * (T.a : ℤ) + 3 * T.b) * deriv ξ T.a + (3 * (T.a : ℤ) + 6 * T.b) * deriv ξ T.b

def fresh (T : Triple) := (cubic T).primeFactors \ channels T

def freshBlock (T : Triple) := (fresh T).gcd (coeff (cubic T))

def inherited (T : Triple) (ξ : ℕ → ℤ) :=
  deriv (fun p => if p ∈ channels T then ξ p else 0) (cubic T)

def residual (T : Triple) (ξ : ℕ → ℤ) := target T ξ - inherited T ξ

def Extends (T : Triple) (ξ : ℕ → ℤ) : Prop :=
  ∃ η, (∀ p ∈ channels T, η p = ξ p) ∧ defect (T.gnPowerLift 3) η = 0 ∧
    ∀ p, p ∉ channels T ∪ (cubic T).primeFactors → η p = 0

theorem cubic_balance (ha : 0 < T.a) (h : defect T ξ = 0) :
    defect (T.gnPowerLift 3) ξ = 0 ↔ deriv ξ (cubic T) = target T ξ := by
  rw [defect,sub_eq_zero] at h
  rw [defect,Triple.gnPowerLift_a,Triple.gnPowerLift_b,Triple.gnPowerLift_c,
    deriv_mul,deriv_pow,deriv_pow,← h]
  have he : (T.c : ℤ) = T.a + (T.b : ℤ) := by exact_mod_cast T.hsum.symm
  have hg : ((GN 3 T.a T.b : ℕ) : ℤ) =
      (T.a : ℤ)^2 + 3*T.a*T.b + 3*(T.b : ℤ)^2 := by
    rw [DkMath.NumberTheory.GN_three_dual_explicit]; push_cast; rfl
  rw [he,hg,target,cubic]
  conv_rhs => rw [← sub_eq_zero,← mul_eq_zero_iff_right (by positivity : (T.a : ℤ) ≠ 0)]
  simp only [Nat.cast_ofNat,show 3 - 1 = (2 : ℕ) by decide]
  ring_nf

theorem inherited_prime (ha : 0 < T.a) (hb : 0 < T.b) {p : ℕ}
    (hp : p ∈ (cubic T).primeFactors) (ho : p ∈ channels T) : p = 3 ∧ 3 ∣ T.a := by
  have hq := Nat.prime_of_mem_primeFactors hp
  have hm : p ∣ T.a*T.b*T.c := by
    rw [channels,← T.hcop.primeFactors_mul,← T.coprime_ab_c.primeFactors_mul] at ho
    exact Nat.dvd_of_mem_primeFactors ho
  have hd := Nat.dvd_of_mem_primeFactors hp
  have he : p ∣ 3 := by
    by_contra hn
    exact T.prime_fresh_of_dvd_GN_pos (by decide : 1 ≤ 3) ha hb hq hn hd hm
  have heq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp he
  subst p
  exact ⟨rfl,((T.oddPrime_exponent_channel Nat.prime_three (by decide)).1).mp hd⟩

theorem inherited_three (hd : 3 ∣ T.a) : padicValNat 3 (cubic T) = 1 := by
  have hc := T.oddPrime_exponent_channel Nat.prime_three (by decide)
  exact hc.2 (hc.1.mpr hd)

private theorem compatible {η : ℕ → ℤ} (h : defect T ξ = 0)
    (he : ∀ p ∈ channels T, η p = ξ p) : defect T η = 0 ∧ target T η = target T ξ := by
  have eq (n : ℕ) (hn : n.primeFactors ⊆ channels T) : deriv η n = deriv ξ n :=
    Finset.sum_congr rfl fun p hp => by rw [he p (hn hp)]
  have ea := eq T.a fun p hp => by simp [channels,hp]
  have eb := eq T.b fun p hp => by simp [channels,hp]
  have ec := eq T.c fun p hp => by simp [channels,hp]
  exact ⟨by rwa [defect,ea,eb,ec],by rw [target,target,ea,eb]⟩

private theorem partition_eval {η : ℕ → ℤ} (he : ∀ p ∈ channels T, η p = ξ p) :
    deriv η (cubic T) - inherited T ξ =
      ∑ p ∈ fresh T, (coeff (cubic T) p : ℤ) * η p := by
  rw [deriv,inherited,deriv,← Finset.sum_sub_distrib,fresh,Finset.sdiff_eq_filter,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => by
    by_cases hp : p ∈ channels T
    · simp [hp,he p hp]
    simp [hp]

/-- Compatibility with the old weights is exactly one divisibility condition.
If the fresh set is empty the divisor is zero and the residual must vanish. -/
theorem extension_iff (ha : 0 < T.a) (h : defect T ξ = 0) :
    Extends T ξ ↔ (freshBlock T : ℤ) ∣ residual T ξ := by
  constructor
  · rintro ⟨η,he,hd,_⟩
    obtain ⟨hη,ht⟩ := compatible h he
    rw [residual,← ht,← (cubic_balance ha hη).mp hd,partition_eval he]
    exact Finset.dvd_sum fun p hp => dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd hp)) _
  · rintro ⟨k,hk⟩
    obtain ⟨z,hz⟩ := coefficient_bezout (fresh T) (coeff (cubic T))
    let η : ℕ → ℤ := fun p => if p ∈ channels T then ξ p
      else if p ∈ (cubic T).primeFactors then z p * k else 0
    have he : ∀ p ∈ channels T, η p = ξ p := fun p hp => by simp only [η,hp,↓reduceIte]
    obtain ⟨hη,ht⟩ := compatible h he
    refine ⟨η,he,(cubic_balance ha hη).mpr ?_,?_⟩
    · rw [ht]
      apply sub_left_inj (a := inherited T ξ) |>.mp
      rw [partition_eval he,← residual,hk,
        freshBlock,hz,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hp',hn⟩ := Finset.mem_sdiff.mp hp
      simp only [η,hp',hn,↓reduceIte,mul_assoc]
    · intro p hp
      simp only [Finset.mem_union,not_or] at hp
      simp only [η,hp.1,hp.2,↓reduceIte]

/-- The unscaled obstruction is a homomorphism to the fresh quotient.
Positive admissible scales are exactly the multiples of the displayed index. -/
theorem extension_scale (ha : 0 < T.a) (h : defect T ξ = 0)
    (hg : 0 < freshBlock T) (k : ℕ) :
    Extends T (fun p => ξ p * k) ↔
      freshBlock T / Nat.gcd (freshBlock T) (residual T ξ).natAbs ∣ k := by
  have hm (η : ℕ → ℤ) (n : ℕ) :
      deriv (fun p => η p * k) n = deriv η n * k := by
    simp only [deriv,Finset.sum_mul,mul_assoc]
  have hd : defect T (fun p => ξ p * k) = 0 := by
    rw [defect,hm,hm,hm,← add_mul,← sub_mul,← defect,h,zero_mul]
  have hi : inherited T (fun p => ξ p * k) = inherited T ξ * k := by
    unfold inherited
    rw [← hm]
    simp only [ite_mul,zero_mul]
  have he : residual T (fun p => ξ p * k) = residual T ξ * k := by
    rw [residual,hi,residual,target,target,hm,hm]
    ring
  rw [extension_iff ha hd,he,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast]
  let a := freshBlock T
  let b := (residual T ξ).natAbs
  let g := Nat.gcd a b
  have hpos : 0 < g := Nat.gcd_pos_of_pos_left b hg
  have heq : a ∣ b*k ↔ a/g ∣ b/g*k := by
    conv_rhs => rw [← mul_dvd_mul_iff_left hpos.ne',← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
  rw [heq]
  exact ⟨(Nat.coprime_div_gcd_div_gcd hpos).dvd_of_dvd_mul_left,
    fun h' => dvd_mul_of_dvd_right h' _⟩

/-- When a=1 and G is prime, the unique new coordinate is large even if
the extension index is one. Both balances are explicit hypotheses. -/
theorem cubic_prime_cost (ha : T.a = 1) (hb : 0 < T.b) (hg : (cubic T).Prime)
    (h : defect T ξ = 0) (hw : W T ξ ≠ 0) (hl : defect (T.gnPowerLift 3) ξ = 0) :
    (3 + 6*T.b) * delta T ≤ height (T.gnPowerLift 3) ξ := by
  have hc : 1 < T.c := by rw [← T.hsum,ha]; omega
  have hd := (chain_le hc h hw).2.1
  have ht : ξ (cubic T) = ((3 + 6*T.b : ℕ) : ℤ) * W T ξ := by
    rw [← deriv_prime ξ hg,(cubic_balance (by omega) h).mp hl,target,W,ha,deriv_one]
    push_cast
    ring
  have hm : cubic T ∈ channels (T.gnPowerLift 3) := by
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    left
    rw [Triple.gnPowerLift_a,show T.a * GN 3 T.a T.b = cubic T by
      change T.a * cubic T = cubic T;rw [ha,one_mul],hg.primeFactors]
    exact Finset.mem_singleton_self _
  have he : (ξ (cubic T)).natAbs ≤ height (T.gnPowerLift 3) ξ :=
    Finset.le_sup (f := fun p => (ξ p).natAbs) hm
  rw [ht,Int.natAbs_mul,Int.natAbs_natCast] at he
  exact (Nat.mul_le_mul_left _ hd).trans he

end DkMath.ABC.Arithmetic
