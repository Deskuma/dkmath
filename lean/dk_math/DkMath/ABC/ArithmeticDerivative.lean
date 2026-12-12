/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.SquareTailGapIdentity
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.GCDMonoid.Finset

/-!
整数重みの算術微分。定義と比較対象は Pasten §§2–4
https://arxiv.org/pdf/2106.16165 および Laniewski–Müller §4
https://arxiv.org/html/2610.26490v1 。各評価は有限な素因数集合だけを見る。
-/
namespace DkMath.ABC.Arithmetic

def coeff (n p : ℕ) := n / p * n.factorization p

def deriv (ξ : ℕ → ℤ) (n : ℕ) : ℤ := ∑ p ∈ n.primeFactors, (coeff n p : ℤ) * ξ p

def block (n : ℕ) := n.primeFactors.gcd (coeff n)

def channels (T : Triple) := T.a.primeFactors ∪ T.b.primeFactors ∪ T.c.primeFactors

def Supported (T : Triple) (ξ : ℕ → ℤ) : Prop := ∀ p, p ∉ channels T → ξ p = 0

def height (T : Triple) (ξ : ℕ → ℤ) := (channels T).sup (fun p => (ξ p).natAbs)

def defect (T : Triple) (ξ : ℕ → ℤ) := deriv ξ T.a + deriv ξ T.b - deriv ξ T.c

def W (T : Triple) (ξ : ℕ → ℤ) : ℤ := T.a * deriv ξ T.b - T.b * deriv ξ T.a

def L (T : Triple) := sqTail T.a * sqTail T.b * sqTail T.c

variable {T : Triple} {ξ : ℕ → ℤ} {n p : ℕ}

@[simp] theorem deriv_zero (ξ : ℕ → ℤ) : deriv ξ 0 = 0 := by simp [deriv]
@[simp] theorem deriv_one (ξ : ℕ → ℤ) : deriv ξ 1 = 0 := by simp [deriv]
@[simp] theorem block_one : block 1 = 0 := by simp [block]

theorem deriv_prime (ξ : ℕ → ℤ) (hp : p.Prime) : deriv ξ p = ξ p := by
  rw [deriv, hp.primeFactors, Finset.sum_singleton, coeff, Nat.div_self hp.pos]
  simp [hp.factorization]

theorem coeff_mul_prime (n p : ℕ) : coeff n p * p = n * n.factorization p := by
  by_cases h : p ∣ n
  · rw [coeff, mul_right_comm, Nat.div_mul_cancel h]
  · simp [coeff, Nat.factorization_eq_zero_of_not_dvd h]

private theorem deriv_on (ξ : ℕ → ℤ) {s : Finset ℕ} (hs : n.primeFactors ⊆ s) :
    deriv ξ n = ∑ p ∈ s, (coeff n p : ℤ) * ξ p := by
  apply Finset.sum_subset hs
  intro p _ hp
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
  simp [coeff, hp]

theorem deriv_mul (ξ : ℕ → ℤ) (m n : ℕ) :
    deriv ξ (m * n) = m * deriv ξ n + n * deriv ξ m := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [deriv_on ξ (Finset.subset_union_left (s₂ := n.primeFactors) (s₁ := m.primeFactors)),
    deriv_on ξ (Finset.subset_union_right (s₁ := m.primeFactors) (s₂ := n.primeFactors)),
    deriv, Nat.primeFactors_mul hm hn, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Nat.primeFactors_mul hm hn] at hp
  have he : coeff (m * n) p = m * coeff n p + n * coeff m p := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.prime_of_mem_primeFactors hp).pos
    rw [add_mul, mul_assoc m, mul_assoc n, coeff_mul_prime, coeff_mul_prime, coeff_mul_prime,
      Nat.factorization_mul hm hn, Finsupp.add_apply]
    ring
  rw [he]
  push_cast
  ring

theorem deriv_pow (ξ : ℕ → ℤ) (n d : ℕ) :
    deriv ξ (n ^ d) = d * (n : ℤ) ^ (d - 1) * deriv ξ n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, deriv_mul, ih, Nat.cast_pow, Nat.cast_succ, Nat.succ_sub_one]
    cases d with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one, pow_succ]; ring

theorem W_forms (h : defect T ξ = 0) :
    W T ξ = T.a * deriv ξ T.c - T.c * deriv ξ T.a ∧
    W T ξ = T.c * deriv ξ T.b - T.b * deriv ξ T.c := by
  rw [defect, sub_eq_zero] at h
  rw [← h, ← T.hsum, Nat.cast_add, W]
  constructor <;> ring

theorem tail_dvd (n : ℕ) : sqTail n ∣ n := Nat.div_dvd_of_dvd (by
  by_cases h : n = 0
  · simp [h]
  exact rad_dvd_nonzero n h)

theorem coeff_factor (hp : p ∈ n.primeFactors) :
    coeff n p = sqTail n * (rad n / p * n.factorization p) := by
  have hd : p ∣ rad n := by
    rw [rad, Nat.support_factorization]
    exact Finset.dvd_prod_of_mem id hp
  rw [coeff, ← mul_assoc, ← Nat.mul_div_assoc _ hd,
    ← nat_eq_sqTail_mul_rad n ((Nat.mem_primeFactors.mp hp).2.2)]

/-- h records precisely the excess common factor beyond the square tail. -/
def extra (n : ℕ) := n.primeFactors.gcd (fun p => rad n / p * n.factorization p)

theorem block_factor (n : ℕ) : block n = sqTail n * extra n := by
  unfold block extra
  rw [← show normalize (sqTail n) = sqTail n by simp, ← Finset.gcd_mul_left]
  exact Finset.gcd_congr rfl fun _ hp => coeff_factor hp

theorem block_dvd (ξ : ℕ → ℤ) (n : ℕ) : (block n : ℤ) ∣ deriv ξ n := by
  exact Finset.dvd_sum fun p hp => dvd_mul_of_dvd_left
    (Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd hp)) _

theorem tail_deriv (ξ : ℕ → ℤ) (n : ℕ) : (sqTail n : ℤ) ∣ deriv ξ n :=
  (Int.natCast_dvd_natCast.mpr (dvd_of_mul_right_eq _ (block_factor n).symm)).trans
    (block_dvd ξ n)

theorem block_pos (hn : 1 < n) : 0 < block n := by
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hn
  have hf := hp
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hf
  apply Nat.pos_of_ne_zero
  apply Finset.gcd_ne_zero_iff.mpr
  refine ⟨p, hp, ?_⟩
  intro hz
  have h := coeff_mul_prime n p
  rw [hz, zero_mul] at h
  exact mul_ne_zero (by omega) hf h.symm

theorem coefficient_bezout (s : Finset ℕ) (f : ℕ → ℕ) :
    ∃ ξ : ℕ → ℤ, ↑(s.gcd f : ℕ) = ∑ p ∈ s, (f p : ℤ) * ξ p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert p s hp ih =>
    obtain ⟨ξ, hξ⟩ := ih
    let x := Nat.gcdA (f p) (s.gcd f)
    let y := Nat.gcdB (f p) (s.gcd f)
    refine ⟨fun q => if q = p then x else ξ q * y, ?_⟩
    rw [Finset.gcd_insert, Finset.sum_insert hp]
    simp only [↓reduceIte]
    change (Nat.gcd (f p) (s.gcd f) : ℤ) = _
    rw [Nat.gcd_eq_gcd_ab, hξ, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun q hq => by
      simp [show q ≠ p from fun e => hp (e ▸ hq), mul_assoc, y]

theorem block_image {u : ℤ} : (block n : ℤ) ∣ u ↔ ∃ ξ, deriv ξ n = u := by
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨ξ, hξ⟩ := coefficient_bezout n.primeFactors (coeff n)
    refine ⟨fun p => ξ p * k, ?_⟩
    rw [block, hξ, Finset.sum_mul, deriv]
    simp only [mul_assoc]
  · rintro ⟨ξ, rfl⟩
    exact block_dvd ξ n

theorem block_lift (T : Triple) {u v w : ℤ} (hu : (block T.a : ℤ) ∣ u)
    (hv : (block T.b : ℤ) ∣ v) (hw : (block T.c : ℤ) ∣ w) :
    ∃ ξ, Supported T ξ ∧ deriv ξ T.a = u ∧ deriv ξ T.b = v ∧ deriv ξ T.c = w := by
  obtain ⟨f, rfl⟩ := block_image.mp hu
  obtain ⟨g, rfl⟩ := block_image.mp hv
  obtain ⟨h, rfl⟩ := block_image.mp hw
  refine ⟨fun p => if p ∈ T.a.primeFactors then f p else if p ∈ T.b.primeFactors then g p
    else if p ∈ T.c.primeFactors then h p else 0, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [channels, Finset.mem_union, not_or] at hp
    simp [hp]
  · exact Finset.sum_congr rfl fun p hp => by simp [hp]
  · apply Finset.sum_congr rfl
    intro p hp
    simp [hp, Finset.disjoint_left.mp T.hcop.symm.disjoint_primeFactors hp]
  · apply Finset.sum_congr rfl
    intro p hp
    simp [hp, Finset.disjoint_left.mp T.coprime_a_c.symm.disjoint_primeFactors hp,
      Finset.disjoint_left.mp T.coprime_b_c.symm.disjoint_primeFactors hp]

end DkMath.ABC.Arithmetic
