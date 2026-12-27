/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticImage

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

def mass (n : ℕ) := ∑ p ∈ n.primeFactors, coeff n p

def S (n : ℕ) : ℚ := (mass n : ℚ) / n

def pair (n m : ℕ) := n * mass m + m * mass n

def envelope (T : Triple) :=
  min (pair T.a T.b) (min (pair T.a T.c) (pair T.c T.b))

def sigma (T : Triple) : ℚ := (envelope T : ℚ) / (T.a * (T.b : ℚ))

def U (T : Triple) (ξ : ℕ → ℤ) := height T ξ * envelope T

theorem S_sum {n : ℕ} (hn : 0 < n) :
    S n = ∑ p ∈ n.primeFactors, (n.factorization p : ℚ) / p := by
  rw [S,mass,Nat.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := (Nat.prime_of_mem_primeFactors hp).pos
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm _ (n : ℚ)]
  exact_mod_cast coeff_mul_prime n p

theorem S_mul {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : S (n*m) = S n + S m := by
  have he (k : ℕ) : deriv (fun _ => 1) k = mass k := by simp [deriv,mass]
  have h := deriv_mul (fun _ => 1) n m
  simp only [he] at h
  have hf : mass (n*m) = n * mass m + m * mass n := by exact_mod_cast h
  rw [S,S,S,hf]
  push_cast
  field_simp
  ring

theorem sigma_eq (ha : 0 < T.a) (hb : 0 < T.b) :
    sigma T = min (S (T.a*T.b)) (min ((T.c : ℚ)/T.b * S (T.a*T.c))
      ((T.c : ℚ)/T.a * S (T.c*T.b))) := by
  have hc : 0 < T.c := by rw [← T.hsum]; omega
  rw [sigma,envelope,Nat.cast_min,Nat.cast_min,
    ← min_div_div_right (by positivity), ← min_div_div_right (by positivity),
    S_mul ha hb,S_mul ha hc,S_mul hc hb]
  unfold S pair
  push_cast
  congr 1
  · field_simp
    ring
  congr 1 <;> field_simp <;> ring

theorem abs_deriv_le {n : ℕ} (hn : n.primeFactors ⊆ channels T) :
    (deriv ξ n).natAbs ≤ height T ξ * mass n := by
  rw [mass,Finset.mul_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro p hp
  rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (Finset.le_sup (f := fun p => (ξ p).natAbs) (hn hp))

theorem eval_bounds (T : Triple) (ξ : ℕ → ℤ) :
    (deriv ξ T.a).natAbs ≤ height T ξ * mass T.a ∧
    (deriv ξ T.b).natAbs ≤ height T ξ * mass T.b ∧
    (deriv ξ T.c).natAbs ≤ height T ξ * mass T.c :=
  ⟨abs_deriv_le fun _ hp => Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl hp))),
   abs_deriv_le fun _ hp => Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr hp))),
   abs_deriv_le fun _ hp => Finset.mem_union.mpr (.inr hp)⟩

private theorem pair_le {n m H : ℕ} {u v : ℤ}
    (hu : u.natAbs ≤ H * mass n) (hv : v.natAbs ≤ H * mass m) :
    ((n : ℤ)*v-m*u).natAbs ≤ H * pair n m := by
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  exact (Nat.add_le_add (Nat.mul_le_mul_left n hv) (Nat.mul_le_mul_left m hu)).trans_eq
    (by unfold pair; ring)

theorem W_le_U (h : defect T ξ = 0) : (W T ξ).natAbs ≤ U T ξ := by
  obtain ⟨ha,hb,hc⟩ := eval_bounds T ξ
  rw [U,envelope,mul_min_of_nonneg _ _ (Nat.zero_le _),mul_min_of_nonneg _ _ (Nat.zero_le _)]
  exact le_min (pair_le ha hb) (le_min (by rw [(W_forms h).1]; exact pair_le ha hc)
    (by rw [(W_forms h).2]; exact pair_le hc hb))

theorem L_le_W (hw : W T ξ ≠ 0) (h : defect T ξ = 0) : L T ≤ (W T ξ).natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr hw) (Int.natCast_dvd.mp (L_dvd_W h))

theorem c_bound (ha : 0 < T.a) (hb : 0 < T.b) (h : defect T ξ = 0) (hw : W T ξ ≠ 0) :
    (T.c : ℚ) ≤ rad (T.a*T.b*T.c) * (height T ξ : ℚ) * sigma T := by
  have he := Nat.mul_le_mul_right (rad (T.a*T.b*T.c)) ((L_le_W hw h).trans (W_le_U h))
  rw [L_rad ha hb,U] at he
  rw [sigma,← mul_div_assoc, le_div_iff₀ (by positivity)]
  rw [mul_comm (T.c : ℚ),mul_assoc, mul_comm (rad _ : ℚ), mul_assoc, mul_comm (rad _ : ℚ)]
  simp only [← mul_assoc]
  exact_mod_cast he

end DkMath.ABC.Arithmetic
