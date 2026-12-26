/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.FiveCorrection
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-! # 補正窓の既約分母に共通して現れる素数の積 -/

namespace DkMath.EulerGamma
open Filter Topology

def fiveWindowPrimes (m : ℕ) : Finset ℕ :=
  (Nat.primesLE (10 * m + 1)).filter (fun p => 5 * m + 1 < p)

def fivePrimeProduct (m : ℕ) : ℕ := ∏ p ∈ fiveWindowPrimes m, p

def fiveSurvivingProduct (m : ℕ) (h : ℚ) : ℕ :=
  ∏ p ∈ (fiveWindowPrimes m).filter (fun p => ¬ p ∣ h.den), p

theorem mem_fiveWindowPrimes {m p : ℕ} :
    p ∈ fiveWindowPrimes m ↔ p.Prime ∧ 5 * m + 1 < p ∧ p ≤ 10 * m + 1 := by
  simp [fiveWindowPrimes, Nat.mem_primesLE, and_left_comm, and_comm]

private theorem product_primes_dvd {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime)
    {d : ℕ} (hd : ∀ p ∈ s, p ∣ d) : (∏ p ∈ s, p) ∣ d := by
  apply Finset.prod_dvd_of_isRelPrime _ hd
  intro p h₁ q h₂ hne
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp _ h₁) (hp _ h₂)).mpr hne)

theorem fiveWindow_largePrime_dvd {m l p : ℕ} (hl : l = 4 * m ∨ l = 4 * m + 1)
    (hp : p ∈ fiveWindowPrimes m) : p ∣ (fiveCorrectedWindow m l).den := by
  obtain ⟨hp, hlo, hhi⟩ := mem_fiveWindowPrimes.mp hp
  have hm : 0 < m := by
    by_contra hn
    have := hp.two_le
    omega
  rcases hl with rfl | rfl
  all_goals
    exact (fiveCorrectedWindow_prime_dvd_den_iff hp (by omega) (by omega) (by omega)).2 (by omega)

theorem fiveWindow_primeProduct_dvd {m l : ℕ} (hl : l = 4 * m ∨ l = 4 * m + 1) :
    fivePrimeProduct m ∣ (fiveCorrectedWindow m l).den :=
  product_primes_dvd (fun _ hp => (mem_fiveWindowPrimes.mp hp).1)
    (fun _ hp => fiveWindow_largePrime_dvd hl hp)

theorem fiveWindow_primeProduct_dvd_gcd (m : ℕ) :
    fivePrimeProduct m ∣ Nat.gcd (fiveCorrectedWindow m (4 * m)).den
      (fiveCorrectedWindow m (4 * m + 1)).den :=
  Nat.dvd_gcd (fiveWindow_primeProduct_dvd (.inl rfl)) (fiveWindow_primeProduct_dvd (.inr rfl))

theorem fiveWindow_primeProduct_pascal (m : ℕ) :
    fivePrimeProduct m ∣ (10 * m + 1).choose (5 * m) := by
  apply product_primes_dvd (fun _ hp => (mem_fiveWindowPrimes.mp hp).1)
  intro p hp
  obtain ⟨hp, hlo, hhi⟩ := mem_fiveWindowPrimes.mp hp
  exact hp.dvd_choose (by omega) (by omega) hhi

theorem fiveWindow_pascal_exponent_one {m p : ℕ} (hp : p ∈ fiveWindowPrimes m) :
    ((10 * m + 1).choose (5 * m)).factorization p = 1 := by
  obtain ⟨hp, hlo, hhi⟩ := mem_fiveWindowPrimes.mp hp
  have hd : p ∣ (10 * m + 1).choose (5 * m) := hp.dvd_choose (by omega) (by omega) hhi
  have hpos := hp.factorization_pos_of_dvd (Nat.choose_ne_zero (by omega)) hd
  have hsq : 10 * m + 1 < p ^ 2 := by
    rw [pow_two]
    have hb := Nat.mul_le_mul_left p hp.two_le
    omega
  exact le_antisymm (Nat.factorization_choose_le_one hsq) hpos

theorem fiveWindow_primeProduct_shift {m l : ℕ} (hl : l = 4 * m ∨ l = 4 * m + 1) (h : ℚ) :
    fiveSurvivingProduct m h ∣ (h + fiveCorrectedWindow m l).den := by
  apply product_primes_dvd (fun _ hp => (mem_fiveWindowPrimes.mp (Finset.mem_filter.mp hp).1).1)
  intro p hp
  obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hp
  rw [add_comm]
  exact (Lib.NumberTheory.prime_dvd_den_add_iff_of_not_dvd
    (mem_fiveWindowPrimes.mp hs).1 _ _ hn).2 (fiveWindow_largePrime_dvd hl hs)

theorem fiveSurvivingProduct_coprime_five (m : ℕ) (h : ℚ) :
    (fiveSurvivingProduct m h).Coprime 5 := by
  rw [Nat.coprime_comm, (show Nat.Prime 5 by decide).coprime_iff_not_dvd]
  intro hd
  obtain ⟨p, hp, hd⟩ := (show Nat.Prime 5 by decide).prime.dvd_finsetProd_iff id |>.mp hd
  have hs := mem_fiveWindowPrimes.mp (Finset.mem_filter.mp hp).1
  have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hs.1).mp hd
  have hp₂ := hs.1.two_le
  omega

theorem fiveSurvivingProduct_eq_div_gcd (m : ℕ) (h : ℚ) :
    fiveSurvivingProduct m h = fivePrimeProduct m / Nat.gcd (fivePrimeProduct m) h.den := by
  let s := (fiveWindowPrimes m).filter (fun p => ¬ ¬ p ∣ h.den)
  let d := ∏ p ∈ s, p
  have hm : fivePrimeProduct m = fiveSurvivingProduct m h * d := by
    exact (Finset.prod_filter_mul_prod_filter_not (fiveWindowPrimes m) (fun p => ¬ p ∣ h.den) id).symm
  have hc : (fiveSurvivingProduct m h).Coprime h.den := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hp
    exact (mem_fiveWindowPrimes.mp hs).1.coprime_iff_not_dvd.mpr hn
  have hd : d ∣ h.den := product_primes_dvd
    (fun _ hp => (mem_fiveWindowPrimes.mp (Finset.mem_filter.mp hp).1).1)
    (fun _ hp => not_not.mp (Finset.mem_filter.mp hp).2)
  have hdp : 0 < d := by
    exact Finset.prod_pos fun p hp => (mem_fiveWindowPrimes.mp (Finset.mem_filter.mp hp).1).1.pos
  rw [hm, Nat.gcd_mul_of_coprime_of_dvd hc hd, Nat.mul_div_cancel _ hdp]

theorem fivePrimeProduct_dvd_surviving_mul_den (m : ℕ) (h : ℚ) :
    fivePrimeProduct m ∣ fiveSurvivingProduct m h * h.den := by
  unfold fivePrimeProduct
  rw [← Finset.prod_filter_mul_prod_filter_not (fiveWindowPrimes m) (fun p => ¬ p ∣ h.den)]
  refine Nat.mul_dvd_mul_left _ (product_primes_dvd ?_ ?_)
  · exact fun _ hp => (mem_fiveWindowPrimes.mp (Finset.mem_filter.mp hp).1).1
  · exact fun _ hp => not_not.mp (Finset.mem_filter.mp hp).2

theorem fiveWindow_primeProduct_error {m l : ℕ} (hl : l = 4 * m ∨ l = 4 * m + 1) (h : ℚ)
    (h5 : 5 ^ (10 * m + 3) ∣ (h + fiveCorrectedWindow m l).den) :
    2 * (fiveSurvivingProduct m h : ℝ) / (25 * (10 * (m : ℝ) + 5)) ≤
      (h + fiveCorrectedWindow m l).den * fiveDefect (m + l) := by
  have hd : (fiveSurvivingProduct m h : ℝ) * 5 ^ (10 * m + 3) ≤
      ((h + fiveCorrectedWindow m l).den : ℝ) := by
    have hc := (fiveSurvivingProduct_coprime_five m h).pow_right (10 * m + 3)
    exact_mod_cast Nat.le_of_dvd (Rat.den_pos _)
      (hc.mul_dvd_of_dvd_of_dvd (fiveWindow_primeProduct_shift hl h) h5)
  have hpow : (5 : ℝ) ^ (10 * m + 3) = 5 * 25 ^ (5 * m + 1) := by
    rw [show 10 * m + 3 = 1 + 2 * (5 * m + 1) by omega, pow_add, pow_mul]
    norm_num
  rw [hpow] at hd
  have hsmall : (25 : ℝ) ^ (m + l) ≤ (25 : ℝ) ^ (5 * m + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have he := (fiveComponent_defect_bounds (m + l)).1
  have hpos : 0 ≤ fiveDefect (m + l) :=
    nonneg_of_mul_nonneg_right ((by positivity : (0 : ℝ) ≤ 2 /
      (125 * (2 * ((m + l : ℕ) : ℝ) + 3))).trans he) (by positivity)
  have hnl : (2 : ℝ) * ((m + l : ℕ) : ℝ) + 3 ≤ 10 * (m : ℝ) + 5 := by
    exact_mod_cast (show 2 * (m + l) + 3 ≤ 10 * m + 5 by omega)
  have hb : (2 : ℝ) / (125 * (10 * m + 5)) ≤ 2 / (125 * (2 * ((m + l : ℕ) : ℝ) + 3)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
  calc
    _ = (fiveSurvivingProduct m h * 5) * (2 / (125 * (10 * (m : ℝ) + 5)))  := by field_simp; ring
    _ ≤ (fiveSurvivingProduct m h * 5) * (25 ^ (m + l) * fiveDefect (m + l)) :=
      mul_le_mul_of_nonneg_left (hb.trans he) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hpos
      exact (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans (by simpa [mul_assoc] using hd)

theorem log_fivePrimeProduct (m : ℕ) :
    Real.log (fivePrimeProduct m) = Chebyshev.theta (↑(10 * m + 1 : ℕ)) -
      Chebyshev.theta (↑(5 * m + 1 : ℕ)) := by
  rw [fivePrimeProduct, Nat.cast_prod, Real.log_prod, Chebyshev.theta_eq_sum_primesLE_log,
    Chebyshev.theta_eq_sum_primesLE_log, fiveWindowPrimes]
  · have hs : Nat.primesLE (5 * m + 1) ⊆ Nat.primesLE (10 * m + 1) := by
      intro p hp
      simp only [Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.trans (by omega), hp.2⟩
    have he : fiveWindowPrimes m = Nat.primesLE (10 * m + 1) \ Nat.primesLE (5 * m + 1) := by
      ext p
      simp only [mem_fiveWindowPrimes, Finset.mem_sdiff, Nat.mem_primesLE]
      constructor
      · rintro ⟨hp, hlo, hhi⟩
        exact ⟨⟨hhi, hp⟩, fun hh => (not_le_of_gt hlo) hh.1⟩
      · rintro ⟨⟨hhi, hp⟩, hn⟩
        exact ⟨hp, lt_of_not_ge fun hlo => hn ⟨hlo, hp⟩, hhi⟩
    change (∑ p ∈ fiveWindowPrimes m, Real.log (p : ℝ)) = _
    rw [he, Finset.sum_sdiff_eq_sub hs]
  · intro p hp
    exact_mod_cast (mem_fiveWindowPrimes.mp hp).1.ne_zero

/-- 素数定理を仮定したときの区間素数積の指数率。 -/
theorem log_fivePrimeProduct_rate
    (hθ : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1)) :
    Tendsto (fun m : ℕ => Real.log (fivePrimeProduct m) / (m : ℝ)) atTop (𝓝 5) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ha (c : ℝ) (hc : 0 < c) :
      Tendsto (fun m : ℕ => Chebyshev.theta (c * m + 1) / (m : ℝ)) atTop (𝓝 c) := by
    have h1 := hθ.comp (tendsto_atTop_add_const_right atTop 1 (hn.const_mul_atTop hc))
    have h2 : Tendsto (fun m : ℕ => c + 1 / (m : ℝ)) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hn)
    have h := h1.mul h2
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hp : (0 : ℝ) < m := by positivity
    dsimp only [Function.comp_apply]
    field_simp
  have h := (ha 10 (by norm_num)).sub (ha 5 (by norm_num))
  norm_num at h
  apply h.congr
  intro m
  rw [log_fivePrimeProduct, sub_div]
  push_cast
  rfl

theorem fiveWindow_primeProduct_error_with_background {m l : ℕ}
    (hl : l = 4 * m ∨ l = 4 * m + 1) (h : ℚ)
    (h5 : 5 ^ (10 * m + 3) ∣ (h + fiveCorrectedWindow m l).den) :
    2 * (fivePrimeProduct m : ℝ) / (25 * (10 * (m : ℝ) + 5) * h.den) ≤
      (h + fiveCorrectedWindow m l).den * fiveDefect (m + l) := by
  have hprod : (fivePrimeProduct m : ℝ) ≤ fiveSurvivingProduct m h * h.den := by
    exact_mod_cast Nat.le_of_dvd
      (Nat.mul_pos (Finset.prod_pos (fun p hp => (mem_fiveWindowPrimes.mp
        (Finset.mem_filter.mp hp).1).1.pos)) h.den_pos) (fivePrimeProduct_dvd_surviving_mul_den m h)
  have hd : (0 : ℝ) < (h.den : ℝ) := by positivity
  refine le_trans ?_ (fiveWindow_primeProduct_error hl h h5)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hprod) (show 0 ≤ 25 * (10 * (m : ℝ) + 5) by positivity)]

/-- 素数定理を仮定すると、指数率が 5 未満の背景では誤差積が発散する。 -/
theorem fiveWindow_error_tendsto_atTop {l : ℕ → ℕ} {H : ℕ → ℚ} {c : ℝ}
    (hθ : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1)) (hc : c < 5)
    (hH : ∀ᶠ m : ℕ in atTop, ((H m).den : ℝ) ≤ Real.exp (c * m))
    (hl : ∀ᶠ m in atTop, l m = 4 * m ∨ l m = 4 * m + 1)
    (h5 : ∀ᶠ m in atTop, 5 ^ (10 * m + 3) ∣ (H m + fiveCorrectedWindow m (l m)).den) :
    Tendsto (fun m : ℕ => ((H m + fiveCorrectedWindow m (l m)).den : ℝ) *
      fiveDefect (m + l m)) atTop atTop := by
  let r : ℝ := (5 - c) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrc : c + r < 5 := by dsimp [r]; linarith
  have ht := (Real.tendsto_exp_div_pow_atTop 1).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hr)
  have ht' := ht.const_mul_atTop (show 0 < 2 * r / 375 by positivity)
  apply tendsto_atTop_mono' _ _ ht'
  filter_upwards [hH, hl, h5, eventually_gt_atTop (0 : ℕ),
    (log_fivePrimeProduct_rate hθ).eventually (lt_mem_nhds hrc)] with m hHm hlm h5m hm hrate
  have hm' : (0 : ℝ) < m := by positivity
  have hp : (0 : ℝ) < fivePrimeProduct m := by
    exact_mod_cast Finset.prod_pos (fun p hp => (mem_fiveWindowPrimes.mp hp).1.pos)
  have hprod : Real.exp ((c + r) * m) ≤ (fivePrimeProduct m : ℝ) := by
    apply (Real.log_le_log_iff (Real.exp_pos _) hp).mp
    rw [Real.log_exp]
    exact ((lt_div_iff₀ hm').mp hrate).le
  have hb : Real.exp (c * m) * Real.exp (r * m) = Real.exp ((c + r) * m) := by
    rw [← Real.exp_add, add_mul]
  have hd' : Real.exp (r * m) ≤ (fivePrimeProduct m : ℝ) / (H m).den := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ Real.exp (r * m) * Real.exp (c * m) := by gcongr
      _ ≤ _ := by rw [mul_comm, hb]; exact hprod
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine le_trans ?_ (fiveWindow_primeProduct_error_with_background hlm _ h5m)
  dsimp only [Function.comp_apply]
  rw [pow_one]
  calc
    _ = 2 * Real.exp (r * m) / (375 * m) := by field_simp
    _ ≤ 2 * Real.exp (r * m) / (25 * (10 * (m : ℝ) + 5)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ ≤ 2 * ((fivePrimeProduct m : ℝ) / (H m).den) / (25 * (10 * (m : ℝ) + 5)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (by norm_num)) (by positivity)
    _ = _ := by field_simp

end DkMath.EulerGamma
