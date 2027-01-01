/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.TernaryPhase
import DkMath.EulerGamma.FareyEscape

#print "file: DkMath.EulerGamma.TernaryCarries"

namespace DkMath.EulerGamma
open Real Analysis.DkReal Lib.NumberTheory Filter
local notation "γ" => eulerMascheroniConstant

/-- 観測ごとに異なる 3 の冪で分母を消せるなら、最後には一つの冪で足りる。
非停止ならば、3 を共有できない隣接分母が何度も現れるためである。 -/
theorem ternary_clear_uniform {b : ℕ} (hb : 0 < b) :
    (∀ᶠ n in atTop, ∃ m : ℕ, gammaMediantDen n ∣ b * 3 * 9 ^ m) ↔
      ∃ m : ℕ, IntegerMultiple (b * 3 * 9 ^ m) γ := by
  have hx : semanticValue gammaDkReal ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [gammaDkReal_semantic]; exact gamma_unit_interval
  constructor
  · intro h
    by_cases hi : Irrational (semanticValue gammaDkReal)
    · have ht : Tendsto gammaMediantDen atTop atTop :=
        adaptive_denomSum_atTop gammaDkReal (depth := id) tendsto_id hx hi
      have hd : ∀ᶠ n in atTop, 3 ∣ gammaMediantDen n := by
        filter_upwards [h, ht.eventually (eventually_gt_atTop b)] with n hn hl
        obtain ⟨m, hm⟩ := hn
        by_contra he
        have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr he).symm
        have hp : (gammaMediantDen n).Coprime 9 := hc.mul_right hc
        have ha := (hc.mul_right (hp.pow_right m)).dvd_of_dvd_mul_right
          (show gammaMediantDen n ∣ b * (3 * 9 ^ m) by rwa [← mul_assoc])
        exact hl.not_ge (Nat.le_of_dvd hb ha)
      obtain ⟨N, hn⟩ := eventually_atTop.mp hd
      have he (i : ℕ) : gammaMediantDen (N + i) = gammaMediantDen N := by
        induction i with
        | zero => rfl
        | succ i ih =>
          have hh : gammaMediantDen (N + i + 1) = gammaMediantDen (N + i) ∨
              (gammaMediantDen (N + i)).Coprime (gammaMediantDen (N + i + 1)) ∧
              gammaMediantDen (N + i + 1) < 2 * gammaMediantDen (N + i) :=
            FareyState.observe_den (FareyState.run gammaInterval (N + i)) (gammaInterval (N + i))
          exact (hh.resolve_right (fun h' => Nat.not_coprime_of_dvd_of_dvd
            (by decide : 1 < 3) (hn _ (by omega)) (hn _ (by omega)) h'.1)).trans ih
      obtain ⟨n, hl, hn'⟩ := ((ht.eventually (eventually_gt_atTop (gammaMediantDen N))).and
        (eventually_ge_atTop N)).exists
      exact (hl.ne (by rw [← he (n - N), Nat.add_sub_of_le hn'])).elim
    · rw [FareyWindow.irrational_iff_no_collision hx] at hi
      push Not at hi
      obtain ⟨n, ⟨m, hm⟩, he⟩ :=
        (h.and (adaptive_stops gammaDkReal (depth := id) tendsto_id hi)).exists
      rw [gammaDkReal_semantic] at he
      exact ⟨m, he ▸ ((adaptive gammaDkReal id n).window.mediant_integerMultiple_iff _).mpr hm⟩
  · rintro ⟨m, hm⟩
    have h := eventual_mediant_dvd gammaDkReal (depth := id) tendsto_id hx (b * 3 * 9 ^ m)
    rw [gammaDkReal_semantic] at h
    exact h.mono fun _ hh => ⟨m, hh.mpr hm⟩

theorem ternary_dvd_iff {s b : ℕ} (hs : 0 < s) (hb : 0 < b) :
    (∃ m : ℕ, s ∣ b * 3 * 9 ^ m) ↔
      ∀ p : ℕ, p.Prime → p ≠ 3 → padicValNat p s ≤ padicValNat p b := by
  have he (m : ℕ) : b * 3 * 9 ^ m = b * 3 ^ (2 * m + 1) := by
    rw [pow_succ, pow_mul, mul_comm ((3 ^ 2) ^ m) 3, mul_assoc]
    norm_num
  simp_rw [he, ← Nat.factorization_prime_le_iff_dvd hs.ne' (by positivity : b * 3 ^ _ ≠ 0)]
  have h3 (m p : ℕ) (hp : p.Prime) (hn : p ≠ 3) :
      (b * 3 ^ m).factorization p = b.factorization p := by
    rw [Nat.factorization_mul hb.ne' (by positivity), Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd
        (fun h => hn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))]
    simp
  constructor
  · rintro ⟨m, h⟩ p hp hn
    simpa only [h3 _ p hp hn, Nat.factorization_def _ hp, ← Nat.padicValNat_def] using h p hp
  · intro h
    refine ⟨s.factorization 3, fun p hp => ?_⟩
    by_cases hn : p = 3
    · subst p
      rw [Nat.factorization_mul hb.ne' (by positivity), Finsupp.add_apply,
        Nat.factorization_pow_self Nat.prime_three]
      omega
    rw [h3 _ _ hp hn, Nat.factorization_def _ hp, Nat.factorization_def _ hp,
      ← Nat.padicValNat_def, ← Nat.padicValNat_def]
    exact h p hp hn

/-- 固定した実効倍率での三進位相の脱出と、3 以外の付値超過の共終性。 -/
theorem ternaryPhase_iff_carry_deficit (k : ℕ) :
    (∃ᶠ m in atTop, 1 / 10 ≤ ternaryPhase (reducedMultiplier k) m) ↔
      ∃ᶠ n in atTop, ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧
        padicValNat p (reducedScale k) + Lib.Cosmic.Gap.pascalCarries p (2 * k) k <
          padicValNat p (gammaMediantDen n) := by
  have hp : 0 < reducedMultiplier k := Nat.mul_pos (reducedScale_pos k) (Nat.centralBinom_pos k)
  simp only [Filter.Frequently, not_le, ternaryPhase_lock hp, ← ternary_clear_uniform hp]
  apply not_congr
  apply eventually_congr
  filter_upwards with n
  rw [ternary_dvd_iff (gammaMediantDen_pos n) hp]
  push Not
  exact forall_congr' fun p => forall_congr' fun h => by rw [reducedMultiplier_valuation k p h]

theorem gamma_irrational_iff_nonternary_deficit :
    Irrational γ ↔ ∀ k : ℕ, ∃ᶠ n in atTop, ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧
      padicValNat p (reducedScale k) + Lib.Cosmic.Gap.pascalCarries p (2 * k) k <
        padicValNat p (gammaMediantDen n) := by
  simp_rw [← ternaryPhase_iff_carry_deficit]
  constructor
  · intro h k
    exact gamma_irrational_iff_ternaryPhase.mp h _
      (Nat.mul_pos (reducedScale_pos k) (Nat.centralBinom_pos k))
  · intro h
    apply (irrational_iff_no_integer_multiple γ).mpr
    intro q hq hm
    have hd : q ∣ reducedMultiplier (q - 1) := by
      simpa only [Nat.sub_add_cancel hq] using succ_dvd_reducedMultiplier (q - 1)
    apply h (q - 1)
    simp only [not_le]
    apply (ternaryPhase_lock (Nat.mul_pos (reducedScale_pos _) (Nat.centralBinom_pos _))).mpr
    exact ⟨0, integerMultiple_of_dvd
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd 3) _) hm⟩

end DkMath.EulerGamma
