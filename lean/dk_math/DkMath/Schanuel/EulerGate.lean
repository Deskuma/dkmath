/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Schanuel.ComplexGN

#print "file: DkMath.Schanuel.EulerGate"

/-!
# 非零複素数への指数観測と可逆な入力尺度
-/

noncomputable section
namespace DkMath.Schanuel

def expUnit (z : ℂ) : ℂˣ := Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)

theorem expUnit_scale_descends_iff (a : ℂ) :
    (∃ f : ℂˣ → ℂˣ, ∀ z, f (expUnit z) = expUnit (a * z)) ↔ ∃ n : ℤ, a = n := by
  constructor
  · rintro ⟨f, hf⟩
    apply (exp_scale_descends_iff a).mp
    refine ⟨fun z => if h : z ≠ 0 then (f (Units.mk0 z h) : ℂ) else 0, fun z => ?_⟩
    simp only [dite_eq_left (Complex.exp_ne_zero z)]
    exact congrArg Units.val (hf z)
  · rintro ⟨n, rfl⟩
    refine ⟨fun z => z ^ n, fun z => Units.ext ?_⟩
    rw [Units.val_zpow_eq_zpow_val]
    exact (Complex.exp_int_mul z n).symm

/-- 可逆ならば逆尺度も指数観測を通過するので、両方とも整数である。 -/
theorem expUnit_scale_equiv_iff (a : ℂ) :
    (∃ f : ℂˣ ≃ ℂˣ, ∀ z, f (expUnit z) = expUnit (a * z)) ↔ a = 1 ∨ a = -1 := by
  constructor
  · rintro ⟨f, hf⟩
    have ha : a ≠ 0 := by
      intro h
      have he : expUnit 0 = expUnit (Real.pi * Complex.I) :=
        f.injective (by rw [hf, hf, h, zero_mul, zero_mul])
      have hc : Complex.exp 0 = Complex.exp (Real.pi * Complex.I) := congrArg Units.val he
      rw [Complex.exp_zero, Complex.exp_pi_mul_I] at hc
      norm_num at hc
    obtain ⟨n, hn⟩ := (expUnit_scale_descends_iff a).mp ⟨f, hf⟩
    obtain ⟨m, hm⟩ := (expUnit_scale_descends_iff a⁻¹).mp
      ⟨f.symm, fun z => by rw [Equiv.symm_apply_eq, hf, mul_inv_cancel_left₀ ha]⟩
    have hnm : (n : ℂ) * m = 1 := by rw [← hn, ← hm, mul_inv_cancel₀ ha]
    have he : n * m = 1 := by exact_mod_cast hnm
    have hu : IsUnit n := ⟨⟨n, m, he, (mul_comm _ _).trans he⟩, rfl⟩
    rw [hn]
    exact_mod_cast Int.isUnit_iff.mp hu
  · rintro (rfl | rfl)
    · exact ⟨Equiv.refl _, fun z => by rw [one_mul]; rfl⟩
    · refine ⟨Equiv.inv _, fun z => Units.ext ?_⟩
      change (Complex.exp z)⁻¹ = Complex.exp (-1 * z)
      rw [neg_one_mul, Complex.exp_neg]

theorem units_zpow_bijective_iff (n : ℤ) :
    Function.Bijective (fun w : ℂˣ => w ^ n) ↔ n = 1 ∨ n = -1 := by
  constructor
  · intro h
    have ha := (expUnit_scale_equiv_iff n).mp
      ⟨Equiv.ofBijective _ h, fun z => Units.ext (by
        change ((expUnit z ^ n : ℂˣ) : ℂ) = _
        rw [Units.val_zpow_eq_zpow_val]
        exact (Complex.exp_int_mul z n).symm)⟩
    exact_mod_cast ha
  · rintro (rfl | rfl)
    · simp only [zpow_one]
      exact Function.bijective_id
    · simpa using (Equiv.inv ℂˣ).bijective

end DkMath.Schanuel
