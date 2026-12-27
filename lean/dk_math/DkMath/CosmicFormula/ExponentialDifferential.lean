/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.IntrinsicEBridge
import DkMath.Lib.NumberTheory.PrimeLogIndependence
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicPiBridge
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing

#print "file: DkMath.CosmicFormula.ExponentialDifferential"

/-!
# 指数関数と普遍微分の差

複素数体の有理数体上の普遍微分 D に対し、D z と exp(z) の対数微分との差を取る。
Leibniz 則と指数の加法公式で有理線形性を得る。有限集合の像の複素次元は
元の有理次元以下である。逆向きの次元評価はここでは仮定しない。
-/

noncomputable section
namespace DkMath.CosmicFormula
open KaehlerDifferential Rotation.CF2D

/-- 対数微分はベクトル空間上のスカラー作用で書く。 -/
def expDifferentialBody (z : ℂ) : Ω[ℂ⁄ℚ] := (Complex.exp z)⁻¹ • D ℚ ℂ (Complex.exp z)

theorem expDifferentialBody_add (x y : ℂ) :
    expDifferentialBody (x + y) = expDifferentialBody x + expDifferentialBody y := by
  unfold expDifferentialBody
  rw [Complex.exp_add, Derivation.leibniz, smul_add, smul_smul, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero x), mul_one,
    mul_right_comm, inv_mul_cancel₀ (Complex.exp_ne_zero y), one_mul, add_comm]

/-- 普遍微分と指数の対数微分の差 w は有理線形写像になる。 -/
def expDifferentialGap : ℂ →ₗ[ℚ] Ω[ℂ⁄ℚ] :=
  AddMonoidHom.toRatLinearMap
    { toFun := fun z => D ℚ ℂ z - expDifferentialBody z
      map_zero' := by simp [expDifferentialBody]
      map_add' := by
        intro x y
        rw [map_add, expDifferentialBody_add]
        abel }

theorem differential_eq_body_add_gap (z : ℂ) :
    D ℚ ℂ z = expDifferentialBody z + expDifferentialGap z :=
  (add_sub_cancel _ _).symm

theorem expDifferentialGap_add (x y : ℂ) :
    expDifferentialGap (x + y) = expDifferentialGap x + expDifferentialGap y :=
  map_add _ _ _

/-- 有理線形写像の像を取り、さらに係数を複素数へ拡げると、次元は増えない。 -/
theorem expDifferentialGap_finrank_le {s : Set ℂ} (hs : s.Finite) :
    Module.finrank ℂ (Submodule.span ℂ (expDifferentialGap '' s)) ≤
      Module.finrank ℚ (Submodule.span ℚ s) := by
  have : Module.Finite ℚ (Submodule.span ℚ s) := Module.Finite.of_fg (Submodule.fg_span hs)
  refine le_trans (b := Module.finrank ℚ (Submodule.span ℚ (expDifferentialGap '' s)))
    (Submodule.finrank_span_le_finrank_span (hs.image _)) ?_
  rw [← Submodule.map_span]
  exact Submodule.finrank_map_le _ _

/-- 素数の実対数は指数を取ると自然数に戻るため、対数微分の項が消える。 -/
theorem expDifferentialGap_primeLog (p : Nat.Primes) :
    expDifferentialGap (Real.log p.val) = D ℚ ℂ (Real.log p.val) := by
  change D ℚ ℂ _ - expDifferentialBody _ = _
  rw [expDifferentialBody, ← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast p.property.pos),
    Complex.ofReal_natCast, Derivation.map_natCast, smul_zero, sub_zero]

theorem expDifferentialGap_one :
    expDifferentialGap 1 = -(intrinsicE : ℂ)⁻¹ • D ℚ ℂ (intrinsicE : ℂ) := by
  change D ℚ ℂ 1 - expDifferentialBody 1 = _
  rw [Derivation.map_one_eq_zero, zero_sub, expDifferentialBody, intrinsicE_eq_exp_one,
    Complex.ofReal_exp, Complex.ofReal_one, neg_smul]

theorem expDifferentialGap_halfTurn :
    expDifferentialGap (intrinsicPi * Complex.I) = D ℚ ℂ (intrinsicPi * Complex.I) := by
  change D ℚ ℂ _ - expDifferentialBody _ = _
  rw [expDifferentialBody, intrinsicPi_eq_real_pi, Complex.exp_pi_mul_I, map_neg,
    Derivation.map_one_eq_zero, neg_zero, smul_zero, sub_zero]

/-- i² = −1 を普遍微分すると (2i) • D i = 0。複素数体では 2i を消去できる。 -/
theorem kaehlerDifferential_I : D ℚ ℂ Complex.I = 0 := by
  have h : (Complex.I + Complex.I) • D ℚ ℂ Complex.I = 0 := by
    rw [add_smul, ← Derivation.leibniz, Complex.I_mul_I, map_neg,
      Derivation.map_one_eq_zero, neg_zero]
  rw [← two_mul] at h
  exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)

/-- 半周点での差分は π の普遍微分に i を掛けたものに等しい。 -/
theorem expDifferentialGap_halfTurn_eq_I_smul :
    expDifferentialGap (intrinsicPi * Complex.I) = Complex.I • D ℚ ℂ (intrinsicPi : ℂ) := by
  rw [expDifferentialGap_halfTurn, Derivation.leibniz, kaehlerDifferential_I, smul_zero, zero_add]

/-- 1 と虚軸上の半周点の有理線形独立性。 -/
theorem one_halfTurn_linearIndependent :
    LinearIndependent ℚ ![(1 : ℂ), intrinsicPi * Complex.I] := by
  rw [linearIndependent_fin2]
  change (intrinsicPi : ℂ) * Complex.I ≠ 0 ∧
    ∀ q : ℚ, q • ((intrinsicPi : ℂ) * Complex.I) ≠ 1
  refine ⟨mul_ne_zero (by exact_mod_cast intrinsicPi_pos.ne') Complex.I_ne_zero, ?_⟩
  intro q h
  have := congrArg Complex.re h
  simp [Complex.smul_re] at this

/-- 素数の実対数の有理線形包は実軸に留まり、虚軸の半周点を含まない。 -/
theorem halfTurn_primeLog_linearIndependent :
    LinearIndependent ℚ (fun o : Option Nat.Primes =>
      Option.casesOn' o (intrinsicPi * Complex.I) (fun p => (Real.log p.val : ℂ))) := by
  have hl : LinearIndependent ℚ (fun p : Nat.Primes => (Real.log p.val : ℂ)) :=
    NumberTheory.primeLog_linearIndependent.map'
      (Complex.ofRealAm.toLinearMap.restrictScalars ℚ)
      (LinearMap.ker_eq_bot.mpr (fun _ _ h => Complex.ofReal_injective h))
  apply hl.option
  intro h
  have hi : ((intrinsicPi : ℂ) * Complex.I).im = 0 := by
    refine Submodule.span_induction (p := fun z _ => z.im = 0) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨p, rfl⟩
      rfl
    · rfl
    · intro x y _ _ hx hy
      rw [Complex.add_im, hx, hy, zero_add]
    · intro q x _ hx
      rw [Complex.smul_im, hx, smul_zero]
  simp [intrinsicPi_pos.ne'] at hi

end DkMath.CosmicFormula
