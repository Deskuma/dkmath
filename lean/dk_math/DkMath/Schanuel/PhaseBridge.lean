/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Schanuel.ComplexGN
import DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseCompletion

#print "file: DkMath.Schanuel.PhaseBridge"

/-!
# 内在的な二分位相と複素 GN の接続

符号付き二分位相で一致を確かめ、連続拡張の一意性を使う。
-/

noncomputable section
namespace DkMath.Schanuel
open CosmicFormula.Rotation.CF2D QuadrantUnitKernel SignedDyadic Filter
open scoped Topology

def kernelComplex : UnitKernel ℝ →* ℂ where
  toFun k := ⟨k.val.core, k.val.beam⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem kernelComplex_zpow (k : UnitKernel ℝ) (j : ℤ) :
    kernelComplex (k ^ j) = kernelComplex k ^ j :=
  (congrArg Units.val (map_zpow kernelComplex.toHomUnits k j)).trans
    (Units.val_zpow_eq_zpow_val _ _)

theorem kernelComplex_sequence (n : ℕ) :
    kernelComplex (sequence n).kernel = Complex.exp (dyadicAngle n * Complex.I) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]
    exact (sequence_trig n).1
  · rw [Complex.exp_ofReal_mul_I_im]
    exact (sequence_trig n).2

theorem kernelComplex_dyadic (a : SignedDyadic) :
    kernelComplex (dyadicKernel a) = Complex.exp ((2 * Real.pi * (a : ℝ) : ℝ) * Complex.I) := by
  obtain ⟨n, j, h⟩ := a.repr
  rw [show a = sample n j from Subtype.ext h.symm, dyadicKernel_sample, coe_sample,
    kernelComplex_zpow, kernelComplex_sequence, ← Complex.exp_int_mul]
  congr 1
  rw [← mul_assoc]
  congr 1
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul]
  congr 1
  unfold phaseAt phaseCount dyadicAngle
  rw [pow_succ]
  field_simp
  ring

/-- 一周を 1 とする内在位相は指数関数の回転と全実数上で一致する。 -/
theorem kernelComplex_intrinsic (t : ℝ) :
    kernelComplex (intrinsicKernel t) =
      Complex.exp ((2 * intrinsicPi * t : ℝ) * Complex.I) := by
  rw [intrinsicPi_eq_real_pi]
  let g := fun x : ℝ => Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
  have hg : Continuous g := by unfold g; fun_prop
  have hf : (fun x => Vec.mk (g x).re (g x).im) = intrinsicPoint := by
    apply intrinsicPoint_unique
    · exact continuous_vec_iff.mpr ⟨Complex.continuous_re.comp hg, Complex.continuous_im.comp hg⟩
    · intro a
      rw [show g a = _ from (kernelComplex_dyadic a).symm]
      rfl
  change Complex.mk (intrinsicPoint t).core (intrinsicPoint t).beam = g t
  rw [← hf]

/-- 内接多角形の面積を尺度にして任意の内在位相を単一の GN 列で回収する。 -/
theorem tendsto_complexGN_intrinsicKernel (t : ℝ) :
    Tendsto (fun m => complexGN m 1 ((2 * areaApprox m * t : ℝ) * Complex.I))
      atTop (𝓝 (kernelComplex (intrinsicKernel t))) := by
  rw [kernelComplex_intrinsic]
  exact tendsto_complexGN (Eventually.of_forall fun _ => one_ne_zero)
    (((Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_areaApprox_intrinsicPi.const_mul 2).mul_const t)).mul_const Complex.I)

end DkMath.Schanuel
