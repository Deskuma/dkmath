/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.FareyUpdate

#print "file: DkMath.EulerGamma.FareyRefinement"

namespace DkMath.EulerGamma
open Real Analysis Analysis.DkReal Lib.NumberTheory Lib.NumberTheory.FareyWindow
local notation "γ" => eulerMascheroniConstant

/-- 任意の二冪深度で使える上界。対数の下界も入力として更新できる。 -/
theorem dyadic_upper {k m : ℕ} (h : m + 2 = 2 ^ k) {l : ℝ} (hl : l ≤ log 2) :
    γ < harmonic (m + 1) - (k : ℝ) * l + 1 / (2 * ((m : ℝ) + 1)) := by
  have ht := tail_upper m
  unfold tail eulerMascheroniSeq at ht
  have he : ((m + 1 : ℕ) : ℝ) + 1 = 2 ^ k := by exact_mod_cast h
  rw [he, log_pow] at ht
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)]

def observation2048 : GapInterval :=
  ⟨observation1024.lo, 577215768 / 1000000000, by norm_num [observation1024, observation512]⟩

set_option maxRecDepth 16384 in
theorem gamma_mem_observation2048 :
    γ ∈ Set.Icc (observation2048.lo : ℝ) (observation2048.hi : ℝ) := by
  refine ⟨gamma_mem_observation1024.1, ?_⟩
  have hh : harmonic 2047 < 820159049057 / 100000000000 := by decide +kernel
  have hr := (Rat.cast_lt (K := ℝ)).mpr hh
  push_cast at hr
  have hu := dyadic_upper (m := 2046) (k := 11) (by decide) log_two_gt_d9.le
  norm_num [observation2048] at hu ⊢
  linarith

def gammaFarey4468 : FareyWindow := ⟨228, 395, 2351, 4073, by decide, by decide, by decide⟩

theorem observation2048_resume :
    follow observation2048 gammaFarey3283 3 = some gammaFarey4468 := by decide +kernel

theorem gamma_inside_4468 : gammaFarey4468.Inside γ :=
  follow_inside gamma_mem_observation2048 gamma_inside_3283 observation2048_resume

theorem gamma_lt_mediant22 : γ < 1895 / 3283 := by
  have h := gamma_mem_observation2048.2
  norm_num [observation2048] at h
  linarith

theorem gamma_denominator_lower_4468 {q : ℕ} (hq : 0 < q) (hm : IntegerMultiple q γ) :
    4468 ≤ q :=
  gammaFarey4468.denominator_lower γ hq gamma_inside_4468 hm

theorem observation2048_pending : follow observation2048 gammaFarey3283 4 = none := by
  rw [show 4 = 3 + 1 by rfl, follow, observation2048_resume, Option.bind_some]
  exact (pending_iff _ _).mpr (by decide +kernel)

end DkMath.EulerGamma
