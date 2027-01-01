/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.Analysis.DkReal.FareyUpdate
import DkMath.EulerGamma.FareyCertificate
import DkMath.EulerGamma.SondowTheorems

#print "file: DkMath.EulerGamma.FareyUpdate"

namespace DkMath.EulerGamma
open Real Analysis Analysis.DkReal Lib.NumberTheory Lib.NumberTheory.FareyWindow
local notation "γ" => eulerMascheroniConstant

theorem gamma_irrational_iff_follow :
    Irrational γ ↔ ∀ k : ℕ, ∃ n : ℕ, ∃ v, follow (gammaInterval n) initial k = some v := by
  have h := irrational_iff_follow gammaDkReal (by rw [gammaDkReal_semantic]; exact gamma_unit_interval)
  rw [gammaDkReal_semantic] at h
  exact h

/-- 調和数を一度だけ評価して得る固定精度の証明書。 -/
def observation512 : GapInterval :=
  ⟨57721534 / 100000000, 57721727 / 100000000, by norm_num⟩

set_option maxRecDepth 4096 in
theorem gamma_mem_observation512 :
    γ ∈ Set.Icc (observation512.lo : ℝ) (observation512.hi : ℝ) := by
  have hh : 68145634095 / 10000000000 < harmonic 511 ∧
      harmonic 511 < 68145634096 / 10000000000 := by decide +kernel
  have hh' : (68145634095 : ℝ) / 10000000000 < harmonic 511 ∧
      (harmonic 511 : ℝ) < 68145634096 / 10000000000 := by
    have h := And.intro ((Rat.cast_lt (K := ℝ)).mpr hh.1) ((Rat.cast_lt (K := ℝ)).mpr hh.2)
    push_cast at h
    exact h
  have hl := tail_lower 511
  have hu := tail_upper 510
  change tail 511 < _ at hu
  unfold tail eulerMascheroniSeq at hl hu
  norm_num at hl hu
  have he : log 512 = 9 * log 2 := by
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, log_pow]
    norm_num
  norm_num [observation512, Set.mem_Icc]
  constructor <;> linarith [hh'.1, hh'.2, log_two_gt_d9, log_two_lt_d9]

def gammaFarey1308 : FareyWindow := ⟨228, 395, 527, 913, by decide, by decide, by decide⟩

theorem observation512_path :
    follow observation512 initial 16 = some gammaFarey1308 := by
  decide +kernel

theorem observation512_pending : follow observation512 initial 17 = none := by
  rw [follow, observation512_path, Option.bind_some]
  exact (pending_iff _ _).mpr (by decide +kernel)

theorem gamma_inside_1308 : gammaFarey1308.Inside γ :=
  follow_inside gamma_mem_observation512 (orbit_inside gamma_unit_interval 0) observation512_path

theorem gamma_denominator_lower_1308 {q : ℕ} (hq : 0 < q) (hm : IntegerMultiple q γ) :
    1308 ≤ q :=
  gammaFarey1308.denominator_lower γ hq gamma_inside_1308 hm

theorem gamma_common_depth_1307 :
    ∃ n, ∀ q : ℕ, 0 < q → q ≤ 1307 → gridCount gammaDkReal q n = 0 := by
  apply common_depth_of_farey gammaDkReal (w := gammaFarey1308)
  rw [gammaDkReal_semantic]
  exact gamma_inside_1308

theorem gamma_pending_iff (w : FareyWindow) :
    (∀ n, selectStep (gammaInterval n) w = none) ↔ γ = w.mediant := by
  have h := always_pending_iff gammaDkReal w
  rw [gammaDkReal_semantic] at h
  exact h

/-- 媒介分数の分子と分母から、相殺に必要な二つの係数を固定する。 -/
theorem gamma_pending_iff_gap_balance (w : FareyWindow) :
    (∀ n, selectStep (gammaInterval n) w = none) ↔
      (((w.b : ℝ) + w.d) - (w.a + (w.c : ℝ))) * (∑' i : ℕ, localGap (i + 1)) =
        (w.a + (w.c : ℝ)) * (∑' i : ℕ, backwardGap ((i : ℝ) + 2)) := by
  have hb := w.hb
  rw [gamma_pending_iff, mediant, eq_div_iff (by positivity),
    localGap_hasSum.tsum_eq, backwardGap_hasSum.tsum_eq]
  constructor <;> intro h <;> linarith only [h]

/-- 媒介分母を含む実効倍率で Sondow 判定が不一致なら、有限精度で分岐できる。 -/
theorem gamma_eventually_step_of_mismatch (w : FareyWindow) {k : ℕ}
    (hk : 256 ≤ k) (hd : w.b + w.d ∣ reducedMultiplier k)
    (hm : Int.fract (reducedLog k) ≠ reducedScaled k) :
    ∀ᶠ n in Filter.atTop, selectStep (gammaInterval n) w = some (w.step γ) := by
  have hne : γ ≠ w.mediant := by
    intro he
    have hr : (mediantQ w : ℝ) = γ := (cast_mediantQ w).trans he.symm
    apply reduced_mismatch_excludes_denominator hk hm _ hr
    refine dvd_trans (den_dvd_of_cast_mul (Nat.add_pos_left w.hb _) (z := w.a + w.c) ?_) hd
    rw [Nat.cast_add, Int.cast_add, cast_mediantQ, mediant]
    have hb := w.hb
    field_simp
  have h := eventually_step gammaDkReal w (by rwa [gammaDkReal_semantic])
  rw [gammaDkReal_semantic] at h
  exact h

/-- 同じ 16 手が既存の DkReal 表現でも十分な深度で再現される。 -/
theorem gamma_eventually_follow16 :
    ∀ᶠ n in Filter.atTop, follow (gammaInterval n) initial 16 = some gammaFarey1308 := by
  obtain ⟨he, hn⟩ := follow_sound gamma_mem_observation512 observation512_path
  have h := eventually_follow_iff gammaDkReal 16
  rw [gammaDkReal_semantic] at h
  rw [he]
  exact h.mpr hn

set_option maxHeartbeats 1000000 in
-- The generic follow_sound induction expands the rational interval certificate.
/-- 第 17 手の永久保留を、前後の無限和の一つの等式に還元する。 -/
theorem gamma_pending17_iff :
    (∀ n, follow (gammaInterval n) initial 17 = none) ↔
      553 * (∑' i : ℕ, localGap (i + 1)) =
        755 * (∑' i : ℕ, backwardGap ((i : ℝ) + 2)) := by
  have hb := gamma_pending_iff_gap_balance gammaFarey1308
  norm_num [gammaFarey1308] at hb
  rw [← hb, gamma_pending_iff]
  constructor
  · intro h
    by_contra hne
    have he := eventually_step gammaDkReal gammaFarey1308 (by rwa [gammaDkReal_semantic])
    obtain ⟨n, hn, hs⟩ := (gamma_eventually_follow16.and he).exists
    specialize h n
    rw [show 17 = 16 + 1 by rfl, follow, hn, Option.bind_some] at h
    exact (Option.some_ne_none _ (hs.symm.trans h))
  · intro he n
    have hp := (gamma_pending_iff gammaFarey1308).mpr he n
    rw [show 17 = 16 + 1 by rfl, follow]
    cases hs : follow (gammaInterval n) initial 16 with
    | none => rfl
    | some v =>
      have hy : γ ∈ Set.Icc ((gammaInterval n).lo : ℝ) ((gammaInterval n).hi : ℝ) := by
        exact ⟨(gammaQ_contains n).1.le, (gammaQ_contains n).2.le⟩
      have hv := (follow_sound hy hs).1
      have hw := (follow_sound gamma_mem_observation512 observation512_path).1
      rw [hv.trans hw.symm]
      exact hp

/-- 下端を保持して上端だけを細分する。 -/
def observation1024 : GapInterval :=
  ⟨observation512.lo, 577216066 / 1000000000, by norm_num [observation512]⟩

set_option maxRecDepth 8192 in
theorem gamma_mem_observation1024 :
    γ ∈ Set.Icc (observation1024.lo : ℝ) (observation1024.hi : ℝ) := by
  refine ⟨gamma_mem_observation512.1, ?_⟩
  have hh : harmonic 1023 < 75081991098 / 10000000000 := by decide +kernel
  have hh' := (Rat.cast_lt (K := ℝ)).mpr hh
  push_cast at hh'
  have hu := tail_upper 1022
  change tail 1023 < _ at hu
  unfold tail eulerMascheroniSeq at hu
  norm_num at hu
  have he : log 1024 = 10 * log 2 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, log_pow]
    norm_num
  norm_num [observation1024]
  linarith [log_two_gt_d9]

def gammaFarey3283 : FareyWindow := ⟨228, 395, 1667, 2888, by decide, by decide, by decide⟩

theorem observation1024_resume :
    follow observation1024 gammaFarey1308 5 = some gammaFarey3283 := by decide +kernel

theorem gamma_inside_3283 : gammaFarey3283.Inside γ :=
  follow_inside gamma_mem_observation1024 gamma_inside_1308 observation1024_resume

theorem gamma_denominator_lower_3283 {q : ℕ} (hq : 0 < q) (hm : IntegerMultiple q γ) :
    3283 ≤ q :=
  gammaFarey3283.denominator_lower γ hq gamma_inside_3283 hm

theorem gap_balance_lower {p q : ℕ} (hp : 0 < p)
    (he : (p : ℝ) * (∑' i : ℕ, localGap (i + 1)) =
      (q : ℝ) * (∑' i : ℕ, backwardGap ((i : ℝ) + 2))) : 3283 ≤ p + q := by
  rw [localGap_hasSum.tsum_eq, backwardGap_hasSum.tsum_eq] at he
  apply gamma_denominator_lower_3283 (by omega)
  refine ⟨q, ?_⟩
  push_cast
  linarith

theorem gamma_follow17_resolved :
    ∃ n, follow (gammaInterval n) initial 17 ≠ none := by
  by_contra! h
  have he := gamma_pending17_iff.mp h
  have := gap_balance_lower (p := 553) (q := 755) (by decide) (by simpa using he)
  omega

theorem observation1024_path :
    follow observation1024 initial 21 = some gammaFarey3283 := by decide +kernel

theorem observation1024_pending :
    follow observation1024 initial 22 = none := by
  rw [show 22 = 21 + 1 by rfl, follow, observation1024_path, Option.bind_some]
  exact (pending_iff _ _).mpr (by decide +kernel)

theorem gamma_eventually_follow21 :
    ∀ᶠ n in Filter.atTop, follow (gammaInterval n) initial 21 = some gammaFarey3283 := by
  obtain ⟨he, hn⟩ := follow_sound gamma_mem_observation1024 observation1024_path
  have h := eventually_follow_iff gammaDkReal 21
  rw [gammaDkReal_semantic] at h
  rw [he]
  exact h.mpr hn

theorem gamma_common_depth_3282 :
    ∃ n, ∀ q : ℕ, 0 < q → q ≤ 3282 → gridCount gammaDkReal q n = 0 := by
  apply common_depth_of_farey gammaDkReal (w := gammaFarey3283)
  rw [gammaDkReal_semantic]
  exact gamma_inside_3283

end DkMath.EulerGamma
