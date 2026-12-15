/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Lib.Cosmic.IntrinsicE
import DkMath.CosmicFormula.Rotation.CF2D.IntrinsicBounds
import Mathlib

#print "file: DkMath.Schanuel.Rectangles"

/-!
# GN と CF2D の長方形による多項式の零点排除

二つの精度は独立に進める。GN の次数を d + 1 とし、次数ゼロを除く。
-/

noncomputable section
namespace DkMath.Schanuel
open CosmicFormula CosmicFormula.Rotation.CF2D Filter Set
open scoped Topology

def enclosure (d n : ℕ) : Set (ℝ × ℝ) :=
  Icc (normalizedGNQ (d + 1) : ℝ) (cosmicExpUpperQ (d + 1) : ℝ) ×ˢ
    Icc (areaApprox n) (outerApprox n)

theorem constants_mem_enclosure (d n : ℕ) : (intrinsicE, intrinsicPi) ∈ enclosure d n :=
  let h := intrinsicE_rational_bounds (Nat.succ_pos d)
  ⟨⟨h.1.le, h.2.le⟩, intrinsicPi_bounds n⟩

theorem eventually_enclosure_subset {U : Set (ℝ × ℝ)} (hu : U ∈ 𝓝 (intrinsicE, intrinsicPi)) :
    ∀ᶠ k : ℕ × ℕ in atTop, enclosure k.1 k.2 ⊆ U := by
  obtain ⟨r, hr, hU⟩ := Metric.mem_nhds_iff.mp hu
  have h₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have h₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hd : Tendsto (fun k : ℕ × ℕ => k.1 + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp h₁
  filter_upwards [(tendsto_normalizedGNQ_intrinsicE.comp hd).eventually
      (lt_mem_nhds (sub_lt_self _ hr)),
    (tendsto_cosmicExpUpper_intrinsicE.comp hd).eventually (gt_mem_nhds (lt_add_of_pos_right _ hr)),
    (tendsto_areaApprox_intrinsicPi.comp h₂).eventually
      (lt_mem_nhds (sub_lt_self _ hr)),
    (tendsto_outerApprox_intrinsicPi.comp h₂).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hr))] with k hl hu ha hb
  rintro ⟨x, y⟩ ⟨⟨hx, hx'⟩, hy, hy'⟩
  apply hU
  simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
  simp only [Function.comp_apply] at hl hu ha hb
  rw [cosmicExpUpperQ_cast] at hx'
  constructor <;> constructor <;> linarith

theorem iInter_enclosure : (⋂ d, ⋂ n, enclosure d n) = {(intrinsicE, intrinsicPi)} := by
  ext z
  simp only [mem_iInter, mem_singleton_iff]
  refine ⟨fun h => ?_, by rintro rfl; exact constants_mem_enclosure⟩
  by_contra hn
  obtain ⟨k, hk⟩ := (eventually_enclosure_subset
    (isClosed_singleton.isOpen_compl.mem_nhds (show (intrinsicE, intrinsicPi) ∈ {z}ᶜ
      from Ne.symm hn))).exists
  exact hk (h k.1 k.2) rfl

/-- 連続な観測量の非零性は有限段階で判定できる。 -/
theorem nonzero_iff_enclosure {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    f (intrinsicE, intrinsicPi) ≠ 0 ↔ ∃ d n, ∀ z ∈ enclosure d n, f z ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (eventually_enclosure_subset (hf.continuousAt (compl_singleton_mem_nhds h))).exists
    exact ⟨k.1, k.2, fun _ hz => hk hz⟩
  · rintro ⟨d, n, h⟩
    exact h _ (constants_mem_enclosure d n)

abbrev IntPoly := MvPolynomial (Fin 2) ℤ

def observe (p : IntPoly) (z : ℝ × ℝ) : ℝ := MvPolynomial.aeval ![z.1, z.2] p

theorem continuous_observe (p : IntPoly) : Continuous (observe p) := by
  unfold observe
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    apply hp.mul
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd

open MvPolynomial in
attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- 整数係数の判定を有理数係数へ移す。分母を局所化で一括して払う。 -/
theorem independent_rat_iff_int {ι : Type*} (x : ι → ℝ) :
    AlgebraicIndependent ℚ x ↔ AlgebraicIndependent ℤ x := by
  refine ⟨AlgebraicIndependent.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ),
    fun h => algebraicIndependent_iff.mpr fun p hp => ?_⟩
  let M := (nonZeroDivisors ℤ).map (C (σ := ι))
  let f := algebraMap (MvPolynomial ι ℤ) (MvPolynomial ι ℚ)
  obtain ⟨⟨q, m⟩, hq⟩ := IsLocalization.surj M p
  change p * f m = f q at hq
  have he : aeval x (f q) = aeval x q := by
    simp only [f, MvPolynomial.algebraMap_def]
    clear hq
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]
  rw [← hq, map_mul, hp, zero_mul] at he
  have hq0 := h.eq_zero_of_aeval_eq_zero q he.symm
  rw [hq0, map_zero] at hq
  exact (mul_eq_zero.mp hq).resolve_right (IsLocalization.map_units (MvPolynomial ι ℚ) m).ne_zero

theorem independent_iff_exclusion :
    AlgebraicIndependent ℚ ![intrinsicE, intrinsicPi] ↔
      ∀ p : IntPoly, p ≠ 0 → ∃ d n, ∀ z ∈ enclosure d n, observe p z ≠ 0 := by
  rw [independent_rat_iff_int, algebraicIndependent_iff]
  constructor
  · exact fun h p hp => (nonzero_iff_enclosure (continuous_observe p)).mp
      (fun he => hp (h p he))
  · intro h p hp
    by_contra hn
    exact (nonzero_iff_enclosure (continuous_observe p)).mpr (h p hn) hp

/-- 次数と係数の絶対値に同時に上限を設ける。 -/
def boundedPolys (D H : ℕ) : Set IntPoly :=
  {p | p ≠ 0 ∧ p.totalDegree ≤ D ∧ ∀ m, |p.coeff m| ≤ (H : ℤ)}

theorem boundedPolys_finite (D H : ℕ) : (boundedPolys D H).Finite := by
  let b : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => D)
  let t := Iic b
  have : Finite t := (finite_Iic b).to_subtype
  let f : IntPoly → t → ℤ := fun p m => p.coeff m
  have hzero {p : IntPoly} (hp : p ∈ boundedPolys D H) {m : Fin 2 →₀ ℕ} (hm : m ∉ t) :
      p.coeff m = 0 := by
    apply MvPolynomial.notMem_support_iff.mp
    intro hs
    exact hm (show m ≤ b from fun i =>
      (MvPolynomial.monomial_le_degreeOf i hs).trans ((p.degreeOf_le_totalDegree i).trans hp.2.1))
  refine Set.Finite.of_injOn (f := f) (t := Icc (fun _ => -(H : ℤ)) (fun _ => (H : ℤ)))
    ?_ ?_ (finite_Icc _ _)
  · intro p hp
    exact ⟨fun m => (abs_le.mp (hp.2.2 m)).1, fun m => (abs_le.mp (hp.2.2 m)).2⟩
  · intro p hp q hq he
    ext m
    by_cases hm : m ∈ t
    · exact congrFun he ⟨m, hm⟩
    · rw [hzero hp hm, hzero hq hm]

theorem mem_some_boundedPolys {p : IntPoly} (hp : p ≠ 0) :
    ∃ D H, p ∈ boundedPolys D H := by
  refine ⟨p.totalDegree, p.support.sup (fun m => (p.coeff m).natAbs), hp, le_rfl, fun m => ?_⟩
  by_cases hm : m ∈ p.support
  · rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.le_sup (f := fun m => (p.coeff m).natAbs) hm
  · rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]
    exact Int.natCast_nonneg _

/-- 有限族なら共通の正の余裕を保ち、長方形全体で零点を排除できる。 -/
theorem finite_uniform_separation {S : Set IntPoly} (hs : S.Finite)
    (h : ∀ p ∈ S, observe p (intrinsicE, intrinsicPi) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ × ℕ in atTop,
      ∀ p ∈ S, ∀ z ∈ enclosure k.1 k.2, ε < |observe p z| := by
  have he : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ∀ p ∈ S, ε < |observe p (intrinsicE, intrinsicPi)| :=
    hs.eventually_all.mpr fun p hp => gt_mem_nhds (abs_pos.mpr (h p hp))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, he'⟩ := (hpos.and (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ε, hε, hs.eventually_all.mpr fun p hp => ?_⟩
  exact eventually_enclosure_subset ((continuous_observe p).abs.continuousAt
    (lt_mem_nhds (he' p hp)))

theorem independent_iff_uniform_separation :
    AlgebraicIndependent ℚ ![intrinsicE, intrinsicPi] ↔
      ∀ D H, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ × ℕ in atTop,
        ∀ p ∈ boundedPolys D H, ∀ z ∈ enclosure k.1 k.2, ε < |observe p z| := by
  rw [independent_iff_exclusion]
  constructor
  · intro h D H
    exact finite_uniform_separation (boundedPolys_finite D H) fun p hp =>
      (nonzero_iff_enclosure (continuous_observe p)).mpr (h p hp.1)
  · intro h p hp
    obtain ⟨D, H, hm⟩ := mem_some_boundedPolys hp
    obtain ⟨ε, he, hev⟩ := h D H
    obtain ⟨k, hk⟩ := hev.exists
    exact ⟨k.1, k.2, fun z hz => abs_pos.mp (he.trans (hk p hm z hz))⟩

open CosmicFormula.Rotation.CF2D.QuadrantUnitKernel

/-- 二分核の両座標は、各有限段階では代数的である。 -/
theorem sequence_algebraic (n : ℕ) :
    IsAlgebraic ℚ (sequence n).core ∧ IsAlgebraic ℚ (sequence n).beam := by
  have h₂ : IsAlgebraic ℚ (2 : ℝ) := by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
  induction n with
  | zero => exact ⟨isAlgebraic_zero, isAlgebraic_one⟩
  | succ n ih =>
    have hc : 0 ≤ (sequence n).core := (sequence n).core_nonneg
    constructor
    · apply IsAlgebraic.of_pow (n := 2) (by decide)
      change IsAlgebraic ℚ (Real.sqrt ((1 + (sequence n).core) / 2) ^ 2)
      rw [Real.sq_sqrt (by positivity)]
      rw [div_eq_mul_inv]
      exact (isAlgebraic_one.add ih.1).mul h₂.inv
    · apply IsAlgebraic.of_pow (n := 2) (by decide)
      change IsAlgebraic ℚ (Real.sqrt ((1 - (sequence n).core) / 2) ^ 2)
      rw [Real.sq_sqrt (by linarith [(sequence n).core_le_one])]
      rw [div_eq_mul_inv]
      exact (isAlgebraic_one.sub ih.1).mul h₂.inv

theorem areaApprox_algebraic (n : ℕ) : IsAlgebraic ℚ (areaApprox n) := by
  have h₂ : IsAlgebraic ℚ (2 : ℝ) := by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
  exact (h₂.pow _).mul (sequence_algebraic n).2

theorem outerApprox_algebraic (n : ℕ) : IsAlgebraic ℚ (outerApprox n) := by
  rw [outerApprox, div_eq_mul_inv]
  exact (areaApprox_algebraic (n + 1)).mul (sequence_algebraic _).1.inv

/-- 二度の二分だけで、内側の面積が 3 を超える。 -/
theorem three_lt_areaApprox_two : 3 < areaApprox 2 := by
  rw [← halfPerimeterApprox_eq_areaApprox_succ 1, halfPerimeterApprox]
  have hc : (QuadrantUnitKernel.sequence 1).core < 23 / 32 := by
    change Real.sqrt ((1 + 0) / 2) < 23 / 32
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hr : 3 / 4 < Real.sqrt (2 - 2 * (QuadrantUnitKernel.sequence 1).core) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  norm_num
  linarith

/-- GN の次数 5、二分深さ 2 以降は全長方形を直線 x = 3 と y = 3 で分離できる。 -/
theorem enclosure_separated_by_three {d n : ℕ} (hd : 4 ≤ d) (hn : 2 ≤ n)
    {z : ℝ × ℝ} (hz : z ∈ enclosure d n) : z.1 < 3 ∧ 3 < z.2 := by
  have hu := hz.1.2
  rw [cosmicExpUpperQ_cast] at hu
  have h₅ : cosmicExpUpper (4 + 1) < 3 := by norm_num [cosmicExpUpper]
  exact ⟨(hu.trans (cosmicExpUpper_strictAnti.antitone hd)).trans_lt h₅,
    three_lt_areaApprox_two.trans_le ((areaApprox_monotone hn).trans hz.2.1)⟩

theorem intrinsicE_lt_intrinsicPi : intrinsicE < intrinsicPi := by
  obtain ⟨he, hp⟩ := enclosure_separated_by_three le_rfl le_rfl (constants_mem_enclosure 4 2)
  exact he.trans hp

theorem eventually_avoids_diagonal :
    ∀ᶠ k : ℕ × ℕ in atTop, ∀ z ∈ enclosure k.1 k.2, z.1 < z.2 := by
  filter_upwards [eventually_ge_atTop ((4, 2) : ℕ × ℕ)] with k hk z hz
  obtain ⟨he, hp⟩ := enclosure_separated_by_three hk.1 hk.2 hz
  exact he.trans hp

end DkMath.Schanuel
