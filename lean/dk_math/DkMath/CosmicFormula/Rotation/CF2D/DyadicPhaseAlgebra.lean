/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.CosmicFormula.Rotation.CF2D.DyadicPhase

#print "file: DkMath.CosmicFormula.Rotation.CF2D.DyadicPhaseAlgebra"

/-!
# 符号付き二分有理位相

周回を保持する実数の加法部分群上で核を定める。整数冪の細分化で表示の選択を
消去し、既存の半開区間の頂点と照合する。床による近似は負の位相でも下側から収束する。
-/

noncomputable section
open Filter Topology
namespace DkMath.CosmicFormula.Rotation.CF2D.QuadrantUnitKernel

/-- 第 n 段階の一周の分割数を実数で表したもの。 -/
def phaseCount (n : ℕ) : ℝ := 4 * 2 ^ n

theorem phaseCount_pos (n : ℕ) : 0 < phaseCount n := by
  unfold phaseCount
  positivity

/-- 整数の分子を許し、周回数も保持する。 -/
def phaseAt (n : ℕ) (j : ℤ) : ℝ := j / phaseCount n

theorem phaseAt_rat (n : ℕ) (j : ℤ) :
    phaseAt n j = ((j / (4 * 2 ^ n) : ℚ) : ℝ) := by
  simp [phaseAt, phaseCount]

theorem phaseAt_add (n : ℕ) (j k : ℤ) :
    phaseAt n (j + k) = phaseAt n j + phaseAt n k := by
  rw [phaseAt, Int.cast_add, add_div]
  rfl

/-- 同じ細分化が位相と核の整数冪の両方を保つ。 -/
theorem refine_signed {n m : ℕ} (h : n ≤ m) (j : ℤ) :
    ∃ k : ℤ, phaseAt m k = phaseAt n j ∧
      (sequence m).kernel ^ k = (sequence n).kernel ^ j := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨j, rfl, rfl⟩
  | succ m _ ih =>
    obtain ⟨k, hk, hg⟩ := ih
    refine ⟨2 * k, ?_, ?_⟩
    · rw [← hk]
      simp only [phaseAt, phaseCount, Int.cast_mul, Int.cast_ofNat, pow_succ]
      field_simp
    · rw [zpow_mul, ← hg]
      have hs : (sequence (m + 1)).kernel ^ (2 : ℤ) = (sequence m).kernel :=
        (zpow_natCast _ 2).trans (sequence_kernel_sq m)
      rw [hs]

theorem dyadicKernel_wellDefined {n m : ℕ} {j k : ℤ} (h : phaseAt n j = phaseAt m k) :
    (sequence n).kernel ^ j = (sequence m).kernel ^ k := by
  obtain ⟨a, ha, hga⟩ := refine_signed (le_max_left n m) j
  obtain ⟨b, hb, hgb⟩ := refine_signed (le_max_right n m) k
  have he := ha.trans (h.trans hb.symm)
  unfold phaseAt at he
  have hab : a = b := by
    exact_mod_cast (div_left_inj' (phaseCount_pos _).ne').mp he
  rw [← hga, ← hgb, hab]

/-- 実数の部分群として通常の距離と加法を継承する。 -/
def signedDyadics : AddSubgroup ℝ where
  carrier := {t | ∃ n j, phaseAt n j = t}
  zero_mem' := ⟨0, 0, by simp [phaseAt]⟩
  neg_mem' := by
    rintro _ ⟨n, j, rfl⟩
    exact ⟨n, -j, by simp [phaseAt, neg_div]⟩
  add_mem' := by
    rintro _ _ ⟨n, j, rfl⟩ ⟨m, k, rfl⟩
    obtain ⟨a, ha, _⟩ := refine_signed (le_max_left n m) j
    obtain ⟨b, hb, _⟩ := refine_signed (le_max_right n m) k
    exact ⟨max n m, a + b, by rw [phaseAt_add, ha, hb]⟩

abbrev SignedDyadic := ↥signedDyadics

namespace SignedDyadic

def sample (n : ℕ) (j : ℤ) : SignedDyadic := ⟨phaseAt n j, n, j, rfl⟩

@[simp] theorem coe_sample (n : ℕ) (j : ℤ) : (sample n j : ℝ) = phaseAt n j := rfl

theorem repr (a : SignedDyadic) : ∃ n j, phaseAt n j = a := a.property

theorem common (a b : SignedDyadic) :
    ∃ n j k, a = sample n j ∧ b = sample n k := by
  obtain ⟨n, j, hj⟩ := repr a
  obtain ⟨m, k, hk⟩ := repr b
  obtain ⟨u, hu, _⟩ := refine_signed (le_max_left n m) j
  obtain ⟨v, hv, _⟩ := refine_signed (le_max_right n m) k
  exact ⟨_, u, v, Subtype.ext (hu.trans hj).symm, Subtype.ext (hv.trans hk).symm⟩

theorem sample_add (n : ℕ) (j k : ℤ) :
    sample n (j + k) = sample n j + sample n k := Subtype.ext (phaseAt_add n j k)

end SignedDyadic

open SignedDyadic

/-- 表示の選択は `dyadicKernel_sample` で消去できる。 -/
def dyadicKernel (a : SignedDyadic) : UnitKernel ℝ :=
  (sequence a.repr.choose).kernel ^ a.repr.choose_spec.choose

theorem dyadicKernel_sample (n : ℕ) (j : ℤ) :
    dyadicKernel (sample n j) = (sequence n).kernel ^ j :=
  dyadicKernel_wellDefined (sample n j).repr.choose_spec.choose_spec

theorem dyadicKernel_zero : dyadicKernel 0 = 1 := by
  rw [show (0 : SignedDyadic) = sample 0 0 from Subtype.ext (by simp [phaseAt]),
    dyadicKernel_sample, zpow_zero]

theorem dyadicKernel_add (a b : SignedDyadic) :
    dyadicKernel (a + b) = dyadicKernel a * dyadicKernel b := by
  obtain ⟨n, j, k, rfl, rfl⟩ := common a b
  rw [← sample_add, dyadicKernel_sample, dyadicKernel_sample, dyadicKernel_sample, zpow_add]

theorem dyadicKernel_neg (a : SignedDyadic) : dyadicKernel (-a) = (dyadicKernel a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← dyadicKernel_add, neg_add_cancel, dyadicKernel_zero]

def dyadicKernelFamily : KernelFamily SignedDyadic ℝ where
  kernel := dyadicKernel
  map_zero := by rw [dyadicKernel_zero]; rfl
  map_add a b := by rw [dyadicKernel_add]; rfl

theorem dyadicKernel_int (k : ℤ) : dyadicKernel (sample 0 (4 * k)) = 1 := by
  have h : (sequence 0).kernel ^ (4 : ℤ) = 1 :=
    (zpow_natCast _ 4).trans initial_kernel_pow_four
  rw [dyadicKernel_sample, zpow_mul, h, one_zpow]

theorem dyadicKernel_one : dyadicKernel (sample 0 4) = 1 := by
  simpa only [mul_one] using dyadicKernel_int 1

theorem dyadicKernel_half : (dyadicKernel (sample 0 2)).val = ⟨-1, 0⟩ := by
  rw [dyadicKernel_sample, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
  exact initial_kernel_sq_val

theorem dyadicKernel_quarter : (dyadicKernel (sample 0 1)).val = ⟨0, 1⟩ := by
  rw [dyadicKernel_sample, zpow_one]
  rfl

theorem dyadicPhase_cast (n : ℕ) (j : Fin (4 * 2 ^ n)) :
    (dyadicPhase n j : ℝ) = phaseAt n j.val := by
  simp [dyadicPhase, phaseAt, phaseCount]

/-- 既存の半開区間の有理位相を通常の有理数の埋め込みで送る。 -/
def DyadicPhase.toSigned (t : DyadicPhase) : SignedDyadic :=
  ⟨t.val, by
    obtain ⟨n, j, hj⟩ := t.property
    exact ⟨n, j.val, by rw [← hj, dyadicPhase_cast]⟩⟩

theorem dyadicKernel_eq_directVertex (n : ℕ) (j : Fin (4 * 2 ^ n)) :
    (dyadicKernel (sample n j.val)).val = directVertex n j := by
  rw [dyadicKernel_sample, zpow_natCast, directVertex, UnitKernel.act, Vec.star_one]

theorem DyadicPhase.dyadicKernel_toSigned (t : DyadicPhase) :
    (dyadicKernel t.toSigned).val = t.vertex := by
  obtain ⟨n, j, hj⟩ := t.property
  have ht : t = ofIndex n j := Subtype.ext hj.symm
  rw [ht, vertex_of_index, show (ofIndex n j).toSigned = sample n j.val from
    Subtype.ext (dyadicPhase_cast n j), dyadicKernel_eq_directVertex]

/-- 全実数に対する第 n 段階の左端近似。 -/
def floorPhase (n : ℕ) (t : ℝ) : SignedDyadic := sample n ⌊t * phaseCount n⌋

theorem floorPhase_error (n : ℕ) (t : ℝ) :
    0 ≤ t - (floorPhase n t : ℝ) ∧ t - (floorPhase n t : ℝ) < 1 / phaseCount n := by
  have hp := phaseCount_pos n
  change 0 ≤ t - ↑⌊t * phaseCount n⌋ / phaseCount n ∧
    t - ↑⌊t * phaseCount n⌋ / phaseCount n < 1 / phaseCount n
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr (Int.floor_le _)), ?_⟩
  rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp, add_comm]
  exact Int.lt_floor_add_one _

theorem tendsto_floorPhase (t : ℝ) :
    Tendsto (fun n => (floorPhase n t : ℝ)) atTop (𝓝 t) := by
  have h : Tendsto phaseCount atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 4)
  have hz := tendsto_const_nhds.div_atTop (a := (1 : ℝ)) h
  rw [← tendsto_sub_nhds_zero_iff]
  simp only [← neg_sub t]
  simpa only [neg_zero] using (squeeze_zero (fun n => (floorPhase_error n t).1)
    (fun n => (floorPhase_error n t).2.le) hz).neg

theorem signedDyadics_dense : DenseRange (fun a : SignedDyadic => (a : ℝ)) := by
  intro t
  exact mem_closure_of_tendsto (tendsto_floorPhase t)
    (.of_forall fun n => ⟨floorPhase n t, rfl⟩)

end DkMath.CosmicFormula.Rotation.CF2D.QuadrantUnitKernel
