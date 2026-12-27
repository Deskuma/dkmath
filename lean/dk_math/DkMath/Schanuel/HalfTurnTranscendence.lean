/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Schanuel.Transcendence

#print "file: DkMath.Schanuel.HalfTurnTranscendence"

/-!
# 半周点の超越性

代数的と仮定した半周点の全共役を取り、部分集合和の指数を足す。
零和を与える部分集合を先に取り除くと、残りの指数和は負の整数になる。
一方で共役の置換対称性から、分母を払った多項式和は有理整数になる。
-/

noncomputable section
namespace DkMath.Schanuel
open Polynomial Finset CosmicFormula CosmicFormula.Rotation.CF2D

private abbrev K := ↥(algebraicClosure ℚ ℂ)

private def conjugates (z : K) : Finset K := (minpoly ℚ z).aroots K |>.toFinset

private def parts (z : K) : Finset (Finset K) :=
  (conjugates z).powerset.filter (fun t => ∑ x ∈ t, x ≠ 0)

private theorem mem_conjugates {z x : K} :
    x ∈ conjugates z ↔ aeval x (minpoly ℚ z) = 0 := by
  simp [conjugates, minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic z).isIntegral]

private theorem map_part {z : K} (σ : K ≃ₐ[ℚ] K) {t : Finset K} (ht : t ∈ parts z) :
    t.map σ.toEquiv.toEmbedding ∈ parts z := by
  obtain ⟨hs, hn⟩ := mem_filter.mp ht
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    rw [mem_conjugates]
    change aeval (σ x) _ = _
    rw [aeval_algHom_apply, mem_conjugates.mp (mem_powerset.mp hs hx), map_zero]
  · rw [sum_map]
    exact (show ∑ x ∈ t, σ x ≠ 0 by rw [← map_sum]; exact (map_ne_zero_iff σ σ.injective).mpr hn)

private theorem fixed_sum (z : K) (g : ℤ[X]) (σ : K ≃ₐ[ℚ] K) :
    σ (∑ t ∈ parts z, aeval (∑ x ∈ t, x) g) = ∑ t ∈ parts z, aeval (∑ x ∈ t, x) g := by
  rw [map_sum]
  refine sum_bij' (fun t _ => t.map σ.toEquiv.toEmbedding)
    (fun t _ => t.map σ.symm.toEquiv.toEmbedding) (fun _ => map_part σ)
    (fun _ => map_part σ.symm) ?_ ?_ ?_
  · intro t _
    ext x
    simp
  · intro t _
    ext x
    simp
  · intro t _
    rw [sum_map]
    have h := aeval_algHom_apply (σ.toAlgHom.restrictScalars ℤ) (∑ x ∈ t, x) g
    rw [map_sum] at h
    exact h.symm

private theorem integral_eval {x : K} (hx : IsIntegral ℤ x) (g : ℤ[X]) :
    IsIntegral ℤ (aeval x g) := by
  rw [aeval_eq_sum_range]
  apply IsIntegral.sum
  intro i _
  rw [Algebra.smul_def]
  exact isIntegral_algebraMap.mul (hx.pow _)

private theorem integral_sum (z : K) {d : ℤ}
    (hd : ∀ x ∈ conjugates z, IsIntegral ℤ (d • x)) (g : ℤ[X]) (N : ℕ) (hg : g.natDegree ≤ N) :
    IsIntegral ℤ ((d : K) ^ N * ∑ t ∈ parts z, aeval (∑ x ∈ t, x) g) := by
  rw [mul_sum]
  apply IsIntegral.sum
  intro t ht
  have hi : IsIntegral ℤ (d • ∑ x ∈ t, x) := by
    rw [smul_sum]
    exact IsIntegral.sum _ fun x hx => hd x (mem_powerset.mp (mem_filter.mp ht).1 hx)
  have h := integral_eval hi (g.scaleRoots d)
  rw [scaleRoots_aeval_smul, zsmul_eq_mul, Int.cast_pow] at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [pow_add, mul_comm ((d : K) ^ _), mul_assoc]
  exact ((show IsIntegral ℤ (d : K) from isIntegral_algebraMap).pow k).mul h

private theorem integer_sum (z : K) {d : ℤ}
    (hd : ∀ x ∈ conjugates z, IsIntegral ℤ (d • x)) (g : ℤ[X]) (N : ℕ) (hg : g.natDegree ≤ N) :
    ∃ b : ℤ, (d : K) ^ N * ∑ t ∈ parts z, aeval (∑ x ∈ t, x) g = b := by
  have h := integral_sum z hd g N hg
  have hq : (d : K) ^ N * ∑ t ∈ parts z, aeval (∑ x ∈ t, x) g ∈
      Set.range (algebraMap ℚ K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    rw [map_mul, map_pow, map_intCast, fixed_sum]
  obtain ⟨q, hq⟩ := hq
  rw [← hq, isIntegral_algebraMap_iff] at h
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  refine ⟨b, ?_⟩
  rw [← hq, ← hb]
  simp

private theorem parts_sum (z : K) (he : Complex.exp (z : ℂ) = -1) :
    ∃ a : ℤ, a ≠ 0 ∧
      ∑ t ∈ parts z, Complex.exp ((∑ x ∈ t, x : K) : ℂ) = (a : ℂ) := by
  classical
  let T := (conjugates z).powerset
  let Z := T.filter (fun t => ¬ (∑ x ∈ t, x ≠ (0 : K)))
  have hz : z ∈ conjugates z := mem_conjugates.mpr (minpoly.aeval _ _)
  have h0 : ∏ x ∈ conjugates z, (Complex.exp (x : ℂ) + 1) = 0 :=
    prod_eq_zero hz (by rw [he, neg_add_cancel])
  rw [prod_add_one] at h0
  have hsum : ∑ t ∈ T, Complex.exp ((∑ x ∈ t, x : K) : ℂ) = 0 := by
    refine Eq.trans (sum_congr rfl fun t _ => ?_) h0
    rw [← Complex.exp_sum]
    congr 1
    exact map_sum (algebraicClosure ℚ ℂ).val _ t
  have hn : Z.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  have hZ : ∑ t ∈ Z, Complex.exp ((∑ x ∈ t, x : K) : ℂ) = Z.card := by
    calc
      _ = ∑ _t ∈ Z, (1 : ℂ) := by
        refine sum_congr rfl fun t ht => ?_
        rw [not_ne_iff.mp (mem_filter.mp ht).2]
        simp
      _ = _ := by simp
  refine ⟨-(Z.card : ℤ), neg_ne_zero.mpr (by exact_mod_cast hn.card_pos.ne'), ?_⟩
  rw [Int.cast_neg, Int.cast_natCast, ← hZ]
  apply eq_neg_of_add_eq_zero_left
  exact (sum_filter_add_sum_filter_not T (fun t => ∑ x ∈ t, x ≠ (0 : K)) _).trans hsum

/-- 全ての複素対数 log(−1) は超越数である。 -/
theorem transcendental_of_exp_eq_neg_one {x : ℂ} (he : Complex.exp x = -1) :
    Transcendental ℚ x := by
  intro ha
  let z : K := ⟨x, mem_algebraicClosure_iff.mpr ha⟩
  have : Algebra.IsAlgebraic ℤ K :=
    ⟨fun y => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic y)⟩
  obtain ⟨a, ha', he'⟩ := parts_sum z he
  obtain ⟨d, hd, hI⟩ := Algebra.IsAlgebraic.exists_integral_multiples (R := ℤ) (conjugates z)
  let f := (algebraicClosure ℚ ℂ).val.restrictScalars ℤ
  apply exp_sum_ne_int (parts z) (fun t => f (∑ y ∈ t, y)) (fun _ => 1) ?_ hd ?_ ha'
  · simp only [Int.cast_one, one_mul]
    exact he'
  · intro t ht
    exact ⟨(Algebra.IsAlgebraic.isAlgebraic (R := ℤ) (∑ y ∈ t, y)).algHom f,
      (map_ne_zero_iff f f.injective).mpr (mem_filter.mp ht).2⟩
  · intro g N hg
    obtain ⟨b, hb⟩ := integer_sum z hI g N hg
    refine ⟨b, ?_⟩
    have h := congrArg f hb
    simp only [map_mul, map_pow, map_intCast, map_sum] at h
    simpa only [Int.cast_one, one_mul, aeval_algHom_apply] using h

theorem transcendental_intrinsicPi : Transcendental ℚ intrinsicPi := by
  intro h
  have hi : IsAlgebraic ℚ Complex.I := differential_eq_zero_iff.mp kaehlerDifferential_I
  have he : Complex.exp ((intrinsicPi : ℂ) * Complex.I) = -1 := by
    rw [intrinsicPi_eq_real_pi, Complex.exp_pi_mul_I]
  exact transcendental_of_exp_eq_neg_one he
    ((h.algHom (Complex.ofRealAm.restrictScalars ℚ)).mul hi)

/-- 二つの普遍微分はそれぞれ非零。二つの方向が一致する可能性は残る。 -/
theorem intrinsic_differentials_ne_zero :
    KaehlerDifferential.D ℚ ℝ intrinsicE ≠ 0 ∧ KaehlerDifferential.D ℚ ℝ intrinsicPi ≠ 0 :=
  ⟨fun h => transcendental_intrinsicE (differential_eq_zero_iff.mp h),
    fun h => transcendental_intrinsicPi (differential_eq_zero_iff.mp h)⟩

theorem defect_one_iff_differentials_proportional :
    expDefect unitHalfTurn = 1 ↔ ∃ c : ℝ, c ≠ 0 ∧
      c • KaehlerDifferential.D ℚ ℝ intrinsicPi = KaehlerDifferential.D ℚ ℝ intrinsicE := by
  rw [defect_unitHalfTurn_eq_one_iff_dependent, algebraicIndependent_iff_differential,
    show (fun i => KaehlerDifferential.D ℚ ℝ (![intrinsicE, intrinsicPi] i)) =
      ![KaehlerDifferential.D ℚ ℝ intrinsicE, KaehlerDifferential.D ℚ ℝ intrinsicPi] by
        funext i; fin_cases i <;> rfl, linearIndependent_fin2]
  obtain ⟨he, hp⟩ := intrinsic_differentials_ne_zero
  change (¬ (KaehlerDifferential.D ℚ ℝ intrinsicPi ≠ 0 ∧ ∀ c : ℝ,
    c • KaehlerDifferential.D ℚ ℝ intrinsicPi ≠ KaehlerDifferential.D ℚ ℝ intrinsicE)) ↔ _
  rw [and_iff_right hp, not_forall]
  simp only [ne_eq, not_not]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun h => he (by rw [← hc, h, zero_smul]), hc⟩
  · rintro ⟨c, _, hc⟩
    exact ⟨c, hc⟩

end DkMath.Schanuel
