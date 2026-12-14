/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib
import DkMath.Lib.Gap.Basic
import DkMath.NumberTheory.PrimitiveSet.FullChannelLogSum
import DkMath.NumberTheory.Legendre.PowerCell
import DkMath.NumberTheory.Legendre.GnomonQFloorPulse
import DkMath.NumberTheory.Legendre.PrimorialWheelBridge
import DkMath.NumberTheory.Legendre.ParitySafeMobiusWave

#print "file: DkMath.NumberTheory.Legendre.ShellDefect"

/-! # 平方間の二重計上と Q 上界の過剰分

同じ整数を覆う素数の個数と、互いに異なる Q の標的を区別する。
前者では二本目以降を戻し、後者では標的外と余因子の二つの和を取り出す。 -/

open Finset
namespace DkMath.NumberTheory.Legendre

open PowerCell

private theorem shell_offset_card {n : ℕ} (hn : 0 < n) :
    (shell n).card = ((squareOffsets n).filter fun r =>
      (squareOffsetPrimeSupport n r).card = 0).card := by
  symm
  refine card_bij (fun r _ => n^2+r) ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr,h0⟩ := mem_filter.mp hr
    have hs := mem_squareOffsets.mp hr
    rw [mem_shell, squareOffset_prime_iff_not_covered hn hs,
      squareOffsetCovered_iff_primeSupport_card_pos, h0, SquareCell]
    unfold SquareOffset at hs
    rw [show (n+1)^2 = n^2+2*n+1 by ring]
    omega
  · intro r _ s _ he; exact Nat.add_left_cancel he
  intro p hp
  obtain ⟨hp,hl,hu⟩ := mem_shell.mp hp
  rw [show (n+1)^2 = n^2+2*n+1 by ring] at hu
  have hr : SquareOffset n (p-n^2) := by unfold SquareOffset; omega
  refine ⟨p-n^2, mem_filter.mpr ⟨mem_squareOffsets.mpr hr, ?_⟩, by omega⟩
  rw [← Nat.le_zero, ← Nat.not_lt, ← squareOffsetCovered_iff_primeSupport_card_pos,
    ← squareOffset_prime_iff_not_covered hn hr, Nat.add_sub_of_le hl.le]
  exact hp

noncomputable def coveredOffsets (n : ℕ) :=
  (squareOffsets n).filter fun r => 0 < (squareOffsetPrimeSupport n r).card

theorem shell_add_covered {n : ℕ} (hn : 0 < n) :
    (shell n).card + (coveredOffsets n).card = 2*n := by
  rw [shell_offset_card hn, coveredOffsets, add_comm]
  simpa only [not_lt, Nat.le_zero, card_squareOffsets] using
    card_filter_add_card_filter_not (s := squareOffsets n)
      (fun r => 0 < (squareOffsetPrimeSupport n r).card)

theorem legendre_iff_uncovered :
    LegendreConjecture ↔ ∀ n : ℕ, 0 < n → (coveredOffsets n).card < 2*n := by
  unfold LegendreConjecture
  refine forall_congr' fun n => forall_congr' fun hn => ?_
  simp_rw [← mem_shell]
  change (shell n).Nonempty ↔ _
  rw [← card_pos]
  have := shell_add_covered hn
  omega

theorem overlap_correction {n : ℕ} (hn : 0 < n) :
    ((shell n).card : ℤ) = 2*n -
      (∑ r ∈ squareOffsets n, ((squareOffsetPrimeSupport n r).card : ℤ)) +
      ∑ r ∈ squareOffsets n, (((squareOffsetPrimeSupport n r).card - 1 : ℕ) : ℤ) := by
  rw [shell_offset_card hn, ← sum_boole]
  have h : (2 : ℤ)*n = ∑ _r ∈ squareOffsets n, (1 : ℤ) := by simp
  rw [h, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  split <;> omega

theorem shell_moebius {n : ℕ} (hn : 0 < n) :
    ((shell n).card : ℤ) = ∑ d ∈ (primorial n).divisors,
      ArithmeticFunction.moebius d *
        ((((n^2 + 2*n) / d : ℕ) : ℤ) - ((n^2 / d : ℕ) : ℤ)) := by
  rw [← card_filter_coprime_Ioc_eq_sum_moebius_div (primorial_pos n) (Nat.le_add_right _ _)]
  congr 2
  ext m
  rw [shell, mem_filter, mem_filter]
  refine and_congr_right fun hm => ?_
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
  have hr : SquareOffset n (m-n^2) := by unfold SquareOffset; omega
  have he := squareOffset_prime_iff_not_covered hn hr
  rw [squareOffsetCovered_iff_exists_prime_dvd, Nat.add_sub_of_le hl.le] at he
  rw [he, primorial_eq_prod_primesLE, Nat.coprime_prod_left_iff]
  constructor
  · intro h p hp
    obtain ⟨hlp,hp⟩ := Nat.mem_primesLE.mp hp
    exact hp.coprime_iff_not_dvd.mpr fun hd => h ⟨p,hp,hlp,hd⟩
  · rintro h ⟨p,hp,hlp,hd⟩
    exact hp.coprime_iff_not_dvd.mp (h p (Nat.mem_primesLE.mpr ⟨hlp,hp⟩)) hd

theorem signed_old_defect {n : ℕ} (hn : 3 ≤ n) :
    gnomonCofactorWindowMass n + gnomonNonSingletonCorrection n -
      Real.log (GnomonPascalCell n : ℝ) = -gnomonPascalShellBirthLogMass n := by
  rw [gnomonPascalCell_log_eq_old_add_birth hn,
    gnomonPascalOldLogBudget_eq_singleton_add_correction hn]
  ring

theorem defect_negative_iff {n : ℕ} (hn : 3 ≤ n) :
    gnomonCofactorWindowMass n + gnomonNonSingletonCorrection n -
      Real.log (GnomonPascalCell n : ℝ) < 0 ↔ (shell n).Nonempty := by
  rw [signed_old_defect hn, neg_lt_zero, gnomonPascalShellBirthLogMass_pos_iff]
  simp only [Finset.Nonempty, mem_shell]

theorem capacity_excess {n : ℕ} (hn : 3 ≤ n) :
    gnomonQTargetCapacityBudget n - gnomonCofactorWindowMass n =
      (∑ y ∈ Icc (n^2+1) (n^2+2*n) \
          (gnomonQPrimeLabels n).image (gnomonNextShellMultiple n), Real.log (y/2 : ℝ)) +
      ∑ p ∈ gnomonQPrimeLabels n, Real.log (((n^2/p+1 : ℕ) : ℝ)/2) := by
  have hs : (gnomonQPrimeLabels n).image (gnomonNextShellMultiple n) ⊆
      Icc (n^2+1) (n^2+2*n) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨hl,hu⟩ := (gnomonQPrimeLabel_packet hn hp).2.2.1
    rw [show (n+1)^2 = n^2+2*n+1 by ring] at hu
    exact mem_Icc.mpr ⟨hl,by omega⟩
  rw [gnomonQTargetCapacityBudget, gnomonQ_eq_prime_label_logs hn,
    ← sum_sdiff hs, sum_image (gnomonQPrimeTarget_injective hn), add_sub_assoc, ← sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun y hy => ?_
    have h := (mem_Icc.mp (mem_sdiff.mp hy).1).1
    have hy0 : 0 < y := by omega
    rw [Real.log_div (by positivity) (by norm_num)]
  refine sum_congr rfl fun p hp => ?_
  have h := (gnomonQPrimeLabel_packet hn hp).1.pos
  unfold gnomonNextShellMultiple
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by norm_num)]
  ring

/-- 任意の有限集合で切り取った素数指数の質量と補集合。 -/
theorem log_partition {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ) :
    Real.log n = (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) +
      ∑ p ∈ n.factorization.support \ S, (n.factorization p : ℝ) * Real.log p := by
  let f := fun p => (n.factorization p : ℝ) * Real.log p
  rw [← PrimitiveSet.sum_factorization_mul_log_eq_log_nat hn]
  have he : ∑ p ∈ n.factorization.support, f p = ∑ p ∈ S ∪ n.factorization.support, f p := by
    refine sum_subset subset_union_right fun p _ hp => ?_
    simp [f, Finsupp.notMem_support_iff.mp hp]
  rw [he, ← sum_sdiff (subset_union_left (s₁ := S) (s₂ := n.factorization.support))]
  rw [add_comm]
  rw [union_sdiff_left]

theorem log_partial_le {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) ≤ Real.log n := by
  rw [log_partition hn S]
  refine le_add_of_nonneg_right (sum_nonneg fun p hp => mul_nonneg (by positivity) ?_)
  have h := (mem_sdiff.mp hp).1
  rw [Nat.support_factorization] at h
  exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp h).1.one_le)

def unusedTargets (n : ℕ) :=
  Icc (n^2+1) (n^2+2*n) \ (gnomonQPrimeLabels n).image (gnomonNextShellMultiple n)

/-- 殻の中央 n(n+1) は二つの小因子に分かれ、大素数の標的にならない。 -/
theorem midpoint_unused {n : ℕ} (hn : 3 ≤ n) : n^2+n ∈ unusedTargets n := by
  refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩, ?_⟩
  intro h
  obtain ⟨p,hp,he⟩ := mem_image.mp h
  obtain ⟨hprime,hlarge,_⟩ := gnomonQPrimeLabel_packet hn hp
  have hd : p ∣ n*(n+1) := by
    rw [show n*(n+1) = n^2+n by ring, ← he, gnomonNextShellMultiple]
    exact dvd_mul_right _ _
  rcases hprime.dvd_mul.mp hd with h | h
  · have := Nat.le_of_dvd (by omega : 0 < n) h
    omega
  have := Nat.le_of_dvd (by omega : 0 < n+1) h
  omega

theorem unused_log_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < ∑ y ∈ unusedTargets n, Real.log (y/2 : ℝ) := by
  have h (y : ℕ) (hy : y ∈ unusedTargets n) : 0 < Real.log (y/2 : ℝ) := by
    have hl := (mem_Icc.mp (mem_sdiff.mp hy).1).1
    have he : (2 : ℝ) < y := by exact_mod_cast (show 2 < y by nlinarith)
    exact Real.log_pos (by linarith)
  exact sum_pos' (fun y hy => (h y hy).le) ⟨_,midpoint_unused hn,h _ (midpoint_unused hn)⟩

/-- 成分 0 は未使用の位置、成分 1 は商を 2 に丸めた分。 -/
noncomputable def capacityDecomposition {n : ℕ} (hn : 3 ≤ n) :
    DkMath.Lib.Gap.GapDecomposition (Fin 2) (gnomonCofactorWindowMass n)
      (gnomonQTargetCapacityBudget n) where
  component := ![∑ y ∈ unusedTargets n, Real.log (y/2 : ℝ),
    ∑ p ∈ gnomonQPrimeLabels n, Real.log (((n^2/p+1 : ℕ) : ℝ)/2)]
  component_nonneg := by
    intro i
    fin_cases i
    · exact (unused_log_pos hn).le
    change 0 ≤ ∑ p ∈ gnomonQPrimeLabels n, Real.log (((n^2/p+1 : ℕ) : ℝ)/2)
    refine sum_nonneg fun p hp => Real.log_nonneg ?_
    have hk : (2 : ℝ) ≤ ((n^2/p+1 : ℕ) : ℝ) := by
      exact_mod_cast (gnomonQPrimeLabel_packet hn hp).2.2.2.1
    linarith
  balance := by
    rw [Fin.sum_univ_two]
    exact (sub_eq_iff_eq_add'.mp (capacity_excess hn)).symm

/-- 上界の厳密な余り。補正込みの旧質量と Pascal Cell の比較は別問題である。 -/
theorem Q_lt_capacity {n : ℕ} (hn : 3 ≤ n) :
    gnomonCofactorWindowMass n < gnomonQTargetCapacityBudget n :=
  (capacityDecomposition hn).strict 0 (unused_log_pos hn)

theorem defect_nonpos {n : ℕ} (hn : 3 ≤ n) :
    DkMath.Lib.Gap.signedDefect (gnomonCofactorWindowMass n + gnomonNonSingletonCorrection n)
      (Real.log (GnomonPascalCell n : ℝ)) ≤ 0 := by
  rw [DkMath.Lib.Gap.signedDefect, signed_old_defect hn]
  exact neg_nonpos.mpr (gnomonPascalShellBirthLogMass_nonneg n)

/-- 小さい端点では個別の素数を取り、全正整数に対する存在の同値を得る。 -/
theorem shell_nonempty_iff_pascal {n : ℕ} (hn : 0 < n) :
    (shell n).Nonempty ↔ ∃ p, p.Prime ∧ n^2 < p ∧ p ∣ GnomonPascalCell n := by
  simp only [Finset.Nonempty, mem_shell]
  by_cases h : 3 ≤ n
  · exact exists_prime_squareCell_iff_gnomonPascalCell h
  interval_cases n
  · exact iff_of_true ⟨2,by unfold SquareCell; decide⟩ ⟨3,by decide⟩
  · exact iff_of_true ⟨5,by unfold SquareCell; decide⟩ ⟨5,by decide⟩

end DkMath.NumberTheory.Legendre
