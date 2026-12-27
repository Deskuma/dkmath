/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.GNCubicShellFrontierBridge

/-!
三次殻の全重複部分の個数を、同じ r の下で補因子と平方商の両方から評価する。
計数対象・導出は ASTRA-RESEARCH-NOTE010.md を参照。
二次式の平方自由値に関する比較資料 (別の計数問題):
D. R. Heath-Brown, Square-Free Values of n²+1,
https://www.impan.pl/shop/en/publication/transaction/download/product/82579
-/

namespace DkMath.ABC

/-- 同じ r = oddPart m を持つ、殻内の相異なる m の集合。 -/
noncomputable def cubicShellFiber (X D r : ℕ) : Finset ℕ :=
  (GNExcessCubicRealizedLargeModulusShell X D).filter (fun m => oddPart m = r)

private theorem exists_value_ge_card {s : Finset ℕ} (hs : s.Nonempty) (f : ℕ → ℕ)
    (hpos : ∀ i ∈ s, 0 < f i) (hinj : Set.InjOn f (s : Set ℕ)) :
    ∃ i ∈ s, s.card ≤ f i := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s f hs
  refine ⟨i, hi, ?_⟩
  have hcard : s.card ≤ (Finset.Icc 1 (f i)).card :=
    Finset.card_le_card_of_injOn f (fun j hj =>
      Finset.mem_Icc.mpr ⟨hpos j hj, hmax j hj⟩) hinj
  simpa [Nat.card_Icc] using hcard

/-- 固定した r では平方商 u が m を定め、補因子 s が入力を定める。 -/
theorem cubicShellFiber_bounds (X D r : ℕ) :
    D * (cubicShellFiber X D r).card ≤ 3 * (X + 1) ^ 2 ∧
    (cubicShellFiber X D r).card ^ 2 * r ^ 3 ≤ 2 * D := by
  classical
  let s := cubicShellFiber X D r
  by_cases hs : s.Nonempty
  case neg =>
    have he : cubicShellFiber X D r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]
  have hm (m : ℕ) (h : m ∈ s) : m ∈ GNExcessCubicRealizedLargeModulusShell X D :=
    (Finset.mem_filter.mp h).1
  have hr (m : ℕ) (h : m ∈ s) : oddPart m = r := (Finset.mem_filter.mp h).2
  have hpacket (m : ℕ) (h : m ∈ s) :=
    GNExcessCubicRealizedLargeModulusSpace_squareCube_packet
      (GNExcessCubicRealizedLargeModulusShell_subset X D (hm m h))
  constructor
  · have hw (m : ℕ) (h : m ∈ s) : ∃ a ∈ GNExcessCubicRealizedLargeModulusShellWitnessSpace X D,
        GNExcessCubicFullRepeatedModulus a = m := by
      apply Finset.mem_image.mp
      rw [GNExcessCubicRealizedLargeModulusShellWitnessSpace_image_eq_shell]
      exact hm m h
    choose! a ha he using hw
    have hpair (m : ℕ) (h : m ∈ s) :
        (m, GNExcessCubicComplement (a m)) ∈
          GNExcessCubicRealizedLargeModulusShellIncidencePairSpace X D :=
      Finset.mem_image.mpr ⟨a m, ha m h, Prod.ext (he m h) rfl⟩
    have hpos (m : ℕ) (h : m ∈ s) : 0 < GNExcessCubicComplement (a m) := by
      obtain ⟨_, _, _, _, _, _, _, _, hp, _⟩ :=
        GNExcessCubicRealizedLargeModulusShellIncidencePair_packet (hpair m h)
      exact hp
    have hinj : Set.InjOn (fun m => GNExcessCubicComplement (a m)) (s : Set ℕ) := by
      intro m h n hn hmn
      have heq : a m = a n := by
        apply GNExcessCubicRealizedLargeModulusShellWitness_pair_injective X D (ha m h) (ha n hn)
        exact Prod.ext (by
          change oddPart (GNExcessCubicFullRepeatedModulus (a m)) =
            oddPart (GNExcessCubicFullRepeatedModulus (a n))
          rw [he m h, he n hn, hr m h, hr n hn]) hmn
      exact (he m h).symm.trans ((congrArg GNExcessCubicFullRepeatedModulus heq).trans (he n hn))
    obtain ⟨m, h, hcard⟩ := exists_value_ge_card hs _ hpos hinj
    exact (Nat.mul_le_mul_left D hcard).trans
      (GNExcessCubicRealizedLargeModulusShellIncidencePair_DS_le (hpair m h))
  · have hrepr (m : ℕ) (h : m ∈ s) :
        m = (GNExcessCubicSquarefulQuotient m) ^ 2 * r ^ 3 := by
      simpa only [hr m h] using (hpacket m h).2.2.2.2.2
    have hinj : Set.InjOn GNExcessCubicSquarefulQuotient (s : Set ℕ) := by
      intro m h n hn hmn
      exact (hrepr m h).trans (by rw [hmn]; exact (hrepr n hn).symm)
    obtain ⟨m, h, hcard⟩ := exists_value_ge_card hs GNExcessCubicSquarefulQuotient
      (fun m h => (hpacket m h).2.2.2.2.1) hinj
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard 2)).trans
    rw [← hrepr m h]
    exact (mem_GNExcessCubicRealizedLargeModulusShell_iff.mp (hm m h)).2.2.le

/-- 二つの評価を同じ r で合わせ、立方の分母を得る。 -/
private theorem fiber_weight {n r D t : ℝ} (hr : 0 ≤ r) (hD : 0 < D) (ht : 0 < t)
    (hn : 0 ≤ n) (h1 : D * n ≤ 3 * t ^ 3) (h2 : n ^ 2 * r ^ 3 ≤ 2 * D) :
    n * Real.sqrt (D + r * t ^ 2) ^ 3 ≤ 7 * t ^ 3 * Real.sqrt D := by
  have hw : 0 ≤ D + r * t ^ 2 := by positivity
  have hc : (D + r * t ^ 2) ^ 3 ≤ 4 * (D ^ 3 + (r * t ^ 2) ^ 3) := by
    nlinarith only [mul_nonneg hw (sq_nonneg (D - r * t ^ 2))]
  have hd := pow_le_pow_left₀ (mul_nonneg hD.le hn) h1 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hw, Real.sq_sqrt hD.le]
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg n),
    mul_le_mul_of_nonneg_left hd hD.le,
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ t ^ 6 by positivity),
    show 0 ≤ D * t ^ 6 by positivity]

private theorem fiber_telescope {a b n t D : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hn : 0 ≤ n) (hd : b ^ 2 - a ^ 2 = t ^ 2)
    (hw : n * b ^ 3 ≤ 7 * t ^ 3 * Real.sqrt D) :
    n ≤ 14 * t * Real.sqrt D / a - 14 * t * Real.sqrt D / b := by
  have hb := ha.trans_le hab
  rw [div_sub_div _ _ ha.ne' hb.ne', le_div_iff₀ (mul_pos ha hb)]
  apply (mul_le_mul_iff_left₀ (add_pos ha hb)).mp
  calc
    _ ≤ n * (b * b) * (b + b) := by gcongr
    _ = 2 * (n * b ^ 3) := by ring
    _ ≤ 2 * (7 * t ^ 3 * Real.sqrt D) := by gcongr
    _ = _ := by
      linear_combination -14 * t * Real.sqrt D * hd

/-- 一つの殻で実現した全重複部分の個数。定数は D に依存しない。 -/
theorem cubicShellCount_le_two_thirds (X D : ℕ) :
    (GNExcessCubicRealizedLargeModulusShellCount X D : ℝ) ≤
      14 * (X + 1 : ℝ) ^ (2 / 3 : ℝ) := by
  rcases D.eq_zero_or_pos with hD | hD
  · have hz := (cubicShellCount_le_min X D).trans (min_le_right _ _)
    rw [hD] at hz
    rw [hD, Nat.eq_zero_of_le_zero hz, Nat.cast_zero]
    positivity
  let t := (X + 1 : ℝ) ^ (2 / 3 : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht3 : t ^ 3 = (X + 1 : ℝ) ^ 2 := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  let W (i : ℕ) := Real.sqrt ((D : ℝ) + i * t ^ 2)
  let F (i : ℕ) := 14 * t * Real.sqrt D / W i
  have hw (i : ℕ) : 0 < W i := by unfold W; positivity
  have hs (i : ℕ) : W i ^ 2 = (D : ℝ) + i * t ^ 2 := Real.sq_sqrt (by positivity)
  have hstep (i : ℕ) : ((cubicShellFiber X D (i + 1)).card : ℝ) ≤ F i - F (i + 1) := by
    obtain ⟨h1, h2⟩ := cubicShellFiber_bounds X D (i + 1)
    apply fiber_telescope (hw i) (show W i ≤ W (i + 1) by unfold W; gcongr; omega)
      (Nat.cast_nonneg _)
    · rw [hs, hs, Nat.cast_add, Nat.cast_one]
      ring
    · apply fiber_weight (by positivity) (by positivity) ht (Nat.cast_nonneg _)
      · rw [ht3]
        exact_mod_cast h1
      · exact_mod_cast h2
  have hmap : Set.MapsTo (fun m => oddPart m - 1)
      (GNExcessCubicRealizedLargeModulusShell X D : Set ℕ) (Finset.range (2 * D)) := by
    intro m hm
    have hr := GNExcessCubicRealizedLargeModulusShell_oddPart_cube_lt hm
    have hle := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) (oddPart m)
    exact Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt (hle.trans_lt hr))
  have hcard : GNExcessCubicRealizedLargeModulusShellCount X D =
      ∑ i ∈ Finset.range (2 * D), (cubicShellFiber X D (i + 1)).card := by
    rw [GNExcessCubicRealizedLargeModulusShellCount, Finset.card_eq_sum_card_fiberwise hmap]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro m hm
    have hpos := (GNExcessCubicRealizedLargeModulusSpace_squareCube_packet
      (GNExcessCubicRealizedLargeModulusShell_subset X D hm)).2.2.2.1
    omega
  rw [hcard, Nat.cast_sum]
  apply (Finset.sum_le_sum (fun i _ => hstep i)).trans
  rw [Finset.sum_range_sub']
  have hF : F 0 = 14 * t := by
    simp only [F, W, Nat.cast_zero, zero_mul, add_zero]
    exact mul_div_cancel_right₀ _ (by positivity)
  rw [hF]
  exact sub_le_self _ (div_nonneg (by positivity) (hw _).le)

end DkMath.ABC
