/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.EulerGamma.TernaryPhase
import DkMath.EulerGamma.OddHierarchy

#print "file: DkMath.EulerGamma.RadixReturn"

noncomputable section
namespace DkMath.EulerGamma
open Real Filter Topology Lib.NumberTheory
local notation "γ" => eulerMascheroniConstant

/-- ℝ 内の ℤ[1/q]。分母の冪を払うという形で定義する。 -/
def radixRing (q : ℕ) : Subring ℝ where
  carrier := {x | ∃ n : ℕ, IntegerMultiple (q ^ n) x}
  one_mem' := ⟨0, 1, by simp⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨i, a, ha⟩
    exact ⟨i, -a, by rw [mul_neg, ha, Int.cast_neg]⟩
  add_mem' := by
    rintro x y ⟨i, hx⟩ ⟨j, hy⟩
    obtain ⟨a, ha⟩ := integerMultiple_of_dvd (pow_dvd_pow q (Nat.le_add_right i j)) hx
    obtain ⟨b, hb⟩ := integerMultiple_of_dvd (pow_dvd_pow q (Nat.le_add_left j i)) hy
    exact ⟨i + j, a + b, by rw [mul_add, ha, hb, Int.cast_add]⟩
  mul_mem' := by
    rintro x y ⟨i, a, ha⟩ ⟨j, b, hb⟩
    exact ⟨i + j, a * b, by rw [pow_add, Nat.cast_mul, mul_mul_mul_comm, ha, hb, Int.cast_mul]⟩

theorem mem_radixRing {q : ℕ} (hq : 0 < q) (y : ℝ) :
    y ∈ radixRing q ↔ ∃ n : ℕ, ∃ a : ℤ, y = a / (q : ℝ)^n := by
  change (∃ n : ℕ, ∃ a : ℤ, ((q ^ n : ℕ) : ℝ) * y = a) ↔ _
  refine exists_congr fun n => exists_congr fun a => ?_
  rw [Nat.cast_pow, eq_div_iff (by positivity), mul_comm y]

/-- 誤差区間が動く片側剛性。上端 1/r に対し補正の次段が r 倍を超えない。 -/
theorem shifted_orbit_rigid {r : ℕ} (hr : 1 < r) (x : ℕ → ℝ) (z : ℕ → ℤ)
    (e : ℕ → ℝ) (hx : ∀ n, x (n + 1) = r * x n) {N : ℕ}
    (he : ∀ n ≥ N, 0 ≤ e n ∧ e n < 1 / (2 * (r : ℝ)) ∧ e (n + 1) ≤ r * e n)
    (hp : ∀ n ≥ N, 0 ≤ x n - z n + e n ∧ x n - z n + e n < 1 / (r : ℝ)) :
    x N = z N := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (r : ℝ) * (1 / r) = 1 := mul_one_div_cancel (by positivity)
  have hc : (r : ℝ) * (1 / (r + 1)) + 1 / (r + 1) = 1 := by field_simp
  have h4 : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr'
  have h5 : 1 / ((r : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hh (n : ℕ) (hn : N ≤ n) : (r : ℝ) * e n + 1 / r < 1 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)).mp (he n hn).2.1
    linarith
  apply integer_orbit_rigid hr x z hx
  intro n hn
  obtain ⟨hl, hu⟩ := hp n hn
  obtain ⟨hl', hu'⟩ := hp (n + 1) (by omega)
  obtain ⟨h0, h1, h2⟩ := he n hn
  have h3 := (he (n + 1) (by omega)).1
  rw [hx] at hl' hu'
  have hz : (z (n + 1) : ℝ) = r * (z n : ℝ) := by
    have h : |(z (n + 1) : ℝ) - r * (z n : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [mul_lt_mul_of_pos_left hu (by positivity : (0 : ℝ) < r),
        mul_nonneg (Nat.cast_nonneg r) hl, (hh n hn)]
    have hi : |z (n + 1) - (r : ℤ) * z n| < 1 := by exact_mod_cast h
    exact_mod_cast sub_eq_zero.mp (Int.abs_lt_one_iff.mp hi)
  rw [hz] at hu'
  rw [abs_lt]
  constructor
  · linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < r + 1)
      (by linarith : (r : ℝ) + 1 ≤ 2 * r)]
  · apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℝ) ≤ r)
    linarith

/-- m e_m が正定数に収束する場合、端点 1/r までの全ての閾値で帰還が判定できる。 -/
theorem radix_return {r : ℕ} (hr : 1 < r) (y : ℝ) {e : ℕ → ℝ} {L c : ℝ}
    (hl : 0 < L) (ht : Tendsto (fun n : ℕ => (n : ℝ) * e n) atTop (𝓝 L))
    (hc : 0 < c) (hu : c ≤ 1 / (r : ℝ)) :
    (∀ᶠ n : ℕ in atTop, Int.fract ((r : ℝ)^n * y + e n) < c) ↔ y ∈ radixRing r := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have he : Tendsto e atTop (𝓝 0) := by
    apply (ht.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [mul_div_cancel_left₀ _ (by positivity)]
  have hs : ∀ᶠ n : ℕ in atTop, 0 ≤ e n ∧ e n < c ∧ e n < 1 / (2 * (r : ℝ)) ∧
      e (n + 1) ≤ r * e n := by
    filter_upwards [ht.eventually (lt_mem_nhds (by linarith : 2 * L / 3 < L)),
      (ht.comp (tendsto_add_atTop_nat 1)).eventually
        (gt_mem_nhds (by linarith : L < 4 * L / 3)),
      he.eventually (gt_mem_nhds hc), he.eventually (gt_mem_nhds
        (by positivity : (0 : ℝ) < 1 / (2 * r)))] with n hn hn' h1 h2
    have hp : 0 < e n := pos_of_mul_pos_right (by linarith : (0 : ℝ) < n * e n)
      (Nat.cast_nonneg _)
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one] at hn'
    refine ⟨hp.le, h1, h2, ?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right hr' hp.le)
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < n + 1)
    linarith
  constructor
  · intro h
    obtain ⟨N, hn⟩ := eventually_atTop.mp (h.and hs)
    let x := fun n : ℕ => (r : ℝ)^n * y
    let z := fun n => ⌊x n + e n⌋
    refine ⟨N, z N, ?_⟩
    rw [Nat.cast_pow]
    apply shifted_orbit_rigid hr x z e
    · intro n
      unfold x
      rw [pow_succ]
      ring
    · exact fun n hN => ⟨(hn n hN).2.1, (hn n hN).2.2.2⟩
    · intro n hN
      rw [sub_add_eq_add_sub]
      exact ⟨Int.fract_nonneg _, (hn n hN).1.trans_le hu⟩
  · rintro ⟨N, hN⟩
    filter_upwards [hs, eventually_ge_atTop N] with n hn hge
    obtain ⟨a, ha⟩ := integerMultiple_of_dvd (pow_dvd_pow r hge) hN
    rw [Nat.cast_pow] at ha
    rw [ha, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hn.1, hn.2.1.trans_le
      (hu.trans (one_div_le_one_div_of_le zero_lt_one (by linarith) |>.trans (by norm_num)))⟩]
    exact hn.2.1

theorem ternaryPhase_localization {b : ℕ} (hb : 0 < b) {c : ℝ}
    (hc : 0 < c) (hu : c ≤ 1 / 9) :
    (∀ᶠ m in atTop, ternaryPhase b m < c) ↔ (b : ℝ) * γ ∈ radixRing 3 := by
  have he (m : ℕ) : ternaryPhase b m =
      Int.fract ((9 : ℝ)^m * (3 * (b * γ)) + ternaryError b m) := by
    obtain ⟨z, hz⟩ := ternaryPhase_balance b m
    push_cast at hz
    have hf : Int.fract (ternaryPhase b m) = ternaryPhase b m := Int.fract_fract _
    rw [← hf]
    apply Int.fract_eq_fract.mpr
    exact ⟨-z, by rw [Int.cast_neg]; linarith⟩
  simp_rw [he]
  have ht := radix_return (r := 9) (by decide) (3 * (b * γ)) (by positivity)
    (ternaryError_limit b) hc (by norm_num; exact hu)
  norm_num only [Nat.cast_ofNat] at ht
  rw [ht]
  constructor
  · rintro ⟨n, a, ha⟩
    refine ⟨2 * n + 1, a, ?_⟩
    push_cast at ha ⊢
    rw [pow_succ, pow_mul, show (3 : ℝ)^2 = 9 by norm_num]
    linarith
  · rintro ⟨n, hn⟩
    obtain ⟨a, ha⟩ := integerMultiple_of_dvd (pow_dvd_pow 3 (show n ≤ 2 * n + 1 by omega)) hn
    refine ⟨n, a, ?_⟩
    push_cast at ha ⊢
    rw [pow_succ, pow_mul, show (3 : ℝ)^2 = 9 by norm_num] at ha
    linarith


theorem radixRing_square (q : ℕ) : radixRing (q ^ 2) = radixRing q := by
  ext x
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨2 * n, by rw [pow_mul]; exact hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← pow_mul]; exact integerMultiple_of_dvd (pow_dvd_pow q (by omega)) hn⟩

/-- j 個の奇数成分を除いた後、対応する Pascal 係数を掛けて帰還を調べる。 -/
theorem peeled_localization (j : ℕ) {b : ℕ} (hb : 0 < b) {c : ℝ}
    (hc : 0 < c) (hu : c ≤ 1 / oddBase j ^ 2) :
    (∀ᶠ m : ℕ in atTop, Int.fract ((oddBase j ^ 2) ^ m *
      (b * (((oddIndex j).choose 2 : ℝ) * peeledMoment j m))) < c) ↔
    (b : ℝ) * (((oddIndex j).choose 2 : ℝ) * γ) ∈ radixRing (oddIndex j) := by
  have ha := oddBase_gt j
  have hr : 1 < oddIndex j ^ 2 := by exact one_lt_pow₀ (by unfold oddIndex; omega) (by decide)
  have ht : Tendsto (fun m : ℕ => (m : ℝ) * (b * pascalError j m)) atTop
      (𝓝 ((b : ℝ) * (1 / (2 * (oddBase j + 1))))) := by
    simpa only [mul_left_comm (b : ℝ)] using (pascalError_limit j).const_mul (b : ℝ)
  have h := radix_return hr ((b : ℝ) * (((oddIndex j).choose 2 : ℝ) * γ)) (by positivity)
    ht hc (by rw [Nat.cast_pow, cast_oddIndex]; exact hu)
  rw [radixRing_square] at h
  simp only [Nat.cast_pow, cast_oddIndex] at h
  rw [← h]
  apply eventually_congr
  filter_upwards with m
  apply (show ∀ a b : ℝ, a = b → (a < c ↔ b < c) from fun _ _ h => h ▸ Iff.rfl)
  apply Int.fract_eq_fract.mpr
  refine ⟨-(b : ℤ), ?_⟩
  rw [Int.cast_neg, Int.cast_natCast, pascalError]
  ring

theorem gamma_irrational_iff_ninth :
    Irrational γ ↔ ∀ b : ℕ, 0 < b → ∃ᶠ m in atTop, 1 / 9 ≤ ternaryPhase b m := by
  rw [gamma_irrational_iff_ternaryPhase]
  refine forall_congr' fun b => forall_congr' fun hb => ?_
  simp only [Filter.Frequently, not_le,
    ternaryPhase_localization hb (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num),
    ternaryPhase_localization hb (by norm_num : (0 : ℝ) < 1 / 9) le_rfl]

end DkMath.EulerGamma
