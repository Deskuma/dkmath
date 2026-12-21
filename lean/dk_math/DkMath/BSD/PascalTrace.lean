/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.BSD.Local
import DkMath.CosmicFormula.PascalBeam
import Mathlib.Algebra.QuadraticAlgebra.Basic

#print "file: DkMath.BSD.PascalTrace"

/-!
# 局所 Euler 因子の冪和と Pascal の内項

q と a は符号付き整数。T²-aT+q の二根を整数上の二次代数で扱う。
根の存在を整数内に仮定せず、整除性は実部（基底 1 の成分）に戻す。
-/
namespace DkMath.BSD
open CosmicFormula CosmicFormula.CoreBeamGap Lib.Cosmic

variable {R : Type*} [CommRing R] {q a : ℤ} {x u : R} {p n : ℕ}

/-- Newton 漸化式を二根の冪和として解く。重根でも成立する。 -/
theorem tracePower_roots (ha : (a : R) = x + u) (hq : (q : R) = x * u) (n : ℕ) :
    (tracePower q a n : R) = x ^ n + u ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePower]; ring
  | one => simpa only [tracePower, pow_one] using ha
  | more n ih ih' =>
    rw [tracePower, Int.cast_sub, Int.cast_mul, Int.cast_mul, ih, ih', ha, hq, pow_succ x (n + 1),
      pow_succ u (n + 1), pow_succ x n, pow_succ u n]
    ring

/-- 冪和の p 乗と p 倍添字の冪和との差は、二根の n 乗から作る Beam。 -/
theorem tracePower_beam (ha : (a : R) = x + u) (hq : (q : R) = x * u)
    (n : ℕ) (hp : 0 < p) :
    ((tracePower q a n ^ p - tracePower q a (n * p) : ℤ) : R) =
      Beam p (x ^ n) (u ^ n) := by
  rw [Int.cast_sub, Int.cast_pow, tracePower_roots ha hq, tracePower_roots ha hq, pow_mul, pow_mul]
  have h := big_eq_core_beam_gap hp (x ^ n) (u ^ n)
  change (x ^ n + u ^ n) ^ p = (x ^ n) ^ p + _ + (u ^ n) ^ p at h
  rw [h]
  ring

/-- 任意の次数 p に対し、内項の係数 gcd と q^n の積が整数の冪和の差を割る。 -/
theorem tracePower_content_dvd (q a : ℤ) (n : ℕ) (hp : 0 < p) :
    (coeffGCD p (Finset.Ico 1 p) : ℤ) * q ^ n ∣
      tracePower q a n ^ p - tracePower q a (n * p) := by
  let A := QuadraticAlgebra ℤ (-q) a
  let α : A := ⟨0, 1⟩
  let β : A := ⟨a, -1⟩
  have ha : (a : A) = α + β := by ext <;> simp [α, β, A, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
  have hq : (q : A) = α * β := by ext <;> simp [α, β, A, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
  have h : (((coeffGCD p (Finset.Ico 1 p) : ℤ) * q ^ n : ℤ) : A) ∣
      ((tracePower q a n ^ p - tracePower q a (n * p) : ℤ) : A) := by
    rw [tracePower_beam ha hq n hp, Int.cast_mul, Int.cast_natCast, Int.cast_pow, hq,
      mul_pow, ← mul_assoc]
    exact content_mul_coords_dvd_beam p _ _
  obtain ⟨z, hz⟩ := h
  refine ⟨z.re, ?_⟩
  simpa only [A, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast, Int.cast_id, mul_zero, zero_mul, add_zero] using
    congrArg (fun t : A => t.re) hz

theorem tracePower_prime_dvd (q a : ℤ) (n : ℕ) (hp : p.Prime) :
    (p : ℤ) * q ^ n ∣ tracePower q a n ^ p - tracePower q a (n * p) := by
  simpa only [coeffGCD_prime_interior p hp] using tracePower_content_dvd q a n hp.pos

/-- GN による一段の持ち上げ。差の因子 b に加え、新たに p が入る。 -/
theorem gn_lift (hp : p.Prime) {b x y : ℤ} (hb : (p : ℤ) ∣ b) (h : b ∣ x - y) :
    (p : ℤ) * b ∣ x ^ p - y ^ p := by
  have hg := prime_dvd_gn_of_dvd hp (hb.trans h) y
  have he := powerCore_eq_gtail_one p y (x - y)
  rw [powerCore, add_sub_cancel] at he
  rw [he, mul_comm (p : ℤ)]
  exact mul_dvd_mul h hg

/-- 法 p の残差が q にも含まれるとき、添字を p 倍するごとに精度が上がる。
最初の Beam が供給する q^n を全段で保持する。 -/
theorem tracePower_lift (hp : p.Prime) (hq : (p : ℤ) ∣ q) (a : ℤ)
    (hn : 0 < n) (t : ℕ) :
    (p : ℤ) ^ t * q ^ n ∣ tracePower q a n ^ (p ^ t) - tracePower q a (n * p ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hq' : (p : ℤ) ^ t * q ^ n ∣ q ^ (n * p ^ t) := by
      have hle : t + n ≤ n * p ^ t := by
        have h := (Nat.lt_two_pow_self (n := t)).trans_le (Nat.pow_le_pow_left hp.two_le t)
        nlinarith
      exact dvd_trans (mul_dvd_mul (pow_dvd_pow_of_dvd hq t) (dvd_refl _))
        (by rw [← pow_add]; exact pow_dvd_pow _ hle)
    have hbase := tracePower_prime_dvd q a (n * p ^ t) hp
    have hstep := gn_lift hp (dvd_mul_of_dvd_right
      (hq.trans (dvd_pow_self q hn.ne')) ((p : ℤ) ^ t)) ih
    rw [pow_succ' (p : ℤ), mul_assoc, pow_succ p, ← mul_assoc n, pow_mul]
    simpa only [sub_add_sub_cancel] using
      dvd_add hstep (dvd_trans (mul_dvd_mul_left _ hq') hbase)

/-- 直接対応する局所対数微分の係数を、p 進精度の付いた整数合同として読む。 -/
theorem tracePower_prime_power (hp : p.Prime) (hq : (p : ℤ) ∣ q) (a : ℤ) (t : ℕ) :
    (p : ℤ) ^ t * q ∣ a ^ (p ^ t) - tracePower q a (p ^ t) := by
  simpa only [pow_one, one_mul, tracePower] using tracePower_lift hp hq a Nat.one_pos t

/-- Fermat の合同を GN で反復し、整数の冪の差に精度を蓄積する。 -/
theorem fermat_gn_lift (hp : p.Prime) (x : ℤ) (t : ℕ) :
    (p : ℤ) ^ (t + 1) ∣ x ^ (p ^ (t + 1)) - x ^ (p ^ t) := by
  let : Fact p.Prime := ⟨hp⟩
  induction t with
  | zero =>
    simp only [Nat.zero_add, pow_zero, pow_one]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [ZMod.pow_card]
  | succ t ih =>
    have h := gn_lift hp (dvd_pow_self _ (Nat.succ_ne_zero t)) ih
    simpa only [← pow_mul, ← pow_succ, ← pow_succ'] using h

/-- 添字を p 倍した二つの冪和の通常の整数合同。 -/
theorem tracePower_successive (hp : p.Prime) (hq : (p : ℤ) ∣ q) (a : ℤ)
    (hn : 0 < n) (t : ℕ) :
    (p : ℤ) ^ (t + 1) ∣ tracePower q a (n * p ^ (t + 1)) - tracePower q a (n * p ^ t) := by
  have h₁ := (dvd_mul_right ((p : ℤ) ^ (t + 1)) (q ^ n)).trans
    (tracePower_lift hp hq a hn (t + 1))
  have h₂ := fermat_gn_lift hp (tracePower q a n) t
  have h₃ := (mul_dvd_mul_left ((p : ℤ) ^ t) (hq.trans (dvd_pow_self q hn.ne'))).trans
    (tracePower_lift hp hq a hn t)
  rw [← pow_succ] at h₃
  simpa only [neg_sub, sub_add_sub_cancel] using dvd_add (dvd_add (dvd_neg.mpr h₁) h₂) h₃

section Local
variable (R₀ : Type*) [CommRing R₀] [IsDomain R₀] [IsDiscreteValuationRing R₀]
  {K : Type*} [Field K] [Algebra R₀ K] [IsFractionRing R₀ K] (E : WeierstrassCurve K)

/-- Mathlib の局所因子の対数微分から読む整数係数。0 番は 0。 -/
noncomputable def localTrace (n : ℕ) : ℤ :=
  PowerSeries.coeff n (-(Lib.Cosmic.Gap.euler (E.localPolynomial R₀) : PowerSeries ℤ) *
    E.localPowerSeries R₀)

theorem localTrace_pos_index (h : (E.minimal R₀).HasGoodReduction R₀) (hn : 0 < n) :
    localTrace R₀ E n = tracePower (Nat.card (IsLocalRing.ResidueField R₀))
      ((Nat.card (IsLocalRing.ResidueField R₀) : ℤ) + 1 -
        Nat.card ((E.minimal R₀).reduction R₀).toAffine.Point) n := by
  obtain _ | n := n
  · omega
  exact local_logDeriv_coeff R₀ E h n

/-- 良い還元の局所係数。有限剰余体の標数を p とすると、正の添字 n
から n*p^t への移動に対し、p^t*q^n を法とする合同が得られる。 -/
theorem localTrace_lift [Finite (IsLocalRing.ResidueField R₀)]
    [CharP (IsLocalRing.ResidueField R₀) p]
    (h : (E.minimal R₀).HasGoodReduction R₀) (hn : 0 < n) (t : ℕ) :
    (p : ℤ) ^ t * (Nat.card (IsLocalRing.ResidueField R₀) : ℤ) ^ n ∣
      localTrace R₀ E n ^ (p ^ t) - localTrace R₀ E (n * p ^ t) := by
  let := Fintype.ofFinite (IsLocalRing.ResidueField R₀)
  obtain ⟨f, hp, hf⟩ := FiniteField.card (IsLocalRing.ResidueField R₀) p
  have hq : p ∣ Nat.card (IsLocalRing.ResidueField R₀) := by
    rw [Nat.card_eq_fintype_card, hf]
    exact dvd_pow_self _ f.pos.ne'
  rw [localTrace_pos_index R₀ E h hn,
    localTrace_pos_index R₀ E h (Nat.mul_pos hn (pow_pos hp.pos t))]
  exact tracePower_lift hp (by exact_mod_cast hq) _ hn t

/-- 剰余体の大きさが p なら、第 p^t 係数は点数差の p^t 乗と法 p^(t+1) で一致する。 -/
theorem localTrace_prime_field (h : (E.minimal R₀).HasGoodReduction R₀) (hp : p.Prime)
    (hq : Nat.card (IsLocalRing.ResidueField R₀) = p) (t : ℕ) :
    (p : ℤ) ^ (t + 1) ∣
      ((p : ℤ) + 1 - Nat.card ((E.minimal R₀).reduction R₀).toAffine.Point) ^ (p ^ t) -
        localTrace R₀ E (p ^ t) := by
  rw [localTrace_pos_index R₀ E h (pow_pos hp.pos t), hq, pow_succ]
  exact tracePower_prime_power hp (dvd_refl _) _ t

end Local

end DkMath.BSD
