/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.GNKummerChannels
import DkMath.NumberTheory.GNThreeQuadratic

/-!
# 三次 GN を複数の原始入力で評価したときの行列式
二点の根の枝と三点の同次 Vandermonde 恒等式を使う。
比較資料 https://arxiv.org/abs/1605.07856 （行列式法）。
-/
namespace DkMath.ABC
open DkMath.CosmicFormulaBinom DkMath.NumberTheory

def cubicDet (T U : Triple) : ℤ := (T.a : ℤ) * U.b - T.b * (U.a : ℤ)

def cubicConjugate (T U : Triple) : ℕ := T.a * U.b + T.b * U.a + 3 * T.b * U.b

/-- 対応する三成分それぞれが共有する因子の積。 -/
def tripleOverlap (T U : Triple) : ℕ :=
  T.a.gcd U.a * T.b.gcd U.b * T.c.gcd U.c

theorem cubicDet_ne_zero {T U : Triple} (ha : 0 < T.a) (hne : T ≠ U) :
    cubicDet T U ≠ 0 := by
  intro hz
  have he : T.a * U.b = T.b * U.a := by exact_mod_cast sub_eq_zero.mp hz
  have haa : T.a = U.a := Nat.dvd_antisymm
    (T.hcop.dvd_of_dvd_mul_left (he ▸ dvd_mul_right T.a U.b))
    (U.hcop.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_left U.a T.b))
  have hbb : U.b = T.b := by
    rw [← haa, Nat.mul_comm T.b] at he
    exact Nat.eq_of_mul_eq_mul_left ha he
  have hcc : T.c = U.c := by rw [← T.hsum, ← U.hsum, haa, hbb]
  apply hne
  cases T
  cases U
  simp_all

theorem tripleOverlap_dvd_det (T U : Triple) : tripleOverlap T U ∣ (cubicDet T U).natAbs := by
  have hd : T.a.gcd U.a * T.b.gcd U.b ∣ T.a * T.b :=
    Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)
  apply (Nat.Coprime.of_dvd hd (Nat.gcd_dvd_left ..) T.coprime_ab_c).mul_dvd_of_dvd_of_dvd
  · apply (Nat.Coprime.of_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)
      T.hcop).mul_dvd_of_dvd_of_dvd
    · apply Int.natCast_dvd.mp
      exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..)) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..)) _)
    · apply Int.natCast_dvd.mp
      exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..)) _)
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..)) _)
  · have he : cubicDet T U = (T.c : ℤ) * U.b - T.b * (U.c : ℤ) := by
      rw [← T.hsum, ← U.hsum, cubicDet]
      push_cast
      ring
    rw [he]
    apply Int.natCast_dvd.mp
    exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..)) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..)) _)

theorem coprime_tripleOverlap_of_cubic {T : Triple} (U : Triple) {m : ℕ}
    (ha : 0 < T.a) (hb : 0 < T.b) (hm : m ∣ GN 3 T.a T.b) (hc : m.Coprime 3) :
    m.Coprime (tripleOverlap T U) := by
  apply Nat.coprime_of_dvd'
  intro q hq hqm hqd
  have he := (hq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hqm hc))
  have hd : tripleOverlap T U ∣ T.a * T.b * T.c := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)) (Nat.gcd_dvd_left ..)
  exact (T.prime_fresh_of_dvd_GN (by decide : 2 ≤ 3) ha hb hq he
    (hqm.trans hm) (hqd.trans hd)).elim

theorem cubic_pair_dvd {T U : Triple} {m : ℕ}
    (hT : m ∣ GN 3 T.a T.b) (hU : m ∣ GN 3 U.a U.b) :
    m ∣ (cubicDet T U).natAbs * cubicConjugate T U := by
  have he : cubicDet T U * (cubicConjugate T U : ℤ) =
      GN 3 T.a T.b * (U.b : ℤ) ^ 2 - GN 3 U.a U.b * (T.b : ℤ) ^ 2 := by
    rw [cubicDet, cubicConjugate, GN_three_dual_explicit, GN_three_dual_explicit]
    push_cast
    ring
  have hd : (m : ℤ) ∣ cubicDet T U * (cubicConjugate T U : ℤ) := by
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hT) _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hU) _)
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natCast_dvd.mp hd

/-- 二つの枝は非例外素数上で交わらない。 -/
private theorem cubic_separate {T U : Triple} {q : ℕ}
    (ha : 0 < T.a) (hb : 0 < T.b) (hx : 0 < U.a) (hy : 0 < U.b)
    (hq : q.Prime) (he : ¬ q ∣ 3)
    (hT : q ∣ GN 3 T.a T.b) (hU : q ∣ GN 3 U.a U.b)
    (hd : q ∣ (cubicDet T U).natAbs) : ¬ q ∣ cubicConjugate T U := by
  intro hs
  have hf (P : Triple) (h₁ : 0 < P.a) (h₂ : 0 < P.b) (h : q ∣ GN 3 P.a P.b) : ¬ q ∣ P.b :=
    fun h' => P.prime_fresh_of_dvd_GN (by decide : 2 ≤ 3) h₁ h₂ hq he h
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h' _) _)
  have hv : q ∣ (2 * T.a + 3 * T.b) * U.b := by
    apply Int.natCast_dvd_natCast.mp
    convert dvd_add (Int.natCast_dvd.mpr hd) (Int.natCast_dvd_natCast.mpr hs) using 1
    unfold cubicDet cubicConjugate
    push_cast
    ring
  have hw := (hq.dvd_mul.mp hv).resolve_right (hf U hx hy hU)
  have hsq : (2 * T.a + 3 * T.b) ^ 2 + 3 * T.b ^ 2 = 4 * GN 3 T.a T.b := by
    rw [GN_three_dual_explicit]
    ring
  have h3 : q ∣ 3 * T.b ^ 2 := (Nat.dvd_add_right
    (dvd_pow hw (by decide : 2 ≠ 0))).mp (hsq.symm ▸ dvd_mul_of_dvd_right hT 4)
  exact hf T ha hb hT (hq.dvd_of_dvd_pow ((hq.dvd_mul.mp h3).resolve_left he))

/-- mod q で決まった枝が共通の深さ k 全体を引き受ける。 -/
theorem cubic_prime_power_branches {T U : Triple} {q k : ℕ}
    (ha : 0 < T.a) (hb : 0 < T.b) (hx : 0 < U.a) (hy : 0 < U.b)
    (hq : q.Prime) (he : ¬ q ∣ 3) (hk : 0 < k)
    (hT : q ^ k ∣ GN 3 T.a T.b) (hU : q ^ k ∣ GN 3 U.a U.b) :
    (q ^ k ∣ (cubicDet T U).natAbs ∧ ¬ q ∣ cubicConjugate T U) ∨
    (q ^ k ∣ cubicConjugate T U ∧ ¬ q ∣ (cubicDet T U).natAbs) := by
  have h := cubic_pair_dvd (T := T) (U := U) hT hU
  have hp := dvd_pow_self q hk.ne'
  by_cases hd : q ∣ (cubicDet T U).natAbs
  · have hs := cubic_separate ha hb hx hy hq he (hp.trans hT) (hp.trans hU) hd
    exact Or.inl ⟨((hq.coprime_iff_not_dvd.mpr hs).pow_left k).dvd_of_dvd_mul_right h, hs⟩
  · exact Or.inr ⟨((hq.coprime_iff_not_dvd.mpr hd).pow_left k).dvd_of_dvd_mul_left h, hd⟩

theorem cubic_same_branch_bound {T U : Triple} {q k : ℕ}
    (ha : 0 < T.a) (hb : 0 < T.b) (hx : 0 < U.a) (hy : 0 < U.b) (hne : T ≠ U)
    (hq : q.Prime) (he : ¬ q ∣ 3) (hk : 0 < k)
    (hT : q ^ k ∣ GN 3 T.a T.b) (hU : q ^ k ∣ GN 3 U.a U.b)
    (hd : q ∣ (cubicDet T U).natAbs) :
    q ^ k * tripleOverlap T U ≤ (cubicDet T U).natAbs := by
  have h := (cubic_prime_power_branches ha hb hx hy hq he hk hT hU).resolve_right
    (fun h => h.2 hd)
  have hc := coprime_tripleOverlap_of_cubic U ha hb hT ((hq.coprime_iff_not_dvd.mpr he).pow_left k)
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr (cubicDet_ne_zero ha hne))
    (hc.mul_dvd_of_dvd_of_dvd h.1 (tripleOverlap_dvd_det T U))

/-- 根の分枝を揃えず、合成数や例外素数を含めた共通約数を取り出す。 -/
theorem cubic_three_dvd {T U V : Triple} {m : ℕ}
    (hT : m ∣ GN 3 T.a T.b) (hU : m ∣ GN 3 U.a U.b) (hV : m ∣ GN 3 V.a V.b) :
    m ∣ (cubicDet T U).natAbs * (cubicDet U V).natAbs * (cubicDet V T).natAbs := by
  have he : -(cubicDet T U * cubicDet U V * cubicDet V T) =
      ((GN 3 T.a T.b : ℕ) : ℤ) * (U.b * (V.b : ℤ) * cubicDet U V) +
      ((GN 3 U.a U.b : ℕ) : ℤ) * (V.b * (T.b : ℤ) * cubicDet V T) +
      ((GN 3 V.a V.b : ℕ) : ℤ) * (T.b * (U.b : ℤ) * cubicDet T U) := by
    simp only [cubicDet, GN_three_dual_explicit]
    push_cast
    ring
  have hd : (m : ℤ) ∣ -(cubicDet T U * cubicDet U V * cubicDet V T) := by
    rw [he]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hT) _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hU) _))
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hV) _)
  simpa only [Int.natAbs_neg, Int.natAbs_mul] using Int.natCast_dvd.mp hd

/-- 入力の共有因子と三点共通の非例外出力を同時に数える。 -/
theorem cubic_three_overlap_dvd {T U V : Triple} {m : ℕ}
    (ha : 0 < T.a) (hb : 0 < T.b) (hx : 0 < U.a) (hy : 0 < U.b)
    (hz : 0 < V.a) (hw : 0 < V.b) (hc : m.Coprime 3)
    (hT : m ∣ GN 3 T.a T.b) (hU : m ∣ GN 3 U.a U.b) (hV : m ∣ GN 3 V.a V.b) :
    m * (tripleOverlap T U * tripleOverlap U V * tripleOverlap V T) ∣
      (cubicDet T U).natAbs * (cubicDet U V).natAbs * (cubicDet V T).natAbs := by
  have hd := ((coprime_tripleOverlap_of_cubic U ha hb hT hc).mul_right
    (coprime_tripleOverlap_of_cubic V hx hy hU hc)).mul_right
    (coprime_tripleOverlap_of_cubic T hz hw hV hc)
  exact hd.mul_dvd_of_dvd_of_dvd (cubic_three_dvd (T := T) (U := U) (V := V) hT hU hV)
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (tripleOverlap_dvd_det T U) (tripleOverlap_dvd_det U V))
      (tripleOverlap_dvd_det V T))

theorem cubic_three_overlap_bound {T U V : Triple} {m : ℕ}
    (ha : 0 < T.a) (hb : 0 < T.b) (hx : 0 < U.a) (hy : 0 < U.b)
    (hz : 0 < V.a) (hw : 0 < V.b) (hc : m.Coprime 3)
    (htu : T ≠ U) (huv : U ≠ V) (hvt : V ≠ T)
    (hT : m ∣ GN 3 T.a T.b) (hU : m ∣ GN 3 U.a U.b) (hV : m ∣ GN 3 V.a V.b) :
    m * (tripleOverlap T U * tripleOverlap U V * tripleOverlap V T) ≤
      (cubicDet T U).natAbs * (cubicDet U V).natAbs * (cubicDet V T).natAbs :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr (cubicDet_ne_zero ha htu))
    (Int.natAbs_pos.mpr (cubicDet_ne_zero hx huv))) (Int.natAbs_pos.mpr (cubicDet_ne_zero hz hvt)))
    (cubic_three_overlap_dvd ha hb hx hy hz hw hc hT hU hV)

/-- The common divisor divides the product of the three distances. -/
theorem cubic_three_distance_dvd {a x z m : ℕ} (hax : a < x) (hxz : x < z)
    (ha : m ∣ GN 3 a 1) (hx : m ∣ GN 3 x 1) (hz : m ∣ GN 3 z 1) :
    m ∣ (x - a) * (z - x) * (z - a) := by
  let P (i : ℕ) : Triple := ⟨i, 1, i + 1, rfl, Nat.coprime_one_right i⟩
  have h := cubic_three_dvd (T := P a) (U := P x) (V := P z) ha hx hz
  simp only [P, cubicDet, Nat.cast_one, one_mul, mul_one] at h
  rw [show ((a : ℤ) - x).natAbs = x - a by omega,
    show ((x : ℤ) - z).natAbs = z - x by omega,
    show ((z : ℤ) - a).natAbs = z - a by omega] at h
  exact h

/-- 三つの異なる根を含む区間の幅。m の素因数分解を仮定しない。 -/
theorem cubic_three_spacing {a x z m : ℕ} (hax : a < x) (hxz : x < z)
    (ha : m ∣ GN 3 a 1) (hx : m ∣ GN 3 x 1) (hz : m ∣ GN 3 z 1) :
    4 * m ≤ (z - a) ^ 3 := by
  have h := cubic_three_distance_dvd hax hxz ha hx hz
  have h₁ : 0 < x - a := by omega
  have h₂ : 0 < z - x := by omega
  have h₃ : 0 < z - a := by omega
  have hm := Nat.le_of_dvd (by positivity) h
  have hs : z - a = (x - a) + (z - x) := by omega
  have hsq : 4 * ((x - a) * (z - x)) ≤ (z - a) ^ 2 := by
    have amgm (r s : ℕ) : 4 * (r * s) ≤ (r + s) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((r : ℤ) - s)]
    rw [hs]
    exact amgm _ _
  calc
    _ ≤ 4 * ((x - a) * (z - x) * (z - a)) := Nat.mul_le_mul_left _ hm
    _ ≤ _ := by rw [← Nat.mul_assoc, pow_succ]; exact Nat.mul_le_mul_right _ hsq

end DkMath.ABC
