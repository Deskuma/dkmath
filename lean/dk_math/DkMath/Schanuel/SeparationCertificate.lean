/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.Schanuel.Rectangles

#print "file: DkMath.Schanuel.SeparationCertificate"

/-!
# 整数係数二変数多項式の有理区間証明書

正係数側と負係数側に分けて両端で評価する。判定が失敗した場合は未判定とする。
-/

namespace DkMath.Schanuel.Certificate
open CosmicFormula CosmicFormula.Rotation.CF2D

/-- 係数と X, Y の次数。 -/
abbrev Term := ℕ × ℕ × ℕ

def value (p : List Term) (x y : ℚ) : ℚ :=
  (p.map fun m => (m.1 : ℚ) * x ^ m.2.1 * y ^ m.2.2).sum

noncomputable def poly (p : List Term) : IntPoly :=
  (p.map fun m => (m.1 : IntPoly) * MvPolynomial.X 0 ^ m.2.1 *
    MvPolynomial.X 1 ^ m.2.2).sum

theorem cast_value (p : List Term) (x y : ℚ) :
    (value p x y : ℝ) = observe (poly p) (x, y) := by
  induction p with
  | nil => simp [value, observe, poly]
  | cons m p ih =>
    simp [value, observe, poly] at ih
    simpa [value, observe, poly] using congrArg (fun r : ℝ =>
      (m.1 : ℝ) * (x : ℝ) ^ m.2.1 * (y : ℝ) ^ m.2.2 + r) ih

theorem observe_mono (p : List Term) {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : x ≤ u) (hv : y ≤ v) :
    observe (poly p) (x, y) ≤ observe (poly p) (u, v) := by
  induction p with
  | nil => exact le_rfl
  | cons m p ih =>
    simp only [poly, observe, List.map_cons, List.sum_cons, map_add, map_mul, map_pow, map_natCast, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at ih ⊢
    have : 0 ≤ u := hx.trans hu
    exact add_le_add (by gcongr) ih

/-- GN の次数 d と内在的な π の有理上下界を使用する。 -/
def below (d : ℕ) (p q : List Term) : Bool :=
  decide (value p (cosmicExpUpperQ d) (256 / 81) < value q (normalizedGNQ d) 3)

def check (d : ℕ) (p q : List Term) : Bool := below d p q || below d q p

theorem below_sound {d : ℕ} (hd : 0 < d) {p q : List Term} (h : below d p q = true) :
    observe (poly p) (intrinsicE, intrinsicPi) < observe (poly q) (intrinsicE, intrinsicPi) := by
  obtain ⟨hl, hu⟩ := intrinsicE_rational_bounds hd
  have he : 0 ≤ intrinsicE := le_trans (by norm_num) intrinsicE_bounds.1.le
  have hg : 0 ≤ (normalizedGNQ d : ℝ) := by unfold normalizedGNQ; positivity
  have hp : 3 ≤ intrinsicPi := three_lt_areaApprox_two.le.trans (areaApprox_le_intrinsicPi 2)
  have hh : (value p (cosmicExpUpperQ d) (256 / 81) : ℝ) < (value q (normalizedGNQ d) 3 : ℝ) :=
    Rat.cast_lt.mpr (of_decide_eq_true h)
  rw [cast_value, cast_value] at hh
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hh
  exact lt_of_le_of_lt (observe_mono p he intrinsicPi_pos.le hu.le intrinsicPi_lt_egyptianPi.le)
    (hh.trans_le (observe_mono q hg (by norm_num) hl.le hp))

theorem check_sound {d : ℕ} (hd : 0 < d) {p q : List Term} (h : check d p q = true) :
    observe (poly p - poly q) (intrinsicE, intrinsicPi) ≠ 0 := by
  rw [observe, map_sub, sub_ne_zero]
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact (below_sound hd h).ne
  · exact (below_sound hd h).ne'

/-- 総次数 D 以下の各単項式を一度ずつ並べる。 -/
def monomials (D : ℕ) : List (ℕ × ℕ) :=
  (List.range (D + 1)).flatMap fun i => (List.range (D + 1 - i)).map fun j => (i, j)

/-- 各係数を −H から H まで選び、正負二つのリストに記録する。 -/
def candidates (H : ℕ) : List (ℕ × ℕ) → List (List Term × List Term)
  | [] => [([], [])]
  | m :: ms =>
    (candidates H ms).flatMap fun (p, q) =>
      (p, q) :: (List.range H).flatMap fun n =>
        [(((n + 1, m) :: p), q), (p, (n + 1, m) :: q)]

/-- 零多項式を除いた探索で証明書を得られなかった候補を返す。 -/
def unresolved (D H d : ℕ) : List (List Term × List Term) :=
  (candidates H (monomials D)).filter fun (p, q) =>
    !(p.isEmpty && q.isEmpty) && !(check d p q)

theorem certified_of_unresolved_empty {D H d : ℕ} (hd : 0 < d)
    (h : unresolved D H d = []) {p q : List Term}
    (hm : (p, q) ∈ candidates H (monomials D)) (hne : p ≠ [] ∨ q ≠ []) :
    observe (poly p - poly q) (intrinsicE, intrinsicPi) ≠ 0 := by
  apply check_sound hd
  by_contra hn
  simp only [Bool.not_eq_true] at hn
  have ht : (p, q) ∈ unresolved D H d := by
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    rcases hne with hp | hq
    · simp [hp, hn]
    · simp [hq, hn]
  simp [h] at ht

set_option maxHeartbeats 1200000 in
-- 27 通りの係数選択に対する有理数の比較をカーネルで簡約する。
theorem linear_height_one : unresolved 1 1 5 = [] := by decide +kernel

end DkMath.Schanuel.Certificate
