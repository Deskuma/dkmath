/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/
import DkMath.ABC.ArithmeticLattice
import DkMath.ABC.ArithmeticLoss
import DkMath.Lib.Gap.Basic

namespace DkMath.ABC.Arithmetic

variable {T : Triple} {ξ : ℕ → ℤ}

open DkMath.Lib.Gap

def nu (T : Triple) := delta T / L T
def level (T : Triple) (ξ : ℕ → ℤ) := (W T ξ).natAbs / delta T

theorem lattice_steps (hc : 1 < T.c) (h : defect T ξ = 0) :
    L T * nu T = delta T ∧ delta T * level T ξ = (W T ξ).natAbs :=
  ⟨Nat.mul_div_cancel' (L_dvd_delta hc),
   Nat.mul_div_cancel' (Int.natCast_dvd.mp (delta_dvd_W hc h))⟩

theorem chain_le (hc : 1 < T.c) (h : defect T ξ = 0) (hw : W T ξ ≠ 0) :
    L T ≤ delta T ∧ delta T ≤ (W T ξ).natAbs ∧ (W T ξ).natAbs ≤ U T ξ := by
  have hd := Int.natCast_dvd.mp (delta_dvd_W hc h)
  have hp := Int.natAbs_pos.mpr hw
  exact ⟨Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd hp) (L_dvd_delta hc),
    Nat.le_of_dvd hp hd, W_le_U h⟩

def chain (hc : 1 < T.c) (h : defect T ξ = 0) (hw : W T ξ ≠ 0) :
    GapStructure (L T) (U T ξ) :=
  let e := chain_le hc h hw
  ((GapStructure.ofNatLE e.1).comp (GapStructure.ofNatLE e.2.1)).comp
    (GapStructure.ofNatLE e.2.2)

/-- Components in order: block index, multiple in the image, analytic shortfall. -/
def gaps (hc : 1 < T.c) (h : defect T ξ = 0) (hw : W T ξ ≠ 0) :
    GapDecomposition (Fin 3) (L T) (U T ξ) where
  component := ![L T * (nu T - 1), delta T * (level T ξ - 1), U T ξ - (W T ξ).natAbs]
  component_nonneg _ := Nat.zero_le _
  balance := by
    obtain ⟨e,f⟩ := lattice_steps hc h
    obtain ⟨ha,hb,hd⟩ := chain_le hc h hw
    simp [Fin.sum_univ_succ,Nat.mul_sub,e,f]
    omega

theorem gaps_comp (hc : 1 < T.c) (h : defect T ξ = 0) (hw : W T ξ ≠ 0) :
    (gaps hc h hw).total = chain hc h hw := GapDecomposition.total_unique ..

/-- Deduct the slack already consumed by switching to the minimum of three pairs. -/
def forced (T : Triple) (ξ : ℕ → ℤ) :=
  loss T (height T ξ) - (height T ξ * pair T.a T.b - U T ξ)

theorem improved (hc : 1 < T.c) (h : defect T ξ = 0) (hw : W T ξ ≠ 0) :
    L T + (L T * (nu T - 1) + delta T * (level T ξ - 1) + forced T ξ) ≤ U T ξ := by
  let g := gaps hc h hw
  have hi : forced T ξ ≤ U T ξ - (W T ξ).natAbs := by
    have := residue_bound hc h
    unfold forced
    omega
  have he := g.improve ![L T * (nu T - 1), delta T * (level T ξ - 1), forced T ξ]
    (by intro i; fin_cases i
        · exact le_rfl
        · exact le_rfl
        · exact hi)
  simpa [Fin.sum_univ_succ,add_assoc] using he

theorem log_gaps (hc : 1 < T.c) (h : defect T ξ = 0) (hw : W T ξ ≠ 0) :
    Real.log ((U T ξ : ℝ) / L T) = Real.log (nu T) + Real.log (level T ξ) +
      Real.log ((U T ξ : ℝ) / (W T ξ).natAbs) := by
  obtain ⟨e,f⟩ := lattice_steps hc h
  have hp := Int.natAbs_pos.mpr hw
  have hu := hp.trans_le (W_le_U h)
  have hd : 0 < delta T := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ f) hp
  have hl : 0 < L T := Nat.pos_of_dvd_of_pos (L_dvd_delta hc) hd
  have hn : 0 < nu T := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ e) hd
  have hk : 0 < level T ξ := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ f) hp
  rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    ← f, Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    ← e,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  ring

theorem log_calibration (ha : 0 < T.a) (hb : 0 < T.b) (h : defect T ξ = 0)
    (hw : W T ξ ≠ 0) :
    Real.log ((U T ξ : ℝ) / L T) + T.abcGap =
      Real.log ((U T ξ : ℝ) / (T.a * (T.b : ℝ))) := by
  have hc : 0 < T.c := by rw [← T.hsum]; omega
  have hu := (Int.natAbs_pos.mpr hw).trans_le (W_le_U h)
  have hl := L_pos ha hb
  have hr := Nat.pos_of_ne_zero (rad_ne_zero (T.a*T.b*T.c))
  have he := congrArg (fun n : ℕ => Real.log n) (L_rad ha hb)
  push_cast at he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at he
  rw [Triple.abcGap,Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)]
  linarith

end DkMath.ABC.Arithmetic
