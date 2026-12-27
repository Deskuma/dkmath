/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import Mathlib
import DkMath.Lib.Cosmic.GTail

#print "file: DkMath.CosmicFormula.QuadraticEnvelope"

/-! # 二次宇宙式の頂点と直線族の交点

x を固定した直線族の異なる二本の交点を求める。逆向きには正の平方根から
二本を構成する。境界にある接点と、二本が異なる場合を区別する。 -/

open Filter Topology
namespace DkMath.CosmicFormula

theorem GTail_one_unit_zero {R : Type*} [CommSemiring R] (x : R) {d : ℕ} (hd : 0 < d) :
    GTail d 1 x 0 = x^(d-1) := by
  rw [GTail_one_eq_sum, Finset.sum_eq_single_of_mem (d-1)
    (Finset.mem_range.mpr (by omega))]
  · simp [Nat.sub_add_cancel hd]
  intro k hk hne
  rw [zero_pow (by have := Finset.mem_range.mp hk; omega : d-1-k ≠ 0), mul_zero]

theorem tendsto_body_unit_zero (x : ℝ) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun u : ℝ => x * GTail d 1 x u) (𝓝 0) (𝓝 (x^d)) := by
  have hc : Continuous (fun u : ℝ => (x+u)^d - u^d) := by fun_prop
  simpa only [add_pow_eq_mul_GTail_one_add_gap, add_sub_cancel_right,
    GTail_one_unit_zero x hd, ← pow_succ', Nat.sub_add_cancel hd] using hc.tendsto 0

/-- 最初の r 項を引いて増分の r 乗で割ると、次数 r の Taylor 係数が残る。
増分 0 での除算を避け、穴あき近傍で多項式 GTail と同定する。 -/
theorem normalized_tail_limit (x : ℝ) {d r : ℕ} (hr : r ≤ d) :
    Tendsto (fun u : ℝ =>
      ((x + u) ^ d - ∑ j ∈ Finset.range r, (d.choose j : ℝ) * u ^ j * x ^ (d - j)) / u ^ r)
      (𝓝[≠] 0) (𝓝 ((d.choose r : ℝ) * x ^ (d - r))) := by
  have hc : Continuous (fun u : ℝ => GTail d r u x) := by
    unfold GTail
    fun_prop
  rw [← GTail_eval_zero]
  refine (hc.continuousAt.continuousWithinAt (s := {0}ᶜ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hne : u ≠ 0 := hu
  rw [add_comm x u, higher_tail_eq_pow_mul_GTail d r u x hr, mul_div_cancel_left₀ _ (pow_ne_zero r hne)]

theorem core_limits (x : ℝ) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun u : ℝ => (x + u) ^ d) (𝓝 0) (𝓝 (x ^ d)) ∧
    Tendsto (fun u : ℝ => u ^ d) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0) := tendsto_id
  exact ⟨by simpa using (h.const_add x).pow d, by simpa [hd.ne'] using h.pow d⟩

namespace QuadraticEnvelope

noncomputable def line (x u : ℝ) := (x+u)^2 - u^2

theorem expand (x u : ℝ) : line x u = x^2 + 2*x*u := by unfold line; ring

theorem vertex (x u : ℝ) : -u^2 ≤ line x u ∧ (line x u = -u^2 ↔ x = -u) := by
  unfold line
  constructor
  · linarith [sq_nonneg (x+u)]
  · rw [sub_eq_iff_eq_add, neg_add_cancel, sq_eq_zero_iff, eq_neg_iff_add_eq_zero]

theorem dual_zero (x u : ℝ) : ((x+u)^2 = 0 ∧ u^2 = 0) ↔ x = 0 ∧ u = 0 := by
  simp only [sq_eq_zero_iff]
  constructor <;> rintro ⟨h,rfl⟩ <;> simp_all

theorem derivatives (x u : ℝ) :
    HasDerivAt (fun t => line t u) (2*(x+u)) x ∧
    HasDerivAt (fun t => (x+t)^2) (2*(x+u)) u ∧
    HasDerivAt (line x) (2*x) u := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [line] using (((hasDerivAt_id' x).add_const u).pow 2).sub_const (u^2)
  · simpa using! ((hasDerivAt_id' u).const_add x).pow 2
  · simp_rw [show line x = fun t => x^2 + 2*x*t from funext (expand x)]
    simpa using ((hasDerivAt_id' u).const_mul (2*x)).const_add (x^2)

theorem rates (x u : ℝ) (hu : u ≠ 0) :
    ((x+u)^2-x^2)/u = 2*x+u ∧ (line x u - x^2)/u = 2*x ∧ u^2/u = u := by
  rw [expand]
  constructor
  · field_simp; ring
  · field_simp
    exact ⟨by ring, trivial⟩

theorem rate_limits (x : ℝ) :
    Tendsto (fun u => ((x+u)^2-x^2)/u) (𝓝[≠] 0) (𝓝 (2*x)) ∧
    Tendsto (fun u : ℝ => u^2/u) (𝓝[≠] 0) (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => u) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  constructor
  · have ht : Tendsto (fun u : ℝ => 2*x+u) (𝓝[≠] 0) (𝓝 (2*x)) := by
      simpa using (tendsto_const_nhds (x := 2*x)).add h
    exact ht.congr' (eventually_mem_nhdsWithin.mono fun u hu => (rates x u hu).1.symm)
  exact h.congr' (eventually_mem_nhdsWithin.mono fun u hu => (rates x u hu).2.2.symm)

theorem intersection {a b : ℝ} (hab : a ≠ b) (u y : ℝ) :
    (line a u = y ∧ line b u = y) ↔ (u = -(a+b)/2 ∧ y = -a*b) := by
  rw [expand, expand]
  constructor
  · rintro ⟨ha,hb⟩
    have h : (a-b)*(a+b+2*u) = 0 := by nlinarith
    have hu : u = -(a+b)/2 := by linarith [(mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)]
    subst u
    exact ⟨rfl, by nlinarith⟩
  rintro ⟨rfl,rfl⟩
  constructor <;> ring

theorem intersection_gap (a b : ℝ) :
    -a*b + (-(a+b)/2)^2 = ((a-b)/2)^2 := by ring

theorem envelope_limit (u : ℝ) :
    Tendsto (fun v : ℝ => -(-u+v)*(-u-v)) (𝓝 0) (𝓝 (-u^2)) := by
  have h : Continuous (fun v : ℝ => -(-u+v)*(-u-v)) := by fun_prop
  convert h.tendsto 0 using 2
  ring

def Cross (u y : ℝ) := ∃ a b : ℝ, a ≠ b ∧ line a u = y ∧ line b u = y

theorem cross_iff (u y : ℝ) : Cross u y ↔ -u^2 < y := by
  constructor
  · rintro ⟨a,b,h,ha,hb⟩
    obtain ⟨rfl,rfl⟩ := (intersection h u y).mp ⟨ha,hb⟩
    linarith [intersection_gap a b, sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr h) two_ne_zero)]
  intro hy
  let v := Real.sqrt (y+u^2)
  have hv : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have he : v^2 = y+u^2 := Real.sq_sqrt (by linarith)
  refine ⟨-u+v,-u-v,by linarith,?_⟩
  unfold line
  constructor <;> nlinarith

theorem mirrored (u y : ℝ) : Cross u (-y) ↔ y < u^2 := by rw [cross_iff, neg_lt_neg_iff]

theorem plane :
    {p : ℝ × ℝ | Cross p.1 p.2 ∨ Cross p.1 (-p.2)} = {(0,0)}ᶜ := by
  ext ⟨u,y⟩
  simp only [Set.mem_ofPred_eq, cross_iff, Set.mem_compl_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  by_cases h : u = 0
  · subst u; simp; grind
  have := sq_pos_of_ne_zero h
  grind

theorem dense_plane :
    closure {p : ℝ × ℝ | Cross p.1 p.2 ∨ Cross p.1 (-p.2)} = Set.univ := by
  rw [plane]
  exact (dense_compl_singleton _).closure_eq

/-- 許された係数から二本を選ぶ。符号は両方を同時に反転する。 -/
def crossings (S : Set ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ p.1 = -(a+b)/2 ∧ (p.2 = -a*b ∨ p.2 = a*b)}

theorem dense_crossings {S : Set ℝ} (hS : Dense S) : Dense (crossings S) := by
  have key (f : ℝ × ℝ → ℝ × ℝ) (hf : Continuous f)
      (him : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → f (a,b) ∈ crossings S)
      (a b : ℝ) (hne : a ≠ b) : f (a,b) ∈ closure (crossings S) := by
    have ho : IsOpen {p : ℝ × ℝ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
    have hm := ho.inter_closure (t := S ×ˢ S) (a := (a,b)) ⟨hne, (hS.prod hS) _⟩
    apply closure_mono _ (image_closure_subset_closure_image hf (Set.mem_image_of_mem f hm))
    rintro _ ⟨⟨x,y⟩,⟨hxy,hx,hy⟩,rfl⟩
    exact him x hx y hy hxy
  apply dense_iff_closure_eq.mpr
  refine Set.eq_univ_of_univ_subset ?_
  rw [← dense_plane]
  apply closure_minimal _ isClosed_closure
  rintro ⟨u,y⟩ (⟨a,b,hab,ha,hb⟩ | ⟨a,b,hab,ha,hb⟩)
  · obtain ⟨rfl,rfl⟩ := (intersection hab u y).mp ⟨ha,hb⟩
    exact key (fun p => (-(p.1+p.2)/2,-p.1*p.2)) (by fun_prop)
      (fun x hx z hz h => ⟨x,hx,z,hz,h,rfl,Or.inl rfl⟩) a b hab
  · obtain ⟨rfl,he⟩ := (intersection hab u (-y)).mp ⟨ha,hb⟩
    rw [show y = a*b by linarith]
    exact key (fun p => (-(p.1+p.2)/2,p.1*p.2)) (by fun_prop)
      (fun x hx z hz h => ⟨x,hx,z,hz,h,rfl,Or.inr rfl⟩) a b hab

theorem rational_dense : Dense (crossings (Set.range (fun q : ℚ => (q : ℝ)))) :=
  dense_crossings Rat.denseRange_cast

theorem integer_discrete : IsDiscrete (crossings (Set.range (fun n : ℤ => (n : ℝ)))) := by
  let scale := fun p : ℝ × ℝ => (2*p.1,p.2)
  have hi : Function.Injective scale := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨he,hb⟩ := Prod.mk.inj h
    exact Prod.ext (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he) hb
  have hl := (Real.isClosedEmbedding_intCast.prodMap Real.isClosedEmbedding_intCast).isEmbedding.isInducing.isDiscrete_range
  apply (hl.preimage (f := scale) (by unfold scale; fun_prop) hi).mono
  rintro ⟨u,y⟩ ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,_,hu,hy⟩
  change u = _ at hu
  change y = _ ∨ y = _ at hy
  subst u
  rcases hy with hy | hy
  · exact ⟨(-(a+b),-a*b), by simp [scale, hy]; ring⟩
  · exact ⟨(-(a+b),a*b), by simp [scale, hy]; ring⟩

end QuadraticEnvelope
end DkMath.CosmicFormula
