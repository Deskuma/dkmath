/-
Copyright (c) 2026 D. and Wise Wolf. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: D. and Wise Wolf.
-/

import DkMath.BSD.PrimeSum
import DkMath.BSD.TraceLimit
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

#print "file: DkMath.BSD.LocalWindow"

/-! # ℚ 上の曲線の局所因子から有限素数冪和へ

Mathlib の LFunction が使う完備化と整環をそのまま使う。
-/
noncomputable section
namespace DkMath.BSD
open NumberField IsDedekindDomain Filter Topology

abbrev place (p : Nat.Primes) : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm p

abbrev localRing (p : Nat.Primes) := (place p).adicCompletionIntegers ℚ

theorem card_local_residue (p : Nat.Primes) :
    Nat.card (IsLocalRing.ResidueField (localRing p)) = (p : ℕ) := by
  let : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let e := (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).toAlgEquiv.toRingEquiv
  let f := (IsLocalRing.ResidueField.mapEquiv e.symm).trans PadicInt.residueField
  rw [Nat.card_congr f.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

variable (E : WeierstrassCurve ℚ)

abbrev atPlace (p : Nat.Primes) := E.baseChange ((place p).adicCompletion ℚ)

/-- 素数冪和に残す全ての場所で良い還元を要求する。 -/
def GoodOutside (N : ℕ) : Prop :=
  ∀ p : Nat.Primes, ¬ (p : ℕ) ∣ N →
    ((atPlace E p).minimal (localRing p)).HasGoodReduction (localRing p)

/-- 素数における局所対数微分の係数。素数以外の値は和には現れない。 -/
def rationalTrace (p j : ℕ) : ℤ :=
  if hp : p.Prime then localTrace (localRing ⟨p, hp⟩) (atPlace E ⟨p, hp⟩) j else 0

variable {N p j : ℕ}

theorem rationalTrace_eq (h : GoodOutside E N) (hp : p.Prime) (hn : ¬ p ∣ N) (hj : 0 < j) :
    rationalTrace E p j = tracePower p (rationalTrace E p 1) j := by
  let v : Nat.Primes := ⟨p, hp⟩
  have hv := h v hn
  simp only [rationalTrace, hp, ↓reduceDIte]
  rw [localTrace_pos_index _ _ hv hj, localTrace_pos_index _ _ hv Nat.one_pos,
    card_local_residue v, tracePower]

theorem tendsto_rationalTrace [Fact p.Prime] (h : GoodOutside E N) (hn : ¬ p ∣ N) (hj : 0 < j) :
    Tendsto (fun t : ℕ => (rationalTrace E p (j * p ^ t) : ℤ_[p])) atTop
      (𝓝 (teichLift (rationalTrace E p j : ZMod p))) := by
  have hp : p.Prime := Fact.out
  rw [rationalTrace_eq E h hp hn hj]
  apply (tendsto_tracePower (p := p) (dvd_refl _) (rationalTrace E p 1) hj).congr'
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [rationalTrace_eq E h hp hn (Nat.mul_pos hj (pow_pos hp.pos t))]

def localWindow (N : ℕ) (L : ℝ) : ℝ :=
  -2 / L ^ 2 * ∑ t ∈ primePowers N L,
    triangle L (t.2 * Real.log t.1) * rationalTrace E t.1 t.2 *
      Real.log t.1 / (t.1 : ℝ) ^ t.2

theorem localWindow_eq (h : GoodOutside E N) :
    localWindow E N = primeSum N (fun p => rationalTrace E p 1) := by
  funext L
  rw [localWindow, primeSum_triangle]
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨p, j⟩ ht
  obtain ⟨hp, hn, hj, _⟩ := mem_primePowers.mp ht
  rw [rationalTrace_eq E h hp hn hj]

theorem rankFormula_iff_localWindow [E.IsElliptic] [Module.Finite ℤ E.toAffine.Point]
    (F : Continuation E) (h : GoodOutside E N)
    (he : PrimeEstimate F N (fun p => rationalTrace E p 1)) :
    RankFormula F ↔ Tendsto (localWindow E N) atTop (𝓝 (algebraicRank E : ℝ)) := by
  rw [localWindow_eq E h, rankFormula_iff_primeSum F N _ he]

end DkMath.BSD
