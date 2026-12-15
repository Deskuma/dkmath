# Real Polygon Phase Overlap and Continuous Theta — Implementation Plan, revision 2026-12-15

## Status and scope

The December revision replaces the July 25 plan in place. The historical observation note is unchanged.

- Repository: `Deskuma/dkmath`.
- Surveyed branch: `feat/DkMath-theorems-261215-v0`.
- Surveyed source commit: [854513b7026ffa7a0f7a21e5f755478ab2d379e7](https://github.com/Deskuma/dkmath/commit/854513b7026ffa7a0f7a21e5f755478ab2d379e7).
- Historical finite-orbit checkpoint: [PR #64, EUC-001–010](https://github.com/Deskuma/dkmath/pull/64), merged 2026-07-22.
- [Original July 25 plan (immutable commit)](https://github.com/Deskuma/dkmath/blob/3ea7fda80d562f7882b5814e577ca67b6a76d042/lean/dk_math/DkMath/Analysis/docs/real-polygon-phase-overlap-theta-implementation-plan-260725.md).
- [Observation and motivation: 実数正多角位相・重なり偏角・連続化観測](../../../../../docs/not_implements/real-polygon-phase-overlap-angle-continuation-260725.md).

### Verified implementation checkpoints (2026-12-15)

The Lean sources at the start of implementation (`dcd01a74ee7f`) matched the surveyed source in DkMath.
See the [checkpoint log](../../../docs/feat/DkMath-theorems-261215-v0/History.md) for commands, dependency paths and results.
[DyadicPhaseReview](../../../DkMathTest/CosmicFormula/Rotation/CF2D/DyadicPhaseReview.lean)
checks examples, collects axioms and follows declaration dependencies. The inherited `Basic` import brings Mathlib into scope.
The audited proofs use only `propext`, `Classical.choice` and `Quot.sound` and avoid standard trigonometry and `Real.pi`.

| Stage                                                                    | Verified API                                                                                                                                                                                                         |
| ------------------------------------------------------------------------ | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| [RPO2-003](../../CosmicFormula/Rotation/CF2D/DyadicPhaseAlgebra.lean)    | `signedDyadics` in ℝ, `phaseAt_rat`, `refine_signed`, `dyadicKernelFamily`, `DyadicPhase.dyadicKernel_toSigned`, `floorPhase_error`, `signedDyadics_dense`                                                           |
| [RPO2-004](../../CosmicFormula/Rotation/CF2D/DyadicPhaseBounds.lean)     | `Vec.d₂_star`, `stepChord_sq`, `stepChord_eq`, `phaseCount_mul_stepChord`, `dyadicKernel_bound` (8), `dyadicKernel_bound_intrinsicPi` (2 intrinsicPi), `dyadicKernel_lipschitz` for coordinate pairs                 |
| [RPO2-005](../../CosmicFormula/Rotation/CF2D/DyadicPhaseCompletion.lean) | `continuous_intrinsicPoint`, `intrinsicPoint_unique`, `tendsto_dyadicKernel`, `intrinsicPoint_vertex`, `intrinsicPoint_q2`, `intrinsicPoint_bound`, `intrinsicPoint_bound_intrinsicPi`, `intrinsicPoint_floor_error` |
| [RPO2-006](../../CosmicFormula/Rotation/CF2D/IntrinsicKernelFamily.lean) | `intrinsicKernelFamily`, `intrinsicPoint_add`, `intrinsicKernel_neg`, `intrinsicKernel_periodic`, `intrinsicPoint_add_half`, `intrinsicKernel_quarter`                                                               |

The four modules above meet the original intrinsic milestone. The following extension completes the inverse construction. The scalar chart, scaled orbit and Euclidean comparison remain separate work.
The CF2D aggregate exports the extension. The incremental root build `./lean-build.sh --agent DkMath DkMath.Lib DkMathTest` passed with zero errors and warnings. The review covers all nine modules including the shared real square-mass lemmas.

| Additional result                                                                      | Verified API                                                                                                                                                                                         |
| -------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| [Sharp bound and period](../../CosmicFormula/Rotation/CF2D/IntrinsicKernelPeriod.lean) | `intrinsicPoint_optimal_lipschitz`, `intrinsicKernel_least_period`, `intrinsicKernel_eq_one_iff`, `intrinsicKernel_eq_iff`                                                                           |
| [Surjectivity](../../CosmicFormula/Rotation/CF2D/IntrinsicKernelSurjective.lean)       | `intrinsicKernel_exists_half`, `intrinsicKernel_surjective`, `range_intrinsicPoint`                                                                                                                  |
| [Cyclic argument](../../CosmicFormula/Rotation/CF2D/IntrinsicArgument.lean)            | `intrinsicPhaseHomeomorph`, `intrinsicArgument`, `continuous_intrinsicArgument`, `intrinsicArgument_mul`, `intrinsicArgument_inv`                                                                    |
| [Polar coordinates](../../CosmicFormula/Rotation/CF2D/IntrinsicPolar.lean)             | `NonzeroState.radius`, `direction`, `argument`, `ofPolar`, `intrinsicPolarHomeomorph`. The origin lemmas are shared through [RealSquareMass](../../CosmicFormula/Rotation/CF2D/RealSquareMass.lean). |

### Main objective

Recover a continuous, additive, square-mass-preserving kernel family from finite intrinsic dyadic phase observations, without defining it through pre-existing trigonometric functions. Connect it to arbitrary positive real phase scales, moving frames, exact closing overlap, and intrinsic theta; establish the standard Euclidean interpretation only afterward.

A regular polygon is an observation of a conserved phase orbit. A positive real scale is not a cardinality of a literal vertex type. The integer part counts completed cells in a chosen chart, and the fractional part describes the remaining cell. This convention retains the original research proposal without asserting that a literal Euclidean polygon with fractional vertex count exists.

## 1. Pre-implementation inventory

Paths below are relative to `lean/dk_math/DkMath/`. CF2D abbreviates `CosmicFormula/Rotation/CF2D`.

| Status                                 | Existing module                                                                                                                                                                                                                  | Reusable facts / API                                                                                                |
| -------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------- |
| Implemented                            | [CF2D/Basic.lean](../../CosmicFormula/Rotation/CF2D/Basic.lean)                                                                                                                                                                  | `Vec.q2_star`, unit kernels, star action, conjugation and q2 conservation                                           |
| Implemented                            | [CF2D/Trig.lean](../../CosmicFormula/Rotation/CF2D/Trig.lean)                                                                                                                                                                    | `KernelFamily`, `kernel_add`, `act_add`, `actLevel`, coordinate identities                                          |
| Implemented                            | [CF2D/CFSinCos.lean](../../CosmicFormula/Rotation/CF2D/CFSinCos.lean)                                                                                                                                                            | `KernelFamily.cfcos`, `cfsin`, addition and square-mass identities                                                  |
| Implemented (semantic backend)         | [CF2D/Real.lean](../../CosmicFormula/Rotation/CF2D/Real.lean)                                                                                                                                                                    | `realTrigKernelFamily` uses Mathlib sine and cosine                                                                 |
| Implemented (finite/semantic)          | [CF2D/CycleDivision.lean](../../CosmicFormula/Rotation/CF2D/CycleDivision.lean)                                                                                                                                                  | `normalizedRealKernelFamily`, `regularPhaseStep`, `regularKernel`, `regularKernel_exactOrder`                       |
| Implemented                            | [CF2D/RegularOrbit.lean](../../CosmicFormula/Rotation/CF2D/RegularOrbit.lean)                                                                                                                                                    | `kernelOrbitVertex`, `regularVertex`, periodicity, injectivity                                                      |
| Implemented (comparison)               | [CF2D/EuclideanRegularOrbit.lean](../../CosmicFormula/Rotation/CF2D/EuclideanRegularOrbit.lean)                                                                                                                                  | standard oriented rotation, `regularStepAngle_eq_two_pi_div`                                                        |
| Implemented                            | [CF2D/HalfKernel.lean](../../CosmicFormula/Rotation/CF2D/HalfKernel.lean)                                                                                                                                                        | `QuadrantUnitKernel.initial`, `half`, `sequence`, `sequence_star`                                                   |
| Implemented                            | [CF2D/HalfKernelOrder.lean](../../CosmicFormula/Rotation/CF2D/HalfKernelOrder.lean)                                                                                                                                              | `sequence_kernel_sq`, `sequence_kernel_orderOf`, `directVertex`, `directVertex_q2`, antipodal and return laws       |
| Implemented                            | [CF2D/HalfKernelRefinement.lean](../../CosmicFormula/Rotation/CF2D/HalfKernelRefinement.lean)                                                                                                                                    | `rawVertex_even`, `directVertex_even`, `directVertex_odd_normalized_midpoint`                                       |
| Implemented                            | [CF2D/DyadicPhase.lean](../../CosmicFormula/Rotation/CF2D/DyadicPhase.lean)                                                                                                                                                      | `dyadicPhase`, `rawVertex_refine`, `directVertex_eq_of_dyadicPhase_eq`, `DyadicPhase.vertex`, `cfcos`, `cfsin`      |
| Implemented                            | [CF2D/IntrinsicPolygon.lean](../../CosmicFormula/Rotation/CF2D/IntrinsicPolygon.lean)                                                                                                                                            | `areaApprox`, `areaApprox_le_four`, `halfPerimeterApprox_eq_areaApprox_succ`                                        |
| Implemented                            | [CF2D/IntrinsicPi.lean](../../CosmicFormula/Rotation/CF2D/IntrinsicPi.lean)                                                                                                                                                      | `intrinsicPi := sSup (Set.range areaApprox)`, positivity and convergence                                            |
| Implemented                            | [CF2D/IntrinsicBounds.lean](../../CosmicFormula/Rotation/CF2D/IntrinsicBounds.lean)                                                                                                                                              | inner/outer bounds and quantitative gap collapse                                                                    |
| Implemented (comparison)               | [CF2D/IntrinsicPiBridge.lean](../../CosmicFormula/Rotation/CF2D/IntrinsicPiBridge.lean)                                                                                                                                          | `sequence_trig`, `intrinsicPi_eq_real_pi`                                                                           |
| Implemented (comparison)               | [CF2D/IntrinsicDirectOrbitBridge.lean](../../CosmicFormula/Rotation/CF2D/IntrinsicDirectOrbitBridge.lean)                                                                                                                        | `directVertex_eq_regularVertex`                                                                                     |
| Implemented                            | [CF2D/Topology.lean](../../CosmicFormula/Rotation/CF2D/Topology.lean)                                                                                                                                                            | coordinate-product topology for `Vec`, continuity wrappers, `LevelSet` topology                                     |
| Implemented                            | [CF2D/Bridge/Matrix.lean](../../CosmicFormula/Rotation/CF2D/Bridge/Matrix.lean)                                                                                                                                                  | `Vec.relative`, `lagrange`, `phi_star`, `phi_conj`, `phi_relative`, `phi_unit`                                      |
| Implemented (path, not additive phase) | [SemanticCF2DPhase](../DkReal/SemanticCF2DPhase.lean), [Normalize](../DkReal/SemanticCF2DNormalize.lean), [Path](../DkReal/SemanticCF2DPath.lean), [PhaseShift](../DkReal/SemanticCF2DPhaseShift.lean)                           | affine transition, q2 normalization, seams, four-phase paths and scalar center shifts                               |
| Implemented (partial GW)               | [EuclideanGeometry.lean](../../EuclideanGeometry.lean), [FermatForm.lean](../../NumberTheory/EuclideanGeometry/FermatForm.lean), [QuadraticConstructible.lean](../../NumberTheory/EuclideanGeometry/QuadraticConstructible.lean) | Fermat-form predicate, forward totient theorem, finite quadratic-expression validity and constructibility transport |

Do not reimplement the above. In the inspected directories, the old proposed `RealPhaseOverlap.lean`, `RealPhaseCarry.lean`, `RealPhaseOrbit.lean` and `EuclideanRealPhase.lean` did not yet exist. The current `DyadicPhase` is a half-open rational representative subtype, not yet an additive group or real continuum. A continuous trigonometric backend already exists semantically; the independent intrinsic completion is the new target.

## 2. Mathematical specification and invariants

### 2.1 Phase, argument, chart and observation

Use normalized full-period units; the neutral period is 1. Distinguish:

- unwrapped phase p ∈ ℝ (keeps winding information);
- oriented phase p modulo ℤ (period 1);
- unoriented direction p modulo (1/2)ℤ (sign quotient);
- positive real resolution/period scale n > 0, with local time t and p = t/n;
- intrinsic radian-scaled theta = 2 intrinsicPi · p;
- Euclidean angle, a downstream comparison, not a construction input.

For any p ∈ ℝ and n > 0, put j = floor(n p) ∈ ℤ and α = n p − j. Then

    0 ≤ α < 1
    p = j/n + α/n
    0 ≤ α/n < 1/n

The local cell is [0,1); its global projection is [0,1/n). For p = 1, put m = floor(n). Recover the original Closing Overlap:

    m/n + (n − m)/n = 1.

For the half-period Big, both summands are divided by two. For 0 < n < 1 the completed count at p = 1 is zero, which is valid arithmetic (not a classical polygon).

Example n = 47/10: completed count 4, local residual 7/10, cell width 10/47, completed width 40/47, closing width 7/47. If one takes a fifth *full* step, the overrun is 3/47. Closing width and overrun are different quantities, summing to the cell width in the noninteger case. Do not conflate a residual cell with an actual overlap of planar edges; a rendering/observation convention is required for the latter.

The seam relation is (j,1) ~ (j+1,0) for closed-cell charts, with reconstruction (j+α)/n invariant. Raw floor and fractional-part functions are discontinuous at carry boundaries; their reconstructed total and appropriately glued charts are continuous. When n varies, closing width itself jumps at integer n, while the completed and closing contributions recombine to 1. Do not assert separate continuity across such carries.

### 2.2 Finite diagonal fan motivation

For a classical regular k-gon (k ≥ 3), rays from one vertex to the other k−1 vertices have equal adjacent angular steps π/k; the two tangent directions supply the two missing steps. Thus, in full-cycle units:

    1/2 = 1/(2k) + (k−2)/(2k) + 1/(2k).

The half-period fan contains k cells, its interior k−2 cells and k−3 diagonals. The step mesh 1/(2k) tends to zero. For an algebraic realization, take a half-step kernel h with h² = r, where r is a primitive regular kernel, and choose the ordered branch; a square root with arbitrary sign need not realize the intended fan orientation. The underlying sign quotient has half-period return. This is the observed motivation, not by itself a proof of continuity of the kernel map. Full chord/direction fan formalization is a follow-up, not a blocker for RPO2 completion.

## 3. Priority A — intrinsic phase completion

### RPO2-003: additive dyadic parameter domain

Implemented in `CF2D/DyadicPhaseAlgebra.lean`. Preserve existing half-open `QuadrantUnitKernel.DyadicPhase`. Introduce or reuse a signed additive dyadic subgroup of ℚ (or ℝ with an explicit rational embedding):

    D = { j / N_d | j ∈ ℤ, d ∈ ℕ },   N_d = 4 · 2^d.

The unwrapped domain is intentional: addition, subtraction, negative phases, periodicity and ordinary distance all make sense before quotienting. The existing half-open type can be recovered by taking the phase modulo 1. Do not assume it is closed under ordinary addition.

Let g_d = (QuadrantUnitKernel.sequence d).kernel. Define K_D(j/N_d) = g_d^j using integer powers of the existing commutative group, or equivalent reduction modulo N_d. Prove independence of representation by common refinement to max(d,e), using `sequence_kernel_sq` and `rawVertex_refine` or an integer-power lift. Show agreement with `DyadicPhase.vertex` at existing representatives.

Required contracts (names illustrative):

    dyadicKernel_wellDefined
    dyadicKernel_zero
    dyadicKernel_add
    dyadicKernel_neg
    dyadicKernel_one
    dyadicKernel_half
    dyadicKernel_eq_directVertex

Here K_D(1) = 1, K_D(1/2) = (−1,0), and K_D(1/4) = (0,1); these are existing finite order facts transported to the new domain. Package as `KernelFamily D ℝ`. Prove density of the image of D in ℝ using floor approximants, not trigonometric density. All finite phase and density proofs must be independent of `Real.pi`, `Real.sin` and `Real.cos`.

### RPO2-004: quantitative phase-to-state continuity (critical theorem)

Implemented in `CF2D/DyadicPhaseBounds.lean`. Let g_d = (c_d,s_d), and use the square-mass distance

    d₂(u,v) = sqrt((u.core − v.core)^2 + (u.beam − v.beam)^2).

Use the established coordinate-product topology. If an auxiliary metric/norm is needed, prove its compatibility or work with coordinates in ℝ × ℝ. Do not equate the standard product norm (max norm) with the L2 norm. The triangle inequality can be obtained by the L2 norm on a two-coordinate representation or an elementary Cauchy–Schwarz proof. No angles are needed.

For one step, establish

    D_d := d₂(g_d, 1)
    D_d² = 2(1 − c_d)
    D_d = 2 s_(d+1)
    N_d D_d = 2 areaApprox(d+1) ≤ 8.

Reason: `HalfKernel.half` uses nonnegative square roots, and `areaApprox(d+1) = 2^(d+2) s_(d+1)`. The existing `areaApprox_le_four` gives the bound without importing the pi bridge. Prove d₂ invariant under multiplication by a unit kernel by distributivity and `Vec.q2_star`.

For a,b ∈ D, refine to a common N_d and write a = j/N_d, b = k/N_d with signed integers j,k. Telescope along |j−k| neighboring states, using triangle inequality and unit-kernel invariance. This proves the new central target:

    d₂(K_D(a), K_D(b)) ≤ 8 |a−b|.

Both bounds hold for signed indices across integer seams. The implementation obtains the triangle inequality by bounding the core of a conjugate product using `Vec.q2_star` and `Vec.q2_conj`. The generic `PiLp` distance introduced a dependency through real powers and complex arguments to `Real.sin` in the initial audit. Direct square roots avoid that path. `Vec.dist_toProd_le` bounds the max distance by the chord length for the completion step.

### RPO2-005: extend from dense dyadics to ℝ

Implemented in `CF2D/DyadicPhaseCompletion.lean`. `Dense.lipschitzWith_extend` supplies a continuous extension into ℝ × ℝ. `continuous_vec_iff` identifies the coordinate topology on Vec. The closed inequalities on dense pairs retain both chord bounds, including the factor 2 intrinsicPi. The explicit approximants are

    q_d(t) = floor(N_d t)/N_d
    0 ≤ t − q_d(t) < 1/N_d.

They are signed dyadics for every real t. `tendsto_floorKernel` is a special case of convergence along any dyadic approximation, including near integer seams. `intrinsicPoint_unique` follows by equality on a dense subset. `intrinsicPoint_q2` establishes the unit constraint by closedness before constructing `intrinsicKernel`.

The certified error for canonical approximants is

    d₂(K_I(t), K_D(q_d(t))) ≤ 8/N_d.

This bound concerns approximation error. Closing Overlap is a separate residual. The construction uses noncomputable real limits. An executable DkReal evaluator remains a separate project.

### RPO2-006: intrinsic real KernelFamily

Implemented in `CF2D/IntrinsicKernelFamily.lean`. `Vec.continuous_star` makes the addition law a closed condition on pairs. `DenseRange.induction_on₂` extends it from D × D to ℝ × ℝ, with no additivity assumption on floor approximants.

Required contracts:

    K_I(0) = 1
    K_I(a+b) = K_I(a) * K_I(b)
    K_I(−t) = (K_I(t))⁻¹
    K_I(t+1) = K_I(t)
    K_I(t+1/2) = −K_I(t)       (underlying Vec)
    K_I(1/4) = (0,1)
    q2(K_I(t)) = 1
    Continuous (fun t => (K_I(t) : Vec ℝ))

The public family is `intrinsicKernelFamily : KernelFamily ℝ ℝ`. Its `cfcos` and `cfsin` inherit the abstract API from `CFSinCos.lean`.

### Sharpness, minimal period and the inverse map

On a single step of size 1/N_d the chord divided by the phase increment is exactly 2 areaApprox(d+1). Taking the supremum proves optimality of 2 intrinsicPi for the chord bound. The max metric on coordinate pairs enters only in the extension argument.

For any positive period p, round (1/2)/p to an integer k. The point at kp is the identity, at chord distance 2 from the half-turn point. Thus 2 ≤ 8 |1/2 − kp| ≤ 4p. If p < 1, apply the same bound to 1 − p to force p = 1/2, contradicting the half-turn anchor. Subtracting the floor then shows K(s) = K(t) exactly when s − t is an integer.

The first coordinate takes every value in [−1,1] on [0,1/2] by continuity. For a prescribed unit vector, the square-mass law determines the second coordinate up to sign. Negating the phase selects the opposite sign when needed. Every unit kernel therefore has a representative with |t| ≤ 1/2.

The induced map from `AddCircle (1 : ℝ)` to `UnitKernel ℝ` is a continuous bijection from a compact space to a Hausdorff space. Its continuous inverse gives the cyclic argument. Normalization extends this to a homeomorphism between nonzero states and (0,∞) × (ℝ/ℤ).

## 4. Priority B — real scale, overlap and moving coordinates

These scalar tasks can be implemented before or independently of Priority A. They should not delay the central completion proof.

### RPO2-001 / RPO2-002: scalar chart and carry

Proposed `Analysis/DkReal/RealPhaseOverlap.lean` and `RealPhaseCarry.lean`. Use existing Mathlib floor and interval lemmas; the following Lean signatures are illustrative, not verified syntax:

```lean
def phaseCellIndex (n p : ℝ) : ℤ := ⌊n * p⌋
def phaseLocalOverlap (n p : ℝ) : ℝ := n * p - (phaseCellIndex n p : ℝ)
def phaseCellWidth (n : ℝ) : ℝ := 1 / n
def phaseCompletedWidth (n p : ℝ) : ℝ := (phaseCellIndex n p : ℝ) / n
def phaseOverlapWidth (n p : ℝ) : ℝ := phaseLocalOverlap n p / n
```

Use n > 0 in chart theorems (or a positive-scale subtype). Specify behavior at zero explicitly; totalized real division at zero is not a meaningful chart. For the old p = 1 API, a natural completed count is valid because n > 0. Preserve convenience wrappers if useful.

Prove reconstruction, uniqueness of (j,α) in ℤ × [0,1), local bounds, overlap interval membership, full and half Closing Overlap, integer-scale zero residual and seam reconstruction. A closed-cell pair quotient or `AddCircle` may be used later; distinguish the unwrapped carry atlas (homeomorphic to ℝ) from the periodic quotient. Do not identify all adjacent integers in the unwrapped chart.

### RPO2-007: generic scaled orbit and exact closing factor

Proposed `CF2D/RealPhaseOrbit.lean`. First write generic lemmas parameterized by F : KernelFamily ℝ ℝ, with explicit neutral/half-period hypotheses where needed. Instantiate with `intrinsicKernelFamily`. The older `normalizedRealKernelFamily` is a comparison/backend test, not the intrinsic definition.

    scaledPhase(n,t) = t/n
    P_F(n,t,z) = F.kernel(t/n) ⋆ z

Prove action composition, q2 preservation, full-period return, half-period sign reversal, continuity for the intrinsic instance, and packaging as `LevelSet ℝ (Vec.q2 z)`. For the zero state all times return, so do not assert exact orbit period without a nonzero/faithful base.

For n > 0, m = floor(n) ∈ ℕ, α = n−m, prove

    R_n = K_I(1/n),  G_n = K_I(α/n)
    R_n^m * G_n = 1.

Also show the more general arbitrary-phase factorization K_I(p) = K_I(j/n) * K_I(α/n), with j ∈ ℤ, and zero residual at integer n. This is exact closure, not numerical error. A separate observation of repeated integer-time samples yields period a when n = a/b > 0 in lowest terms; irrational n has no finite return for a faithful orbit. Do not make these optional number-theory/density results prerequisites.

### RPO2-008: moving frame and relative phase

Proposed `CF2D/RealPhaseFrame.lean`. Use the generic conjugation/inverse action first:

    frame(n,t,w) = K_I(−t/n) ⋆ w
    frame(n,t,P_I(n,t,z)) = z.

For any phases p,q prove the relative kernel law conj(K_I(p)) ⋆ K_I(q) = K_I(q−p). For unit reference frames, this is the intrinsic relative coordinate. For a nonunit reference vector, conj(u) ⋆ v alone has extra scale; division by q2(u) is needed for the inverse, and u = 0 is invalid as a frame.

The new `Bridge/Matrix.lean` already proves `Vec.relative`, `Vec.phi_star`, `Vec.phi_conj`, `Vec.phi_unit`. Reuse it in a downstream matrix wrapper if needed, rather than introducing a dependency on matrices in the core completion. The width α/n is invariant under translation of the entire chart together with its reference, not under arbitrary changes of resolution or of the reference alone.

## 5. Priority C — theta and external comparison

### RPO2-009: normalized phase and intrinsic radian scale

Use names that distinguish the unwrapped phase p, the cyclic phase class, local overlap α/n and the radian-scaled theta. Define

    dkPhaseArgument(n,t) = t/n
    dkOverlapArgument(n,p) = phaseOverlapWidth(n,p)
    intrinsicTheta(p) = 2 * intrinsicPi * p.

Proposed `CF2D/IntrinsicTheta.lean` (may be a small wrapper if existing APIs suffice). Define continuous intrinsic cosine and sine as projections of `intrinsicKernelFamily`. Normalized-turn input and radian input must have distinct names or clear conversion: radian input θ uses p = θ/(2 intrinsicPi). Positivity of intrinsicPi is already proved. State explicitly that the map from phase to theta is not yet an inverse argument extractor for arbitrary vectors.

The cyclic inverse is available as `intrinsicArgument` on unit states and `NonzeroState.argument` after normalization. These return turns modulo integers. A representative in [0,1) has a cut discontinuity. The origin is excluded from the argument domain.

### RPO2-010: comparison with standard trigonometry and existing regular orbits

Proposed `CF2D/EuclideanRealPhase.lean`. This is the layer permitted to import `IntrinsicPiBridge`, `IntrinsicDirectOrbitBridge` and `CycleDivision`.

On dyadic samples, `directVertex_eq_regularVertex` and the existing kernel definitions show K_I(p) = normalizedRealKernelFamily.kernel p; extend to signed dyadics using period 1, then to all reals by continuity and density. Prove equality of underlying Vec and lift via unit-kernel extensionality. Do not define K_I by this equality.

Required outcomes:

    K_I(p) = normalizedRealKernelFamily.kernel p
    cfcos_I(p) = Real.cos(2 * Real.pi * p)
    cfsin_I(p) = Real.sin(2 * Real.pi * p)
    intrinsicTheta(p) = 2 * Real.pi * p

For k > 0 natural, K_I(1/k) = regularKernel k and P_I(k,j,1) = kernelOrbitVertex (regularKernel k) (Vec.one ℝ) j for j ∈ ℕ. Provide `Fin k` compatibility with `regularVertex` and the existing Euclidean rotation theorem, including cyclic successor. Exact period and phase classification for nonzero vectors can follow from the faithful action and existing trigonometric period facts. Verify the induced sign quotient has period 1/2.

### RPO2-011: normalized affine path comparison (follow-up)

Existing `SemanticCF2DNormalize` gives a boundary-valued continuous path, not uniform additive phase. On the first quarter its normalized affine formula is ((1−s),s)/sqrt((1−s)^2+s^2), s ∈ [0,1]. It agrees with the intrinsic family at endpoints and midpoint, but generally not at parameter p = s/4. First prove endpoint and image-set compatibility; an explicit strictly monotone reparameterization is a separate target (e.g. derive via the cyclic argument or arctan in the comparison layer). Avoid claiming affine parameter additivity.

## 6. Independent Gauss–Wantzel continuation (RPO2-012)

PR #64 does not establish the complete classical equivalence. The inspected `FermatForm.lean` and `QuadraticConstructible.lean` still expose only the forward arithmetic and kernel-to-orbit transport pieces.

Known in source:

```lean
IsGaussWantzelIndex n → ∃ e, Nat.totient n = 2 ^ e
QuadraticallyConstructibleUnitKernel (regularKernel k) →
  QuadraticallyConstructibleRegularOrbit k
```

Missing: converse arithmetic classification (for positive n); Fermat form → quadratically constructible regular kernel; necessity from constructibility via cyclotomic degree/towers; equivalence of the finite expression model with literal straightedge-and-compass incidence constructions. The classical polygon theorem concerns n ≥ 3.

A concrete near-term partial theorem is the power-of-two case. Prove constructibility of `QuadrantUnitKernel.initial` and of `half u` from constructibility of u using the existing rational, add, sub, mul, inv and sqrt closure laws. The radicands (1±core)/2 are nonnegative by the existing quadrant and norm properties. Induct on `sequence`; use `regularKernel_dyadic` in the comparison layer to obtain constructibility at k = 4·2^d, with k=1,2 treated separately if generalizing to every power of two. Then lift to regular orbits. Place this in a separate NumberTheory/EuclideanGeometry file so intrinsic completion has no GW dependency.

The remaining Fermat-prime factors require a separate quadratic tower/cyclotomic argument. Neither density nor the limit construction implies finite quadratic constructibility (constructible numbers are not closed under arbitrary limits). Keep the GW research branch logically independent.

## 7. DkReal approximation and relative multi-scale follow-up

Old RPO-009 remains open as a computational interface. Real-valued noncomputable limits are not executable interval approximations. After the semantic core is closed, use rational enclosures for the half-kernel square roots and propagate certified coordinate errors, together with the explicit 8/N_d phase error. A computable input representation of the real scale and phase is needed. Exact floor at an integer cannot in general be decided from arbitrary real approximations; handle seam uncertainty by compatible neighboring charts or use known floor certificates.

For rational finite phase scales with different denominators, synchronize on their least common multiple, as in [design-p-scale-sync-refinement.md](design-p-scale-sync-refinement.md). Dyadic refinement is the nested special case. Do not infer arbitrary prime-scale intrinsic finite constructibility from dyadic approximation.

## 8. Dependency and public API plan

Proposed new filenames are suggestions, not compulsory if equivalent modules already exist. Avoid changing stable APIs unnecessarily. All paths are relative to DkMath/.

```text
Analysis/DkReal/RealPhaseOverlap.lean
Analysis/DkReal/RealPhaseCarry.lean

CF2D/DyadicPhaseAlgebra.lean
CF2D/DyadicPhaseBounds.lean
CF2D/DyadicPhaseCompletion.lean
CF2D/IntrinsicKernelFamily.lean
CF2D/IntrinsicKernelPeriod.lean
CF2D/IntrinsicKernelSurjective.lean
CF2D/IntrinsicArgument.lean
CF2D/RealSquareMass.lean
CF2D/IntrinsicPolar.lean

CF2D/RealPhaseOrbit.lean
CF2D/RealPhaseFrame.lean
CF2D/IntrinsicTheta.lean
CF2D/EuclideanRealPhase.lean
```

Here CF2D = CosmicFormula/Rotation/CF2D. Dependency direction:

```text
Basic / Trig / Topology / HalfKernelOrder / DyadicPhase / IntrinsicPolygon
  -> DyadicPhaseAlgebra + DyadicPhaseBounds
  -> DyadicPhaseCompletion
  -> IntrinsicKernelFamily
     -> IntrinsicKernelPeriod + IntrinsicKernelSurjective
     -> IntrinsicArgument -> IntrinsicPolar <- RealSquareMass
  -> RealPhaseOrbit <- scalar overlap / carry
  -> RealPhaseFrame
  -> IntrinsicTheta <- IntrinsicPi
  -> EuclideanRealPhase <- existing comparison modules
```

Check the actual transitive imports of `DyadicPhase` and `HalfKernelRefinementGeometry` before claiming an import-level pi-free closure. If a mixed file imports a comparison layer, split out only the needed algebraic declarations, or depend on the lower `HalfKernelOrder` and `HalfKernelRefinement` modules and provide a separate compatibility lemma. The intrinsic proof dependency must not rely on the standard trigonometric or pi comparison results. Mathlib real arithmetic, square roots, metric/topological tools and completeness are allowed. Do not infer absence of forbidden dependencies from a text search alone.

`CycleDivision` imports `SemanticCF2DPhaseShift`; avoid an Analysis ↔ CF2D import cycle. Add scalar chart exports to `DkMath.Analysis`; intrinsic family and generic phase exports to the CF2D aggregate after validation; Euclidean bridge exports to `DkMath.EuclideanGeometry` if appropriate. Do not import the entire geometry aggregate into scalar Analysis. Matrix wrappers stay downstream.

## 9. Execution order and old-plan crosswalk

| Old milestone                    | December replacement / status                                                |
| -------------------------------- | ---------------------------------------------------------------------------- |
| RPO-001 scalar decomposition     | RPO2-001, generalize to arbitrary phase p                                    |
| RPO-002 carry                    | RPO2-002, integer-index closed-cell seam                                     |
| RPO-003 semantic kernel          | Existing semantic backend; RPO2-003–006 intrinsic completion, RPO2-007 orbit |
| RPO-004 finite compatibility     | RPO2-010, reuse direct/regular bridge                                        |
| RPO-005 continuity               | RPO2-004–006, intrinsic Lipschitz and completion; RPO2-007 LevelSet          |
| RPO-006 Euclidean theta          | RPO2-009–010, intrinsicPi-based scale then comparison                        |
| RPO-007 affine path              | RPO2-011, separate reparameterization                                        |
| RPO-008 Gauss–Wantzel            | RPO2-012, independent power-of-two first                                     |
| RPO-009 computable approximation | Section 7, after semantic proof                                              |

RPO2-003–006 are implemented and audited. The next parameter-side steps are RPO2-001–002 and RPO2-007–010. The inverse argument branch is complete. The affine and GW branches remain separate.

## 10. Verification and completion checklist

Before implementation, inspect the current project instructions, toolchain, existing imports and `lean/dk_math/lean-build.sh`. Use the project's current build wrapper and supported options; avoid needless clean builds. Check new module targets and relevant tests first, then aggregate targets. A full root build is required before marking the integration complete; report if not executed.

For each task:

- Reuse existing lemmas and record their exact names; candidate names in this plan are not asserted to exist.
- No `sorry`, `admit`, new axioms or opaque assumed existence of the desired kernel. Do not use `native_decide` to bypass the intended mathematical proof.
- Add focused tests and axiom checks in `DkMathTest` following local conventions. Report actual command, result and axiom dependencies; standard axioms may be expected, project-specific assumptions must not be introduced.
- Audit intrinsic proof/import boundaries separately from the Euclidean bridge. Do not count a semantic alias to `Real.sin`/`Real.cos` as completion.
- Record implemented/partial/open status, touched modules, build results, and unresolved proof obligations in this document or linked checkpoint reports.

Regression cases: phases 0, 1/4, 1/2, 3/4, 1, negative phase, integer winding; dyadic equivalent representations across depths; rational scale 47/10 (closing 7/47); integer scale 5 (zero closing); 0<n<1; arbitrary signed p, carry at integer np; zero vector (q2 preserved, no unique argument); nonzero base for exact return; natural regular kernels k=3,4,5,6,7,13 (comparison, not a claim of quadratic constructibility).

**Minimum complete intrinsic milestone:** a continuous real `KernelFamily` defined via the dyadic completion, agreement with finite direct vertices, additive law, unit q2, quarter/half/full return and explicit approximation bound, verified without standard trig in the construction.

**Complete parameter-side milestone:** general phase chart, exact closing factor, moving-frame cancellation, q2-preserving real-scale orbit, intrinsic theta, and exact compatibility with existing natural finite orbits and standard Euclidean interpretation. The computable DkReal backend and complete Gauss–Wantzel theorem are tracked separately.

The central proof target is the dyadic Lipschitz estimate. The scalar overlap chart preserves the July observation; the completed intrinsic kernel supplies the missing analytic realization. Geometry remains a downstream observation of the conserved action.
