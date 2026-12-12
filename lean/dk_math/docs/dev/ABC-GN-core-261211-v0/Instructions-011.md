# NOTE-011 — ASTRA Special Research Mission II
## Arithmetic Wronskian & Equilibrium Frontier

Branch: dev/ABC-GN-core-261211-v0
Mathematical base: 050ce4ae7313649b6894f144f6391bc317213316 (includes GAP-001).
Read [RESEARCH-DOSSIER-NOTE011.md](RESEARCH-DOSSIER-NOTE011.md) first. It records literature, proof ideas, known obstacles, and candidate theorems.

## 0. Mission and research discipline

Astra is requested to conduct independent mathematics, not simply generate many Lean lemmas. Aim at new unconditional arithmetic constraints relevant to ABC, potentially a breakthrough; solving ABC is welcome but not a completion criterion. Research first, identify promising exact statements and counterexamples, formalize the useful mathematics, and record failed paths. Do not spend the entire budget on generic scaffolding or reproducing the existing literature. Keep existing ABCConjecture quantifiers unchanged. Announced unpublished proofs are not evidence of a theorem.

First inspect actual HEAD, existing relevant Lib/ABC modules, RESEARCH-FRONTIER.md and HANDOFF-ABC-GN-core.md. Preserve all proved endpoints. Reuse GAP-001, not a parallel duplicate calculus.

## A. Minimum mathematical kernel (required)

Implement weighted arithmetic derivative on positive Nat with Int-valued weights; optionally extend to Int if useful. Finite support on abc, zero/one conventions explicit. Choose minimal imports and reuse radical/factorization/padic APIs.

- Leibniz, prime and power evaluation, SquareTail divisibility.
- Balanced derivative defect D(a)+D(b)−D(c)=0, Wronskian W=aD(b)−bD(a) and its three equivalent forms.
- L=abc/rad(abc) divides W. Nonzero W → L≤|W|. Prime-weight rational S(n), H finite sup norm, analytic upper bound with minimum of three pair bounds (σ). If log estimates are easy, derive c≤R H log(c)/log2.
- Explicit degenerate cases (1,1,2), a=1 or b=1, and coprimality. Do not require global additivity.

## B. Exact arithmetic image and degeneracy (highest priority)

First close the elementary relaxed W image LZ using Bezout as detailed in dossier §3. This is a useful small invariant independent of weighted derivatives.

Then reduce the actual derivative space to three independent gcd blocks g(a),g(b),g(c), and balance. Verify and formalize exact W image ΔZ via Lemma 4.1 of arXiv:2610.26490 if feasible; prove Δ>0 for c>2 and L|Δ. Handle g(1)=0. Avoid implementing a general-purpose Smith normal form if an elementary proof closes it. If heavy, prove exact block image and W generator divisibility, then state precise missing lemma.

Analyze h(n)=g(n)/sqTail(n) for n>1 and primewise gcd/valuation contributions. Compare relaxed vs actual space, Δ=νL. Explore effective lifts and their norm; image generator existence alone does not give a small-norm lift.

Prove W=0 iff all three derivative evaluations have the common integer slope t (u,v,w)=t(a,b,c). Distinguish evaluation-zero kernel from nonzero common slope. For all entries >1, prove attainable slopes t∈JZ with J=lcm_{n∈{a,b,c}} g(n)/gcd(g(n),n). The disjoint-support gcd lifting suffices; if an entry=1 then t=0. Use this to prove the nondegeneracy criterion: nontrivial evaluations and H min S(n)<J imply W≠0. These are candidate lemmas: verify first, don't claim literature novelty.

## C. Equilibrium & Gap Calculus (required connection)

For W≠0 let U=ab H σ, Δ=νL and |W|=kΔ. Use actual GapStructure.comp / GapDecomposition / improve from DkMath.Lib.Gap.
Construct a typed nonnegative 3-component decomposition of L≤U:
L + L(ν−1) + Δ(k−1) + (U−|W|) = U.
If Δ is not yet formalized, use L≤|W|≤U first and leave refinement explicit.
Track exact log identity log(U/L)=logν+logk+log(U/|W|) under positivity; connect to existing ABCGap/Calibration, distinguish log and multiplicative coordinates.
Literature Prop.4.4 already proves U/H is the best homogeneous coefficient. Do not waste effort trying to uniformly shrink it for all balanced weights. Its attainment does NOT imply small norm. Examine the simultaneous attainable region of H,k,τ=|W|/U and ν. Aim at a new lower bound on one of the genuine gap components or a useful coupled bound with controlled norm. No conclusion from a tautological deficit definition alone.

## D. Independent breakthrough attempt (main research time)

Pasten's precise baseline: Thm2.6 product bound on independent weight vectors; Thm2.8 norm c^(1/2+ε) for nontrivial evaluations under all entries>1; Lemma3.5 nondegenerate norm O(c log c ω(abc)); Conj3.9 fixed θ<1 excludes (1,N,q prime) up to permutation. Fixed θ gives weak ABC, not full ABC; reverse direction of Thm4.5 is conditional. See dossier.

Investigate:
1. Degenerate common-slope lattice / evaluation-zero kernel: can lower bounds on independent degenerate directions force a short nondegenerate vector? Use local congruences p|v_p(n)ξ_p (known), exact J, support/valuation restrictions, not just dimension.
2. Quotient norm and short lifts: W≠0 is the quotient by degenerate lattice. Try exact 2D/3D congruence reformulations, successive minima, elementary integer approximations, short vectors separated from the degenerate subspace. Minimal W generator and minimal H are different optimization problems. Search for counterexamples to tempting uniform bounds.
3. GN–Kummer: derive arithmetic derivative formulas from a GN completion with balance imposed on that equation; independent extra balance constraints require proof of nondegenerate feasibility. Inspect whether prime channels, Hensel depth, determinant constraints, or existing completion arithmetic constrain the degenerate slope or the block gcds. Do not assume the same weight is additive on all equations.
4. Propose alternative stronger invariants if these paths stall. An unconditional bound for a rigorously described subfamily, a nontrivial new inequality with correct quantifiers, or a sharp obstruction/counterexample is valuable. Aim for genuine progress beyond formalizing known results. A conditional result is labeled conditional; a pointwise or average result does not yield global finite exceptions.

Spend substantial research effort on D before optional expansions. If a promising new route arises, prioritize that over checklist completion; record what was skipped and why.

## E. Secondary counting frontier (only after A–D)

Dossier §6 gives the fixed Radical counting candidate for distinct exceptional outputs:
#Fη(X) ≤ 2 C_{δ/2} X^((1−η)/2+δ), 0<η<1, δ>0.
Prefer finite sums/geometric bounds, not a broad new analytic library. Preserve distinction between output and triple counts. A count-gap bridge for finite A⊆B may be useful. The general p-point Vandermonde and cubic 3/8 moment remain optional, not required for NOTE-011.

## F. Verification and deliverables

- Choose small focused modules, library layer only for genuinely reusable mathematics; no Lib→ABC dependency. Preserve 371 prior audit entries (325+46), add strict audit of all new public definitions/theorems (Lean.collectAxioms, allowlist propext, Classical.choice, Quot.sound). No new sorry/admit/axiom/unsafe/native_decide. No weakening of prior declarations.
- Regressions: 1+1=2, 1+108=109 (degenerate vector and norm obstruction), 1+80=81, 1+2400=2401, positive triples with all entries>1, W=0 vs nonzero, sign changes, empty support, gcd/exact image, actual GAP-001 usage. Independently compute cited numerical examples before asserting them.
- Build via existing lean-build.sh --agent --check, cache preserved, focused first then integrated targets DkMath.ABC DkMath DkMath.FLT DkMath.Lib DkMathTest. Keep logs concise; don't restart long healthy processes or repeatedly clean. git diff --check. Save actual evidence; do not fabricate PASS.
- Write ASTRA-RESEARCH-NOTE011.md (mathematics, proofs, attempts, counterexamples, literature references and independent novelty boundary), IMPLEMENTATION-NOTE011-261213.md, evidence/validation-note011.txt, update ROADMAP.md / RESEARCH-FRONTIER.md / HANDOFF-ABC-GN-core.md. PROVED / CONDITIONAL / OPEN separate. Save incremental coherent checkpoints before budget exhaustion; record unfinished evidence explicitly. Do not create broken report links.
- Work on this branch; no merge into develop, no PR creation. PR #122 is already open. User handles merge.

## Guiding principle

Equilibrium is the zero origin. Pursue negative components, identify what prevents simultaneous equality, and transfer the discovered constraint back into a stronger inequality. The purpose is mathematical insight, not theorem count.

マイナス要素を追え！
