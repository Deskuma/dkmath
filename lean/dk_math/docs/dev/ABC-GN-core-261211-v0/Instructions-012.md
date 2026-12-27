# NOTE-012 — ASTRA Special Research Mission III
## Prime-addressed Wronskian fibres & nondegenerate height frontier

Branch: `dev/ABC-GN-core-261211-v0`
Mathematical base: `c8ec115b40eb181261d615620d298ba20fa5c4f4` (NOTE-011 complete).
Read ASTRA-RESEARCH-NOTE011.md, IMPLEMENTATION-NOTE011-261213.md, RESEARCH-FRONTIER.md, HANDOFF-ABC-GN-core.md, RESEARCH-DOSSIER-NOTE011.md, and this instruction. Reuse DkMath.ABC.Arithmetic and GAP-001; no duplicate calculus.

## 0. Review and objective

NOTE-011 accepted on source review: 11 mathematical modules, 86 distinct audited roots with matching saved logs, 18 examples, saved integrated 12564 jobs SUCCESS, 457 cumulative audit entries. Independent Lean build not performed by reviewer. Preserve all previous endpoints.

PROVED: relaxed image LZ, actual image ΔZ, slope image JZ, generator/height unbounded separation (a=2,c prime,R≥c), residue loss, three-gap composition, conditional GN joint height. The all-odd-height sharpness at 4+5=9 is a paper proof in research note; Lean tests H=3. No need to repeat NOTE-011. Integer ABC remains OPEN.

**Main objective:** develop genuinely new quantitative control of nondegenerate weights in the difficult region R=rad(abc)<c (or a precisely described significant subfamily). Seek a uniform power saving, or an independently useful structural obstruction/counterexample. Do not require solving ABC. Work on mathematical discovery first and formalize the valuable kernel, not a large list of trivial reformulations. Remaining research budget is finite; preserve coherent incremental checkpoints. Do not assume a future run or force success.

Notation: positive primitive T=(a,b,c), a+b=c. R=rad(abc), s_n=sqTail(n), r_n=rad(n), L=s_a s_b s_c, LR=abc. D=deriv, g=block, H=height, balance defect=0, W=aD(b)-bD(a), Δ=delta, ν=Δ/L, k=|W|/Δ, U=H*envelope=ab Hσ. Use signed normalized Wronskian j=W/L∈Z, not k, for congruences. Positivity of L and Δ (c>2) explicit.

### Circularity warning (required)

For W≠0,
    Hσ/(ν k) = (c/R) * U/|W|.
Consequently bounding Hσ/(νk) by Cε R^ε is sufficient for ABC but already entails ABC by U≥|W|. The best homogeneous envelope is attained for some rational/integer direction (Laniewski–Müller, NOTE-011 literature); scaling weights does not improve this ratio. Do not claim an independent advance merely by choosing large k, optimizing W/H without norm control, assuming the same balance on several equations, or proving this identity. Use genuinely independent upper estimates on H, lower estimates on |j|, or simultaneous estimates with arithmetic content. A fixed saving H≪c^θ, θ<1, gives only a weak ABC exponent (logs must be absorbed); full ABC needs appropriate all-ε quantifiers. The separation family is outside the difficult region. Use actual hard examples such as (1,8,9), (1,80,81), (1,2400,2401), (5,27,32), (3,125,128) only after checking R<c; examples not satisfying it are controls, not evidence for that region. Include (2,3,5) and (1,108,109) as controls.

## A. Prime-addressed normalized W (first new kernel)

Candidate elementary derivation by Wise Wolf, not yet Lean verified. Extend ArithmeticLocal.local_slope beyond W=0. Define signed reduced evaluation E_n=D(n)/s_n (or use an exact integer witness, avoid unguarded division), so
    E_n = Σ_{q|n} (r_n/q) e_q ξ_q, e_q=v_q(n).
For p|n, modulo p, E_n ≡ (r_n/p)e_p ξ_p. All other terms vanish. Existing erase_product, other, cancel_rad are private; promote/reuse appropriately rather than copy many lemmas.

Use W_forms and L_dvd_W. The exact identities are
    s_c j = r_a E_b - r_b E_a,
    s_b j = r_a E_c - r_c E_a,
    s_a j = r_c E_b - r_b E_c.
Thus for p in the support of a,b,c respectively:
    s_c j ≡ -r_b (r_a/p)e_p ξ_p (mod p),
    s_c j ≡  r_a (r_b/p)e_p ξ_p (mod p),
    s_b j ≡  r_a (r_c/p)e_p ξ_p (mod p).
All displayed multipliers except e_p are units mod p by primitivity and squarefree radical. In particular prove for every p∈channels:
    p | j ↔ p | e_p ξ_p.
Signed casts / natAbs must be handled explicitly. This works also for W=0, unit components and primes dividing their own exponent.

Consequences to verify:
- For p∤e_p, j fixes ξ_p mod p, and if H<p then p|j iff ξ_p=0. If p|e_p then p|j for all balanced weights; apply exact_image to j=ν (c>2) to deduce p|ν. The converse p|ν↔p|e_p may require the actual block image and local p-adic matrix analysis; investigate, do not assume.
- Define effective local modulus m_p=p/gcd(p,e_p), either p or 1. For two balanced weights with same W, their differences are multiples of m_p coordinatewise. More generally if j≡j' mod p, corresponding weights differ by multiples of m_p.
- Exact support identity for gcd(R,|j|): product of p on channels with p|e_p ξ_p. Hence inactive primes divide j, not merely W. For nonzero W, product of inactive primes (and any additionally ramified primes) is a lower bound on νk. No assertion that all primes in an arbitrary hard sequence are shared.
- Compare with extra_prime and local_slope from NOTE-011. Analyze valuation of ν via gcd of minors, including primes outside R. A direct first-layer identity may be enough; avoid full p-adic generalization if no quantitative use.
- Optionally prove j divisible by R iff every D(n)/n is an integer for n=a,b,c, using the reduced local congruence. This makes W divisible by abc. Distinguish common slope W=0 from independent integral slopes.

## B. Exact bounded-height fibre: separate local address and global shift

Target: for fixed j, describe all weights with W=L j and balance. Use relaxed_image to choose one integer evaluation triple (u0,v0,w0) with the tail divisibility and W=L j (does not need actual weight). Any balanced evaluation triple at same W is
    (u,v,w)=(u0,v0,w0)+t(a,b,c), t∈Z
by gcd(a,b)=1, even if the starting point is only relaxed.

From A, select one residue ρ_p modulo m_p for each channel (if p|e_p, require p|j first, m_p=1). Choose centered representatives if useful. All candidate weights are ξ_p=ρ_p+m_p z_p, z_p∈Z. For each n, show (u0-Dρ(n))/n is integral (with matching u0 for that block); reduced evaluations agree modulo r_n by squarefree CRT. Then evaluation constraints become
    Σ_{p|n} (e_p/gcd(p,e_p)) z_p = d_n+t,
where d_n=(u0-Dρ(n))/n, similarly b,c. Height cap |ξ_p|≤H gives explicit integer intervals for z_p. For a unit block the sum is empty and enforces its evaluation zero.
Prove an exact equivalence between bounded-height feasibility and the intersection of the three shifted finite integer sumsets (or an equivalent finite linear system). If too heavy, close the affine fibre + local congruences and a usable necessary/sufficient criterion. Include j=0, negative j, j not divisible by ν, and nonempty fibres.
This is intended to identify the real obstruction: local residues may fit the height box but their integer corrections may fail the common shift. Do not replace bounded sumsets by their intervals without proof; holes can persist. Use counterexamples to determine conditions under which the holes vanish. A new quantitative lift theorem is more valuable than fully general enumeration infrastructure.

## C. Pigeonhole using the forbidden (degenerate) directions (main quantitative candidate)

The following is a new independent counting argument to verify, improve, and apply. It does not require constructing a shortest vector or fixing k=1.

Let s=ω(abc), fix integer H≥1, consider all supported weights in {0,...,H}^s. There are (H+1)^s weights. The defect values are multiples of d=gcd(g(a),g(b),g(c))>0 and lie in an interval of length H M, M=mass(a)+mass(b)+mass(c). Hence at most
    D_H=1+floor(H M/d)
different defects.

If no balanced nondegenerate weight of height ≤H exists, two weights in the same defect fibre differ by a balanced W=0 vector of height ≤H. Therefore in each defect fibre (not necessarily defect zero) all weights differ by common-slope directions, and local_slope imposes the residue constraints m_p|difference on every prime coordinate.

Fix a reference weight in a nonempty fibre. Its differences to other weights have slopes t∈JZ if all entries >1. The possible t occupy an interval of length at most H min_n S(n) because the original unsigned cube has D(n) in [0,H mass(n)] (differences of two slopes also obey this bound). Thus at most
    T_H=1+floor(H min_n S(n)/J)
possible slopes. If a unit component, slopes are only 0; take T_H=1, not division by J=0.
For each nonempty prime block choose a pivot prime, whose weight is uniquely determined by that block's evaluation after fixing all other coordinates and t (coeff>0). For fixed t, each nonpivot coordinate can take at most 1+floor(H/m_p) possibilities in its fixed congruence class. Consequently the size of each fibre under the no-nondegenerate hypothesis is at most
    B_H=T_H * Π_{p nonpivot}(1+floor(H/m_p)).
(Choose pivots to minimize B_H, e.g. remove largest factor per block; verify empty blocks.)
Hence the strict numerical criterion
    (H+1)^s > D_H B_H
forces a balanced nondegenerate weight with height ≤H. Subtraction of two cube weights yields an integer signed weight; retain support. This argument is independent of the unproved ABC inequality. A weaker version dropping pivots or slope restriction is allowed for initial proof but try the full gain. It is enough to use a finite explicit product/count proof, no full geometry-of-numbers formalization.

Research tasks:
- Prove the count criterion with correct floors and endpoints; possible alternative prove more general bound on multiplicity of (defect,W) fibres directly, yielding lower bounds on distinct W at same defect or nonzero differences.
- Inspect when D_H B_H loses information: pivots, slopes, block gcd, congruence classes, equal-defect constraint. Improve with actual sumset cardinality, not just interval length. Use GapDecomposition or finite cardinal gaps when meaningful.
- Study H≈c^θ and H≈R^ε on the R<c region. Find an explicit nonvacuous subfamily with a proven uniform saving, or show criterion fails systematically on some hard families. Check with integer arithmetic on known abc examples and generated test triples before claiming usefulness. Do not infer a universal saving from finite data or a condition already equivalent to ABC. Compare Pasten's Thm2.6/2.8/3.5 in existing dossier; distinguish evaluation-nonzero vs W≠0.
- Simple comparison bound: choose one prime from each of two distinct nonempty blocks, set third evaluation zero, balance using gcd of two positive coefficients with appropriate signs. Gives supported W≠0 and H≤max(C1,C2)/gcd(C1,C2). Optimize over pairs, test whether this or C improves known upper bounds on a meaningful hard subfamily. Avoid spending main research time on merely proving this elementary bound.

## D. GN as a new constraint: exact extension cost, not assumed simultaneous balance

Use existing ArithmeticGNLift, GNKummerChannels, GNGeneralHenselLift. For cubic G=a²+3ab+3b² and balanced original u=D(a),v=D(b), derive by Leibniz/power rules:
    lifted balance on (aG,b³,c³) iff
    D(G)=(2a+3b)u+(3a+6b)v
for a>0. This is the formal derivative of the polynomial G on the specific original balanced equation; no global additivity.
When 3∤a, all primes of G are fresh relative to abc (prove using existing odd-prime channels). Thus the original weights extend without modification on abc to a lifted balanced weight iff block G divides that target. If not, scaling the original by block G/gcd(block G,|target|) gives the minimal positive scale to make the extension possible, but does NOT bound the heights of new prime weights. For 3|a, isolate the inherited prime 3 (v_3(G)=1) and subtract its fixed contribution, replace block G by gcd of fresh coefficients; handle empty fresh support (gcd=0) separately. Check signs and positivity. Reuse block_image via a finite subset gcd lifting if needed.
Investigate whether the extension index or fresh-prime local constraints from A produce a genuinely independent restriction on short nondegenerate original weights in R<c; if not, record exact obstruction and don't overbuild. General p via GTail formal partial derivatives only if useful. Repeated lifts require primitivity and actual compatibility of balances. A finite extension after scaling is not a uniformly short extension.

## E. Research outcomes and priorities

A → C is the principal route; B supplies an exact geometric interpretation and D connects to GN. Prioritize a nontrivial new arithmetic estimate or obstruction over full checklist coverage. Spend substantial reasoning on R<c and its difficult small-support cases. If these directions fail, propose and test a better invariant, including counting or alternative GN structure. The earlier fixed-radical output counting bound in dossier remains optional; do not use it to avoid the central height problem. Full ABC is not required; separate weak ABC exponent, conditional results, actual new theorem, and open boundary. Literature novelty unverified unless independently checked.

## F. Verification & deliverables

- New focused Lean modules in appropriate ABC/Lib ownership; reuse existing imports and proofs. Preserve existing ABCConjecture/ABCBoundAt, 457 audit entries, old declarations. No new sorry/admit/axiom/unsafe/native_decide; audit new public declarations by Lean.collectAxioms (propext, Classical.choice, Quot.sound only). No blanket claim of repository-wide axiom freedom.
- Test regressions for A (all three blocks, p|e, p∤e, j=0, ±j, unit), B/C (feasible/infeasible cap, holes, pivot, zero-slope kernel, hard examples, actual constructive witnesses), D (fresh vs exceptional primes, extension exists vs impossible unscaled). Verify numerical data independently.
- Focused build then integrated DkMath.ABC DkMath DkMath.FLT DkMath.Lib DkMathTest using lean-build.sh --agent --check; preserve cache, no unnecessary clean, git diff --check. Save evidence/validation-note012.txt with actual outputs. If budget exhausted, report unexecuted validation rather than fabricating.
- Write ASTRA-RESEARCH-NOTE012.md, IMPLEMENTATION-NOTE012-261213.md, update ROADMAP/RESEARCH-FRONTIER/HANDOFF. Include derivations, examples, failed approaches, explicit quantifiers, novelty boundary, PROVED/CONDITIONAL/OPEN. Commit coherent checkpoints as needed. Remain on this branch, no merge into develop or new PR. Existing PR #122.

**マイナス要素を追え！** 退化方向の許容量を計測し、その空間だけでは全ての整数点を収容できない条件を探す。Equilibrium is the zero origin; forbidden regions should yield genuine arithmetic information, not just tautological slack.
