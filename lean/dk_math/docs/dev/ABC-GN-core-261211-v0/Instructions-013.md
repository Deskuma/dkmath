# NOTE-013 — ASTRA Special Research Mission IV
## Defect holes / modular fibres / exact finite packing

Branch: dev/ABC-GN-core-261211-v0
Base: 69199ef1cb913e20fe243c17090a2f686892637d (NOTE-012)
Read ASTRA-RESEARCH-NOTE012.md, IMPLEMENTATION-NOTE012-261213.md, ArithmeticPacking.lean, ArithmeticHeight.lean, ArithmeticRadicalHeight.lean, ArithmeticFibre.lean, and GAP-001.

## 0. Scope and review

NOTE-012 accepted on source review. 57 distinct new audit roots match the saved 57 results; 17 examples; saved integrated build 12571 jobs SUCCESS, cumulative 514 entries. Reviewer did not independently run Lean. The radical integer condition is Lean proved; selection of prime pair and asymptotic H0 ≪ε c^(1+ε)/sqrt R, and the full paper classification of the exceptional factor of ν, are paper arguments, not Lean endpoints.

**Only about 21% of the current research allowance remains. This is the final run of this session.** Focus on one mathematical frontier: unreachable defect values (holes), quantitative modular fibre bounds, and an actual stronger nondegenerate height certificate. Do not implement broad new frameworks, redo NOTE-011/012, or attempt every secondary research task. Save usable partial work before exhaustion. Full ABC is not a completion condition.

Positive primitive T=(a,b,c), R=rad(abc). Reuse existing Short, separated, onePivot, pinned, cost, spanCost, stride, modulus, coeff, defect, separated_zero, rectangle. Keep ABCConjecture unchanged. Distinguish R<c, R≥c^δ, units, fixed triples, uniform bounds. The new research must not assume ABC or circularly use an assumed bound on Hσ/(νk).

## A. Exact defect space and gap (required, small)

Let P=channels T. For widths w_p≥0, cube X=Π_{p∈P}{0,...,w_p}. V=Π(w_p+1).
For p in its unique block n∈{a,b,c} write C_p=coeff n p>0. Reflect coordinates in the c block, z_p=w_p−x_p there and z_p=x_p elsewhere. Then
    defect T x + cost w c = Σ_{p∈P} C_p z_p.
This is a bijective reparametrization, not a new assumption of balance on individual points.
Define attainable nonnegative sums S_w={Σ C_p z_p : 0≤z_p≤w_p}. Q=spanCost T w. d=stride T>0. S_w⊆I={0,d,...,floor(Q/d)d}. Both endpoints 0,Q are attained and d|Q.
Prove finite cardinal gap #S_w + #(I\S_w) = #I = Q/d+1 (typed GapStructure if lightweight; use existing GAP-001).
Refactor/generalize rectangle: under its original positivity/separated/height guards, V>#S_w implies Short T H. Thus V+holes>#I implies Short. No collision in a (defect,W) fibre can occur by separated_zero. Preserve existing rectangle theorem and import structure.
Avoid treating the exact finite enumeration alone as a breakthrough: prove a useful bound on #S_w, without enumerating the entire box.

## B. Modular split into thinner intervals (main new candidate)

Independent candidate from Wise Wolf; verified numerically, not Lean verified. Choose a nonempty subset I0 of coordinates (or just one pivot p). Let g=gcd(C_p : p∈I0)>0, Q0=Σ_{p∈I0} C_p w_p. Then g|Q0. Let B be the sumset of the complementary coordinates. Every full sum is b + a0, b∈B, with a0 a multiple of g in [0,Q0].
For each attained residue r mod g of B, define bmin_r,bmax_r as the least/greatest b in B of that residue. Then the full sums of this residue lie in
    { bmin_r + g t : 0≤t≤(Q0+bmax_r−bmin_r)/g }.
The intervals are disjoint by residue. Hence
    #S_w ≤ Σ_{r∈B mod g} (1 + (Q0+bmax_r−bmin_r)/g) = C_mod.
Use integer exact division. Empty complement B={0}, width zero, g=1 and signed reflection are boundary cases. Do not include empty residues or divide by zero.
This is a bound by the residual span *within each class*, not by the full span for every class. Prove it by finite set maps / interval counting; first implement singleton pivot if general partition costs too much. If practical show C_mod ≤ Q/d+1 (or take min; avoid asserting a wrong bound when g not aligned with d).
Combine V>C_mod with separated to derive Short, using A. This is the main target.

A cheaper coarse bound if useful: number of attained residues ≤ min(g/d, Π_{p∉I0} min(w_p+1,g/gcd(g,C_p))). Multiply by floor(Q/g)+1. The refined per-residue bounds are the priority; the coarse bound often barely improves the original.

### Singleton pivot: exact hole formula (optional extension if affordable)

For I0={p}, g=C_p, h=w_p. Within each residue, sort distinct quotients of B: t1<...<tk, after removing common residue. Full sums correspond to union of intervals [ti,ti+h]. Exact cardinal of that union is
    h+1 + Σ_{i=2}^k min(h+1, ti−t_{i−1}).
Thus per-residue holes inside its hull equal Σ max(ti−t_{i−1}−(h+1),0). Also missing residues contribute holes. This is a clean Gap decomposition with two different kinds of non-attainment (residue holes vs internal holes). Verify proof and formalize only if it can be done cheaply. A reusable finite interval union lemma is preferable to a large sorted-list framework. Use positive separation; duplicate quotient values removed.

## C. Independent numeric certificates (required actual use)

Reviewer ran a separate exact Python search over widths allowed by NOTE-012 separated, using positive reflected coefficients and grouping complement sums by residue. The following certificates use SINGLETON pivot bounds, no full-box enumeration. Recompute independently. Widths are listed by prime; unlisted widths zero. These are sufficient upper bounds, not all claims of optimality.

T=(1,80,81), H=4, w2=4,w5=4,w3=4, pivot p=2, V=125, C_mod=121 (old rectangle first H=12). NOTE-011 proves H0=4, so this recovers optimal height via counting.
T=(1,2400,2401), H=20, w2=20,w3=2,w5=4,w7=20, pivot p=2, V=6615, C_mod=6551 (old H=57). NOTE-011 proves H0=20; new method recovers it.
T=(5,27,32), H=3, all three widths 3, pivot p=3, V=64, C_mod=55 (old H=9).
T=(3,125,128), H=6, all widths 6, pivot p=5, V=343, C_mod=313 (old H=22).
Optional T=(1,4095,4096), H=8, w3=8,w5=4,w7=6,w13=8,w2=8, pivot p=2, V=25515,C_mod=24787 (old H=19).
Optional T=(1,4374,4375), H=74,w2=74,w3=2,w5=74,w7=6,pivot p=5,V=118125,C_mod=118101 (old H=198).
Optional T=(9,6241,6250), H=41,w3=41,w79=41,w2=41,w5=0,pivot p=2,V=74088,C_mod=73768 (old H=56).

Prioritize at least two small examples with Lean proof using the NEW generic bound, not merely a direct witness or native_decide. For (1,2400,2401) the complement box is only 3*5*21=315 points; avoid checking thousands of full points. For (5,27,32) pin by J*n>cost in a block. Check each separated guard. Use decide +kernel or explicit small certs; no native_decide, no huge reducible computations. If large example computation is expensive, keep it as independent Python evidence and prove smaller examples.

## D. Research goal beyond finite examples (limited time)

Seek a quantitative analytic estimate on modular fibre spans/residue counts for genuinely difficult R<c families. Explain which arithmetic of the coefficients C_p=n e_p/p forces missing residues or short spans; e.g. common gcd of coefficients in a block and isolated residue classes. Can one prove nontrivial saving over the original interval bound uniformly on an explicit family, including a unit block? If no such bound obtained, give a precise new open inequality and a counterexample to a tempting approximation. Do not extrapolate from finite examples.

Optional if time remains: three-pivot alternative with pin by cost < J*n. With three nonempty blocks, one full-width pivot each, remaining clipped thin, volume ≥(H+1)^3 min(H+1,P). If Q≤HM, M≤H³ and M≤H² P, and an actual pin holds, yields Short. This is only meaningful when J is large enough; do not presume the pin. Prefer main modular holes route.

Do NOT spend time on full asymptotic re-formalization of NOTE-012, generic convex hulls, the pending fixed-radical output count, or GN lift expansion unless a concrete connection to the main result appears. Existing GN extension example already rules out automatic short simultaneous extension.

## E. Verification & handoff

- Aim for one or two small new ABC modules (e.g. ArithmeticDefectHoles), one audit extension/file, minimal public imports. Preserve 514 previous entries and old signatures. If modifying existing private helpers, maintain all public declarations.
- Audit new public declarations with Lean.collectAxioms; allowed propext, Classical.choice, Quot.sound. No new sorry/admit/axiom/unsafe/native_decide. Focused build first, integrated DkMath.ABC DkMath DkMath.FLT DkMath.Lib DkMathTest when time permits, lean-build.sh --agent --check, no cache clean. git diff --check.
- Checkpoint proved kernel early. Save ASTRA-RESEARCH-NOTE013.md, IMPLEMENTATION-NOTE013-261213.md, actual evidence/validation-note013.txt, update HANDOFF/RESEARCH-FRONTIER/ROADMAP concisely. Explicitly mark any unexecuted integrated validation and paper-only results; no fake PASS or broken evidence link. No merge/new PR (PR #122 exists).
- Most valuable completion: modular hole bound proved, strict smaller height certificates on hard examples, and a mathematically honest next quantitative frontier. If allowance tight, prioritize A/B and a small C regression over extras.

**マイナス要素を追え！**
The defect interval is Big, the attainable set is Body, and unreachable integers are Gap. Count the Gap, and let it improve the existence theorem.
