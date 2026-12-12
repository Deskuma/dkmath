# NOTE-011 research dossier — Arithmetic Wronskian & Equilibrium Frontier

2026-12-13 / D. & Wise Wolf
Research base: 050ce4ae7313649b6894f144f6391bc317213316 (NOTE-001–010 + GAP-001)

## 0. Evidence levels and sources

ABC remains an open proof obligation in DkMath. No reliance on announced but unpublished proofs. Distinguish established literature, proved DkMath declarations, and new candidates below.

- Hector Pasten, Arithmetic derivatives through geometry of numbers, arXiv:2106.16165v3 (2021), Canadian Mathematical Bulletin 65 (2022), 906–923, DOI 10.4153/S0008439521000990. https://arxiv.org/abs/2106.16165 ; https://arxiv.org/pdf/2106.16165 . Read §§2–4 in particular.
- R. Laniewski and K. Müller, Pasten's arithmetic derivatives and the decomposition into gains, arXiv:2610.26490v1 (2026-10-19), https://arxiv.org/abs/2610.26490 . Lemma 4.1, Corollary 4.3, Proposition 4.4, Proposition 4.6, §§5–7. HTML/text available at the abstract URL; direct PDF retrieval failed in this session.
- Bernert, Browning, Lichtman, Teräväinen, Bounds on the exceptional set in the abc conjecture, https://arxiv.org/abs/2410.12234 (v2, 2026-05-09). Counts triples, not distinct outputs. Public ongoing formalization https://github.com/b-mehta/ABC-Exceptions and https://b-mehta.github.io/ABC-Exceptions/ (earlier 33/50 version).
- Alpöge's 2026-12-07 UTC announcement and statements-only archive: https://alpo.ge/statements_only.tar.gz ; https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/ . Companion analysis (hypotheses about possible definitions, NOT a proof): https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf . 41 theorem statements with sorry; hidden definition/proofs unavailable. Companion PDF could not be reopened in this session. Do not assume correctness, infer private motivation, import as a theorem, or try to reconstruct a secret proof merely from claims.

## 1. DkMath base

See RESEARCH-FRONTIER.md, HANDOFF-ABC-GN-core.md, ASTRA-RESEARCH-NOTE010.md and ../ABC-GN-gap-calculus-261212-v0/IMPLEMENTATION-GAP001.md.
Existing ABC definitions and equivalences must remain unchanged. NOTE-006 reduced Wronskian on polynomials; NOTE-007 evaluation-depth obstruction; NOTE-008 GN–Kummer and lift; NOTE-009 calibration; NOTE-010 exact cutoff, cubic moment 1/6, determinant constraints, height-exception density zero. GAP-001 adds proof-carrying GapStructure / GapDecomposition, signedDefect, improve, cubic_three_spacing_eight and calibrationCutoffGap. Existing 325+46 audit roots (371 entries). No independent new Lean build in this dossier.

## 2. Arithmetic derivative baseline (literature)

Positive primitive T=(a,b,c), a+b=c. Let R=rad(abc), s_n=n/rad(n), L=s_a s_b s_c=abc/R, e_p=v_p(n). Integer prime weights ξ_p supported on abc.
Dξ(n)=Σ_{p|n} (n/p)e_p ξ_p, Dξ(1)=0, Dξ(0)=0 if extending the domain. Leibniz; no global additivity. Define balance defect Eξ=Dξ(a)+Dξ(b)−Dξ(c). Restrict to Eξ=0.
W= aDξ(b)−bDξ(a)=aDξ(c)−cDξ(a)=cDξ(b)−bDξ(c). Then s_n divides Dξ(n) and L divides W. Nonzero W essential.
Define H=max_{p|abc}|ξ_p|, S(n)=Σ_{p|n} v_p(n)/p (rational), S(n)≤log(n)/(2log2).
The three W expressions give U=ab H σ, where σ=min{S(ab),(c/b)S(ac),(c/a)S(bc)}.
Then c≤R H σ≤R H log(c)/log2 for W≠0.
Pasten Thm 2.6: rank r=ω(abc)−1, independent basis-sized list with product norms ≤ω(abc)c log(c)/(2log2) (not necessarily an integral basis).
Cor 2.7: a short nonzero weight, possibly all derivative evaluations vanish. Thm 2.8: all entries >1, short nontrivial evaluations, exponent 1/2+ε, not necessarily W≠0. Lemma 3.5: W≠0 achievable with norm at most the product bound. Conj 3.9: fixed θ in (0,1) with H<c^θ eventually, excluding permutations of (1,N,q) with q prime. Excluded family satisfies R>c directly; (1,1,2) is degenerate and handled separately. Fixed θ gives eventual c<R^M for M>1/(1−θ), not full ABC. Thm 4.5 gives the reverse implication under weak ABC with 1<M<2 and θ>1−(2−M)/(4M). Do not use this conditional result as an unconditional smallness theorem.

## 3. Exact lattice image (literature + independent elementary candidate)

Let g(n)=gcd_{p|n} ((n/p)v_p(n)), g(1)=0. For pairwise coprime components the derivative image on the three blocks is exactly g(a)Z × g(b)Z × g(c)Z before imposing balance (Bezout, disjoint supports).
Laniewski–Müller Lemma 4.1: for nontrivial triples (c>2, may swap a,b),
Δ = gcd(c g(a)g(b), b g(a)g(c), a g(b)g(c))/gcd(g(a),g(b),g(c)).
The balanced W image is ΔZ, Δ>0 and L|Δ. Proof route: integer two-row matrix with rows (g_a,g_b,−g_c) and (−b g_a,a g_b,0), unimodular reduction of first row and gcd of 2×2 minors. Can use a small explicit Bezout proof instead of a full SNF library.
DkMath relaxed-space candidate: allow arbitrary u,v,w∈Z, u+v=w, s_a|u,s_b|v,s_c|w. Exact W image LZ. Forward divisibility as above. For reverse choose r_a=rad(a),r_b=rad(b); solve r_a y−r_b x=s_c by Bezout. Set u=s_a x,v=s_b y; then W=L and a(u+v)=cu+W implies s_c|u+v by coprimality. Scaling gives all multiples. Note: for (1,1,2) relaxed space works, actual derivative image is {0}; distinguish.
Candidate local refinement: g(n)=s_n h(n), h(n)=gcd_{p|n} ((rad(n)/p)v_p(n)) for n>1. Analyze h(n) primewise and its extra factors beyond SquareTail. ν=Δ/L is positive on nontrivial triples.

## 4. Exact gaps and optimal analytic coefficient (literature and DkMath bridge)

Laniewski–Müller Cor.4.3 and Prop.4.4: U=ab H σ is a sharp homogeneous bound, attained for some nonzero balanced weights after clearing rational denominators. Hence cannot uniformly lower this coefficient alone over all balanced weights. This does not give a small-norm witness.
For W≠0, let k=|W|/Δ∈N_{>0}, τ=|W|/U∈(0,1]. Then
L + L(ν−1) + Δ(k−1) + (U−|W|) = U.
Use GapDecomposition with 3 named components; preserve Int/Nat/Real casts, positive guards. The paper's logarithmic identity becomes
log(U/L) = log ν + log k + log(1/τ),
or, with Q=log(c)/log R,
1 + log(Hσ/ν)/log R − Q = (log k + log(1/τ))/log R.
The second identity has two nonnegative gaps, exactly as Prop.4.4. DkMath's extra decomposition tracks ν explicitly.
Minimizing |W| (k=1) and minimizing H are NOT the same. Maximizing τ is NOT the same as finding a small H. Important research object is the coupled feasible region of (H,k,τ,ν), not the homogeneous coefficient alone. Connect to existing ABC gap/calibration identities using actual bounds, not circular equivalences.
For example paper gives exact minimal-norm comparisons for 1+80=81 and 1+2400=2401; use for regression after independent verification. 1+108=109 is Pasten's example of a small degenerate vector (1,−1,0) and large nondegenerate norm ≥108.

## 5. New candidate: degeneracy is a common integer slope

Let u=Dξ(a), v=Dξ(b), w=Dξ(c) and balance u+v=w.
W=0 iff (u,v,w)=t(a,b,c) for some t∈Z. Proof: av=bu and gcd(a,b)=1 imply a|u, b|v, same integer t; w follows. Conversely immediate.
Thus two degeneracy levels: all evaluations zero (t=0) versus common nonzero integer slope.
For all a,b,c>1 the attainable common slopes are exactly t∈JZ where
j(n)=g(n)/gcd(g(n),n), J=lcm(j(a),j(b),j(c)).
Indeed g(n)|tn iff j(n)|t; disjoint supports + Bezout lift all evaluation triples. If a=1 or b=1, Dξ(1)=0 forces t=0, so no nonzero slope.
For a,b,c>1, nonzero slope implies H S(n)≥|t|≥J for every n. Hence nontrivial evaluations plus H min{S(a),S(b),S(c)}<J imply W≠0.
This is an elementary candidate to formalize, not a claimed new theorem in literature. It provides a precise forbidden region for the nonzero-slope branch. Compare with Pasten Thm2.8, without assuming its hypotheses for a=1. Investigate whether GN–Kummer or large prime supports yield useful uniform subfamilies. No conclusion for t=0 without nontrivial evaluations.
The degenerate kernel also obeys local congruences p|v_p(n)ξ_p (divide Dξ(n)=tn by n and clear rad(n); isolate p). These can lower-bound norms of independent degenerate directions. Pasten §4.2 uses this fact; don't rediscover it as novelty.
Research question: can the negative region of the degenerate slope lattice or the quotient norm supply an unconditional power saving for a nondegenerate vector? Exact image alone does not bound the norm of a lift. Beware examples of rank-two lattices where short vectors all degenerate.

## 6. Secondary output-count candidate (previous discussion, unformalized)

For X≥1 and 0<η<1, F_η(X) is the set of distinct c≤X admitting a positive primitive violation rad(abc)<c^(1−η).
A=rad(ab), B=rad(c), AB=R, hence min(A,B)≤X^((1−η)/2).
For squarefree r and λ>0, fixed-r single integers have reciprocal-power sum Π_{p|r}1/(p^λ−1). Ordered coprime positive pairs with rad(ab)=r have sum of (ab)^(-λ) equal to Π_{p|r}2/(p^λ−1).
Both bounded uniformly in r by C_λ=Π_{p^λ<3}2/(p^λ−1) (finite, all factors >1). Thus count of n≤X with rad(n)=r ≤C_λ X^λ; pairs a,b≤X ≤C_λ X^(2λ).
Union of the two cases yields #F_η(X)≤2 C_{δ/2} X^((1−η)/2+δ), δ>0. A finite-sum geometric bound suffices; no analytic infinite-product development required. Output-only relaxation has ≥X^(1−η)/8−1 candidates by multiples of a suitable 2-power. Distinct outputs and triples differ. This does not imply finite exceptions and does not require GN; secondary task only.
An exact count-gap bridge for finite A⊆B is #A+#(B\A)=#B, with nonexistence/correlation treated as mathematical targets. Do not expand the scope unless the main arithmetic Wronskian frontier is closed.
