STAGE: PROOF-AUDIT
VERDICT: VERIFIED

CLAIM:
Corollary 3 (squares.tex l.34-39, label cor:one): in Proposition 1 one can take C_D=1, and f≡1 for every H when a_D=1. Also checked: its use in adaptive.tex l.40-46 (eq. (diagram)) and the listed edits in adaptive.tex, main.tex Part F and the proof of Proposition 1.

EVIDENCE:
Theory only. I read squares.tex in full, adaptive.tex in full, main.tex l.690-737 (Part F), flips.tex l.1-13 (Section raw), and grep hits in main.tex Parts B and C for the ideal rules. No code was run.

Corollary 3, step by step:
- Kronecker multiplicativity holds. The diagram D is a combinatorial object fixed independently of the order. (H⊗K)_{(x,x'),(a,a')}=H_{xa}K_{x'a'}, so each square sign factors as [H-sign]·[K-sign]. That includes repeated vertices inside a square: a repeated vertex carries one label pair, and both coordinates are shared. Labels are unrestricted, with no distinctness constraint (squares.tex l.24), so the sum over pair-labels of free vertices factors as a product of sums. Then (nm)^{-k}=n^{-k}m^{-k}. Hence f_{H⊗K}((i,i'),(j,j'))=f_H(i,j)f_K(i',j'), and Σ1 and Σ2 are multiplicative. If labels had distinctness constraints this would fail, but the definition has none.
- H⊗K has ±1 entries and (H⊗K)(H⊗K)^T=nI⊗mI=nmI. Relabelling the pairs as 1..nm permutes the rows and columns of f and leaves Σ1 and Σ2 unchanged.
- n=1: H=[±1] and every square sign is h^4=1, so f=n^{-k}=1. Then C_D=1 holds in both cases: a_D=0 gives Σ2=1≤√1, and a_D=1 gives a residual of 0.
- a_D=0: Proposition 1 applies to H^{⊗t} of order n^t with C_D uniform over orders. This gives Σ2(H)^t≤C_D n^{t/2}, so Σ2(H)≤C_D^{1/t}√n→√n.
- a_D=1: Σ(f−1)^2 over n^{2t} cells equals Σ2^t−2Σ1^t+n^{2t}=n^{2t}(σ^t−2μ^t+1)≤C_D n^{t/2}. Since n≥2 the left factor tends to 0. |f|≤1 gives |μ|≤1 and σ∈[0,1].
  - If |μ|<1, the left factor is ≥1−2|μ|^t→1, a contradiction.
  - If μ=−1, then Σ1=−n^2 with |f|≤1 forces f≡−1, so σ=1, and the left factor is 1+2+1=4 for odd t, a contradiction.
  - So μ=1, and an average of values ≤1 that equals 1 forces f≡1. The residual is then 0≤√n.
- Uniformity of C_D over orders is used, and Proposition 1 supplies it ("for every order n"). As a by-product, a_D is uniquely determined: a_D=1 forces f≡1, which is incompatible with the a_D=0 bound at orders 2^t. The corollary does not need this fact.

COVERAGE:
- All of the Corollary 3 statement and proof.
- adaptive.tex l.40-54.
- adaptive.tex l.79, l.112, l.166-168.
- main.tex l.706-724.
- squares.tex l.45, 52, 88, 91, 98. The brief's "line ~45" n^{-1/2} gain is the l.52 sentence ("Since the normalized L² norm is exactly n^{-1/2} ..."). I also checked l.45, the orthogonality step.
- Not re-audited: Proposition 1 as a whole (it has its own audit, as instructed), Part C/B ideal rules beyond locating them, and Lemma op beyond its use of the n^2 bound.

DEPENDENCIES:
- Proposition 1 exactly as stated: uniform C_D, max|f|≤1, a_D∈{0,1}.
- Part S "From programs to diagrams" (squares.tex l.42), for the claim that leaf-cumulant terms satisfy the connectivity conditions.
- Part S "Cutting a square" (l.100), for children meeting the conditions.
- Part C multiplication rules and Part B l.606 (multi-input gates on ideal inputs), for the added telescoping sentence.

ERRATA:
None mathematical. Exposition notes:
(E1) adaptive.tex l.46 is redundant, and its citation is slightly mismatched. Corollary 3 already gives ||E_f||_F≤n^{1/4} for every Proposition 1 diagram, so (diagram) holds with C_0=1 and |a|≤1. The four-way-split telescoping that follows is no longer needed. Read as "the squared estimate in the proof (Section 'The squared estimate') has constant one", it cites the corollary for an intermediate base-case estimate, which the corollary does not state but which it supersedes. Suggested fix: "By Corollary 3, (diagram) holds with C_0=1." Then either delete the split paragraph or label it an alternative, self-contained route. The split argument itself is correct. S(f_ab)/√n has op norm ≤|a|+||E||_F/√n. Telescoping the triple and then the entry factor gives 1+b_new≤∏(1+b) over the four children. Each cut adds 3 pieces, so there are ≤3k+1 leaves.
(E2) adaptive.tex l.46: "any connected diagram" should read "any diagram with the connectivity conditions of Part S (connected corner graph and links)". Proposition 1 needs link connectivity, not only connectivity. Lemma op does assert the connected-link property, so this is wording only.
(E3) adaptive.tex l.79: "multiplies failure probabilities by a factor O(n^2)" should be "by at most a factor O(n^2)".
(E4) adaptive.tex l.54: "the general rules of Part C" could also cite Part B §2 (main.tex l.606), where the extension to arbitrary multi-input ideal gates is written out.

EXPOSURE:
- Low. The corollary rests only on Proposition 1's statement, together with standard Kronecker and tensor-power facts.
- The only route by which adaptive.tex could fail is a leaf-cumulant term outside Proposition 1's class. Part S l.42 asserts it is inside, and Proposition 1's audit owns that.

RESOURCES:
File reads and greps only. No Python, numerics or scripts.

| # | Item | Verdict | Note |
|---|------|---------|------|
| 1a | Kronecker multiplicativity of f | OK | factors because labels are unrestricted; repeated vertices share a pair label; (nm)^{-k} splits |
| 1b | H⊗K is a sign Hadamard of order nm | OK | (H⊗H')(H⊗H')^T = nmI |
| 1c | n=1 | OK | f=1; C_D=1 holds in both cases (implicit in text) |
| 1d | a_D=0 | OK | Σ2^t ≤ C_D n^{t/2} ⇒ Σ2 ≤ √n; needs uniform C_D (given) |
| 1e | a_D=1, incl. μ=−1 | OK | |μ|<1 gives limit ≥1; μ=−1 ⇒ f≡−1, σ=1, value 4 at odd t; so μ=1 ⇒ f≡1 |
| 1f | "C_D=1" in both cases | OK | Σ2 ≤ √n, or residual 0 |
| 2a | Corollary 3 supplies (diagram) | OK, more than needed | gives C_0=1 directly; split paragraph redundant (E1) |
| 2b | Leaf-cumulant f covered by Prop. 1 | OK (conditional on Part S l.42) | P•Q, P⋆Q, P* are odd entry and cubic products with H=H∘1 as an input; f is the gauged square-sign sum, and physical signs enter only through S(·) in the split |
| 2c | Split children | OK | new diagrams pinned at cut corners; conditions per Part S l.100; k=0 child has f≡1 |
| 2d | Pinned at a non-distinguished corner | OK | Prop. 1's distinguished corner is arbitrary, so repinning gives a Prop. 1 diagram; unrestricted sum ≤ n^2·max|f| ≤ n^2 |
| 3a | Multi-input telescoping sentence (l.54) | OK | raw-ideal telescoping (flips.tex l.13) is generic; raw subpower norms come from Thm mom (multi-input); ideal rules from Part C / Part B l.606 (E4); p frozen |
| 3b | M = 1 − E tanh²(a+√aG) | OK | posterior mean tanh(y) for y=aJ+√aG, matches main.tex l.961 with s=1/a; tanh²≤z² gives 1−a−a²; e(v)=(1−q)/(1+(1−q)a) exact; 3p^4 rechecked |
| 3c | Ratio (1+z)^k/(z/2)^M decreasing for z>M | OK | d/dz log = k/(1+z) − M/z < 0 since k < M; lower bounds for R at z>M hold (negative argument: e^{-1}(z−1)^M/M! ≥ e^{-1}(z/2)^M/M!) |
| 3d | Conditioning-factor wording (l.79) | OK | ⌊pn²⌋ is within 1 of the binomial mode ⌊(N+1)p⌋; mode mass ≥ 1/(N+1); adjacent ratio 1+O(1/(Np)) → 1 uniformly since p ≥ (log n)^{-K}; minor wording (E3) |
| 3e | Part F "For v>0" / "No step uses an upper bound on v" | OK | u_± real for v>0; u_0 = u_- for v<1, v for v>1; contour cases v<1, =1, >1 exhaust v>0; no upper bound used; Part G's v→∞ use is covered |
| 3f-i | l.52 n^{-1/2} gain | OK | E_x(E_c H_{xc}g(c))² = 1/n exactly for any ±1 g; iterated Cauchy–Schwarz uniform in the other labels; one factor gives (Eφ²)^{1/2} |
| 3f-ii | l.88 b≠j | OK | row-i count −1; j count unchanged iff b≠j (+1 if b=j); cycle (length ≥3) and path-from-j uses have b≠j |
| 3f-iii | l.91 free-row loop | OK | a free row exists (l.50); the row graph is connected, so i has a square to another row; one excess edge excludes loop + repeated edge, and loops alone give p=0 |
| 3f-iv | l.98 x≠i, y≠j | OK | the residual case is the tree case at row i (bullets l.91-95): no square uses i twice, and a tree link has no loop jy with y=j |
