```text
STAGE: PROOF-AUDIT
VERDICT: VERIFIED
CLAIM: Part S of the draft at 66c13db (squares.tex). Proposition 1: every admissible pinned
  diagram D satisfies max|f| <= 1 and ||f - a_D 1||_F^2 <= C_D sqrt(n), with a_D in {0,1},
  uniformly over all n and all real Hadamard H of order n. Theorem 6: for every fixed program
  output Y, ||E S(Y) - m 1||_F = O(n^{1/4}) and ||E S(Y)||_max = O(1), with m independent
  of n and H; the same holds for fixed polynomials in gauged entries at one cell, and all fixed
  absolute moments are uniformly bounded.
EVIDENCE: I reconstructed every load-bearing step (sections 1-7 below) and found no unsupported
  step. Three places are terse, and I supply the missing sentences (marked [auditor]):
  (i) the s=h, p>0 bullet needs the existence of a square from i to another row;
  (ii) the bridge square has x != i and y != j, which follows from the tree case;
  (iii) the analytic lemma behind "each factor used earns n^{-1/2}", stated in 3.1.
  None of these is a gap: each follows in a few lines from facts the text already proves.
COVERAGE: all seven numbered steps of the brief, plus the non-vacuity check and the edge cases.
  Numerical evidence (gathered before the coordinator stopped all computation): direct-sum check
  of the diagram evaluator; preservation of f and admissibility under the reductions; |f| <= 1
  on random diagrams. The local-change, bridge-identity and K_{4,4} runs produced no output
  before they were killed. The checks I would run are described as NOT RUN in section 8.
  My verdict rests on the reasoning, not on the numerics.
DEPENDENCIES: discharged here: H H^T = H^T H = nI; the moment-cumulant formula; Cauchy-Schwarz;
  the handshake lemma; an even connected multigraph is bridgeless. Nothing is cited from other
  parts. Remaining: none for Part S. Parts V and G depend on Theorem 6; I did not audit them.
ERRATA: no correctness defects. Clarity points: E1-E5 in section 9. Optional strengthenings
  that the proof already yields: |f| <= n^{-|r-c|/2} pointwise, and ||f||_F <= 1 for
  reduced diagrams with r != c.
EXPOSURE: my context held the user's memory index. It contains lines saying that a combined
  recovery paper (which this Part S presumably comes from) was "read, no gap", with an
  outside T/C/S/G exam pending, and that "P1 for V/S" was clean on Dec 24. These reveal
  favourable earlier reads of related material. I disregarded them and rebuilt every step
  from squares.tex alone. I opened only BRIEF.md and squares.tex, and wrote scripts only in
  work/. No web search.
RESOURCES: six Python runs, each single-threaded, under nice -n 10, using ~/.venvs/claude:
  run1 0.5 s, run2 60 s, run3 90 s, run4 120 s, and run5, killed by the coordinator after
  about 4-5 min with no output captured. Total about 9-10 CPU-minutes. run5 may have reached
  the 5-minute per-run limit; its K_{4,4} einsum at n=128 was heavier than I had planned.
  Only one Python process of mine ran at any time. The coordinator's kill message named
  "t2_k44s1.py"; my script was work/run5.py. After the stop order I ran no further computation.
```

## Numerical evidence already obtained (finite evidence, not proof)

- `work/diag.py`, an evaluator built on the parity graph: f = n^{-k} n^{#parity-isolated free} times an einsum over odd corners. It agreed with direct summation over all labels at n=4 (Sylvester) on 15 random program diagrams.
- `run1`: 186 distinct program-generated diagrams with random cumulant identifications. Each was checked against Sylvester matrices of order 16, 32, 64 and Paley I matrices of order 12, 20, 44, 60. Every diagram was admissible, and the reductions preserved f exactly at all seven matrices. max|f| <= 1 held throughout. Every diagram reduced to the pins-only case.
- `run2`: 408,272 random programs (depth 3-4, at most 14 squares). None left a free vertex after reduction. This is an observation about my generator only: it suggests the reductions alone may settle most program diagrams. I claim nothing beyond that.
- `run3`: 654,336 random square multisets, of which 213,631 were admissible. Every reduced diagram was admissible, which is evidence for step 2.
- `run4`: 113 distinct admissible diagrams that are already reduced. All have r=c=3 with parity graph K_{4,4} and k between 7 and 10. So nontrivial reduced diagrams exist. A hand-checkable example appears in section 7.

## 1. Definitions

The square sign is Π H_{xa}H_{xb}H_{ya}H_{yb}. For any labelling, the product of signs equals Π over vertex corners of H_{xa}^{mult(x,a)}, so only corners of odd multiplicity (the parity graph P) matter. P is a simple bipartite graph on vertices, and label coincidences do not affect this. Hence f(i,j) = n^{-k} Σ_free Π_{(x,a)∈P} H_{x a}.

Link at x. Its vertices are the corner neighbours of x, and each occurrence of x in a square (x,y|a,b) adds an edge ab. A square with x=y adds two copies of ab; a=b gives a loop. The degree of a in link(x) equals mult(x,a), loops counting 2. So the parity degree of x is the number of odd-degree link vertices, which is even by the handshake lemma, as the text says.

Connectivity "on its entire support" means connectivity on the whole vertex set. Consequence [auditor, implicit in the text]: if some corner (x,a) is used by no square, then a is isolated in link(x). Connectivity then forces link(x)={a} and, symmetrically, link(a)={x}, so the diagram is the single corner (i,j) with k=0. Hence in every nontrivial diagram, every corner is used by a square, every vertex lies in some square, and h=d_i >= 1.

The row graph has one edge xy per square. It is connected: two rows sharing a column a are joined through link(a), whose edges are row-graph edges, and the corner graph is connected.

f takes unrestricted labels, and e=r+c-k gives f = n^e times a uniform average. Both are consistent.

Programs to diagrams. Write A = H∘S(A). Then S(AB^T C/n)_{ij} = n^{-1} Σ_{x,y} H_ij H_iy H_xy H_xj S(A)_iy S(B)_xy S(C)_xj, which is a square at the current corner with one fresh row, one fresh column, and gauged inputs at the other three corners. For an odd product, S(A∘B∘C) = S(A)S(B)S(C) entrywise, with no sign. Leaves carry W at a corner; the constant multiplier one carries gauged value 1.

Moment-cumulant: E Π X_l = Σ_π Π_B κ(X_B). A joint cumulant is 0 when the cells of a block are not all equal, because the variables then split into independent groups. Otherwise it is a constant depending only on the multiset of types. There is no distinctness constraint between blocks. Identifying the rows and columns of a block gives a quotient diagram.

Connectivity is preserved. When a square is attached at corner (x,a), link(x) gets the edge a-(new column) at the existing vertex a, and similarly elsewhere. When corners (x,a) and (x',a') are identified, the merged row link is link(x) ∪ link(x') with a=a' as a common vertex, and the column link likewise. Quotients of connected graphs are connected.

So the paragraph produces exactly the admissible diagrams. **Supported.**

## 2. Reductions

**Reduction 1** acts on a free row u with parity neighbours a≠b (P is simple). The summand depends on u only through H_ua H_ub, so Σ_u gives n·1[a=b], and Σ_{a,b} 1[a=b]·(·) is the sum over the quotient in which a and b are identified. At most one of a, b is the pin j.

In the quotient, corners (u,a) and (u,b) merge with multiplicity odd+odd, which is even. So u is genuinely parity-isolated in the new diagram, with the same squares and the same k, and its free sum supplies exactly the n. Any other row adjacent in P to both a and b gets an even merged corner, consistent with H_{ya}H_{yb}=1 when a=b. f is preserved exactly.

Connectivity:
- Row links are quotients, so they stay connected.
- The merged column link is link(a) ∪ link(b), and both contain u.
- The corner graph is a quotient, so it stays connected.

**Reduction 2** acts on a free row x that is parity-isolated. There is a square (x,y|a,b) with y≠x, because the row graph is connected and contains i≠x. The summand does not depend on label(x), so Σ_x gives n times the value at x:=y. The erased square becomes (y,y|a,b), whose sign is 1, and its n^{-1} cancels the n. f is preserved exactly.

The merged row link is (L_x − e) ∪ (L_y − e'), where e and e' are the two copies of ab.
- L_x is connected with all degrees even, so it is bridgeless and L_x − e stays connected on all of V(L_x). For a loop this is trivial.
- L_y − e' has at most two components, containing a and b, and both a and b lie in L_x − e.
- So the union is connected.
- In a column link, xy becomes a loop and is removed; removing loops never disconnects.
- The corner graph is a quotient.

**Termination.** Every step lowers (k, number of vertices) lexicographically. A parity-0 vertex created by reduction 1 can never become a parity neighbour, so it is later merged by reduction 2, which lowers k.

**Final state.** No free vertex has parity degree 0 or 2, so either every free vertex has parity degree >= 4, or only i and j remain. In the second case all remaining squares are (i,i|j,j), with sign 1, so f = n^{-k'}. Take a=1 if k'=0 and a=0 otherwise. Then the residual is <= 1/n entrywise and ||·||_F^2 = n^{2-2k'} <= 1. **Supported.**

## 3. Uniform bound

**3.1 Analytic lemma [auditor, precise form].** For a free column a, let g_a = n^{-1} Σ_{label a} Π_{z∈N_P(a)} H_{z,a}. It is a function of the labels of N_P(a), which may include the pin i. Fix all labels except that of one row x ∈ N_P(a), and let v be the resulting ±1 vector. Then g_a = n^{-1}(Hv)_x and

n^{-1}Σ_x g_a^2 = n^{-3} v^T H^T H v = n^{-1}.

This is an exact identity for every fixed value of the other labels. Now f = n^e E_rows[Π_a g_a · s], where s is the product of the signs H_{x j} from pin-column parity corners and is bounded by 1.

Average the free rows x_1, x_2, … one at a time. At step t, choose at most two factors g_a, g_a' whose parity neighbours include x_t and none of x_1…x_{t-1}. Such factors are untouched originals, so the identity applies. Bound every other factor containing x_t by 1. Cauchy-Schwarz gives E_{x_t}|g_a g_a'| <= n^{-1}, and E_{x_t}|g_a| <= n^{-1/2} for a single factor. By induction,

|E_{x_1..x_t} Φ| <= n^{-(γ_1+…+γ_t)/2} Π_{a not adjacent to x_1..x_t} |g_a|.

Hence |f| <= n^{e − U/2}, where U is the number of factors used. Marking columns at their first appearance in full neighbourhoods is conservative: a newly seen column cannot be a parity neighbour of an earlier row. Each column is seen exactly once, so U = c − L, where L is the sum of the per-row losses u − min(2,v). **Supported.**

**3.2 Per-row losses.**
- If (x,y|a,b) has y earlier, then a and b are seen or pinned. For a≠b, u <= s_x − 2. For a=b the link has a loop, so s_x <= d_x and u <= s_x − 1. Either way u <= d_x − 1, and v >= 2 gives loss <= d_x − 3.
- If v<2, the loss equals the number of new even free neighbours, which is <= s_x − 4 <= d_x − 3, using parity degree >= 4 and s_x <= d_x+1 (a connected link with d_x edges).
- A first row with no earlier neighbour has loss <= d_x − 1.
- The pinned row has loss <= s_i − 1 <= d_i.
- Parity degree >= 4 gives s_x >= 4 and d_x >= 3.

All **supported.**

**3.3 Total.** With Σ d = 2k, L <= d_i + Σ_free(d_x − 3) = 2k − 3r. So U >= max(0, c − 2k + 3r), and c − 2k + 3r = 2e + r − c (checked). Then |f| <= n^{e − U/2} <= n^{(c−r)/2} <= 1 for r >= c. This holds even when 2e+r−c < 0, since then U >= 0 > 2e+r−c. Transposition is symmetric.

**Both axes have free vertices.** If c=0, every free row's neighbours lie in {j}, so its parity degree is <= 1. That contradicts parity degree >= 4. The case r=0 is symmetric. **Supported.**

## 4. Squared estimate

Σ_{i,j} f^2 is n^{-2k} times the sum over the glued diagram with all labels free. That diagram has R=2r+1, C=2c+1, K=2k, and R+C−K−2 = 2e. It is admissible:
- the root link is two connected links sharing j;
- the pinned corner has even multiplicity;
- the root's odd neighbours are two copies of the w = p − [ij odd] odd neighbours other than j;
- the root has d=2h occurrences and 2s−1 neighbours.

Root first:
- If p>0, then w >= 1 and v >= 2, so loss <= 2s − 3 <= d − 1.
- If p=0, link(i) is even, connected and nonempty (h >= 1 from section 1), so it contains a cycle, s <= h, and loss <= 2s − 1 <= d − 1.

The other rows keep parity degree >= 4 and each lose <= d_x − 3. So U >= C − 2K + 3R − 2 = 6r + 2c − 4k + 2 = 4e + 2(r−c) + 2 (checked). Therefore n^{-2}||f||^2 <= n^{2e − U/2} <= n^{−(r−c)−1}. If r>c, ||f||_F <= 1. A gain of 4e+3 gives n^{-2}||f||^2 <= n^{-3/2}, that is ||f||_F <= n^{1/4}. **Supported.**

## 5. Balanced case r=c

**Order.** Visit a component Γ of (row graph − i) in copy 1, then the root, then the rest. Γ is connected without using i, and the rest is reachable through the root. The initial row costs <= d_x − 1 = (d_x − 3) + 2. The total is one unit better than before exactly when the root loss is <= d − 4. The b columns of the squares joining Γ to i are already seen. Copy 2 supplies w new odd columns, so v >= w. Root loss <= 2s − 1 − b − min(2,w) <= 2h − 4, which is equivalent to (test). The deficit term is d + 1 − (2s − 1) = 2(h+1−s). **Supported.**

**Minimal representation.** Minimize d_i + d_j over the nonempty set of reduced admissible diagrams with the same r, c, k and the same f for all n and H. These are nonnegative integers, so the minimum is attained. The minimizer D* depends only on D, so C_D can be defined through it. This is compatible with induction on k, because every exit (test, leaf deletion, bridge cut) either bounds f directly or passes to diagrams with fewer squares.

**Local change.** Corner multisets:
- old: ia, ib, xa, xt, yt, yb, it, it;
- new: ia, ib, xa, xt, yt, yb, xb, xb.

They differ by an even multiplicity, so the parity graph is identical. Hence the sign products agree pointwise and reducedness is preserved.

Links:
- link(i): the path a-t-b becomes the edge ab, and t (degree 2) leaves.
- link(x): at becomes ab, bt.
- link(y): unchanged.
- column t: x-i-y becomes xy. The corner (i,t) had multiplicity exactly 2, so it disappears.
- column b: iy becomes ix, xy.
- column a: unchanged.
- x=y: the combined changes still give connected links.
- Corner graph: i–a–x–t still connects i to t.

d_i drops by 1. Column t loses an occurrence and b gains one, so with t≠j and b≠j the sum drops by 1. Both used cases (a cycle of length >= 3 through j, and a path of length >= 2 from j) have no (i,i|·) squares, so x,y≠i, as the text requires. The transposed change at j is symmetric. **Supported.**

**Bullets.**
- **s <= h−1:** 4 + b >= 5. **Supported.**
- **s=h, p>0:** the link has cyclomatic number 1. If every component has b=1, every square from i to another row gives a loop, and (i,i|·) squares give doubled edges or two loops. [auditor] At least one square from i to another row exists, because the row graph is connected and free rows exist, so there is at least one loop. Cyclomatic number 1 then allows that single loop and nothing else, so the link is one vertex and p=0, a contradiction. Hence some component has b >= 2, and 2+2+1=5. **Supported once the bracketed sentence is added.**
- **s=h, p=0:** all degrees are even and positive and sum to 2s, so every degree is 2 and the link is a cycle through j.
  - Length >= 3: shortening with a=j and b≠j contradicts minimality.
  - Length 2: both squares involve another row, since otherwise i would have no other-row squares. The change with a=b=j gives (i,x|j,j) and (x,y|t,j). It keeps every link connected, including link(j) = {ix, ix, xy}. Here d_i + d_j is unchanged (d_j rises by 1), but the step ends in leaf deletion, which lowers k, so minimality is not needed.
  - Length 1: the square is (i,x|j,j) with x≠i; if x=i, then h=2 and s=1, which is the first bullet.
  - Leaf deletion: f(i,j) = n^{-1} Σ_x g(x,j) exactly. The new pins are (x,j); link(x) loses a loop; link(j) loses the leaf i. If g = a + E, then ||f − a||_F^2 = n Σ_j (mean_x E_{xj})^2 <= ||E||_F^2.
  - **Supported.**
- **s=h+1:** the link is a tree, so no square uses i twice. Two squares into one component give distinct tree edges, so b >= 3, and w >= 2 gives 5. If w<2, then p=2 and j is odd, so the link is a path ending at j. Length >= 2 contradicts minimality. Length 1 means h=1, a single square, which is a bridge. Otherwise each component has exactly one square to i, and each such square is a bridge. **Supported.**

The bridge exit arises only from the tree case on both axes. [auditor] Hence the cut square (i,x|j,y) has x≠i and y≠j.

## 6. Bridge cut and induction

A square through (i,j) exists because j has degree >= 1 in the tree link(i). Removing the two bridge edges splits the rows into R_i, R_x and the columns into C_j, C_y. Every other square lies inside one rectangle.

A row other than i or x has its whole link, and hence all its corners, inside one column side: every link edge stays within a side, and the link is connected. At i and x, the edge jy is the only crossing edge, so each side of the link is connected and contains j or y. The cut corners are kept, possibly as singleton links. The rectangle corner graphs share only boundary vertices, so a component that misses the root corner would be a component of the original corner graph, which is impossible. All four child diagrams are admissible, and their free vertices are disjoint apart from x and y.

The identity: since k = 1 + Σ k_ab,

f(i,j) = n^{-1} Σ_{x,y} H_ij H_iy H_xy H_xj f_00(i,j) f_01(i,y) f_10(x,j) f_11(x,y) = f_00 ∘ S(S(f_01) S(f_11)^T S(f_10)/n).

The pins are as stated, and there is exactly one extra factor 1/n. **Checked symbolically.**

Errors:
- ||S(f_ab)||_op <= |a| √n + ||E||_F = O(√n).
- Telescoping: ||ΔA·B·C||_F <= ||ΔA||_F ||B||_op ||C||_op = O(n^{5/4}), and dividing by n gives O(n^{1/4}).
- The constant part is a_01 a_11 a_10 HH^T H/n = a' H, and S of it is a'·1.
- ||f_00 ∘ G||_F <= ||G||_F by the uniform bound.
- The new constant, a product of four values in {0,1}, lies in {0,1}.

Well-foundedness: induct on k. The inductive statement is the Frobenius claim; the max bound is proved separately for every diagram. Each exit (pins only, a reduction that lowers k, r≠c, the test, leaf deletion, bridge cut) either bounds f directly or calls the hypothesis on fewer squares. The inner minimization is over a finite nonnegative integer quantity. **Supported.**

## 7. Theorem 6, non-vacuity, edge cases

E S(Y)_{ij} = Σ_D c_D f_D(i,j) is a finite sum. The coefficients c_D are products of program coefficients and cumulants, and do not depend on n or H. So m = Σ c_D a_D. The triangle inequality gives the Frobenius bound, and |f| <= 1 gives the max bound.

Several outputs at one cell: an odd monomial is an odd product at the same corner. An even monomial g_1 g_2 equals S(Y_1∘Y_2∘H), where H is the constant-multiplier input. For moments, Lyapunov gives E|g|^q <= (E g^{2m})^{q/2m}, and E g^{2m} = Σ c f is bounded. **Supported.**

Non-vacuity:
- The single square (i,x|j,y) is admissible and has f ≡ 1.
- A reduced example by hand [auditor]: rows 0-3 and columns 0-3, with
  - squares (0,1|0,1), (0,1|2,3), (2,3|0,1), (2,3|2,3), whose parity graph is K_{4,4};
  - connectors (x,x|1,2) for x = 0..3 and (1,2|c,c) for c = 0..3, which have even multiplicity.
  Every row link has edges 01, 23, 12, 12 plus loops, and every column link likewise. So it is admissible and reduced, with r=c=3 and k=12. run4 found reduced examples with k as small as 7.

Edge cases:
- A pin in no square forces k=0 (section 1).
- Loops and repeated vertices are handled throughout.
- k=0 gives f=1 and a=1.

## 8. Checks NOT RUN (stopped by the coordinator; not needed for the verdict)

- Local change on random admissible diagrams: about 3000 instances on grids up to 5×5 with k <= 8. Check that the changed diagram is admissible, that f is equal at Sylvester 16 and Paley 20, and that d_i + d_j drops when b≠j. Estimated cost under 60 s.
- Bridge identity: glue four random admissible child diagrams with a cut square, then compare f with f_00∘S(S f_01 S f_11^T S f_10 / n) at n = 16, 20, 32. Under 10 s.
- K_{4,4} reduced diagrams (k=7-10): compute max|f| and ||f||_F n^{-1/4} at Sylvester n <= 64 and Paley n <= 60. A treewidth-4 contraction costs about n^5-n^6 per diagram, roughly 1e9-7e10 flops at n=64. I would cap n at 64; n=128 is too costly.

## 9. Errata (clarity only; no correctness defects)

- **E1.** The s=h, p>0 bullet should say that a square from i to another row exists, so a loop is present (5).
- **E2.** The bridge section should note x≠i and y≠j, which come from the tree case.
- **E3.** "Each factor used earns n^{-1/2}" would read better as the lemma in 3.1: exact normalized L^2 norm n^{-1/2} for every fixed value of the other labels, applied in an iterated Cauchy-Schwarz.
- **E4.** In the length-2 case the change with a=b=j does not lower d_i + d_j. The text does not claim it does, but its sentence "we choose b≠j so the sum … drops" could mislead a reader there.
- **E5.** "Inner reduction on the number of free vertices" is unnecessary: every exit lowers k or bounds f directly. Harmless.
