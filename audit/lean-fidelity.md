STAGE: STATEMENT-FIDELITY
VERDICT: PASS WITH NOTES

Cold audit of the Lean formalization on branch `lean`. The task names commit 38024aa. The worktree HEAD is ab1b747, which differs from 38024aa only in `Makefile`, `.gitignore` and the package version in `lean/lakefile.toml` (`git diff --stat 38024aa HEAD`). No Lean source or paper file differs, so everything below applies to 38024aa. Per the brief, I took as given that CI run 51723810850 compiled 38024aa with no `sorry` and standard axioms only. I ran no Lean.

Printed numbers come from `pdftotext paper/main.pdf`: Theorems 1–7, Proposition 1, Corollaries 1–3 and Lemmas 1–7. The lemmas are Lemma 1 (`lines`), Lemma 2 (`geom`), Lemma 3 (`clip`), Lemma 4 (`cov`) and Lemma 5 (`fall`) in Part V, and Lemma 6 (`op`) and Lemma 7 (`tilt`) in Part G.

## 1. Statement fidelity of the principal declarations

**Paper, Proposition 1 (A bound for one pinned diagram), Part S.** "For each diagram $D$ with the connectivity conditions above there exist $a_D\in\{0,1\}$ and a finite $C_D$ such that for every order $n$ and every real sign Hadamard $H$ of that order, $\max_{i,j}|f(i,j)|\le1$ and $\sum_{i,j}(f(i,j)-a_D)^2\le C_D\sqrt n$."

**Paper, Corollary 3 (Constant one), Part S.** "In Proposition 1 one can take $C_D=1$. Moreover $f\equiv1$ for every $H$ when $a_D=1$."

| Lean declaration | Lean statement (plain) | Paper sentence | Mark | Reason |
|---|---|---|---|---|
| `HadamardRecovery.prop1` | For every `D : Diagram` with `D.Admissible` there are a real `aD` with `aD = 0 ∨ aD = 1` and a real `C` such that for all `n : ℕ` and `M : SignHadamard n`, $\lvert$`D.eval M i j`$\rvert\le1$ for all $i,j$, and $\sum_{i,j}($`D.eval M i j`$-a_D)^2\le C\sqrt n$. | Proposition 1 | EQUAL | The quantifiers are in the same order: $\forall D$, then $\exists a_D,C_D$ depending only on $D$, then $\forall n,H$, then $\forall i,j$. `Admissible` is the paper's class (§2). The only difference is that $C$ is a real number rather than "finite", which is the same thing. For $n=0$ both sides are vacuous. |
| `HadamardRecovery.Diagram.uniform` | For admissible `D`, any `n`, `M : SignHadamard n` and `i j`: $\lvert$`D.eval M i j`$\rvert\le1$. | First bound of Proposition 1, proved in "Counting the gain from a row order" ("This proves $\lvert f\rvert\le1$"). | EQUAL | Same quantifiers, with the bound uniform in $n$ and $H$. |
| `HadamardRecovery.Diagram.prop1_sharp` | For admissible `D`: either `D.eval M i j = 1` for all `n`, `M`, `i`, `j`, or $\sum_{i,j}($`D.eval M i j`$)^2\le\sqrt n$ for all `n`, `M`. | Corollary 3 | EQUAL (see note) | The left disjunct gives $a_D=1$ with residual $0\le1\cdot\sqrt n$ and $f\equiv1$. The right disjunct gives $a_D=0$ with $C_D=1$. Conversely, Corollary 3 implies the disjunction. Note: the Lean statement does not tie the disjunct to the particular $a_D$ chosen in `prop1`. Inside the proof, `tensor_dichotomy` takes $a_D=0$ to the right disjunct and $a_D=1$ to the left, but that link is not exported. Mathematically it costs nothing. The two disjuncts cannot both hold at $n=2$ ($\sum1=4>\sqrt2$), and $a_D$ in Proposition 1 is unique because Sylvester orders $2^t$ are unbounded. Neither fact is formalized. |
| `HadamardRecovery.Diagram.tensor_dichotomy` | For any `D : Diagram` (no admissibility hypothesis): if the conclusion of Proposition 1 holds for `D`, then the dichotomy above holds. | Proof of Corollary 3 (the tensor power trick) | EQUAL | This is exactly the implication the paper proves. The Lean version omits `Admissible`, which is a harmless generalization, since the paper's proof uses only the conclusion of Proposition 1 on Kronecker powers. The cases $n=0$ (trivial) and $n=1$ (`eval_one`) are handled separately, matching "For $n=1$ every square sign is one". For $a_D=1$ the paper argues with $\sigma^t-2\mu^t+1\to0$. Lean proves only that $\mu<1$ is impossible, using odd $t$ and Cauchy–Schwarz with $\mu^t\le1/2$. That is a different but valid route to the same conclusion. |
| `GDiagram.prop1`, `GDiagram.uniform` (counterparts) | The same two statements for diagrams over arbitrary finite types in `Type`, with arbitrary pins `pr`, `pc` required to form a corner. | Proposition 1, and the remark in Part G (eq. (diagram)) that the first bound holds "pinned at any one of its corners". | EQUAL | `Diagram.prop1_of_G` transfers it to `Diagram` through `toG`, which is proved value-preserving (`eval_toG`) and admissibility-preserving in both directions (`admissible_toG`). The universe restriction to `Type` does not matter for `Fin` diagrams. |

No principal declaration is WEAKER or STRONGER than the paper in substance.

**Quantifier checks.**
- "for each diagram": every admissible `D`.
- "there exist $a_D$, $C_D$": these depend on `D` only.
- "for every order $n$ and every real sign Hadamard": all `n` and all `M`.
- "$\max_{i,j}$": all `i`, `j`.
- "$f\equiv1$ for every $H$": all `n`, `M`, `i`, `j`.
- Part G's "pinned at any one of its corners" is covered by `GDiagram` with arbitrary corner pins.

All of these match.

## 2. Definitions on the path

| Lean definition | Paper definition | Verdict |
|---|---|---|
| `SignHadamard n`: real `H : Fin n → Fin n → ℝ`, entries $\pm1$, $\sum_a H_{ia}H_{ja}=n\,\delta_{ij}$ and $\sum_i H_{ia}H_{ib}=n\,\delta_{ab}$ | "real sign Hadamard $H$" ($HH^\top=nI$, intro of the paper) | EQUAL. Column orthogonality is redundant for square matrices but harmless. |
| `squareSign M i j a b` $=H_{ia}H_{ib}H_{ja}H_{jb}$, applied as `squareSign M (x) (y) (a) (b)` | Square $(x,y\,\vert\,a,b)$ has sign $H_{xa}H_{xb}H_{ya}H_{yb}$ | EQUAL |
| `Diagram`: `r`, `c`, `k`; rows `Fin (r+1)`, columns `Fin (c+1)`, pin `0` on each axis; squares `Fin k → (x,y,a,b)`; `corner : Fin (r+1) → Fin (c+1) → Bool` | Row and column vertices, $r$ free rows and $c$ free columns, the pinned corner $(i,j)$, $k$ squares, and an allowed-corner graph | EQUAL. Squares form an indexed family, so repeated squares are allowed, as in the paper. |
| `Diagram.eval D M i j` $=\big(\sum_{\sigma:\mathrm{Fin}\,r\to\mathrm{Fin}\,n}\sum_{\tau}\prod_s \mathrm{squareSign}(\ldots)\big)/n^k$, with pins set by `Fin.cons i σ`, `Fin.cons j τ` | "$f(i,j)$ is the sum of the product of square signs over all assignments of the free vertices, divided by $n^k$. All labels are unrestricted, including coincidences." | EQUAL. Unrestricted functions $\sigma,\tau$ allow coincidences. |
| `GDiagram.eval`: sum over all $\sigma,\tau$ with the indicator $\sigma(\mathrm{pr})=i\wedge\tau(\mathrm{pc})=j$ | same | EQUAL (and `eval_toG` proves agreement) |
| `Diagram.uses u v`: the number of the four corner slots $(x,a),(x,b),(y,a),(y,b)$ over all squares equal to $(u,v)$ | "uses its four corners with multiplicity" | EQUAL. A square with $x=y$ uses $(x,a)$ and $(x,b)$ twice each, so they are even. |
| `rowLinkAdj D u p q`: $\exists s$, $u\in\{x_s,y_s\}$ and $\{a_s,b_s\}=\{p,q\}$ | Link at row $x$: an edge $ab$ for each occurrence of $x$ in a square | EQUAL for connectivity. Multiplicity (the paper's "count both occurrences if $x=y$") is irrelevant to connectivity and is kept where it matters: in `uses`, `pdeg` and `occ` (`occ` counts $x=y$ twice, the paper's $d_x$). |
| `colLinkAdj` | "the same for column links" | EQUAL |
| `cornerAdj`: bipartite adjacency from `corner` | the allowed-corner graph | EQUAL |
| `Admissible`: (i) the pin $(0,0)$ is a corner; (ii) every square's four corners are corners; (iii) the corner graph on all of `Fin (r+1) ⊕ Fin (c+1)` is connected; (iv) for each row $u$ and corner neighbours $p,q$ of $u$, $p$ and $q$ are joined in the link at $u$; (v) the same for columns | "a connected bipartite graph of allowed corners, a distinguished corner … Require this link graph to be connected, including the convention that a singleton is connected. Require the same for column links." | EQUAL. A path in `rowLinkAdj u` stays among corner neighbours of $u$ by (ii), so (iv) is connectivity of the link on its vertex set. The paper's derived claim that "the row graph is connected" is not part of either definition. |
| `Diagram.transpose`, `toG` | transposition ("transposing if necessary") and the general form | Correct, and value and admissibility preservation are proved. |

**Edge cases.**
- **$n=0$.** `Fin 0` has no `i`, `j`. Both bounds are vacuous, the double sum is $0\le C\cdot0$, and the division by $0^k$ is never reached. The paper's "every order $n$" is equally vacuous here. No defect.
- **$n=1$.** Every square sign is $H_{11}^4=1$ and $f=1$ (`Diagram.eval_one`). Proposition 1 holds with $C\ge(1-a_D)^2$, and Corollary 3 holds in either branch. This matches the paper.
- **$r=0$ or $c=0$.** `Fin 1` holds only the pin, and $\sigma:\mathrm{Fin}\,0\to\mathrm{Fin}\,n$ is unique. Take $r=0$, $c>0$. Every square has $x=y=0$, so every sign is $1$ (`collapsed_square`) and $f=n^{c-k}$. Admissibility forces the pin-row link on $c+1$ columns to be connected, so $k\ge c$ and $\lvert f\rvert\le1$, with $f=1$ exactly when $k=c$. Both the paper and Lean give $a_D=1$ there. With $r=c=0$, $f=n^{-k}$ (`eval_pins_only`), which is the paper's "$f=n^{-k'}$" case. No defect.
- **$k=0$.** The product is empty and `eval` $=n^{r+c}$. Admissibility forces $r=c=0$, so the formula gives $f=1$. Proof: with no squares every link has no edges, so each vertex has exactly one corner neighbour, and a connected graph in which every vertex has degree one is a single edge, namely the pin corner. So no free vertex can contribute a stray factor $n$. Paper and Lean agree.
- **Loops.** $x_s=y_s$ gives sign $1$, a link edge counted for the row and an even `uses`. $a_s=b_s$ gives a loop `rowLinkAdj u p p`, which does not affect connectivity, exactly as in the paper ("For $a=b$ these are loops").
- **Repeated squares.** They are allowed (`Fin k →` is not required to be injective). They multiply signs, square to $1$ in pairs and add to `uses`. This is consistent with the paper, which counts squares with multiplicity.
- **The explicit corner set.** It never enters `eval`. It enters only `Admissible`. When $k\ge1$, admissibility forces the corner set to equal the set of corners used by some square. If $u$ has two or more corner neighbours, link connectivity at $u$ puts every neighbour $v$ in a square with $u$. If $u$ has the single neighbour $v$, the same holds at $v$, unless $\{u,v\}$ is a whole component, that is $r=c=0$, where all squares are $(0,0\,\vert\,0,0)$. It also follows that every vertex lies in some square. When $k=0$ the corner set is $\{(0,0)\}$. So the explicit corner set adds no freedom beyond the paper's. Its one job, which the paper's wording also does, is to forbid free vertices outside every square, which would otherwise contribute a factor $n$ and break $\lvert f\rvert\le1$. Lean's condition (iii), over all vertices, enforces this.

**Definition defects: none found.**

## 3. Declaration map

### 3a. Every declaration printed by `lean/HadamardRecoveryAudit.lean` (75)

| Declaration(s) | Numbered results covered (statement or proof step) |
|---|---|
| `flat_lower` | Lemma 2, step: the flat map $Q$ (coefficients $\pm1/n$) applied to a probability vector has coordinates $\ge-1/n$ ("Flatness and $\lVert d\rVert_1=1$…"). |
| `direction_energy` | Lemma 2, first assertion $\lVert d\rVert_F^2\le3/n$: the last algebraic step only. The orthogonality of $Q$ (`iso`) and $\lVert d+Qd\rVert_F^2\le4/n$ (`hsymm`) are hypotheses. |
| `gauge_eq_abs` | Part V, the unnumbered claim before Lemma 2 that $d=H\circ(H-A)/\lVert H-A\rVert_1$ is a probability vector (pointwise: $h(h-a)=\lvert h-a\rvert$). Used by Lemma 2. |
| `bias_pairing` | Theorem 2, proof (Margin paragraph): "Its entire bias costs $O_t(n^{-1/4})$ by the direction bound" (Cauchy–Schwarz with $\lVert d\rVert^2\le3/n$). |
| `flip_enclosure` | No numbered result. It checks the displayed consequence after Theorem 2: $.14257<(1-\sqrt{.511})/2$ and $(1-\sqrt{.510})/2<.14293$, in squared form. |
| `fallback_quadratic` | Lemma 4, closing inequality $(V-\kappa)^2/(-4\kappa)<.934^2$, in the equivalent form $(V-\kappa)x+\kappa x^2<.934^2$ for all real $x$ (equivalent since $\kappa<0$). Also Lemma 5, step: "The scalar quadratic is at most $.934^2$ on the whole real line". |
| `margin_budget` | Lemma 5, final total $(.934+.002)/.995+.004+.004<.955$. Theorem 2, Margin paragraph: $.025<1-.008-.955$. |
| `round_eq_of_close`, `recover_of_margin` | Theorem 2, final step (Optimization and selection; also the intro paragraph "Why optimization can recover the exact signs"): a margin of $.01$ with optimizer error $.0002$ gives $\ell_1$ error $\le.02$, and rounding returns $H$. The hypotheses are as general as the paper uses. |
| `score_stability` | Theorem 2, step: the margin degrades by at most (maximum score perturbation)$\times\lVert H-A\rVert_1$, used to pass from the ideal to the computed weights and from $.025$ to $.01$. |
| `collapsed_square` | Proposition 1 (loops and collapsed squares). Corollary 3, proof ("For $n=1$ every square sign is one", via `squareSign_fin_one`). |
| `erase_degree_two`, `erase_isolate` | Proposition 1, proof (averaging a parity-degree-two vertex; erasing an isolated row). |
| `double_at_pins`, `doubled_gain`, `root_loss`, `sum_sq_homSum` | Proposition 1, proof ("The squared estimate": gluing at the pins, the gain $4e+2(r-c)+2$, test (1) bounding the root loss). |
| `col_factor_l2`, `ordered_cs`, `hom_bound` | Proposition 1, first bound ("Counting the gain from a row order"). |
| `bridge_compose` | Proposition 1, proof ("Cutting a square": the triple-product telescoping). |
| `avg_leaf` | Proposition 1, proof (length-one and length-two cycle case: averaging over the new pin contracts the Frobenius norm). |
| `Diagram.eval_eq_homSum`, `GDiagram.eval_eq_homSum` | Proposition 1 (parity collapse to the parity graph). |
| `Diagram.eval_transpose`, `Diagram.admissible_transpose`, `GDiagram.eval_transpose`, `GDiagram.admissible_transpose` | Proposition 1 ("Assume $r\ge c$, transposing if necessary"). |
| `Diagram.uniform_of_selection`, `GDiagram.uniform_of_selection`, `GDiagram.exists_selection` | Proposition 1, first bound (row order and gain $\ge2e$). |
| `Diagram.sq_of_selection`, `GDiagram.sq_of_selection` | Proposition 1, squared estimate (gain $\ge4e+3$ gives $\sum f^2\le\sqrt n$). |
| `GDiagram.pdeg_even` | Proposition 1 ("Each vertex has even parity degree"). |
| `GDiagram.eval_avgRow`, `GDiagram.admissible_avgRow` | Proposition 1 (reduction R1, orthogonality averaging). |
| `GDiagram.exists_merge_square`, `GDiagram.eval_mergeRow`, `GDiagram.admissible_mergeRow` | Proposition 1 (reduction R2, merging an isolated row). |
| `GDiagram.uniform`, `Diagram.uniform` | Proposition 1, first bound (statement). |
| `GDiagram.eval_reorient`, `admissible_reorient`, `odd_reorient`, `occ_reorient`, `occCol_reorient` | Proposition 1 (orientation bookkeeping for the local change and the cut). |
| `GDiagram.eval_localChange`, `odd_localChange`, `reduced_localChange`, `admissible_localChange`, `occ_localChange`, `occCol_localChange` | Proposition 1 (the local change $(i,x\vert a,t),(i,y\vert t,b)\to(i,x\vert a,b),(x,y\vert t,b)$). |
| `GDiagram.eval_leafDelete`, `GDiagram.admissible_leafDelete` | Proposition 1 (deleting the square $(i,x\vert j,j)$ and re-pinning at $(x,j)$). |
| `GDiagram.eval_pins_only` | Proposition 1 (the pins-only case, $f=n^{-k'}$). |
| `GDiagram.sq_bound_unbalanced` | Proposition 1 (case $r>c$). |
| `GDiagram.sq_bound_of_test` | Proposition 1 (case $r=c$ with test (1)). |
| `GDiagram.balanced_cases`, `BC_balanced_cases` | Proposition 1 (the three bulleted cases in "The squared estimate"). |
| `GDiagram.exists_cut_square`, `GDiagram.bridge_cut` | Proposition 1 ("Cutting a square": choosing the cut square and factoring into four children). |
| `GDiagram.prop1`, `Diagram.prop1_of_G`, `prop1`, `Diagram.eval_toG`, `Diagram.admissible_toG` | Proposition 1 (statement and transfer). |
| `Diagram.eval_kron`, `Diagram.eval_one`, `Diagram.sqSum_kron`, `Diagram.totSum_kron`, `Diagram.sqSum_kpow`, `Diagram.totSum_kpow` | Corollary 3, proof (multiplicativity of $f$, $\Sigma_1$ and $\Sigma_2$ under $\otimes$, and $n=1$). |
| `Diagram.tensor_dichotomy` | Corollary 3, proof (Proposition 1 implies Corollary 3). |
| `Diagram.prop1_sharp` | Corollary 3 (statement). |

Indirectly, through Proposition 1 and Corollary 3, these declarations also serve Theorem 6, Theorem 2, Theorem 7 and Lemmas 1, 4, 5 and 6 (§3c).

### 3b. README cell for every numbered result

| Result | Cell |
|---|---|
| Theorem 1 (Random erasures) | `no` |
| Theorem 2 (Random sign flips) | `partial: final rounding step (recover_of_margin, round_eq_of_close); score-perturbation step (score_stability); bias cost by the direction bound (bias_pairing); margin arithmetic .025 < 1 − .008 − .955 (margin_budget)`. Proposition 1 and Corollary 3 are Lean-checked results on its dependency path, but only through Theorem 6, which is not formalized. |
| Theorem 3 (Optimal errors for fixed estimators) | `no` |
| Theorem 4 (Joint law under reuse) | `no` |
| Theorem 5 (Comparison of observation channels) | `no` |
| Theorem 6 (Bias at any fixed polynomial depth) | `partial: Proposition 1 and Corollary 3 (the per-diagram bounds its proof sums)`. The reduction "From programs to diagrams" (cumulant expansion, and that every expansion term is an admissible diagram) and the summation over diagrams are not formalized. |
| Theorem 7 (Adaptive polynomial scores) | `partial: Proposition 1 and Corollary 3 (eq. (diagram) of Part G, with $C_0=1$)`. The rest (Lemma 6, Lemma 7, label counting, the sign assertion) is not formalized. |
| Proposition 1 | `yes` |
| Corollary 1 (Gaussian threshold) | `no` |
| Corollary 2 (Cubic score at a fixed flip rate) | `no` |
| Corollary 3 (Constant one) | `yes` |
| Lemma 1 (`lines`) | `no` |
| Lemma 2 (`geom`) | `partial: last algebraic step of the bound $\lVert d\rVert_F^2\le3/n$ (direction_energy), with the flatness step (flat_lower) and the probability-vector gauge (gauge_eq_abs)`. The positive-semidefinite argument giving $\lVert d+Qd\rVert_F\le2/\sqrt n$, the orthogonality of $Q$ and the transfer inequality (2) are not formalized. |
| Lemma 3 (`clip`) | `no` |
| Lemma 4 (`cov`) | `partial: the closing numeric inequality $(V-\kappa)^2/(-4\kappa)<.934^2$ in equivalent quadratic form (fallback_quadratic)`. The values of $V$, $\kappa$ and the covariance limits are not formalized. |
| Lemma 5 (`fall`) | `partial: scalar quadratic bound (fallback_quadratic) and final total $<.955$ (margin_budget)` |
| Lemma 6 (`op`) | `partial: Proposition 1 and Corollary 3 (eq. (diagram), used for the glued-diagram $n^2$ bound and the mean error)` |
| Lemma 7 (`tilt`) | `no` |

On the standard: a numbered result that its proof relies on counts as a step only if it is used directly. Theorem 2's proof uses Theorem 6, not Proposition 1, so I did not list Proposition 1 as a step of Theorem 2. If the owner counts transitive reliance, Theorem 2 and Lemmas 1, 4 and 5 could add "Proposition 1 and Corollary 3 via Theorem 6". I would not, since Theorem 6 itself is not checked.

### 3c. Which numbered results rely on Proposition 1 or Corollary 3

| Result | Reliance | Paper location |
|---|---|---|
| Theorem 6 | direct (Proposition 1) | Part S, final paragraph: "For Theorem 6 sum the finitely many diagrams with their cumulant coefficients." |
| Theorem 7 | direct (Proposition 1 and Corollary 3; Corollary 3 essential for the constant $C_0^{k+1}$ at growing degree) | Part G, §"Simultaneous control", "Quantitative consequence of the square proof", eq. (diagram), and the paragraph after it ("The quantitative error comes only from (diagram)"). Also through Lemma 6, used in the proofs of both assertions. |
| Lemma 6 | direct (eq. (diagram), from Proposition 1 and Corollary 3) | Part G, proof of Lemma 6: "Apply the $n^2$ bound above" and "add the mean error from (diagram)". |
| Theorem 2 | through Theorem 6 | Part V §"The raw iteration and its truncations" ("covered by Theorem 6"); §"Truncation levels" ("operator norm $O_t(\sqrt n)$ by Theorem 6"); eq. (bias); the Margin paragraph. |
| Lemma 4 | through Theorem 6 | Proof of Lemma 4: "use Theorem 6 on $Y$ and on the three raw products". |
| Lemma 5 | through Lemma 4 | Proof of Lemma 5: "By Lemma 4". |
| Lemma 1 | through eq. (bias), which uses Theorem 6 | Proof of Lemma 1: "Equation (bias) gives the assertion for $e_\ell$." |

No other numbered result cites Part S. Part C notes that uncapped compositions "will also need the moment estimates in Part S", but that is used only in Part V. Theorems 1, 3, 4, 5, Corollaries 1 and 2, and Lemmas 2, 3 and 7 do not rely on Proposition 1 or Corollary 3.

## 4. Non-vacuity

| Theorem | Hypotheses needing an instance | Witness |
|---|---|---|
| `prop1`, `Diagram.uniform`, `prop1_sharp`, `GDiagram.prop1` | `D.Admissible`, and for the conclusions to say anything, `SignHadamard n` must be inhabited for large `n`. | Admissible: the trivial $k=0$, $r=c=0$, corner $\{(0,0)\}$ ($f=1$). A nontrivial case is the one-square diagram $r=c=1$, $k=1$, square $(0,1\,\vert\,0,1)$, all four corners allowed. Its links are single edges, the corner graph is $K_{2,2}$, and $f(i,j)=n^{-1}\sum_{x,b}H_{ij}H_{ib}H_{xj}H_{xb}=1$, so $a_D=1$. An $a_D=0$ case: $r=c=0$, $k=1$, square $(0,0\,\vert\,0,0)$, with $f=1/n$. Inhabitants: Lean constructs only `SignHadamard.one` and Kronecker products and powers. No `SignHadamard 2` (Sylvester $\begin{pmatrix}1&1\\1&-1\end{pmatrix}$) is defined, so Lean itself never exhibits an order above 1. Adding it as an `example`, with `kpow` giving orders $2^t$, would close this. It does not affect correctness. |
| `Diagram.tensor_dichotomy` | the conclusion of Proposition 1 for `D` | Discharged by `prop1` for any admissible `D`, as `prop1_sharp` does. |
| `uniform_of_selection`, `sq_of_selection` | a selection with gain $\ge2e$ (respectively $\ge4e+3$) | Discharged internally by `exists_selection` and the balanced and unbalanced lemmas, so they are jointly satisfiable. |
| `eval_avgRow`, `eval_mergeRow`, `eval_localChange`, `eval_leafDelete`, `bridge_cut`, `sq_bound_of_test` | local configuration hypotheses | All are used inside the proof of `GDiagram.prop1`, which closes. For example, `eval_avgRow` holds in the one-square diagram with row $x=1$, $a=0$ (pin column), $b=1$. |
| `direction_energy` | probability vector `d`; `q` with $q_i\ge-1/n$; `energy q = energy d`; `energy (d+q) ≤ 4/n` | $d$ uniform on $N\ge n$ cells and $q=d$: then $\mathrm{energy}(d+q)=4/N\le4/n$. In the paper the hypotheses come from $q=Qd$ in Lemma 2. |
| `bias_pairing`, `recover_of_margin`, `score_stability`, `root_loss`, `doubled_gain` | inequalities and margins | `recover_of_margin`: $K=\{H\}$, $A=C=H$ satisfies `gap` and `opt`. `root_loss`: $h=s=2$, $b=3$, $w=2$ gives test value $5$. `doubled_gain`: $c<r$. All are plainly satisfiable. |
| `flip_enclosure`, `fallback_quadratic`, `margin_budget` | none (closed numeric statements) | — |

## 5. Other notes (not fidelity defects)

1. `lean/README.md` says "`Squares.lean`, `Bias.lean`, `Margin.lean` and `Constants.lean` contain finite lemmas toward Part V". `Squares.lean` actually holds the core definitions `SignHadamard` and `squareSign` and Part S lemmas (`collapsed_square`, `erase_degree_two`, `erase_isolate`, `double_at_pins`, `doubled_gain`, `root_loss`). Only `Bias`, `Margin` and `Constants` are Part V.
2. `lean/README.md` cites CI run 51723194933, while the brief says run 51723810850 compiled 38024aa. I did not check either run. The run in the README should be the one that compiled the stated commit.
3. The README says `prop1_sharp` "has not yet had a separate audit against Corollary 3". This report is such an audit: EQUAL, with the $a_D$-link note in §1.
4. The README table lists only Proposition 1 and Corollary 3. The owner's standard asks for a row per numbered result (§3b gives the cells).

## 6. Comparison with round-1 report

I read `R1-fidelity.md` only after sections 1–5 were written. R1 audited an earlier frozen snapshot (`lean-frozen/R1-bdac5b1`, the files `Squares`, `Pattern`, `Diagram`, `Bounds`, `Matrix` and `Theorems`), when `prop1` was only a target statement.

**Agreements.**
- `prop1` is EQUAL to Proposition 1, with the same quantifier order and the same remark that $C$ need not be nonnegative.
- `SignHadamard` is EQUAL; its `cols` field is redundant.
- `squareSign`, `Diagram`, `Diagram.eval`, `uses`, the link relations, `cornerAdj`, `Admissible` and `transpose` are all EQUAL, with the same reason for link connectivity: multiplicity is irrelevant, and paths stay inside the corner neighbourhood by `sq_corners`.
- The edge cases agree: $n=0$ is vacuous; $r=0$ or $c=0$ gives a single free term; $k=0$ forces $r=c=0$ and $f=1$; loops and $x=y$ give sign 1 and even `uses`.
- Both reports show that an allowed but unused corner occurs only in the trivial diagram, so the explicit corner set adds no freedom.
- Both use the same two witnesses (R1's D1 and D2 are my one-square diagram and the $(0,0\vert0,0)$ diagram).
- Both find no definition defect.

**Differences and additions.**
1. *Scope.* R1 predates `Diagram.uniform`, `GDiagram.*`, `tensor_dichotomy` and `prop1_sharp`. This report adds the Corollary 3 pairing: `prop1_sharp` is EQUAL, with the note that it is not exported which $a_D$ goes with which disjunct. It also adds the `GDiagram` counterparts with arbitrary corner pins, which R1 could not check. R1's advisory 4 ("`prop1` should stay `partial`") is superseded now that the CI build closes `prop1`.
2. *Non-vacuity of the matrix type.* R1 used the existence of Sylvester matrices for unbounded $n$ to pin down $a_D$. I agree mathematically, but note that the Lean library itself constructs no `SignHadamard` of order above 1. Only `one`, `kron` and `kpow` exist, so a Sylvester `example` would make the non-vacuity internal.
3. *Labels on helpers.* R1 marked `doubled_gain` WEAKER (it derives $4e+3$ rather than the paper's $O(1)$ for $r>c$). I did not grade the helper lemmas separately. I agree that this is a sufficient weakening of a proof remark, not of any numbered statement.
4. *Declaration map and README cells.* R1 had no map to the paper's numbered results. This report maps all 75 audited declarations, including the Part V finite lemmas (`Bias`, `Margin`, `Constants`) to Lemmas 2, 4 and 5 and Theorem 2. It gives a cell for each of the 18 numbered results, and lists the results that rely on Proposition 1 or Corollary 3 (Theorem 6 directly; Theorem 7 and Lemma 6 directly through Part G eq. (diagram); Theorem 2 and Lemmas 1, 4 and 5 through Theorem 6).
5. *README notes* (§5) are new: the `Squares.lean` description, the CI run number and the per-result rows.

No finding of R1 contradicts a finding here.

## EXPOSURE

Files read: `paper/squares.tex` (whole); `paper/main.tex` lines 100–258, 405–420, 894–905, 1010–1074 and the grep outline; `paper/flips.tex` (whole); `paper/adaptive.tex` lines 1–70, 120–160 and the grep hits; `pdftotext` of `paper/main.pdf` (grep for numbered results only); `lean/HadamardRecoveryAudit.lean`; `lean/HadamardRecovery.lean`; `lean/README.md` (head); Lean files `Diagram.lean`, `GDiagram.lean`, `Theorems.lean`, `Prop1G.lean`, `Bias.lean`, `Constants.lean`, `Margin.lean`, `Squares.lean` (statements); `Kron.lean` lines 19–121; `Tensor.lean` (`tensor_dichotomy` in full, other signatures); `Uniform.lean` lines 100–131; statement headers of the `GDiagram` lemmas in `Reductions.lean`, `Counting.lean`, `LocalChange.lean`, `Balanced.lean`, `BridgeCut.lean`, `GDiagramBasic.lean`, `Bounds.lean`, `Pattern.lean`, `Matrix.lean`, `BCHelpers.lean`; `git log` and `git diff --stat 38024aa HEAD`. After the tables: the report of the earlier audit of `prop1` (a private working file).

## Not checked

- Proofs (taken from CI as given). Helper files `DHelpers`, `EHelpers`, `FHelpers`, `LCHelpers`, `SQHelpers`, `CUTHelpers`, `MAINHelpers`, `SqDefs`, `Pattern` beyond the signatures quoted.
- The definitions `Selection`, `Reduced`, `IsRowComponent`, `testValue`, `RowBridgeAt`, `rowAdjExcept`, `reorient`, `localChange`, `leafDelete`. They appear only in intermediate lemmas, not in the principal statements, so they cannot affect statement fidelity.
- The mathematical correctness of the paper's other parts.
- Whether the CI run numbers correspond to the stated commits.
- Lean compilation (no Lean run, per the brief).
