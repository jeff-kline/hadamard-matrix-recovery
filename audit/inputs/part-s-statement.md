# Stage 1 packet: a bias bound for pinned square diagrams over Hadamard matrices

This packet states a claim and its definitions. It contains no proof. Your task is to find a concrete failure.

## Objects

A **real sign Hadamard matrix** of order $n$ is an $n\times n$ matrix $H$ with entries in $\{+1,-1\}$ and $HH^\top=nI$. Then also $H^\top H=nI$. The order $n$ and the matrix $H$ may vary freely: any order for which such a matrix exists, and any such matrix of that order.

### Diagrams

A **diagram** $D$ consists of:

- finitely many **row vertices** and **column vertices**;
- a distinguished row vertex $i$ and a distinguished column vertex $j$, the **pins**; all other vertices are **free**;
- $k\ge 0$ **squares**. A square is an ordered quadruple $(x,y\,\vert\,a,b)$ with rows $x,y$ and columns $a,b$. Repeats are allowed: $x=y$ and/or $a=b$ may hold. A square uses the four corners $(x,a),(x,b),(y,a),(y,b)$, counted with multiplicity;
- a bipartite **corner graph**, whose edges are the allowed corners (row, column). It contains every corner used by a square and must be connected. It also contains the pinned corner $(i,j)$.

Here and below a vertex also denotes the index assigned to it.

**Link graphs.** For each row vertex $x$, form a multigraph on the columns adjacent to $x$ in the corner graph, which is its **corner neighborhood**. Add one edge $ab$ for each occurrence of $x$ in a square $(x,y\,\vert\,a,b)$ or $(y,x\,\vert\,a,b)$. If $x=y$ in a square, that square contributes the edge $ab$ twice. An edge with $a=b$ is a loop. Define the link of each column vertex in the same way, using the rows.

**Admissibility.** Every row link and every column link must be connected on its vertex set, which is that vertex's whole corner neighborhood. A single vertex, with or without loops, counts as connected.

(Consequences stated by the author: the graph on rows with one edge $xy$ per square is connected, and so is the analogous graph on columns.)

### The pinned function

Let $r$ be the number of free rows, $c$ the number of free columns and $k$ the number of squares. Fix labels $i,j\in\{1,\dots,n\}$ for the pins. Define
$$
f_{D,H}(i,j)=\frac{1}{n^k}\sum_{\text{free labels}}\ \prod_{\text{squares }(x,y\mid a,b)} H_{xa}H_{xb}H_{ya}H_{yb},
$$
where the sum runs over all assignments of labels in $\{1,\dots,n\}$ to the free vertices. **Labels are unrestricted:** distinct vertices may receive equal labels, including the labels of the pins. Equivalently, $f=n^{e}\cdot(\text{uniform average over free labels})$ with $e=r+c-k$.

## Claim A (Proposition 1)

For each admissible diagram $D$ there exist $a_D\in\{0,1\}$ and a finite constant $C_D$, both chosen **before** $n$ and $H$, such that for every order $n$ and every real sign Hadamard $H$ of order $n$:
$$
\max_{i,j}\lvert f_{D,H}(i,j)\rvert\le 1,\qquad
\sum_{i,j=1}^{n}\bigl(f_{D,H}(i,j)-a_D\bigr)^2\le C_D\sqrt n .
$$

## Claim B (Theorem 6, which the author derives from Claim A)

Write $S(Y)=H\circ Y$ for the entrywise (Hadamard) product. Consider arrays $H\circ W^{(a)}$, where the cell vectors $(W^{(a)}_{xy})_a$ are independent across cells $(x,y)$ and identically distributed, and have fixed finite moments of every order. Coordinates within one cell may be dependent. Include the constant multiplier one.

A **program** builds outputs from these inputs using:
- fixed linear combinations;
- odd entrywise products;
- matrix products $AB^\top C/n$.

Longer alternating odd products with the corresponding normalization follow by composition. All coefficients and program sizes are fixed, independent of $n$.

**Claim B.** For any such output $Y$ there is a scalar $m$, independent of the order $n$ and of the target $H$, such that
$$
\lVert \mathbb E\,S(Y)-m\mathbf 1\rVert_F=O(n^{1/4}),\qquad \lVert \mathbb E\,S(Y)\rVert_{\max}=O(1).
$$
Here $\mathbf 1$ is the all-ones matrix. The same estimates hold for the expectation of any fixed polynomial in the gauged entries of several outputs at the same cell, relative to that polynomial's own scalar. In particular every fixed absolute moment is uniformly bounded.

The author's route to Claim B: every expected signed output is a fixed finite linear combination of functions $f_{D,H}$ over admissible diagrams. This uses the moment–cumulant formula across cells. A joint cumulant vanishes unless all its cells coincide.

## What is wanted

- **Primary target: Claim A.** Look for a counterexample: an admissible diagram and a family of Hadamard matrices for which $\lvert f\rvert>1$ somewhere, or $\sum(f-a)^2$ grows faster than $\sqrt n$ for every choice of $a\in\{0,1\}$. Also look for diagrams where the natural constant is not 0 or 1.
- **Secondary target:** whether Claim B follows from Claim A as described. In particular, check whether the diagrams that a program produces are admissible.

Probe, among others:
- missing hypotheses and quantifier order (the constants are fixed before $n$ and $H$);
- degenerate diagrams ($k=0$, pins only, loops, repeated vertices within one square, a pin occurring in no square);
- whether admissibility is consistent and non-vacuous;
- structured Hadamard families (Sylvester $H_{2^m}$, Paley types I and II, Kronecker products) as candidate extremal cases.

Remember that $f$ is invariant under signing rows and columns of $H$.

A suspected missing hypothesis without a checked counterexample is UNRESOLVED, not REFUTED. A failure to derive the claim is not evidence against it.

## Tools and limits

- Python with numpy: `~/.venvs/claude/bin/python` (numpy 2.0.2). Never use system Python. Write scripts in your `work/` folder and run them by path.
- One core, low priority (`nice -n 10`). At most about 30 CPU-minutes in total, and at most 5 minutes per run. Estimate the size of any enumeration before running it.
- Evaluate $f$ by tensor contraction (`numpy.einsum`), not by explicit loops over $n^{r+c}$ assignments. Keep $n\le 256$, and keep contraction intermediates under about $10^8$ entries.
- macOS has no `timeout` command.
- You may consult public literature on Hadamard matrices. Do not search the web for this claim or for any draft containing it.

## Isolation rules

Work only inside this packet folder (`.../partS-cold-2026-12-24/stage1/`). Do not open:
- any other folder under `reviews/`;
- the repository `hadamard-matrix-recovery_release` or any other repository;
- memory files under `~/.claude`.

If you notice prior verdicts in your context, disregard them, and say so under EXPOSURE.


**Amended 2026-12-24 by the coordinator:** computation is no longer allowed. This is theory only, under the owner's machine policy. Any further computation must be specified with a size estimate and labelled NOT RUN.
