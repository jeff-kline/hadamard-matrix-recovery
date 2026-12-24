# Stage 2 brief: proof audit of Part S

**Target:** `squares.tex` in this folder. It is Part S of a private draft at commit 66c13db. It is self-contained: it states Theorem 6 ("Bias at any fixed polynomial depth") and Proposition 1 ("A bound for one pinned diagram"), and proves both.

**Deliverable:** a proof audit in the format below, written to `PROOF-AUDIT.md` in this folder.

The claim is consequential. Two other parts of the draft rely on it, one quantitatively, so read for load-bearing correctness, not style.

VERIFIED requires a complete checked argument for the stated claim. A missing finding is not enough. GAP names a specific unsupported step. It does not refute the theorem. If the text is only a sketch at some step, supply the missing argument yourself where you can and mark it as yours. Otherwise record a GAP.

## Load-bearing steps to check

The list below is neutral. It says where to look, not what to conclude. For each step, give the precise statement being used and say whether the text supports it.

1. **Definitions.** Check:
   - diagrams;
   - link multigraphs: loops, and the doubled edge when $x=y$;
   - connectivity "on its entire support";
   - $f$ with unrestricted labels;
   - $e=r+c-k$.

   Check also that the program-to-diagram paragraph produces exactly these objects. That paragraph covers attaching a square, odd entrywise products, moment–cumulant blocks, and identification of corners.
2. **Reductions.** These are averaging a free vertex of parity degree two, and merging a parity-isolated free vertex into a neighbor. For each, check:
   - that $f$ is preserved exactly, including all $n$-powers;
   - that every link and the corner graph stay connected;
   - termination;
   - that the two conclusions are correct: every free vertex has parity degree $\ge4$, or only the pins remain. In the pins-only case $f=n^{-k'}$, with the constant $1$ or $0$ as stated.
3. **Uniform bound.** The text says that averaging a free column gives factors with normalized $L^2$ norm $n^{-1/2}$ in each parity row neighbor. It then averages rows in a connected order, uses up to two factors per row by Cauchy–Schwarz, and charges unused factors. Check:
   - the analytic claim, stated precisely: which factors are still available at each row, and why the pointwise bounds survive earlier averaging;
   - the per-row loss bounds $d_x-3$ and $d_x-1$, and the pinned-row loss $d_i$;
   - the uses of $s_x\le d_x+1$ and of parity degree $\ge 4$;
   - the case $v<2$;
   - the transposition to $r\ge c$;
   - the arithmetic $c-2k+3r=2e+r-c$, and the conclusion $|f|\le1$ even when this is negative;
   - the claim that a reduced diagram with free vertices has free vertices on both axes.
4. **Squared estimate by doubling.** Check:
   - the parameters of the glued diagram $(R,C,K)$;
   - the root's occurrence count and neighbor count ($d=2h$, $2s-1$);
   - the root-start cost $d-1$ in both cases $p>0$ and $p=0$;
   - the gain $4e+2(r-c)+2$;
   - how a gain of $4e+3$ gives $\lVert f\rVert_F\le n^{1/4}$.
5. **The balanced case $r=c$.** Check:
   - the visiting order (one component of the row graph minus $i$ in copy one, then the root, then the rest) and why the initial row costs "its usual $d_x-3$ plus two";
   - the test inequality $2(h+1-s)+b+\min(2,w)\ge5$ and why it gives a root loss of at most $d-4$;
   - the minimal-representation device: what is minimized, over what set, and whether the minimum is attained and compatible with the induction;
   - the local change $(i,x\mid a,t),(i,y\mid t,b)\to(i,x\mid a,b),(x,y\mid t,b)$, and why the sign products agree and every link stays connected;
   - each bullet case ($s\le h-1$; $s=h$ with $p>0$; $s=h$ with $p=0$, the cycle of length 1, 2 or at least 3; $s=h+1$, the tree);
   - the leaf deletion and its averaging step;
   - the conclusion that otherwise every square at the pins is a bridge, on both axes.
6. **Bridge cut and induction.** Check:
   - that a square through the pinned corner exists;
   - the partition of the remaining squares into four rectangles;
   - that each rectangle diagram is admissible;
   - the exact identity $f=f_{00}\circ S\big(S(f_{01})S(f_{11})^\top S(f_{10})/n\big)$, including which pins each child uses and the single extra factor $1/n$;
   - the propagation of the Frobenius error: operator norms, telescoping, entrywise multiplication by $f_{00}$;
   - the composition of constants via $HH^\top H/n=H$, and why the result lies in $\{0,1\}$;
   - well-foundedness of the induction: outer on $k$, inner on the free-vertex count, together with the minimal-representation step.
7. **Theorem 6 from Proposition 1.** Check:
   - the finite expansion;
   - the scalar $m$, and that it is independent of $n$ and $H$;
   - "several outputs at the same cell";
   - "even powers bound the absolute moments of all lower orders".

Also check non-vacuity: some nontrivial admissible diagram exists. Check the edge cases too: a pin in no square, loops, repeated vertices within a square, and $k=0$.

## Tools and limits

- Numerical spot checks are allowed. Use Python with numpy (`~/.venvs/claude/bin/python`, never system Python), with scripts in `work/`.
- Run on one core at low priority (`nice -n 10`): at most about 30 CPU-minutes in total and 5 minutes per run. Keep $n\le256$ and evaluate by `einsum`.
- Agreement on finitely many cases is evidence, not proof.

## Isolation rules

- Work only inside this folder (`.../partS-cold-2026-12-24/stage2/`).
- Do not open other folders under `reviews/`, the repository, or memory files under `~/.claude`.
- Do not search the web for this draft. Public literature on Hadamard matrices and standard tools is fine.
- If prior verdicts appear in your context, disregard them and record that under EXPOSURE.

## Format

```text
STAGE: PROOF-AUDIT
VERDICT: VERIFIED | GAP | REFUTED | INCOMPLETE
CLAIM: exact version and scope
EVIDENCE: checked argument/certificate, unsupported step, or counterexample
COVERAGE: load-bearing steps, cases, sources and computations checked; omissions
DEPENDENCIES: discharged and remaining obligations
ERRATA: corrections; separate optional generalizations from correctness defects
EXPOSURE: reviewed revisions and initial-report reference
RESOURCES: observed use and limits
```

After the block, give one section per numbered step above with your detailed reasoning. Keep it as long as the mathematics needs and no longer.


**Amended 2026-12-24 by the coordinator:** computation is no longer allowed. This is theory only, under the owner's machine policy. Any further computation must be specified with a size estimate and labelled NOT RUN.
