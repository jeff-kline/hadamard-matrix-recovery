# Eighth claims check: the rewritten sections through the proof guide

Date: 25 December 2026. Reviewer: a process-separated AI auditor (Claude Sonnet), reading files only. Scope: the five sections of `paper/main.tex` from *Exact recovery for arbitrary Hadamard matrices* through *Guide to the proof*, after they were rewritten for readability, compared sentence by sentence with the audited text they replaced. A mechanical comparison had already shown that the three theorem statements, the nine displayed equations, the Parts table and the multiset of citations, cross-references and labels are unchanged.

## Findings

No claim of the earlier text was dropped, weakened or strengthened, and no credit, citation or number changed. The content of each run-in heading that was replaced by a lead sentence is preserved. No new sentence makes a claim of priority, novelty or comparison.

Two new sentences needed fixing, and one optional change was suggested:

1. "Theorem 7 gives lower bounds that still hold when the data choose the coefficients" suggested that both bounds of Theorem 3 carry over. Only the squared-error bound does; Theorem 7's sign bound is $\exp(-Cd)n^2$ errors, over a smaller range of degrees. It now reads "Theorem 7 also gives lower bounds when the data choose the coefficients."
2. "Exact recovery from flips begins with Part S" stated a reading order the earlier text did not; Part V also relies on Parts C and N, and Part S serves Part G as well. It now reads "For exact recovery from flips, Part S proves the square expansion independently of the threshold calculation."
3. Optional: "We consider two classes of estimators" now reads "For erasures we consider two classes of estimators", since the estimators for independent flips start from the posterior scores of Part N.

Verdict: FIXES NEEDED. All three changes were applied before the author approved the text.
