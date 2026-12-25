# Seventh claims check: the rewritten introduction

Date: 25 December 2026. Reviewer: a process-separated AI auditor (Claude Sonnet), reading files only. Scope: the introduction of `paper/main.tex` after it was rewritten for readability, compared sentence by sentence with the audited introduction it replaced. The rewrite removed the run-in headings, joined short sentences and added lead sentences; it was meant to change no claim.

## Findings

Every sentence of the earlier introduction has its claim in the new text, with the same strength, quantifiers and hypotheses, and every citation is attached to the same claim and the same authors. The citation keys and cross-references are the same as before.

Two new framing sentences needed narrowing, and one optional change was suggested:

1. "We study two kinds of damage" was too broad, since Part N also treats noisy observations, including additive Gaussian noise. It now reads "We give algorithms for two kinds of damage."
2. "Both rates lie below thresholds …" opened a paragraph two paragraphs after the rates were last named. It now reads "The corruption rates 57.5% and 14.257% lie below thresholds …". The auditor confirmed the comparison: $p_*\le .42499$ puts the erasure threshold above 57.5%, and $r_{\rm B}>.14257$.
3. Optional: "how fast $H$ can be found" now reads "whether $H$ can be found in polynomial time", which is what the cited results address.

The auditor checked the other new sentences against the abstract and the paper and found them supported: the vanishing fraction covered by each earlier polynomial-time guarantee, the reuse of the observations by the iterations (Theorem 4), the direction defined by a competing matrix (Lemma 2), and the remark that a bound on the sum of squared biases still allows exceptional positions.

Verdict: FIXES NEEDED. All three changes were applied before the author approved the text.
