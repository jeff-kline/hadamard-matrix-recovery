# Lean formalization

This directory holds the Lean 4 formalization that is part of version 1.0.0. The section [*Formal verification*](../README.md#formal-verification) of the repository's README lists what is formalized for each result of the paper, names the declarations and states the hypotheses they take; the [paper](../paper/main.pdf) is the source of the claims. Lean and Mathlib are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). The [workflow](../.github/workflows/lean.yml) builds the library and prints the axioms of the declarations listed in [HadamardRecoveryAudit.lean](HadamardRecoveryAudit.lean). The build fails on any warning, including a `sorry`, and the workflow rejects `admit`, `native_decide` and added axioms. [VERIFICATION.md](../VERIFICATION.md) names the CI run whose axiom report is pinned in [evidence/lean-axioms.txt](../evidence/lean-axioms.txt).

`Squares.lean` holds the basic definitions (`SignHadamard`, `squareSign`) and finite identities for Part S. `Bias.lean`, `Margin.lean` and `Constants.lean` contain finite lemmas toward Part V. None of these four files states a theorem of the paper.

## Building

```sh
make lean                           # from the repository root: build, then compare the axiom report with evidence/lean-axioms.txt
bash lean/check.sh                  # build, axiom report, warning check
bash lean/check.sh --inventory-only # every theorem is in the axiom audit (CI runs this first); no toolchain needed
```
