# Verification

The theorems are proved on paper. Finite calculations certify the numerical bounds that the proofs use; they cannot establish the asymptotic results or the complexity claim. Process-separated AI reviews of the proofs are indexed in the [review record](audit/REVIEW.md).

## Build and checks

```sh
make verify   # checks every tracked file against MANIFEST.sha256
make paper    # builds paper/main.pdf with pdfLaTeX, three passes
make check    # runs the finite calculations; see verification/README.md
make lean     # builds the Lean formalization and compares its axiom report with the pinned copy
```

`make paper` writes no timestamp into the PDF. On 25 December 2026 two consecutive builds of the candidate with pdfTeX from TeX Live 2021 produced byte-identical files ([record](audit/build-reproducibility.md)). A different TeX distribution may produce different bytes.

The [verification guide](verification/README.md) lists each calculation, the part of the paper it supports and its expected output. The driver compares the grid and channel logs byte for byte. The logs were generated when the calculations were integrated, in commit `f885d30` of the earlier private history, which this repository does not contain; the scripts and logs have not changed since. On 25 December 2026 (UTC) the [check workflow](.github/workflows/check.yml) ran `make verify` and `make check` in GitHub Actions on commit `b909e1e` of this repository, with Python 3.12.3 on Ubuntu 24.04 ([run 51721445080](https://github.com/jeff-kline/hadamard-matrix-recovery/actions/runs/51721445080)). Every manifest entry matched, every regenerated log was byte-identical to its recorded copy, and every check passed. The commits after it, up to the one that added this sentence, change only records, not the scripts or logs.

## Pinned output

| File | SHA-256 |
|---|---|
| paper/main.pdf | 1b609d1c184e6b5bfccc45da33e52246f6d64283ad8b81cc85496ac63b2b9a8c |

The reading copy above carries the version DOI and the date of first release on its title page, and has a section "Release history". The PDF tagged as v1.0.0, without these, has SHA-256 `89de5d96d639382563db702153ccae2ff8ee8b82a8367e46e8eb10c3845aff14`, and `make paper` on the Zenodo archive reproduces it.

## Lean

`make lean` builds the formalization in [`lean/`](lean/) with the pinned toolchain and compares its axiom report with [evidence/lean-axioms.txt](evidence/lean-axioms.txt). The pinned report comes from [CI run 51795292425](https://github.com/jeff-kline/hadamard-matrix-recovery/actions/runs/51795292425) on commit `0da0c02` of the `lean` branch, whose `lean/` directory this version carries unchanged; the formalization entered the default branch as one squashed commit of that branch tip. It lists 95 theorems, each depending on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, and the build reports no `sorry` and no warning. The laptop used for this release does not build Lean; the CI run is the record.
