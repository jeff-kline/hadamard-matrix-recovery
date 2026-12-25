# Verification

The theorems are proved on paper. Finite calculations certify the numerical bounds that the proofs use; they cannot establish the asymptotic results or the complexity claim. Process-separated AI reviews of the proofs are indexed in the [review record](audit/REVIEW.md).

## Build and checks

```sh
make verify   # checks every tracked file against MANIFEST.sha256
make paper    # builds paper/main.pdf with pdfLaTeX, three passes
make check    # runs the finite calculations; see verification/README.md
```

`make paper` writes no timestamp into the PDF. On 24 December 2026 two consecutive builds of the candidate with pdfTeX from TeX Live 2021 produced byte-identical files ([record](audit/build-reproducibility.md)). A different TeX distribution may produce different bytes.

The [verification guide](verification/README.md) lists each calculation, the part of the paper it supports and its expected output. The driver compares the grid and channel logs byte for byte. The logs were generated when the calculations were integrated, in commit `f885d30` of the earlier private history, which this repository does not contain; the scripts and logs have not changed since. On 25 December 2026 (UTC) the [check workflow](.github/workflows/check.yml) ran `make verify` and `make check` in GitHub Actions on commit `b909e1e` of this repository, with Python 3.12.3 on Ubuntu 24.04 ([run 51721445080](https://github.com/jeff-kline/hadamard-matrix-recovery/actions/runs/51721445080)). Every manifest entry matched, every regenerated log was byte-identical to its recorded copy, and every check passed. The commits after it, up to the one that added this sentence, change only records, not the scripts or logs.

## Pinned output

| File | SHA-256 |
|---|---|
| paper/main.pdf | 5d6b5e27038bc1fa424cb7dfeed26221b17777cd863d9a9a0c9fdb16371e0666 |

## Lean

A Lean formalization of Proposition 1 (Part S) is in progress on the `lean` branch of the repository. It is not part of version 1.0.0, and no claim of this version depends on it.
