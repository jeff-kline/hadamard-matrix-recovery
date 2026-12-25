# Build reproducibility record

Date: 25 December 2026.

TeX: pdfTeX 3.141592653-2.6-1.40.22 (TeX Live 2021/MacPorts 2021.58693_2).

Command: `refresh_records.py --build "make -s paper" --pdf paper/main.pdf --record VERIFICATION.md`, from the release tooling. It runs `make -s paper` twice and compares the two PDFs byte for byte. Each `make paper` run is a fresh three-pass pdfLaTeX build in a new temporary directory, so the second run does not reuse the first run's auxiliary files.

Output:

```text
PASS: two builds identical; paper/main.pdf sha256 1b609d1c184e6b5bfccc45da33e52246f6d64283ad8b81cc85496ac63b2b9a8c
```

This is the reading copy whose hash `VERIFICATION.md` pins. A different TeX distribution may produce different bytes.
