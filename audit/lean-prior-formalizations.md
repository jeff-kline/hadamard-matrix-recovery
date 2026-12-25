# Prior Lean formalizations near the new formalization (bounded search, 2026-12-24)

Scope: GitHub repo/code search, Mathlib, Google DeepMind repos, TauCeti, three web searches.
Read: file headers, declaration lists, READMEs. Nothing was built; no proof was checked.

## Query log (all dated 2026-12-24)

| # | Tool | Exact query | Results | Relevant hits |
|---|---|---|---|---|
|1|gh search repos|`"hadamard" --language=Lean --limit 50`|50 (cap reached)|Feather1118/hadamard-paley-formal, damek/counting_hadamard, chinmayhegde/lea-hadamard, SamuelSchlesinger/hadamard-conjecture, JD-Jones-ASES/Hadamard-formal, L-iet/HadamardBound and HadamardEntropyDesigns, 0thernes/barker-hadamard-frontier, Butson repos; also the requester's own repos (excluded as prior work)|
|2|gh search repos|`"hadamard matrix lean"`|0|none|
|3|gh search code|`"Hadamard" --language=Lean --limit 50`|<=50 (output truncated at 8000 bytes)|complexitylib (Hadamard code), AxiomMath/CFSG, unrelated senses (complex analysis, entrywise product, quantum gate)|
|4|gh search code|`"IsHadamard"`|50 (cap)|openai/math lean/.../MutuallyUnbiased (complex 6x6)|
|5|gh search code|`"HadamardMatrix" --language=lean`|50 (cap)|formal-papers Combinatorics/HadamardMatrix, formal-conjectures, TauCeti InnerProduct, benblackthorn/formalizations|
|6|gh search code|`"hadamard_matrix"`|50 (cap)|no Lean hits in returned page|
|7|gh search code|`"Hadamard" --repo leanprover-community/mathlib4`|11|Mathlib/LinearAlgebra/Matrix/HadamardMatrix.lean (and Matrix/Hadamard.lean = entrywise product)|
|8|gh search repos|`formal-papers`|20 (cap)|google-deepmind/formal-papers, formal-papers-YYYY|
|9|gh search code|`"Hadamard" --owner google-deepmind`|50 (cap)|listed under findings|
|10|gh search repos|`TauCeti`|20 (cap)|TauCetiProject/TauCeti|
|11|gh search code (mathlib4)|`homDensity`; `homCount`; `homomorphismDensity`; `graphon`|0; 0; 0; 9|the 9 `graphon` hits look like substring/tokenizer noise (graphOn), not opened|
|12|gh search code|`"homDensity" --language=Lean --limit 40`|40 (cap)|TauCeti DenseGraphLimits, formal-conjectures HomDensity, LeanPool SidorenkoCases|
|13|gh search code|`"Sidorenko" --language=Lean --limit 40`|40 (cap)|LeanPool, formal-papers-*, wispiANt/lean-proofs, linh-math-proofs|
|14|gh search code|`"IsHadamard kronecker homDensity" --language=Lean`|0|none|
|15|gh search code|`"Hadamard homomorphism sum sign matrix" --language=Lean`|0|none|
|16|gh search repos|`"graph homomorphism density lean"`|0|none|
|17|gh search repos|`"Sidorenko lean"`|3|Sidorenko variants, none Hadamard|
|18|gh search code|`"hadamard matrix" --language=Lean --limit 30`|~30|formal-conjectures, formal-papers, TauCeti, lean-pool; no new item|
|19|gh search code|`"tensor_power_trick"`; `Hadamard "tensor power trick"` (Lean)|0; 0|none (GitHub tokenized search; weak evidence)|
|20|gh search code|`"Lindsey" --language=Lean --limit 20`|20 (cap)|TauCeti InnerProduct, Complexitylib (via competemath/tengoku), cslib-frontier, benblackthorn ADWalsh|
|21|gh search code|`"IsHadamard quasirandom" --language=Lean`|0|none|
|22|gh api search/code|`IsHadamard` total count|NOT PERFORMED: HTTP 403 "API rate limit exceeded"|(query 4 had already run)|
|W1|WebSearch|"Lean 4 formalization Hadamard matrix"|10|Mathlib product docs, quantum libs; no new Hadamard-matrix theory|
|W2|WebSearch|"Lean mathlib Hadamard matrices formalized"|10|Zulip thread (Sylvester/Kronecker question), arXiv 2511.14653 (one lemma in Lean)|
|W3|WebSearch|"Lean formalization graph homomorphism density bound"|10|arXiv 2607.23500 (flag algebras), 2611.17885 and 2610.18277 (Goodman bounds), formal-conjectures HomDensity|

Limits: most searches hit their result cap. The git trees of formal-papers and TauCeti returned `truncated: true`, so their file lists may be incomplete. Web hits (W1-W3) were read only as search snippets. GitHub code search indexes default branches only.

## Findings

### Hadamard matrix definitions and Kronecker products (overlap: yes, reuse)
- **Mathlib** `Mathlib/LinearAlgebra/Matrix/HadamardMatrix.lean` (added 2026-06-16, PR #38582; latest touch 2026-12-18): `Matrix.IsHadamard` (unitary entries, `A * Aᴴ = n•1`, both sides), `IsHadamard.kronecker`, `transpose`, `reindex`, `neg`, `of_mul_conjTranspose`, `four_dvd_card`. Header also lists Sylvester and the order identity for constant line sums. The new formalization should build on this, not redefine it.
- **google-deepmind/formal-papers** `PaperLib/Combinatorics/HadamardMatrix/*` (2026-12-04 to 12-20; Basic, Equivalence, Generalized, Paley, GoethalsSeidel, ...), `LinearAlgebra/Matrix/HadamardMatrix/{Conjecture,Williamson}`: built on Mathlib's predicate; real ±1 API (`mul_transpose`, `entry_sq_eq_one`), normalized/regular/Bush types, Kronecker closure of regular ones, Sylvester.
- **google-deepmind/formal-conjectures** `Wikipedia/Hadamard.lean` (2025-05-10 to 2026-12-09): own `IsHadamard` and the conjecture.
- Smaller repos (constructions, counting, existence, not labeling sums, going by README): Feather1118/hadamard-paley-formal (2026-12-03; Paley, Kronecker, Williamson); damek/counting_hadamard and chinmayhegde/lea-hadamard (2026-04/05; partial Hadamard counting); benblackthorn/formalizations hadamard-counting (2026-12-07; counting upper bound); SamuelSchlesinger/hadamard-conjecture (2026-06); JD-Jones-ASES/Hadamard-formal (2026-08; existence); L-iet/HadamardBound, HadamardEntropyDesigns (2026-11).
- openai/math MutuallyUnbiased (2026-10-06): complex order-6 use. AxiomMath/CFSG `HadamardMatrix.lean`: despite the name, the only listed declaration is a Cayley-Hamilton lemma.
- Lean 3 mathlib `data/matrix/hadamard.lean` is the entrywise product only, not Hadamard matrices.

### Homomorphism sums / densities (overlap: general machinery, not the Hadamard statement)
- **Mathlib**: no `homDensity`/`homCount` hits.
- **TauCetiProject/TauCeti** `Combinatorics/DenseGraphLimits/` (HomDensity/Basic 2026-08-18 to 11-24; Finite 08-17 to 12-14; Counting lemma): graphon densities `t(F,W)`, finite-host `homDensityFin`, cut-norm counting lemma.
- **formal-papers** `DenseGraphLimits/` (2026-12-04 to 12-20):
  - `KernelDensity.lean`: `kernelHomDensity` for bounded *signed* symmetric kernels, |K|<=1 bounds, disjoint-union multiplicativity, C4/box-norm identities.
  - `WalshKernel.lean`: a 4x4 ±1 block kernel (+1 diagonal, -1 off; it is a sign matrix of the Hadamard type J-2I up to sign) with `|t(F,K)| <= 1/2` for every nonempty graph F and `<= 1/4` for small connected F, via Walsh expansion and cycle-space duality. Closest hit found. It is one fixed order-4 symmetric kernel, not arbitrary H with HH^T = nI.
  - `GeneralizedHolder.lean`: Finner/Hölder bound t(F,W) <= (∫W^r)^{e(F)/r} for graphons (nonnegative).
  - `ExtremalGraphTheory/{SidorenkoConjecture,SidorenkoCube,TreeHomomorphismBound}`: nonnegative-host inequalities.
- **formal-conjectures** `FormalConjecturesForMathlib/.../HomDensity.lean` (2026-05-02): `homCount`, `homDensity <= 1`.
- LeanPool SidorenkoCases, Sidorenko repos: nonnegative hosts.

### Related Hadamard sum bounds
- **TauCeti** `CommunicationComplexity/InnerProduct.lean` (2026-12-09): Sylvester matrix of order 2^n is `IsHadamard`; Lindsey bound `|Σ_{A×B}| <= sqrt(|A||B|2^n)`. This is a rectangle sum for one family, stated for the inner-product function. Complexitylib has a Lindsey file (not opened).
- Lean files on the "Hadamard code" (complexitylib) and quantum Hadamard gates: unrelated in content.

## Summary
Overlap: Hadamard matrix definitions, ±1 orthogonality API, and Kronecker closure already exist (Mathlib `Matrix.IsHadamard` / `IsHadamard.kronecker`; formal-papers adds a real API). Homomorphism densities, including signed kernels, exist in TauCeti and formal-papers, with a single fixed Walsh kernel having absolute density bounds, and Lindsey's rectangle bound exists for Sylvester matrices. Not found in the searches performed: bounds on normalized sums over row/column labelings of pinned square diagrams for arbitrary Hadamard matrices, a tensor-power argument improving such bounds, or the rounding/margin lemmas (not searched individually). "Not found" is limited by result caps, truncated trees, and no full-text reading of proofs; it is not a proof of absence.
