# Citation audit: hadamard-matrix-recovery, 32 bibitems (2026-12-24)

Scope: paper/main.tex and flips.tex (adaptive.tex and squares.tex contain no \cite). All 32 entries are cited. "Line" = main.tex unless marked flips. Metadata was checked against arXiv abs/API, doi.org CSL, Crossref, PMLR, JMLR, Zenodo, GitHub and Hexagon; claims against downloaded full text. Page numbers are PDF pages of the version read. No Python or computation was run.

Totals: 28 OK, 2 CLAIM (cspw, dr), 0 METADATA, 2 UNVERIFIED (blm, geometric).

| key | status | note / quote |
|---|---|---|
| unique (l.84, 210) | OK | Zenodo 25452098 = v1.1.0, title and author match. Thm 1.1: "Let n ≥ 2, let H ∈ H_n be fixed, and let q ∈ [C′/log n, 1]." Remark 1.8, p.4: flips with η<1/2, H uniquely minimizes disagreements "once q(1−2η)² ≥ 8C/log n". At q=1 this is η ≤ 1/2−√(2C/log n), as cited. "The proof gives no efficient decoder" supports "leave the running time open". |
| geometric (l.84, 207) | UNVERIFIED | Metadata OK (TCS 778, 33–46, 2019). ScienceDirect returns 403, so Theorem 1 and the threshold 1/2 were not read. Abstract (copy in ~/Downloads): "If an n×n Hadamard H has O(n²/log n) randomly-selected entries set to 0, then one can expect to perfectly recover the original H ... same asymptotic computational cost as matrix inversion." Peres et al. p.2 restate the method as X − sign(t_s(X^t − nX^{−1})), with no value of s given there. Author should check "Theorem 1", "uniformly random" and "1/2" against the published PDF. |
| kol (l.84, 207, 1044) | OK | Repo public; commit 9ad9e0e dated 2026-12-06T03:45:40Z; owner "Sasha Kolpakov". Note: T(X) "recovers H from independent, unmarked sign flips of probability p ≤ c/log n, with probability 1−O(n^{-2}) ... uniform in H", with S(X)=(2n−1)X−XXᵀX. The erasure consequence on l.207 is the paper's own inference and is worded as such. |
| stuck (l.210) | OK | Hexagon 2612.04791v1 resolves; "Written by GPT, with help from Teo Banica", 2026-12-20. Prop 5.2 p.24: "Fewer than N arbitrary erasures can be decoded uniquely in polynomial time whenever a completion exists." Thm 5.5 p.26: at most 2^{2c²} completions for cN holes, c≥1. Prop 5.6 p.27: "listed deterministically in time 2^{20c²}N^{O(1)}". |
| dr (l.213) | CLAIM (minor) | Metadata OK (vol 55, issue 4, 299–326). Published numbering confirmed: Prop 4.4 = projection √n·UVᵀ; Remark 4.6 (journal p.318): completion with known entries "can be cast within the above framework". Their Hadamard experiments (Example 4.1) search with no fixed entries, so "use ... for Hadamard completion" overstates. Fix 2. |
| peres (l.213) | OK | arXiv 2201.13157 matches. p.2: "we focus on the matrix completion task. Here a random number of the {−1,1} entries ... is set to zero. Then, we want to train NNs ..." |
| lvx (l.213) | OK | arXiv 2610.14416 matches. §5.4 "Hadamard Matrix Completion", p.19: "A run is numerically feasible when ‖XᵀX − nIₙ‖_F < 10^{-2}." |
| ct (l.216) | OK | TIT 51(12), 4203–4215. Abstract (arXiv math/0502327): exact recovery by ℓ1 "provided that the support of the vector of errors is not too large, ‖e‖₀ ≤ ρ·m". |
| rpca (l.216) | OK | JACM 58(3), 1–37. Abstract: recovery "even though a positive fraction of its entries are arbitrarily corrupted" (under incoherence and random support). |
| cspw (l.216) | CLAIM | Metadata OK (SIOPT 21(2), 572–596). The paper does not show constant-fraction removal. It gives deterministic incoherence conditions; for the random model, Cor. 4 requires m ≲ n^{1.5}/(log n·√max(k,log n)) corrupted entries, which is o(n²). Fix 1. |
| bandeira (l.216) | OK | FoCM 18(2), 345–379. Abstract: implies "the optimality of the semidefinite relaxation approaches to problems such as Z2 Synchronization and Stochastic Block Model recovery". |
| abh (l.216) | OK | TIT 62(1), 471–487. Abstract: SDP relaxation "proved to succeed in recovering the communities close to the threshold". |
| mp (l.219) | OK | arXiv 1602.06509 "Orthogonal AMP": de-correlated linear and divergence-free nonlinear estimation. |
| he (l.219) | OK | arXiv 2611.29179v1, title and five authors match. Conjecture 1 "(Gaussian equivalence)", p.3: "For each fixed t ≥ 1 with τ_L^t, τ_s^t > 0, under suitable regularity conditions on the signal model, the following hold in probability". Model §II: Y=L+S, L bi-rotationally invariant, independent of S, "entries of S are i.i.d." Φ•(v)=v·m•/(v−m•), matching Φ=(1/e−1/v)^{-1}. Optional Fix 3 adds "i.i.d.". The Φ/(1−Φ) rescaling is the paper's own algebra. |
| ged (l.219) | OK | Zenodo 25587258 = v1.0.0, title matches; abstract: "We prove their conjecture", with "deterministic tuning parameters". Note: the PDF at tag v1.0.0 is headed "Version 1.0.0, release candidate". A v1.1.0 (with Lean) exists; citing v1.0.0 is valid. |
| troiani (l.219, 719, 724) | OK | PMLR 190, 97–112. Result 1 (optimal rotationally invariant shrinker) and Result 2 (analytic MMSE) for Gaussian noise; agrees with the β=1 form restated in He eqs. (6), (8). The identity with z−2v Re g is the paper's computation; not re-derived here. |
| sem (l.219) | OK | arXiv 2402.16719; Gaussian/orthogonally invariant additive denoising. Published: J. Stat. Phys. 191, 139 (2024). |
| cmw (l.219) | OK | arXiv 2002.12903; lower bounds for general first order methods under Gaussian design (Thm 1). |
| dlm (l.219) | OK | AoS 54(1), 466–489. Preprint arXiv 2405.18081 abstract: smallest error "among a broad class of iterative algorithms under a fixed iteration budget". |
| dls (l.222) | OK | arXiv 2204.04281: universality on "semi-random matrices". |
| wzf (l.222) | OK | arXiv 2206.13037: "reducing AMP universality to ... a tensor network". Published: Ann. Appl. Probab. 2024. |
| lwf (l.222) | OK | arXiv 2506.23010: non-separable classes "including local denoisers, spectral denoisers for generic signals". |
| sw (l.222) | OK | arXiv 2412.06943: entrywise nonlinearities on "symmetric orthogonally invariant random matrix ensembles". |
| jp (l.222) | OK | arXiv 2404.07881. Def. 5.2 (cavity diagrams), p.34: graphs "with two distinct, ordered root vertices". |
| gjkp (l.222) | OK | arXiv 2604.11729v1, four authors and title match. Def. 3.4, p.20: "a matrix diagram with roots (r1, r2)". |
| ocw (l.568) | OK | arXiv 1502.02353v1, pages 213–221 match. Theorem 4, p.4: "Any trade in H has size at least n." |
| rp (l.908) | OK | arXiv 1911.12263. Lemma 2(3), p.16: at fixed χ²-capacity "the least noisy is BEC and the most noisy is BSC" (less-noisy order). |
| blm (flips l.117) | UNVERIFIED | Book not openly accessible. Metadata confirmed by Crossref (OUP 2013, three authors, title). Gaussian concentration and Poincaré content not checked against the text. |
| lv (flips l.117) | OK | arXiv math/0611343: frame representations converted by iterated truncation and re-expansion. Published: IEEE TIT 56 (2010), 3491–3501. |
| fission (flips l.277) | OK | JASA 120, 135–146 (issue 549, 2025). v9 Prop. 10, p.28: for X∼Ber(θ) release f(X)=X(1−Z)+(1−X)Z, then g(X)=X. |
| thinning (flips l.277) | OK | JMLR 25(57), 1–35. v3 Remark 5, p.7: the integer restriction "prevents us from thinning the Bernoulli or categorical distributions". |
| dkv (flips l.300) | OK | arXiv 1507.03549v2. Thm 7.1, p.15: under Thm 1.1 assumptions, a rational feasible X* with relative error ε in polynomial time. Published: SIAM J. Optim. 26 (2016), 1944–1961; theorem number checked only in the arXiv version, which is the one linked. |

## Fixes

Fix 1 (required, main.tex l.216). Replace
`and principal component pursuit removes a constant fraction of corrupted entries from low-rank matrices~\cite{rpca,cspw}.`
with
`and principal component pursuit removes a constant fraction of corrupted entries from low-rank matrices~\cite{rpca}; see also the deterministic recovery conditions of~\cite{cspw}.`

Fix 2 (recommended, l.213). Replace
`Arag\'on Artacho, Borwein and Tam~\cite[Proposition 4.4 and Remark 4.6]{dr} use orthogonality and sign projections for Hadamard completion.`
with
`Arag\'on Artacho, Borwein and Tam~\cite[Proposition 4.4 and Remark 4.6]{dr} search for Hadamard matrices using orthogonality and sign projections and note that completion with known entries fits the same framework.`

Fix 3 (optional, l.219). Replace
`rotationally invariant signals in independent additive noise.`
with
`rotationally invariant signals in independent additive noise with i.i.d. entries.`

Open (no text change proposed): read geometric Theorem 1 in the published PDF; check blm in the book, or accept it as a standard textbook reference.
