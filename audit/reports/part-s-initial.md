```text
STAGE: INITIAL
VERDICT: NOT-BROKEN
EVIDENCE: No counterexample found. Three exact reductions, each proved by hand and the first
  checked numerically: (1) For Sylvester H of every order, f_{D,H}(i,j) = n^{-s} at EVERY (i,j),
  where s = k - (V-2) + rank_F2(M). Here V = r+c+2 and M is the row-by-column parity matrix of
  corner multiplicities, the "odd graph" G_odd. So Claim A for Sylvester is equivalent to s >= 0
  for every admissible D, with a_D = [s = 0]. (2) If repeated orthogonality contractions remove
  every free vertex of G_odd (contract free degree-2 vertices by sum_x H_xu H_xv = n delta_uv),
  then f is the same constant n^{-s} for EVERY Hadamard H, so Claim A holds trivially for D.
  (3) Kronecker closure: f_{D,A⊗B} = f_{D,A} f_{D,B}. Hence Claim A forces, for every Hadamard A
  of every order: if s >= 1, then sum_{ij} f_{D,A}^2 <= sqrt(n_A) exactly (no constant); if s = 0,
  then f_{D,A} ≡ 1 identically. So any admissible D with s = 0 whose G_odd has a
  non-contractible core would be a counterexample: Sylvester gives f ≡ 1, and A^{⊗t} for some
  A with f_A ≢ 1 breaks the Frobenius bound for both a = 0 and a = 1. I found no such D.
  The smallest core is K_{4,4}. I found admissible K_{4,4} diagrams with s = 1 (k = 6) and s = 2
  (k = 7). For any diagram whose G_odd is K_{4,4} (with any extra all-even vertices) I proved
  |f| <= n^{-s} for every H, using max|4-profile| <= n and Parseval. So these satisfy Claim A.
COVERAGE: Hand: all small diagrams with k = 0..3 below; the degenerate cases (k = 0, pins only,
  loops, x=y or a=b squares, a pin in no square); the structural reductions (1)-(3); the K_{4,4}
  bound; the derivation B <- A, including admissibility of program diagrams under gluing and
  cumulant identification. Numeric, before the stop order: einsum on Sylvester orders 16 and 32,
  Paley I orders 12, 20, 24 and Paley II order 28, for 9 diagrams (all universal, exact
  agreement with n^{-s}); simulated annealing and random 16-gon quadrangulations searching for
  admissible core diagrams of minimal s. Searched with at most 6 rows, at most 6 columns and
  k <= 12: found nothing below s = 1. UNCHECKED: (a) the existence of an admissible diagram with
  s = 0 and a core (decisive; see the NOT RUN list); (b) whether Sylvester is extremal for cores
  larger than K_{4,4} with s >= 1; (c) the requested growth fits on Paley q up to 251 and
  Sylvester up to 256. These were stopped by the coordinator. For non-core diagrams, (2) makes
  the fits trivial: sum (f-a)^2 is exactly 0 or n^{2-2s}.
DEPENDENCIES: Only HH^T = nI and H_{xa}^2 = 1. The Sylvester formula uses H_{xa} = (-1)^{<x,a>}
  over F_2^m. G_odd has even degree at every vertex: a row's odd columns are the odd-degree
  vertices of its link, so each row has an even number of them, and likewise each column. This
  gives rank(M_ff) = rank(M) and makes the Sylvester sign identically +1. Paley I/II
  constructions were checked numerically to satisfy HH^T = nI. No literature consulted.
EXPOSURE: Packet STATEMENT.md only, as revised at 10:48 on 2026-12-24. Did not open the
  repository or any other reviews/ folder. My context did contain the owner's memory index, which
  says a combined recovery/flip-decoder paper with "Part S families" was "read, no gap" and has
  a "P1 for V/S clean Dec 24" note, plus coordinator chat about Lean work. These imply prior
  favourable reads. I disregarded them.
RESOURCES: About 6.4 CPU-minutes total, one core, nice 10, all runs sequential and in the
  foreground: t1 0.2 s, anneal_core 92 s, disk_k44 40 s, anneal_seed 75 s, t2_k44s1 173 s (it
  ended with SIGTERM/143 and gave no output). I never ran a script named run5.py. After the
  coordinator's stop order (theory only) I ran nothing further.
```

## Supporting detail

### Notation
Rows and columns are numbered from 0, with pins (row 0, col 0) unless stated. A square (x,y|a,b) is written (x,y,a,b). V = r+c+2, e = r+c-k, and M is the corner multiplicity mod 2. Then
s = k - (V-2) + rank_F2(M) = rank_F2(M) - e.

### (1) Sylvester closed form (hand proof)
Take H_{xa} = (-1)^{x·a} on F_2^m. Then f = n^{-k} Σ (-1)^{Σ_{(x,a) odd} x·a}.
- Summing a free column a gives n·[Σ_{x∈N_odd(a)} x = 0].
- Solving the resulting linear system over the free rows gives n^{r - rank(M_ff)} solutions, or none.
- Every column has even G_odd-degree. So the pin row of M is the sum of the free rows, and the system is always consistent. In the same way the pin column is the sum of the free columns, which makes the character sum trivial (sign +1).

Hence f(i,j) = n^{c-k} n^{r-rank} = n^{-s} for all i and j. Numerically confirmed at n = 16 and 32 for the nine diagrams in the table.

### (2) Universality
Contraction uses only orthogonality, so it holds for every H. When no free vertex survives, the residual odd graph lives on the pins and has even degrees, so it is empty. Then f is the same power of n for every H, and (1) identifies that power as n^{-s}.

### (3) Kronecker
Sums over pair labels factor, and n^k = n_A^k n_B^k. So f_{A⊗B} = f_A ⊗ f_B. Then:
- Σ_{A^{⊗t}} f^2 = S_A^t, which must be at most C n_A^{t/2} for all t. This requires S_A <= sqrt(n_A).
- When a = 1: Σ (f-1)^2 = S_A^t - 2T_A^t + n_A^{2t}, where T_A = Σ_{ij} f_A. This stays O(n^{t/2}) only if f_A ≡ 1.

### Small diagrams, by hand and numerically

| name | squares | r,c,k,e | s | f (all H tested) |
|---|---|---|---|---|
| k0 | none | 0,0,0,0 | 0 | 1 |
| sq_pin | (0,1,0,1) | 1,1,1,1 | 0 | 1 |
| sq_ii_jb | (0,0,0,1) | 0,1,1,0 | 0 | 1 |
| sq_ii_jj | (0,0,0,0) | 0,0,1,-1 | 1 | 1/n |
| K24 | (0,1,0,1),(0,1,0,2),(0,1,0,3) | 1,3,3,1 | 0 | 1 |
| chain2, pins (1,1) | (0,1,0,1),(1,2,1,2) | 2,2,2,2 | 0 | 1 |
| triangle (all corners even) | (0,1,0,1),(0,1,1,2),(0,1,2,0) | 1,2,3,0 | 0 | 1 |
| latin3 | (0,1,0,1),(1,2,1,2),(2,0,2,0) | 2,2,3,1 | 1 | 1/n |
| cube Q3 (sphere, all corners even) | 6 faces | 3,3,6,0 | 0 | 1 |

All nine were checked by einsum on Sylvester orders 16 and 32, Paley I orders 12, 20 and 24, and Paley II order 28. The constant matched exactly. All nine are universal. Closed quadrangulated surfaces give s = 2 - χ >= 0, and disks and planar surfaces with boundary give s = 0.

A pin in no square forces k = 0: the pin's link would have an isolated vertex.

### Core diagrams found
K_{4,4} with s = 1 (k = 6, e = 0, r = c = 3):
D1 = (0,1,3,2),(0,2,1,2),(1,2,1,3),(1,3,0,3),(2,3,0,1),(3,0,2,0).

Checked by hand:
- Every corner is odd, with multiplicity 1 or 3, so G_odd = K_{4,4}.
- Each row link is a star (centres at columns 2, 3, 1, 0 for rows 0, 1, 2, 3), and each column link is a star. So D1 is admissible for every choice of pins.
- f = n^{-6} Σ_{a1,a2,a3} H_pq H_pa1 H_pa2 H_pa3 T(q,a)^3, where T is the column 4-profile.
- Hence |f| <= n^{-6} · n · n^4 = 1/n for every H, which Sylvester attains, and Σf^2 <= 1.

The K_{4,4} disk family (16-gon, 7 squares, s = 2, k = 7, e = -1) has 1394 admissible labellings out of 174657 random tries. Example: (0,2,1,2),(0,2,3,2),(1,2,1,3),(1,3,0,3),(2,1,3,2),(2,3,0,1),(3,0,2,0).

Annealing with up to 5 rows and 5 columns, k <= 12, found cores at s = 4..7. Annealing seeded from the disks, with up to 6 rows and 6 columns, k <= 10, found s = 1, 2, 3, 4. Neither found s = 0.

An s = 0 core would need k = X + 5 (X = number of extra vertices). Link counting gives only k >= 6 + E_ext/2, which leaves X >= 2 open.

### Growth exponents
- Non-core diagrams: Σ(f-a)^2 is identically 0 (s = 0) or n^{2-2s} (s >= 1). The exponent is 0 or at most 0, below 1/2.
- K_{4,4} cores: Σ f^2 <= n^{2-2s} <= 1 for every H.
- No fitted exponent exceeded 0. The requested numerical fits over larger n were not run.

### Secondary target (by hand)
An n^{-1}AB^TC product contributes one square (i,b|a,j) with normalisation 1/n, and the sub-diagrams are glued at the corners (i,a), (b,a) and (b,j). Odd entrywise products glue diagrams at the pins. Gluing at a corner keeps every link connected, because both links contain the shared vertex.

A cumulant block identifies cells, which merges a row and a column at the same time. A merged row link is the union of two connected links that share the merged column, and every other link only has vertices identified. Both operations preserve connectivity, so program diagrams are admissible. Linearity and the triangle inequality then give Claim B from Claim A, with m = Σ c_D a_D. I found no gap in this step.

### NOT RUN (would decide or strengthen)
1. **Exact search for an admissible s = 0 diagram with a core (decisive).** Use SAT or ILP over multisets of k = X+5 squares on (4+x_r) × (4+x_c) vertices for X = 2..4. Constraints: G_odd = K_{4,4} parity; all link and corner-graph connectivity, encoded with flow constraints; and the rank stays 1 automatically. Size: about 225 square types and k <= 9. A naive enumeration is C(233,9) ≈ 10^15, so it needs a solver or canonical augmentation: minutes to hours in a SAT solver, not feasible by brute force. A hit refutes Claim A through Kronecker powers of H_12.
2. **D1 on Paley I with q <= 47 and Sylvester up to 64.** Use the T-tensor formula at cost about n^5 operations (2.5e8 at n = 48), a few seconds each. Expected |f| <= 1/n, which is already proved.
3. **Sylvester extremality for larger cores (min free degree >= 4, more than 8 vertices) with s = 1.** Evaluate S_A on orders 12, 20, 24 and 28 and check S_A <= sqrt(n_A). Intermediates are at most n^5 ≈ 1.7e7 at n = 28.
