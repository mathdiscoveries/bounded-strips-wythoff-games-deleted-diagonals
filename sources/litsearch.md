# Prior work

## Searches

| time_utc | engine | query | total | returned |
| --- | --- | --- | --- | --- |
| 2026-12-25T00:54:18Z | arxiv | all:Wythoff AND (all:diagonal OR all:Grundy) | 16 | 10 |
| 2026-12-25T00:54:26Z | hexagon | Wythoff Nim diagonal moves bounded distance | 0 | 0 |
| 2026-12-25T00:54:29Z | datacite | Larsson AND (conjecture OR Wythoff) | 41 | 10 |
| 2026-12-25T00:54:33Z | oeis | Wythoff Nim | 10+ | 10 |
| 2026-12-25T00:54:35Z | scholar | directed graph kernels Wythoff Nim independent dominating sets diagonal moves |  | 8 |
| 2026-12-25T00:54:39Z | core | bounded discrepancy complementary sequences prescribed differences Beatty sequences | 8690345 | 10 |
| 2026-12-25T00:54:56Z | arxiv | ti:"Maharaja Nim" | 1 | 1 |
| 2026-12-25T00:55:10Z | arxiv | all:"Wythoff’s game" AND all:Grundy | 7 | 7 |
| 2026-12-25T00:55:23Z | arxiv | ti:"Greedy queens" | 1 | 1 |
| 2026-12-25T00:55:36Z | arxiv | ti:"Restrictions of" AND all:"Wythoff Nim" | 2 | 2 |
| 2026-12-25T00:56:21Z | datacite | 10.5281/zenodo.8273216 | 2 | 2 |
| 2026-12-25T00:57:57Z | oeis | Wythoff's game | 10+ | 10 |
| 2026-12-25T00:58:26Z | datacite | Wythoff AND (diagonal OR Maharaja OR Grundy) | 23 | 10 |


## Nearest works

| id | source | title | passage |
| --- | --- | --- | --- |
| C1 | https://math.colgate.edu/~integers/g3/g3.pdf | Permutations of the Natural Numbers with Prescribed Difference Multisets — 10.5281/zenodo.8273216 | PDF pp. 6, 10, 14, Proposition 3.1(ii), Theorem 3.3 and Proposition 3.4 — “Let M be a ﬁnitary multiset and suppose d(M+) and d(M−) both exist” Hegarty and Larsson cover greedy difference permutations. For h=1, g=0, J empty, shift both coordinates by one, take S=N and multiplicity 1 on allowed differences and 0 elsewhere. The first unused admissible column is the cold choice. Their signed densities are μ₊/2 and μ₋/2 under symmetric interval normalization, and the lower ratio is 1/λ₋. This gives occupancy and the forward slope limit there, with a symmetric converse. Their greedy index is not a Grundy level. No bounded two-count cancellation criterion or jump perturbation follows. |
| C2 | https://library.slmath.org/books/Book63/files/131104-Fraenkel-2.pdf | Harnessing the unwieldy MEX function — 10.1017/9780511820809.008 | PDF p. 10, Theorem 4.3 — “Then both A and B are approximately linear if and only if c = B −A is approximately linear.” Fraenkel and Peled require strictly increasing complementary sequences intersecting at zero. Their indexed difference must be linear with bounded error. A strip need not give this condition in 3(b), and two asymmetric sides need not form that complementary pair. |
| C3 | https://arxiv.org/pdf/1207.0765 | Maharaja Nim, Wythoff’s Queen meets the Knight — arXiv:1207.0765 | PDF pp. 4, 6, 18, Theorem 1.2, Lemma 1.4 and Conjecture 4.1 — “Each P-position of Maharaja Nim lies on one of the ‘bands’” Larsson and Wästlund prove the golden-ratio strip for the two knight jumps. Lemma 1.4 allows an unordered second sequence but requires complementary sequences with indexed differences δn+O(1). They ask about general finite additions and do not resolve arbitrary deletions or all levels. |
| C4 | https://library.slmath.org/books/Book56/files/43nivasch.pdf | More on the Sprague–Grundy function for Wythoff’s game — 10.1017/cbo9780511807251.019 | PDF pp. 2, 9, 15, Theorems 1.1, 2.3 and 2.15 — “every diagonal e contains a g-value” Nivasch proves occupancy and bounded coordinate deviations from the classical Beatty pairs for each g. Reflection covers negative diagonals. The game fixes h=1, all diagonals and no extra jumps, leaving variable label counts and their converse outside scope. |
| C5 | https://arxiv.org/pdf/1612.03068 | Generalized Algorithm for Wythoff’s Game with Basis Vector (2ᵇ, 2ᵇ) — arXiv:1612.03068 | PDF pp. 9–10, Theorems 3.1–3.2 and §4 Asymptote Conjecture — “The sequence (pn, qn) describes all P-positions of the (a, a) game.” Aggarwal, Geller, Sadhuka and Yu give cold-position algorithms. The displayed conjectural radical at a=h matches part 6, though the accompanying quadratic omits the h dependence. The separate Grid Conjecture counts a finite square. Neither assertion establishes a uniform strip for arbitrary levels, labels and jumps. |
| C6 | https://dcartermath.github.io/drafts/VVWN.pdf | Various Variants of Wythoff Nim — D. Carter, Various Variants of Wythoff Nim, draft (2022), https://dcartermath.github.io/drafts/VVWN.pdf | PDF pp. 2, 8–9, Theorems 1–2 and Conjecture 3 — “If DGDNk + J is nice (cordial) for any finite J then DGDNk + J ′ is nice (cordial) for all finite sets J ′.” Carter derives conditional ray equations and proves a bounded horizontal estimate for upper cold positions of GDN₂. The stability assertion is conjectural. The draft has no criterion from two arbitrary signed label counts for every mex level. |
| C7 | https://perso.liris.cnrs.fr/eric.duchene/articles/Duchene_Gravier.pdf | Geometrical extensions of Wythoff’s game — E. Duchêne and S. Gravier, 2009, doi:10.1016/j.disc.2007.12.089 | PDF pp. 12–13, Lemma 14 and Proposition 15 — “(p4k+2, q4k+2) = (2j, 2j + 2k + 1)” Duchêne and Gravier describe the [2,2,1] cold pairs by groups of four with differences 2k, 2k, 2k+1, 2k−1, including the reflected (3,2). This covers h=2 without holes or jumps and supplies no level-uniform discrepancy criterion. |
| C8 | https://math.colgate.edu/~integers/mg2/mg2.pdf | A generalized diagonal Wythoff Nim — U. Larsson, A generalized diagonal Wythoff Nim, Integers 12 (2012) | PDF pp. 2–4, Theorem 1 — “the limit lim n∈N bₙ/aₙ does not exist.” Larsson proves nonconvergence of bₙ/aₙ in (1,2)GDWN. Both orientations of all positive multiples give M(R)=2 floor(R/2). This witnesses linear growth at h=1 and g=0, outside the sublinear hypothesis, without addressing every admissible budget or simultaneous levels. |
| C9 | https://arxiv.org/pdf/2609.31336 | Greedy queens and the golden ratio | PDF pp. 1–2, 6, equation (1), Theorem 1 and Lemma 6 — “does not share a row, diagonal, or antidiagonal with any previous queen” Ho obtains bounded golden-ratio errors with an antidiagonal exclusion. That requires opposite coordinate changes and cannot be encoded by positive jumps. The diagonal discrepancy bound concerns that particular permutation. |
| C10 | https://arxiv.org/pdf/0901.4683 | Restrictions of m-Wythoff Nim and p-complementary Beatty Sequences | PDF pp. 8–9, Theorem 2.1 — “Fix m, p ∈ Z>0 and let a and b be as in (2) and (3).” Larsson gives explicit cold pairs for restricted games from p-complementary Beatty sequences with exact differences mi. These multiplicities concern coordinate occurrences and do not supply arbitrary signed XOR capacities or strip necessity. |


## Not searched

- Unindexed seminar notes and print-only collections were not searched. Some DOI redirects and Crossref endpoints were unavailable. The supplied chapter copies, author manuscript, journal PDFs and DataCite record were used for matching. Formula typography in C7 and C8 is normalized.


## Restatements

A. Directed graph kernels. On the induced lattice vertices with low k bits XOR in L_(j-i), put arcs to smaller rook neighbors and predecessors by 2^k times positive diagonal vectors or J. Delete the unique kernel (independent and absorbing) repeatedly, indexing from zero. For every finite J and layer g, each allowed signed difference and XOR label occurs in exactly one quotient cell. With infinite label counts in both directions, for any slopes λ_s>1 the layer's quotient cells lie within bounded vertical error b−λ_s a on both sides iff the two cumulative counts below (λ_s−1)t and (1−1/λ_opposite)t sum to t with uniformly bounded error for both signs and all real t≥0.

B. Discrepancy theory. Put one atom per allowed label at |e| on its side, counting zero on each side. For each s push the s and opposite measures forward by division by λ_s−1 and 1−1/λ_opposite respectively and add. For arbitrary such infinite measures with multiplicities ≤h=2^k and common mass at zero, bounded discrepancy against Lebesgue measure on [0,t) for both sums is equivalent to bounded displacement of b from λ_s a for every fixed finite jump set and fixed mex color in the above graph. Uniform forward cost O_{h,λ}(1+g+|J|+sup discrepancy), reverse cost ≤4 sup displacement/(min λ−1)+h+3. Broader matching analogies are search leads only.

A search on Scholar for “directed graph kernels Wythoff Nim independent dominating sets diagonal moves” returned 8 records. C9 treats an extra antidiagonal constraint. C7 uses a game kernel for cold positions.
B search on CORE for “bounded discrepancy complementary sequences prescribed differences Beatty sequences” returned 10 records. C10 fixes exact arithmetic differences. C1 and C2 test the broader density and complementarity routes.


## Supplementary web searches

- "Wythoff" "finite" jumps bounded distance Maharaja Nim generalizations slopes 2026 — Carter and Maharaja Nim, C6 and C3.
- "Wythoff" deleted diagonals Grundy bounded discrepancy prescribed difference multisets — Nivasch, C4.
- "10.1016/j.disc.2007.12.089" Wythoff Duchene — Geometrical extensions of Wythoff’s game, C7.
- "10.1017/CBO9780511807251.019" Nivasch — Cambridge chapter for C4.


## Special cases

C4 — Wythoff's game — For Wythoff's game on the full board with h=1 and J empty, Gabriel Nivasch in More on the Sprague–Grundy function for Wythoff’s game, Theorem 2.3, gives each g≥0 on each e≥0 and bounded displacement from the Beatty pairs, agreeing with λ=φ and occupancy including e=0 and, by reflection, negative e, with uniqueness from diagonal attacks.

C3 — ti:"Maharaja Nim" — For Maharaja Nim, Urban Larsson and Johan Wästlund in arXiv:1207.0765, Theorem 1.2, give y=φx+O(1) for cold pairs y≥x, agreeing by symmetry on both sides including the origin with the full board at h=1, g=0 and J={(1,2),(2,1)}.
