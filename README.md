# Wythoff-type games with deleted diagonals and extra jumps: when a Grundy level stays near two lines (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

In Wythoff's game two players in turn lower one coordinate of a pair `(x, y)` of natural numbers, or
lower both by the same amount. The cold positions, from which the player to move loses, lie near two lines
whose slope is given by the golden ratio. This package changes the game in two ways. It deletes parts of
diagonals from the board, and it adds jumps. It proves when the positions of a given Grundy value still
stay near two lines.

## The game

Let `h = 2^k`. A position is written `(h i + r, h j + t)` with `0 ≤ r, t < h`. For every integer `e` a set
`L_e` of labels in `{0, …, h - 1}` is prescribed, and the position is on the board exactly when
`r XOR t` lies in `L_(j - i)`. On the *full board* every label is allowed. A move leads to a position on
the board. It lowers one coordinate, or subtracts `(h u, h u)` with `u ≥ 1`, or subtracts `(h u, h v)` with
`(u, v)` in a set `J` of pairs of positive integers. Except where a statement says otherwise, `J` may be
finite or infinite.

The Grundy value of a position is the least natural number that is not the value of a position reachable in
one move. A cold position has value 0. The block `(i, j)` is a *level-g block* if it contains a position of
Grundy value `g`. It lies on the side `+` if `i ≤ j` and on the side `-` if `j ≤ i`. Its smaller coordinate
is `a = min(i, j)` and its larger one is `b = max(i, j)`.

- `Q_s(x)` is the sum of the sizes of `L_(s e)` over the integers `0 ≤ e < x`, for each sign `s`. These are
  the label counts. *Unbounded* means that `Q_s(x)` tends to infinity.
- `M(R)` is the number of pairs `(u, v)` in `J` with `max(u, v) ≤ R`. `M ≤ f` means `M(R) ≤ f(R)` for every
  natural number `R`.
- For slopes `λ_+, λ_- > 1`: `α_s = (1 - 1/λ_(-s)) / (1 - 1/(λ_s λ_(-s)))`, `μ_s = α_s / (λ_s - 1)` and
  `Λ = λ_+ λ_-`.
- `Δ(T)` is the maximum of `|Q_s(D) - μ_s D|` over both signs and the integers `0 ≤ D ≤ T`.
- `Γ` is the supremum of `|Q_s((λ_s - 1) t) + Q_(-s)((1 - 1/λ_(-s)) t) - t|` over both signs and real
  `t ≥ 0`. It may be infinite.
- Estimates for level-`g` blocks, such as `b = λ_s a + O(1)` on both sides, are for all level-`g` blocks of
  side `s`, for both signs `s`. In `o(a)` the smaller coordinate `a` tends to infinity.
- The *slope* of a position whose smaller coordinate is positive is its larger coordinate divided by its
  smaller one. Convergence of slopes is meant as the smaller coordinate tends to infinity.

## Scope and Verified Claims

The package proves **21 of 21** compared theorems. They are stated in `Challenge.lean`, exported by
`Solution.lean` and listed in `comparator.json`. No theorem has an external hypothesis. There is no `sorry`
outside `Challenge.lean` and no `native_decide`. The only axioms are `propext`, `Classical.choice` and
`Quot.sound`. `Verify.lean` prints the axioms of 370 declarations: the 21 compared theorems
and 349 supporting declarations, 104 of them in `Sanity.lean`.

1. `forward_estimate`. Let both label counts be unbounded, let λ_+, λ_- > 1, and let J be any set of
   jumps. For every g, every level-g block of side s with smaller coordinate a and larger coordinate
   b satisfies |b - λ_s a| ≤ C (1 + g + M(b) + Δ(b)). The constant C is explicit and depends only on
   h, λ_+ and λ_-.
2. `occupancy`. Let both label counts be unbounded and let J be finite. For every g, every allowed
   diagonal label is occupied by level g in exactly one block.
3. `bounded_error_forward`. Let both label counts be unbounded, let λ_+, λ_- > 1, and let J be
   finite. If Q_s(D) = μ_s D + O(1) for both signs, then for every g the level-g blocks satisfy b =
   λ_s a + O(1) on both sides.
4. `bounded_error_converse_fails`. The converse of the last statement fails. Take h = 1, J empty, g
   = 0 and λ_+ = λ_- = 2, and keep the diagonal e exactly when e = 0 or the exponent of 2 in |e| is
   even. Then μ_+ = μ_- = 2/3, both label counts are unbounded, every level-0 block has b = 2a, and
   Q_s(D) - (2/3) D is unbounded for each sign.
5. `exact_criterion`. Let both label counts be unbounded, let λ_+, λ_- > 1, and let J be finite. For
   every g, the level-g blocks satisfy b = λ_s a + O(1) on both sides if and only if Γ is finite.
6. `exact_criterion_upper`. For given h and λ_+, λ_- > 1 there is one constant C' such that, for
   every board with both label counts unbounded and Γ finite, every finite J and every g, all
   level-g blocks satisfy |b - λ_s a| ≤ C' (1 + g + |J| + Γ).
7. `exact_criterion_lower`. Let both label counts be unbounded, let λ_+, λ_- > 1, and let J be
   finite. If |b - λ_s a| ≤ K for all level-g blocks of both sides, for one g, then Γ ≤ 4K /
   (min(λ_+, λ_-) - 1) + h + 3.
8. `exact_criterion_independent`. Let both label counts be unbounded and let λ_+, λ_- > 1. Whether
   the level-g blocks satisfy b = λ_s a + O(1) on both sides is the same for all g and all finite J.
9. `sublinear_error_iff`. Let both label counts be unbounded, let λ_+, λ_- > 1, and let J be finite.
   For every g, Q_s(D) = μ_s D + o(D) holds for both signs if and only if the level-g blocks satisfy
   b = λ_s a + o(a) on both sides.
10. `general_error_forward`. Let both label counts be unbounded and let λ_+, λ_- > 1. Let F be
    nondecreasing on the natural numbers with F ≥ 1, F(T) = o(T) and F(2T) = O(F(T)), and let J,
    finite or infinite, have M(T) = O(F(T)). If Q_s(D) = μ_s D + O(F(D)) for both signs, then for
    every g every row and every column contains a level-g block, and b = λ_s a + O(F(a)) on both
    sides.
11. `general_error_converse`. Let the board, the slopes, F and J be as in the last statement, and
    let the sum of F(⌈T / Λ^m⌉) over the integers m ≥ 0 with Λ^m ≤ T be O(F(T)). If, for one g,
    every row and every column contains a level-g block and b = λ_s a + O(F(a)) on both sides, then
    Q_s(D) = μ_s D + O(F(D)) for both signs.
12. `power_error_admissible`. For 0 < c < 1 the function F(T) = max(1, T)^c satisfies all conditions
    on F in the last two statements, and the condition on the sum for every Λ > 1.
13. `general_error_converse_fails`. For F = 1 the reverse implication fails without the condition on
    the sum. On the board of bounded_error_converse_fails, with J empty, g = 0 and λ_+ = λ_- = 2,
    the function F = 1 satisfies the conditions of the forward implication, every row and every
    column contains a level-0 block, and b = λ_s a + O(1) on both sides, but Q_s(D) = μ_s D + O(1)
    fails for each sign.
14. `full_board_slopes`. For λ_+, λ_- > 1, μ_+ = μ_- = h holds exactly when λ_+ = λ_- = λ, where λ =
    (1 + √(1 + 4h²)) / (2h). This λ is greater than 1, and with these slopes Δ(T) = 0 on the full
    board for all T.
15. `full_board_bounded_iff`. Let f be a nondecreasing function from the natural numbers to
    themselves. On the full board, the cold positions stay within a bounded distance of the two
    lines y = λx and x = λy, with the λ of full_board_slopes, for every J with M ≤ f if and only if
    f is bounded.
16. `full_board_slopes_iff`. Let f be a nondecreasing function from the natural numbers to
    themselves. On the full board, the slopes of the cold positions converge to the λ of
    full_board_slopes for every J with M ≤ f if and only if f(R) = o(R).
17. `full_board_bounded_violation`. If a nondecreasing f from the natural numbers to themselves is
    unbounded, then one symmetric J with M ≤ f has, for every g, positions of Grundy value g on the
    full board at unbounded distance from the two lines y = λx and x = λy, with the λ of
    full_board_slopes.
18. `full_board_slopes_violation`. If a nondecreasing f from the natural numbers to themselves does
    not satisfy f(R) = o(R), then there is one symmetric J with M ≤ f such that, for every g, the
    slopes of the positions of Grundy value g on the full board do not converge to the λ of
    full_board_slopes.
19. `level_formula_decidable`. One computable function takes k, a finite list J of pairs of positive
    integers, g, and a finite Boolean combination of linear inequalities in x and y with rational
    coefficients, written as a word. It decides whether the full board with h = 2^k has a position
    (x, y) of Grundy value g that satisfies the combination.
20. `half_board_example`. Take h = 1 and keep the diagonal e exactly when e ≤ 0 or e is even. The
    slopes λ_+ = 1 + 2/√3 and λ_- = √3 are greater than 1 and give μ_+ = 1/2, μ_- = 1 and Δ(T) ≤ 1/2
    for all T. Both label counts are unbounded.
21. `wythoff_strip_theorem`. The whole theorem in one statement: the conjunction of the statements
    of the 20 other compared theorems.

## How the proof goes

- *Blocks.* The Grundy value of a position depends only on its block and on the label `r XOR t`. The values
  of the pairs of a block and a label satisfy a recurrence of their own.
- *Rank theorem.* Let both label counts be unbounded and let `J` be finite. List the level-`g` blocks of one
  side by increasing smaller coordinate. For a block with difference `d = b - a`, the number of earlier
  blocks differs from `Q_s(d)` by at most a constant that depends only on `h` and `g + |J|`. This also gives
  the occupancy statement.
- *Forward estimate.* Rows and columns are complementary, so the counts of the smaller and of the larger
  coordinates determine each other. This gives a contraction for the error. An infinite `J` is replaced by
  the pairs of `J` with entries at most `b`.
- *Exact criterion.* If `Γ` is finite, then `Q_s` is linear up to a small relative error and a constant. That is
  enough to run the contraction with `Q_s` in place of a linear function.
- *Full board.* If `f` is a nondecreasing and unbounded function from the natural numbers to themselves, the
  set `J` is built in stages. Each stage takes one value `g` and one row `i` of blocks, and adds jumps that
  exclude level-`g` blocks `(i, j)` with `j` near `λ i`.
- *Decidability.* Let `J` be finite. The slope `λ` is irrational, with an explicit positive lower bound for
  `|A + B λ|` when the integers `A` and `B` are not both zero. So beyond a computable bound each inequality
  has a constant truth value on the positions of value `g` of one side, and a bounded search is enough.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: statements, proofs and configuration for the
  comparator.
- `BoundedStripsWythoffGamesDeletedDiagonals/Defs.lean`: the definitions, the same as in `Challenge.lean`.
- `Basic.lean`, `Blocks.lean`: Grundy values and the block recurrence.
- `Counting.lean`, `Level.lean`, `Sides.lean`, `Rank.lean`: the rank theorem and occupancy.
- `Index.lean`, `Forward.lean`: the forward estimate.
- `Necessity.lean`, `NearlyLinear.lean`, `Sufficiency.lean`: the exact criterion.
- `Deviation.lean`, `ErrorForward.lean`, `ErrorConverse.lean`, `PowerError.lean`: sublinear and general
  error terms.
- `EvenBoard.lean`, `EvenCount.lean`, `HalfBoard.lean`: the two particular boards.
- `FullSlopes.lean`, `Stage.lean`, `FullBoard.lean`: the full board.
- `GrundyPrimrec.lean`, `WordEval.lean`, `SmallModel.lean`, `Decidable.lean`: decidability.
- `Main.lean`: the whole theorem.
- `ClassicalCold.lean`, `Sanity.lean`, `Verify.lean`: tests of the hypotheses and definitions, and printed
  axioms.

## Encoding Conventions

- A board is a function from the integers to the finite subsets of `Fin (2 ^ k)`, and `J` is a set of pairs
  of positive integers (`ℕ+`).
- `Side.plus` and `Side.minus` are the two signs, and `lam s` is `λ_s`. `SideBlock L J g s a b` says that a
  level-`g` block of side `s` has smaller coordinate `a` and larger coordinate `b`.
- `gamma L lam` is `Γ` as a value in `[0, ∞]`.
- Asymptotic statements in `D`, `T` or `R` use Mathlib's `=O[atTop]` and `=o[atTop]` on the natural numbers.
- In the decision problem a formula is given as a word in postfix order, in which a rational coefficient is
  its numerator and denominator. "Computable" is Mathlib's `Computable`.

## Prior Work and Antecedents

- **Shubham Aggarwal, Jared Geller, Shuvom Sadhuka, and Max Yu** (2016), *"Generalized Algorithm for Wythoff's Game with Basis Vector (2^b, 2^b)"* (`https://arxiv.org/abs/1612.03068`) — Definition 3.1, Theorems 3.1 and 3.2, and Section 4. Studies the (a, a) game, in which the diagonal moves subtract positive multiples of (a, a). For a = 2^b it gives algorithms for the cold positions. The slope (1 + √(1 + 4h²)) / (2h) agrees with the radical in its Asymptote Conjecture.
- **Gabriel Nivasch** (2009), *"More on the Sprague–Grundy function for Wythoff's game"* (`https://doi.org/10.1017/cbo9780511807251.019`) — Theorems 1.1, 2.3 and 2.15; Games of No Chance 3 (2009), 377-410. For Wythoff's game (h = 1, full board, no extra jumps) it proves that every level g occupies every diagonal and stays within a bounded distance of the cold positions. This is the special case that the present statements extend.
- **Urban Larsson and Johan Wästlund** (2012), *"Maharaja Nim, Wythoff's Queen meets the Knight"* (`https://arxiv.org/abs/1207.0765`) — Theorem 1.2, Lemma 1.4, Question 2 and Conjecture 4.1. For the two extra jumps (1, 2) and (2, 1) with h = 1 on the full board, the cold positions stay within a bounded distance of the lines of golden-ratio slope. The paper asks about general finite sets of extra moves. Its Question 2 asks whether one can decide if some cold position satisfies a given linear inequality.
- **Peter Hegarty and Urban Larsson** (2006), *"Permutations of the Natural Numbers with Prescribed Difference Multisets"* (`https://doi.org/10.5281/zenodo.8273216`) — Proposition 3.1, Theorem 3.3 and Proposition 3.4; Integers 6 (2006), A3; copy at https://math.colgate.edu/~integers/g3/g3.pdf. Greedy permutations with prescribed differences. For g = 0 and J empty they give the occupancy statement, and the limits of the slopes when the densities of the differences exist and are positive.
- **Aviezri Fraenkel and Udi Peled** (2015), *"Harnessing the unwieldy MEX function"* (`https://doi.org/10.1017/9780511820809.008`) — Theorem 4.3; Games of No Chance 4 (2015), 77-94. For strictly increasing complementary sequences A and B, both are approximately linear if and only if their difference is. The two sides here need not form such a pair.
- **Daniel Carter** (2022), *"Various Variants of Wythoff Nim"* (`https://dcartermath.github.io/drafts/VVWN.pdf`) — Theorems 1 and 2, and Conjecture 3; draft (2022). Restricts the common moves to multiples of k, and studies generalized diagonal moves and finite sets of extra jumps. No positions are removed from the board. Its Conjecture 3 is about the stability of the cold positions under a change of the finite set of jumps.
- **Eric Duchêne and Sylvain Gravier** (2009), *"Geometrical extensions of Wythoff's game"* (`https://doi.org/10.1016/j.disc.2007.12.089`) — Lemma 14 and Proposition 15; Discrete Mathematics 309 (2009), 3595-3608. Describes the cold positions of the game with h = 2 on the full board without extra jumps.
- **Urban Larsson** (2012), *"A generalized diagonal Wythoff Nim"* (`https://math.colgate.edu/~integers/mg2/mg2.pdf`) — Theorem 1; Integers 12 (2012). Adds the multiples of (1, 2) and (2, 1) as jumps to Wythoff's game and proves that the slopes of the cold positions do not converge. This is one instance of non-convergence under linear growth of the number of jumps.
- **Boon Suan Ho** (2026), *"Greedy queens and the golden ratio"* (`https://arxiv.org/abs/2609.31336`) — Theorem 1 and Lemma 6. A greedy placement of queens stays within a bounded distance of lines given by the golden ratio. Its rule also excludes antidiagonals, which no set of positive jumps expresses.
- **Urban Larsson** (2009), *"Restrictions of m-Wythoff Nim and p-complementary Beatty Sequences"* (`https://arxiv.org/abs/0901.4683`) — Theorem 2.1; Games of No Chance 4. Restricted games whose cold positions are given by p-complementary Beatty sequences, with exact differences.
- **Mirabel Hu, Daniel Sleator and William Tsin** (2024), *Wythoff's Nim with Finite Alterations* (https://arxiv.org/abs/2408.02851). Their Theorem 1 concerns finitely many prescribed outcomes and asymptotic agreement after translation. Its proof gives the strip at level zero for h = 1, no jumps and any finite set of deleted signed differences.
- **Urban Larsson** (2014), *Wythoff Nim Extensions and Splitting Sequences* (https://cs.uwaterloo.ca/journals/JIS/VOL17/Larsson/larsson5.pdf). For the symmetric (1,2) infinite family, splitting is stronger than failure of slope convergence.
- **Bastien Mignoty, Antoine Renard, Michel Rigo and Markus A. Whiteland** (2025), *Automatic proofs in combinatorial game theory* (https://doi.org/10.1007/s00182-025-00953-3). They prove statements about variants of Wythoff's game automatically once a finite automaton recognizes the candidate positions. The decision procedure here assumes no automaton. Their base-two game has the cold positions of the board here whose label counts have unbounded error, with more moves on the full board.
- **Antoine Renard and Michel Rigo** (2025), *Variants of Wythoff game with terminal positions or blocking maneuvers* (https://arxiv.org/abs/2512.11601). Their Corollary 19 bounds the distance from a line of golden-ratio slope when the terminal positions are those with x + y at most ℓ. After subtracting ℓ + 1 from both coordinates this is the board with h = 1, the differences of absolute value at most ℓ deleted and no jumps.
- **Jon Kay and Geremías Polanco** (2022), *Relaxed Wythoff has All Beatty Solutions* (https://arxiv.org/abs/2208.00041). Games with other rules whose cold positions are exact Beatty pairs.
- **Urban Larsson** (2012), *(1,2)-GDWN splits* (https://arxiv.org/abs/1206.4485). Splitting of the cold positions for (1,2)-GDWN, which adds all multiples of (1, 2) and (2, 1) to the classical game.
- **Raúl Sánchez Galán and Yijie Xu** (2026), *A remoteness formula for generalized Wythoff games* (https://arxiv.org/abs/2610.30427). Quotes the exact cold positions of the generalized Wythoff games and gives the length of play from every position. The game with removals that differ by at most one is the full board with h = 1 and the jumps |u − v| = 1, of slope 1 + √2.
- **Matthew Cook, Urban Larsson and Turlough Neary** (2016), *A cellular automaton for blocking queen games* (https://doi.org/10.1007/s11047-016-9581-2). Recalls Wythoff's formula for the cold positions of the classical game. That is the case h = 1, full board, no jumps, level zero of the strip, the occupancy and the decision statement.
- **Urban Larsson, Peter Hegarty and Aviezri S. Fraenkel** (2011), *Invariant and dual subtraction games resolving the Duchêne–Rigo conjecture* (https://doi.org/10.1016/j.tcs.2010.11.015). Recalls Wythoff's formula for the cold positions of the classical game. That is the case h = 1, full board, no jumps, level zero of the strip, the occupancy and the decision statement.
- **Urban Larsson** (2012), *Rational Heap Games* (https://arxiv.org/abs/1201.3350). Recalls Wythoff's formula for the cold positions of the classical game. That is the case h = 1, full board, no jumps, level zero of the strip, the occupancy and the decision statement.
- **Tanya Khovanova and Shuheng Niu** (2016), *m-Modular Wythoff* (https://arxiv.org/abs/1608.01025). Recalls Wythoff's formula for the cold positions of the classical game. That is the case h = 1, full board, no jumps, level zero of the strip, the occupancy and the decision statement.
- **F. Michel Dekking, Jeffrey Shallit and N. J. A. Sloane** (2020), *Queens in Exile: Non-attacking Queens on Infinite Chess Boards* (https://doi.org/10.37236/8905). Up to quarter turns about the origin, their greedy queens on a spiral are the points (X_n, Y_n) of the first quadrant. These points and their reflections (Y_n, X_n) are the cold positions with h = 1, no jumps and exactly the differences 0 and ±M_n kept, where M_n = Y_n − X_n. Theorem 16 and Corollary 21 keep these within a bounded distance of the line whose slope is the Tribonacci constant. Also recalls Wythoff's formula for the classical game.
- **Robbert Fokkink and Dan Rust** (2019), *A modification of Wythoff's Nim* (https://arxiv.org/abs/1904.08339). Recalls from Blass and Fraenkel that every level occupies every diagonal of the classical game, and recalls the generalized Wythoff games with removals that differ by less than a fixed number. With the smaller pile first, the cold positions of Splythoff Nim are the same points (X_n, Y_n) as for the greedy queens on a spiral, with bounded discrepancy quoted from Adamczewski.
- **Benoit Cloitre** (2026), *The Golden Sieve* (https://arxiv.org/abs/2602.17735). For the sieve on the numbers an + b with a at least 2 and 0 ≤ b < a, the shifted pairs of survivors and deletions are the cold positions with h = 1, no jumps and exactly the differences ±(δ_n − σ_n) kept. Theorem 4.6 gives the slope (a + √(a² + 4a))/2 and Lemma 4.4 leads to the bounded distance. Also recalls Wythoff's formula.
- **Urban Larsson, Indrajit Saha and Makoto Yokoo** (2024), *Subtraction games in more than one dimension* (https://doi.org/10.1016/j.tcs.2024.114775). Recalls the theorem of Larsson and Wästlund on Maharaja Nim, which is the strip for h = 1, the full board and the two knight jumps at level zero. Its own results concern finite sets of moves.
- **Lior Goldberg and Aviezri S. Fraenkel** (2018), *Patterns in the generalized Fibonacci word, applied to games* (https://doi.org/10.1016/j.disc.2018.03.003). By its abstract, studies when the cold positions of a game are preserved if they are a pair of complementary Beatty sequences. Nothing more is claimed for it.
- **Kahori Komaki, Ryohei Miyadera and Aoi Murakami** (2025), *A Variant of Wythoff's Game Defined by Hofstadter's G-Sequence* (https://arxiv.org/abs/2510.11767). After a shift by three in both coordinates its cold positions are those with h = 1, the differences of absolute value at most 2 deleted and no jumps. They stay within a bounded distance of the golden-ratio line.
- **Jon Asier Bárcena-Petisco, Luis Martínez, María Merino, Juan Manuel Montoya and Antonio Vera-López** (2025), *Fibonacci-like partitions and their associated piecewise-defined permutations* (https://arxiv.org/abs/2503.19696). Its pairs with v_n = 2⌊φn⌋ + n and u_n the increasing complement give one symmetric board with h = 1 and no jumps whose cold positions stay within a bounded distance of a line of slope 2φ.
- **Urban Larsson** (2011), *Blocking Wythoff Nim* (https://doi.org/10.37236/607). Recalls Wythoff's formula for the cold positions of the classical game. That is the case h = 1, full board, no jumps, level zero of the strip, the occupancy and the decision statement.
- **Urban Larsson** (2007), *2-pile Nim with a Restricted Number of Move-size Imitations* (https://arxiv.org/abs/0710.3632). Hegarty's appendix, equation (11), proves for every integer h at least 1 that the cold positions of (h,1)-Wythoff Nim stay within a bounded distance of the lines of slope (1 + √(1 + 4h²))/(2h) and its reciprocal. For h a power of two these are the cold blocks of the full board without jumps, so this is the strip there at level zero. By Proposition 1 the cold positions of (h,m)-Wythoff Nim are the cold blocks when all labels are kept on the differences divisible by m and none elsewhere, and Section 1.4.5 quotes linear bounds for them from a thesis of Hadad. Also recalls Wythoff's formula for the classical game.
- **Yanxi Li and Wen Wu** (2020), *Self-similarity of P-positions of (2n+1)-dimensional Wythoff's game* (https://arxiv.org/abs/2008.03503). Recalls Wythoff's formula for the cold positions of the classical game. That is the case h = 1, full board, no jumps, level zero of the strip, the occupancy and the decision statement.
- **Kai Hirokawa, Ryohei Miyadera, Yusuke Sakamoto and Koki Suetsugu** (2020), *Variant of Wythoff's Game-Corner Two Rooks* (https://doi.org/10.2197/ipsjjip.28.970). Recalls Wythoff's formula for the cold positions of the classical game. That is the case h = 1, full board, no jumps, level zero of the strip, the occupancy and the decision statement.

What this work adds is a criterion for bounded strips in terms of the slopes and the label counts alone. It
holds for every set of deleted labels that leaves both label counts unbounded, every finite set of jumps
and every Grundy value. The comparison covers works found in a search made in December 2026, which did not
cover print-only sources or unindexed manuscripts.

## Verification

```sh
lake exe cache get
lake build BoundedStripsWythoffGamesDeletedDiagonals BoundedStripsWythoffGamesDeletedDiagonals.Sanity Solution
lake env lean BoundedStripsWythoffGamesDeletedDiagonals/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/bounded-strips-wythoff-games-deleted-diagonals

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after the audit, with its Lean code unchanged, also carries its digest at the audit.
