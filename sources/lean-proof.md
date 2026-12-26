# How the Lean proof follows `proof.md`

The Lean proof takes the route of `proof.md`. No step is assumed: the package has no hypothesis from the
literature. The tables name, for every numbered statement and every separate argument of `proof.md`, the
library theorem that proves it. The word *replaced* marks a step for which Lean proves something else that
does the same work, and the row says what. All names are in the namespace
`BoundedStripsWythoffGamesDeletedDiagonals`, and `h = 2 ^ k` throughout.

## Vocabulary

- A triple `(i, j, c)` of `proof.md` is an element of `ℕ × ℕ × Fin (2 ^ k)`, and `LevelTriple L J g i j c`
  says that its label is allowed and its value is `g`.
- `SidePoints L J g p lab` describes level `g` when every row and every column of blocks has a level-`g`
  block. On the plus side `p .plus i` is the column of the level-`g` triple of row `i`, on the minus side
  `p .minus j` is the row of the level-`g` triple of column `j`, and `lab` gives the labels. The points
  of side `s` are the `i` with `i ≤ p s i`. Here `i` is the smaller coordinate `a`, and `p s i` is the
  larger coordinate `b`.
- The points are not listed as a sequence `p_n`. The index `n` of a point is `pointCount (p s) i`, the
  number of points of side `s` with smaller coordinate below `i`. This function is `A_s`, and
  `farCount (p s)` is `P_s`. Both take natural numbers. For real `t` the theorems use `⌈t⌉`, which gives
  the same count.
- The lemmas of the module `Level` are about the plus side. They are applied to the minus side through the
  transposed board and jump set (`sideBoard`, `sideJumps`, `sideValue`).

## Sections 0 and 1: identities, blocks, truncation

| `proof.md` | Lean | Remarks |
|---|---|---|
| (0.1), `α_s + β_{-s} = 1` | `alpha_add` | stated with `α_{-s} / λ_{-s}` for `β_{-s}` |
| (0.1), `0 < α_s < 1` | `alpha_pos`, `alpha_lt_one` | |
| (0.1), the other two identities | `mu_mul` | replaced: `μ_s (λ_s - 1) = α_s` is used directly |
| Transposition | `BlockSystem.transpose`, `jumpCount_transpose`, `exists_finset_sideJumps`, `plusLabels_sideBoard` | the block system passes to the transposed board and jumps; `M` and, for finite `J`, the size of `J` are kept; `Q_s` is the plus count of the board seen from side `s` |
| Lemma 1 | `xor_reach`, `xor_cancel_right`, `xor_cancel_left`, `xorLabel` | smaller labels are reached; the label itself is not reached; the definition `xorLabel` contains the bound `< h` |
| Proposition 2(a) | `BlockStep.value_ne` | values differ along every step of the recurrence; a smaller label in the same block is one kind of step |
| Proposition 2(b) | `grundy_eq_blockValue` | the function `v` is `blockValue`, with the recursion equation `blockValue_eq` |
| Consequences: level blocks and occupied labels as triples | `levelBlock_iff`, `occupies_iff` | |
| Lemma 3 | `blockValue_congr`, `levelTriple_congr`, `levelBlock_congr`, `sideBlock_congr` | for any two jump sets with the same pairs up to `T`; `mem_truncate_iff` applies this to `truncate J T` |

## Section 2: level sets

| `proof.md` | Lean | Remarks |
|---|---|---|
| Lemma 4, at most one triple | `blockSystem_blockValue` (fields `row`, `col`, `diag`) | for all values at once |
| Lemma 4, at most `g` triples of smaller value | `card_le_of_rel` | replaced: the triples are counted by their values inside the proofs of Lemmas 6(a), 7 and 8 |
| Lemma 5 | `blockSystem_blockValue` (field `reason`) | a value `g` below the value of an allowed triple is found at one of the five places of the recurrence; case (V) is the case that the value is below `g` |
| Lemma 6(a) | `plusLabels_le_of_empty_row` | with `n = T - i`, and any finite set that contains the pairs of `J` with both entries at most `T` |
| Lemma 6(b) | `meetsAllLines_of_finite` | existence; uniqueness is Lemma 4 |
| Lemma 6(c) | `meetsAllLines_of` | replaced: it is enough that for each side `s` and each `i` some natural `n` has `g + (h + 1) i + M(i + n) < Q_s(n)`; this is verified inside `general_error_forward` |
| Points, their labels and indices | `exists_sidePoints`, `SidePoints.sideBlock_iff`, `pointCount_lt`, `index_inj`, `exists_index` | with infinitely many points every natural number is an index |

## Section 3: the rank theorem

`B = g + |J|`, and `J` is finite.

| `proof.md` | Lean | Remarks |
|---|---|---|
| Lemma 7 | `card_grow_le`, `card_straddle_le` | the first is the count of the rows at which `N` can grow |
| Lemma 8 | `card_passed_le`, `plusLabels_le` | |
| Lemma 9, the lower bound for a sum | `sq_card_le_sum` | `q² ≤ 2h Σ + h q` when no value is taken more than `h` times |
| Lemma 9, columns | `card_columns_le` | multiplied by `2h + 1` |
| Lemma 9, rows | `SidePoints.rows_ge` | multiplied by `2h + 1`; both sides |
| Lemma 9, infinitely many points | `SidePoints.exists_point_ge` | both sides |
| Lemma 10 | `SidePoints.fill_le` | `K` is `fillBound k B` |
| Theorem 11, the split of the points into four kinds | `SidePoints.pointCount_le` | one lemma serves both parts of the theorem |
| Theorem 11(1) | `SidePoints.occupied`, `occupancy` | existence on one side; exactly one block for each allowed label |
| Theorem 11(1), `#{n : d_n < x} = Q_s(x)` | `SidePoints.exists_points_finset`, `labelCount_ceil` | at natural `x`, and `Q_s(x) = Q_s(⌈x⌉)` for real `x` |
| Theorem 11(2) | `SidePoints.rank`, `le_rankBound`, `SidePoints.rank_abs` | both one-sided bounds, and the bound for the absolute value; `R₀` is `rankBound k B` |
| Theorem 11, `R₀ ≤ c_h (1 + B)` | `rankBound_le` | `c_h` is `rankConst k` |

## Section 4: the forward estimate

| `proof.md` | Lean | Remarks |
|---|---|---|
| Lemma 12 | `SidePoints.complement` | at natural numbers `t`: the sum lies between `t` and `t + h` |
| Theorem 13, Step 1 | `farCount_estimate` | for one side and natural `t`; the theorem is about a map and four numbers, with the bounds of `proof.md` as hypotheses, and is applied inside `SidePoints.forward` |
| Theorem 13, Step 2 | `contraction` | for a finite family; here both signs and the integers up to `T` |
| Theorem 13, Step 3 | `SidePoints.forward`, `forward_finite` | the constant is `forwardConst k lam`, the `C` of `proof.md` |
| Corollary 14 | `forward_estimate` | `ncard_truncate` says that the truncated set has `M(b)` elements |
| Part 3(a) | `bounded_error_forward` | |
| (4.1) | `position_block_estimate` | replaced: the bound is `h λ` in place of `(h - 1) λ`, for every `λ > 1` |

## Section 5: the exact criterion

| `proof.md` | Lean | Remarks |
|---|---|---|
| Theorem 15, the two comparisons | `SidePoints.labelCount_near_pointCount`, `SidePoints.labelCount_near_farCount` | replaced by sharper bounds: `K₀ / (λ_s - 1) + 1` in place of `2 K₀ / (λ_s - 1) + 1` |
| Theorem 15 | `exact_criterion_lower` | with the constant of `proof.md` |
| Lemma 16, `C_s(t) = Ψ_s(t) + Ψ_{-s}(t / λ_{-s})` | `balance_eq` | `C_s` is `balance`, `Ψ_s` is `psiFun` |
| Lemma 16, (5.1) and its iteration | `psiFun_step`, `psiFun_iterate` | |
| Lemma 16, (5.2) | `psiFun_lipschitz` | with `λ_s` in place of `λ_max` |
| Lemma 16, the constant `κ` | `exists_linear_le_pow` | replaced: `n + 1 ≤ ε r ^ n + C` for all `n`, with no logarithm |
| Lemma 16, (QL) | `exists_nearly_linear` | some constant `c₂ ≥ 1` that depends only on `h` and the slopes; its value is not given |
| Theorem 17, Step 1 | `farCount_near` | at natural `t`; the proof compares `(λ - 1)(b - t)` with `z + (λ - 1) z'` |
| Theorem 17, Steps 2 and 3 | `contraction`, `SidePoints.sufficiency` | the supremum `H` runs over the integers up to the smaller coordinate `a` |
| Theorem 17 | `exact_criterion_upper` | replaced: one constant `C'` for given `h` and slopes; its value is not given |
| Part 3(c) | `exact_criterion`, `exact_criterion_independent` | |

## Section 6: the even board

| `proof.md` | Lean | Remarks |
|---|---|---|
| The partition of the positive integers | `evenExp_two_mul` | doubling changes the parity of the exponent |
| Theorem 18(1) | `evenBoard_cold`, `sideBlock_evenBoard`, `meetsAllLines_evenBoard` | through the kernel test `cold_iff`; that a row or column has only one cold position is Lemma 4 |
| Theorem 18(2), `μ_s = 2/3` | `mu_two` | with `mu_mul` this gives `α_s = 2/3` too |
| Theorem 18(2), the counts | `labelCount_evenBoard_rec`, `exists_evenBoard_error` | replaced: `Q_s(4D + 2) = Q_s(D + 1) + 2D + 1` gives, for every `n`, a positive integer where the error is `(n + 1) / 3`; the formula for that integer is not stated |
| Theorem 18(2), `Q_s(D) → ∞` | `labelsUnbounded_evenBoard` | |
| Part 3(b) | `bounded_error_converse_fails` | |
| The remark `Γ ≤ 4` | `gamma_evenBoard_le` | |

## Section 7: sublinear and general errors

`U_s` is `countDev`. In place of the function `φ` of the setting S(φ), Lemma 19(a), (b) and (c) have a
number `f` that bounds the errors `|b - λ_s a|` of the points with `a < t`.

| `proof.md` | Lean | Remarks |
|---|---|---|
| Lemma 19(a) | `farCount_near_pointCount` | with the sharper bound `f + 1` |
| Lemma 19(b), (c) | `SidePoints.countDev_add`, `SidePoints.countDev_step` | with the sharper bounds `f + h + 2` and `2f + 2h + 4` |
| Lemma 19(d) | `countDev_iterate`, `countDev_linear`, `countDev_le_of_sum` | replaced: the iterated sum for every number of steps, then one bound for steps of at most linear growth (part 4) and one under condition (G) (part 5) |
| Lemma 19(e) | `countError_at_point` | |
| Lemma 19(f), a point in each interval | `exists_point_in_interval` | |
| Lemma 19(f) | `countError_le_of_dev` | with the explicit bound `3 W + (2 + 3 μ_s) f` |
| Theorem 20, (⇒) | `blocksSublinear_of` | |
| Theorem 20, (⇐) | `SidePoints.exists_sublinear`, `countError_isLittleO_of` | |
| Part 4 | `sublinear_error_iff` | |
| (7.1) | `IsErrorFunction.doubling`, `IsErrorFunction.of_linear` | |
| Theorem 21(a) | `general_error_forward` | |
| Theorem 21(b), infinitely many points for any `J` | `SidePoints.exists_point_ge_any` | |
| Theorem 21(b), the same index in the truncated game | `SidePoints.eq_of_truncate`, `SidePoints.rank_any` | the rank bound at a point with larger coordinate `b`, with `M(b)` in place of the size of `J` |
| Theorem 21(b) | `countError_isBigO_of_dev`, `general_error_converse` | |
| Theorem 21(c) | `power_error_admissible` | for every `Λ > 1` |
| Theorem 21(d) | `general_error_converse_fails` | |

## Section 8: the full board

| `proof.md` | Lean | Remarks |
|---|---|---|
| `Q_s(D) = h D` for integers `D ≥ 0` | `labelCount_fullBoard` | for real `x`, with `h ⌈x⌉₊`; for natural `D` this is `h D` |
| Lemma 22, the slopes and `Δ = 0` | `full_board_slopes`, `fullSlope_root`, `mu_fullSlope` | |
| Lemma 22, `λ` is irrational | `slopeForm_ne_zero`, `one_le_slope_form` | replaced: for integers `A`, `B`, not both `0`, `h A² + A B - h B² ≠ 0`, and so the absolute value of `A + B λ` is at least `1 / (h m)`, where `m` is the sum of the absolute values of `A` and `B` |
| Lemma 22, `λ - 1 > 1 / (2h)` | `half_lt_fullSlope` | |
| Corollary 14 on the full board | `forward_fullBoard` | |
| Theorem 23(a) | `nearLines_of_bounded` | |
| Theorem 23(b) | `slopesConverge_of_sublinear` | |
| Theorem 23, choice of the row | `SidePoints.exists_strict_row` | |
| Theorem 23, one stage and the Claim | `exists_stage` | the new vectors are `stageVectors` and their transposes, the width `w` is `stageWidth` |
| Theorem 23, the limit and the allowance | `exists_limit_set` | one symmetric `J` with `M ≤ f` |
| Theorem 23(c) | `full_board_bounded_violation` | |
| Theorem 23(d) | `exists_slope_gap`, `full_board_slopes_violation` | one gap `κ > 0` for all levels `g`; its value is not stated |
| Part 6 | `full_board_bounded_iff`, `full_board_slopes_iff` | |

## Section 8: decidability

`proof.md` first decides whether the formula is eventually true on a side, and otherwise searches a finite
square. The Lean proof replaces this by one bounded search and proves that the bound is large enough.

| `proof.md` | Lean | Remarks |
|---|---|---|
| Reduction to atoms | `clear_denominators`, `holds_le_iff`, `holds_lt_iff` | `≤` and `<` both stay as atoms, with integer coefficients |
| Every position of value `g` is near a line | `block_near`, `position_near` | with bounds in natural numbers |
| Beyond a threshold an atom has a constant truth value on each side | `sign_beyond`, `same_truth_beyond`, `atom_same`, `holds_same` | for points within `c` of the line; then for whole formulas |
| There are positions of value `g` beyond the threshold | `exists_position_beyond` | on each side, with an upper bound for the coordinates |
| The case distinction on eventual truth values | `exists_small_solution` | replaced: a formula that holds at some position of value `g` holds at one with both coordinates at most `searchBound` |
| Computing the Grundy values | `primrec_codeValue` | on the full board, primitive recursive in `k`, the list for `J` and the code of the position |
| Testing the formula | `foldl_word`, `evalWord_word`, `primrec_evalWord` | from the word of the formula |
| Theorem 24 | `primrec_searchBound`, `primrecPred_found`, `level_formula_decidable` | |

## Section 8: the example of part 8

For natural `D`, `labelCount_halfBoard_plus` says that `2 Q_+(D) = D + (D mod 2)`, which is
`Q_+(D) = ⌈D/2⌉`, and `labelCount_halfBoard_minus` says that `Q_-(D) = D`. The densities and the bound
for `Δ` are proved in `half_board_example`. The intermediate values of `Λ` and `α_s` in `proof.md` are
not stated separately.

## Section 9

`wythoff_strip_theorem` puts the 20 part theorems together.
