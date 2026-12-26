# Formalization Status (`BoundedStripsWythoffGamesDeletedDiagonals`)

**Remaining barriers: 0. No compared theorem has an external hypothesis.**

All 21 compared theorems are proved in Lean 4 without `sorry` and without `native_decide`. They use only
the axioms `propext`, `Classical.choice` and `Quot.sound`. The table names the modules with the last steps of
each proof.

| # | Compared theorem | Status | Modules |
|---|---|---|---|
| 1 | `forward_estimate` | proved | `Forward` |
| 2 | `occupancy` | proved | `Rank` |
| 3 | `bounded_error_forward` | proved | `Forward` |
| 4 | `bounded_error_converse_fails` | proved | `EvenBoard`, `EvenCount` |
| 5 | `exact_criterion` | proved | `NearlyLinear`, `Sufficiency`, `Necessity` |
| 6 | `exact_criterion_upper` | proved | `NearlyLinear`, `Sufficiency` |
| 7 | `exact_criterion_lower` | proved | `Necessity` |
| 8 | `exact_criterion_independent` | proved | `Sufficiency` |
| 9 | `sublinear_error_iff` | proved | `ErrorForward`, `ErrorConverse` |
| 10 | `general_error_forward` | proved | `ErrorForward` |
| 11 | `general_error_converse` | proved | `Deviation`, `ErrorConverse` |
| 12 | `power_error_admissible` | proved | `PowerError` |
| 13 | `general_error_converse_fails` | proved | `EvenCount` |
| 14 | `full_board_slopes` | proved | `FullSlopes` |
| 15 | `full_board_bounded_iff` | proved | `FullBoard` |
| 16 | `full_board_slopes_iff` | proved | `FullBoard` |
| 17 | `full_board_bounded_violation` | proved | `Stage`, `FullBoard` |
| 18 | `full_board_slopes_violation` | proved | `Stage`, `FullBoard` |
| 19 | `level_formula_decidable` | proved | `GrundyPrimrec`, `WordEval`, `SmallModel`, `Decidable` |
| 20 | `half_board_example` | proved | `HalfBoard` |
| 21 | `wythoff_strip_theorem` | proved | `Main` |

## Outside the compared statements

- The constant of `exact_criterion_upper` depends only on `h` and the two slopes. It is proved to exist, and
  its value is not given.
- `level_formula_decidable` says that a computable function exists. The library proves that its search is
  primitive recursive, and it has no bound for the running time.
