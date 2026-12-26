/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BoundedStripsWythoffGamesDeletedDiagonals.Main
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Tests of the definitions and witnesses for the hypotheses

Section 1 gives, for each compared theorem with hypotheses, an example that satisfies all of them
together. Section 2 does the same for hypotheses that stand inside a conclusion. Section 3 tests
every definition with one case that holds and one that fails.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals.Sanity

open BoundedStripsWythoffGamesDeletedDiagonals
open Filter Asymptotics

/-! ## 1. Examples satisfying the hypotheses of the compared theorems -/

/-- The block `(1, 2)` of `evenBoard` with slopes `2` satisfies the hypotheses of part 1. -/
theorem forward_estimate_nonvacuous :
    ∃ (k : ℕ), ∃ (L : Board k), ∃ (_ : LabelsUnbounded L), ∃ (J : JumpSet), ∃ (lam : Side → ℝ),
      ∃ (_ : ∀ s, 1 < lam s), ∃ (g : ℕ), ∃ (s : Side), ∃ (a b : ℕ), ∃ (_ : SideBlock L J g s a b),
        True :=
  ⟨0, evenBoard, labelsUnbounded_evenBoard, ∅, fun _ => 2, fun _ => one_lt_two, 0, .plus, 1, 2,
    (sideBlock_evenBoard _ _ _).2 ⟨rfl, evenExp_odd 0⟩, trivial⟩

/-- The label `(1, 0)` of `evenBoard`, with one extra jump, satisfies the hypotheses of part 2. -/
theorem occupancy_nonvacuous :
    ∃ (k : ℕ), ∃ (L : Board k), ∃ (_ : LabelsUnbounded L), ∃ (J : JumpSet), ∃ (_ : J.Finite),
      ∃ (_ : ℕ), ∃ (e : ℤ), ∃ (c : Fin (2 ^ k)), ∃ (_ : c ∈ L e), True :=
  ⟨0, evenBoard, labelsUnbounded_evenBoard, {(1, 2)}, Set.finite_singleton _, 3, 1, 0,
    by simp [evenBoard], trivial⟩

/-- The standing assumption holds on every full board. -/
theorem labelsUnbounded_fullBoard (k : ℕ) : LabelsUnbounded (fullBoard k) :=
  labelsUnbounded_of _ fun _ n => ⟨n, le_rfl, ⟨⟨0, Nat.two_pow_pos k⟩, Finset.mem_univ _⟩⟩

/-- On the full board with its own slopes the counting error is `0`, hence `O(F)` for all `F`. -/
theorem countError_fullBoard_isBigO (k : ℕ) (F : ℕ → ℝ) (s : Side) :
    countError (fullBoard k) (fun _ => fullSlope k) s =O[atTop] F := by
  have h : countError (fullBoard k) (fun _ => fullSlope k) s = fun _ => 0 :=
    funext (countError_fullBoard k s)
  rw [h]
  exact isBigO_zero _ _

/-- The full board with `h = 2` and its own slopes satisfies the hypotheses of part 3(a). -/
theorem bounded_error_forward_nonvacuous :
    ∃ (k : ℕ), ∃ (L : Board k), ∃ (_ : LabelsUnbounded L), ∃ (J : JumpSet), ∃ (_ : J.Finite),
      ∃ (lam : Side → ℝ), ∃ (_ : ∀ s, 1 < lam s), ∃ (_ : ℕ),
      ∃ (_ : ∀ s, countError L lam s =O[atTop] (fun _ : ℕ => (1 : ℝ))), True :=
  ⟨1, fullBoard 1, labelsUnbounded_fullBoard 1, {(1, 2)}, Set.finite_singleton _,
    fun _ => fullSlope 1, fun _ => (fullSlope_root 1).2, 0,
    fun s => countError_fullBoard_isBigO 1 _ s, trivial⟩

/-- `evenBoard` with one extra jump satisfies the hypotheses of the criterion in part 3(c). -/
theorem exact_criterion_nonvacuous :
    ∃ (k : ℕ), ∃ (L : Board k), ∃ (_ : LabelsUnbounded L), ∃ (J : JumpSet), ∃ (_ : J.Finite),
      ∃ (lam : Side → ℝ), ∃ (_ : ∀ s, 1 < lam s), ∃ (_ : ℕ), True :=
  ⟨0, evenBoard, labelsUnbounded_evenBoard, {(1, 2)}, Set.finite_singleton _, fun _ => 2,
    fun _ => one_lt_two, 0, trivial⟩

/-- Slopes `2` satisfy the hypothesis of the quantitative sufficiency in part 3(c). -/
theorem exact_criterion_upper_nonvacuous :
    ∃ (_ : ℕ), ∃ (lam : Side → ℝ), ∃ (_ : ∀ s, 1 < lam s), True :=
  ⟨0, fun _ => 2, fun _ => one_lt_two, trivial⟩

/-- On `evenBoard` with slopes `2` the bound `K₀ = 0` holds for all level-`0` blocks. -/
theorem exact_criterion_lower_nonvacuous :
    ∃ (k : ℕ), ∃ (L : Board k), ∃ (_ : LabelsUnbounded L), ∃ (J : JumpSet), ∃ (_ : J.Finite),
      ∃ (lam : Side → ℝ), ∃ (_ : ∀ s, 1 < lam s), ∃ (g : ℕ), ∃ (K₀ : ℝ),
      ∃ (_ : ∀ s a b, SideBlock L J g s a b → |(b : ℝ) - lam s * (a : ℝ)| ≤ K₀), True :=
  ⟨0, evenBoard, labelsUnbounded_evenBoard, ∅, Set.finite_empty, fun _ => 2, fun _ => one_lt_two,
    0, 0, fun s a b h => by simp [((sideBlock_evenBoard s a b).1 h).1], trivial⟩

/-- Two different finite jump sets and two different levels, for the independence statement. -/
theorem exact_criterion_independent_nonvacuous :
    ∃ (k : ℕ), ∃ (L : Board k), ∃ (_ : LabelsUnbounded L), ∃ (lam : Side → ℝ),
      ∃ (_ : ∀ s, 1 < lam s), ∃ (J J' : JumpSet), ∃ (_ : J.Finite), ∃ (_ : J'.Finite),
      ∃ (_ : ℕ), ∃ (_ : ℕ), True :=
  ⟨0, evenBoard, labelsUnbounded_evenBoard, fun _ => 2, fun _ => one_lt_two, ∅, {(1, 2)},
    Set.finite_empty, Set.finite_singleton _, 0, 1, trivial⟩

/-- `evenBoard` with one extra jump satisfies the hypotheses of part 4. -/
theorem sublinear_error_iff_nonvacuous :
    ∃ (k : ℕ), ∃ (L : Board k), ∃ (_ : LabelsUnbounded L), ∃ (J : JumpSet), ∃ (_ : J.Finite),
      ∃ (lam : Side → ℝ), ∃ (_ : ∀ s, 1 < lam s), ∃ (_ : ℕ), True :=
  exact_criterion_nonvacuous

/-- With no jumps, `M = 0` is `O(F)` for every `F`. -/
theorem jumpCount_empty_isBigO (F : ℕ → ℝ) :
    (fun T : ℕ => (jumpCount ∅ (T : ℝ) : ℝ)) =O[atTop] F := by
  simp only [jumpCount, Set.mem_empty_iff_false, false_and, Set.ofPred_false, Set.ncard_empty,
    Nat.cast_zero]
  exact isBigO_zero _ _

/-- The error function `max(1, T) ^ (1/2)` satisfies the conditions of both halves of part 5. -/
theorem sqrt_error_admissible (Lam : ℝ) (h : 1 < Lam) :
    IsErrorFunction (fun T : ℕ => max 1 (T : ℝ) ^ (1 / 2 : ℝ)) ∧
      SumCondition (fun T : ℕ => max 1 (T : ℝ) ^ (1 / 2 : ℝ)) Lam :=
  power_error_admissible _ (by norm_num) (by norm_num) Lam h

/-- The full board with `F(T) = max(1, T) ^ (1/2)`, for the forward implication of part 5. -/
theorem general_error_forward_nonvacuous :
    ∃ (k : ℕ), ∃ (L : Board k), ∃ (_ : LabelsUnbounded L), ∃ (J : JumpSet),
      ∃ (lam : Side → ℝ), ∃ (_ : ∀ s, 1 < lam s), ∃ (_ : ℕ), ∃ (F : ℕ → ℝ),
      ∃ (_ : IsErrorFunction F),
      ∃ (_ : (fun T : ℕ => (jumpCount J (T : ℝ) : ℝ)) =O[atTop] F),
      ∃ (_ : ∀ s, countError L lam s =O[atTop] F), True :=
  ⟨1, fullBoard 1, labelsUnbounded_fullBoard 1, ∅, fun _ => fullSlope 1,
    fun _ => (fullSlope_root 1).2, 0, _, (sqrt_error_admissible 2 one_lt_two).1,
    jumpCount_empty_isBigO _, fun s => countError_fullBoard_isBigO 1 _ s, trivial⟩

/-- `evenBoard` with `F(T) = max(1, T) ^ (1/2)`, for the reverse implication of part 5. -/
theorem general_error_converse_nonvacuous :
    ∃ (k : ℕ), ∃ (L : Board k), ∃ (_ : LabelsUnbounded L), ∃ (J : JumpSet),
      ∃ (lam : Side → ℝ), ∃ (_ : ∀ s, 1 < lam s), ∃ (g : ℕ), ∃ (F : ℕ → ℝ),
      ∃ (_ : IsErrorFunction F), ∃ (_ : SumCondition F (slopeProduct lam)),
      ∃ (_ : (fun T : ℕ => (jumpCount J (T : ℝ) : ℝ)) =O[atTop] F),
      ∃ (_ : MeetsAllLines L J g), ∃ (_ : BlocksWithin L J g lam F), ∃ (_ : Side), True :=
  have h : 1 < slopeProduct (fun _ => 2) := by norm_num [slopeProduct]
  ⟨0, evenBoard, labelsUnbounded_evenBoard, ∅, fun _ => 2, fun _ => one_lt_two, 0, _,
    (sqrt_error_admissible _ h).1, (sqrt_error_admissible _ h).2, jumpCount_empty_isBigO _,
    meetsAllLines_evenBoard,
    ⟨0, fun s a b hb => by simp [((sideBlock_evenBoard s a b).1 hb).1]⟩, .plus, trivial⟩

/-- Numbers satisfying the hypotheses of the example in part 5. -/
theorem power_error_admissible_nonvacuous :
    ∃ (c : ℝ), ∃ (_ : 0 < c), ∃ (_ : c < 1), ∃ (Lam : ℝ), ∃ (_ : 1 < Lam), True :=
  ⟨1 / 2, by norm_num, by norm_num, 2, one_lt_two, trivial⟩

/-- A nondecreasing function, for the first equivalence in part 6. -/
theorem full_board_bounded_iff_nonvacuous :
    ∃ (_ : ℕ), ∃ (f : ℕ → ℕ), ∃ (_ : Monotone f), True :=
  ⟨0, id, monotone_id, trivial⟩

/-- A nondecreasing function, for the second equivalence in part 6. -/
theorem full_board_slopes_iff_nonvacuous :
    ∃ (_ : ℕ), ∃ (f : ℕ → ℕ), ∃ (_ : Monotone f), True :=
  ⟨0, id, monotone_id, trivial⟩

/-- The identity is nondecreasing and unbounded. -/
theorem full_board_bounded_violation_nonvacuous :
    ∃ (_ : ℕ), ∃ (f : ℕ → ℕ), ∃ (_ : Monotone f), ∃ (_ : ¬ ∃ K : ℕ, ∀ R, f R ≤ K), True :=
  ⟨0, id, monotone_id, fun ⟨K, hK⟩ => absurd (hK (K + 1)) (by simp), trivial⟩

/-- The identity is nondecreasing and not `o(R)`. -/
theorem full_board_slopes_violation_nonvacuous :
    ∃ (_ : ℕ), ∃ (f : ℕ → ℕ), ∃ (_ : Monotone f),
      ∃ (_ : ¬ (fun R : ℕ => (f R : ℝ)) =o[atTop] (fun R : ℕ => (R : ℝ))), True := by
  refine ⟨0, id, monotone_id, fun h => ?_, trivial⟩
  obtain ⟨n, hn, h1⟩ := ((h.def (by norm_num : (0 : ℝ) < 1 / 2)).and
    (eventually_ge_atTop 1)).exists
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  simp only [id, Real.norm_natCast] at hn
  linarith

/-! ## 2. Examples for hypotheses inside conclusions -/

/-- `Γ` is finite on every full board with its own slopes. -/
theorem gamma_fullBoard_lt_top (k : ℕ) : gamma (fullBoard k) (fun _ => fullSlope k) < ⊤ :=
  (gamma_fullBoard_le k).trans_lt ENNReal.ofReal_lt_top

/-- The hypotheses inside the quantitative sufficiency of part 3(c), all together. -/
theorem exact_criterion_upper_inner :
    ∃ (k : ℕ) (lam : Side → ℝ) (L : Board k) (J : JumpSet) (g : ℕ) (s : Side) (a b : ℕ),
      (∀ s, 1 < lam s) ∧ LabelsUnbounded L ∧ gamma L lam < ⊤ ∧ J.Finite ∧ SideBlock L J g s a b :=
  ⟨0, fun _ => fullSlope 0, fullBoard 0, ∅, 0, .plus, 0, 0, fun _ => (fullSlope_root 0).2,
    labelsUnbounded_fullBoard 0, gamma_fullBoard_lt_top 0, Set.finite_empty, le_rfl,
    (levelBlock_zero_iff _ _ _ _ _).2 ⟨present_fullBoard 0 _, grundy_origin _ _⟩⟩

/-- A nonempty symmetric jump set with `M ≤ f` for the unbounded function `f(R) = 2 R`, as in the
quantifier over `J` in part 6. -/
theorem jumpsBelow_example :
    JumpsBelow {(1, 1)} (fun R => 2 * R) ∧ JumpsSymmetric {(1, 1)} := by
  constructor
  · intro R
    rcases Nat.eq_zero_or_pos R with h | h
    · have : {w : ℕ+ × ℕ+ | w ∈ ({(1, 1)} : Set (ℕ+ × ℕ+)) ∧
          max ((w.1 : ℕ) : ℝ) ((w.2 : ℕ) : ℝ) ≤ (R : ℝ)} = ∅ := by
        ext w
        simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl, h2⟩
        rw [h] at h2
        norm_num at h2
      rw [jumpCount, this, Set.ncard_empty]
      exact Nat.zero_le _
    · refine (Set.ncard_le_ncard (t := {(1, 1)}) (fun w hw => hw.1)
        (Set.finite_singleton _)).trans ?_
      rw [Set.ncard_singleton]
      change 1 ≤ 2 * R
      omega
  · intro u v h
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩

/-! ## 3. Tests of the definitions -/

theorem fullBoard_holds :
    (0 : Fin (2 ^ 1)) ∈ fullBoard 1 (-3) ∧ (1 : Fin (2 ^ 1)) ∈ fullBoard 1 5 :=
  ⟨Finset.mem_univ _, Finset.mem_univ _⟩

theorem fullBoard_fails : fullBoard 0 2 ≠ (∅ : Finset (Fin (2 ^ 0))) :=
  Finset.univ_nonempty.ne_empty

/-- For `h = 2` the position `(2, 5)` lies in block `(1, 2)` with label `0 XOR 1 = 1`. -/
theorem present_holds : Present (k := 1) (fun e => if e = 1 then {1} else ∅) (2, 5) :=
  ⟨1, by decide, by decide⟩

/-- On the same board the position `(2, 4)` has label `0`, which is not allowed. -/
theorem present_fails : ¬ Present (k := 1) (fun e => if e = 1 then {1} else ∅) (2, 4) := by
  unfold Present
  decide

/-- For `h = 1` a board is `ℕ × ℕ` with entire signed diagonals deleted. -/
theorem present_of_side_one (L : Board 0) (x y : ℕ) :
    Present L (x, y) ↔ (L ((y : ℤ) - (x : ℤ))).Nonempty :=
  present_zero_iff L x y

/-- For `h = 2` the diagonal move subtracts `(2, 2)`, and the jump `(1, 2)` subtracts `(2, 4)`. -/
theorem move_holds :
    Move (fullBoard 1) ∅ (3, 2) (1, 0) ∧ Move (fullBoard 1) {(1, 2)} (3, 4) (1, 0) :=
  ⟨⟨present_fullBoard 1 _, Or.inr (Or.inr (Or.inl ⟨1, one_pos, rfl, rfl⟩))⟩,
    ⟨present_fullBoard 1 _, Or.inr (Or.inr (Or.inr ⟨(1, 2), rfl, rfl, rfl⟩))⟩⟩

/-- For `h = 2` the vector `(1, 1)` cannot be subtracted. -/
theorem move_fails : ¬ Move (fullBoard 1) ∅ (1, 1) (0, 0) := by
  rintro ⟨-, h | h | ⟨u, hu, h1, -⟩ | ⟨w, hw, -⟩⟩
  · exact absurd h.2 (by decide)
  · exact absurd h.1 (by decide)
  · simp only [pow_one] at h1
    omega
  · exact absurd hw (Set.notMem_empty w)

/-- A move needs a present destination: `(0, 2)` is deleted on `evenBoard`. -/
theorem move_fails_absent : ¬ Move evenBoard ∅ (0, 3) (0, 2) := fun h => by
  have h1 := (present_evenBoard 0 2).1 h.1
  exact (evenExp_two_mul one_pos).1 (by simpa using h1) (evenExp_odd 0)

theorem mex_holds : mex {0, 1, 3} = 2 :=
  mex_eq (by simp) (fun m hm => by interval_cases m <;> simp)

theorem mex_fails : mex {0, 1, 3} ≠ 3 := by
  rw [mex_holds]
  decide

/-- With `h = 2` the position `(1, 1)` is cold: its followers `(0, 1)` and `(1, 0)` have value
`1`. -/
theorem grundy_holds : grundy (fullBoard 1) ∅ (1, 1) = 0 := by
  have h0 : grundy (fullBoard 1) ∅ (0, 0) = 0 := grundy_origin _ _
  refine grundy_eq_of (fun q hq h => ?_) (fun m hm => absurd hm (Nat.not_lt_zero m))
  obtain ⟨x, y⟩ := q
  have hm : ¬ Move (fullBoard 1) ∅ (1, 1) (0, 0) := move_fails
  rcases hq with ⟨-, h' | h' | ⟨u, hu, h1, -⟩ | ⟨w, hw, -⟩⟩
  · simp only at h'
    obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 1 := by omega
    exact absurd ((fullBoard_line_unique (h.trans h0.symm)).1 rfl) (by decide)
  · simp only at h'
    obtain ⟨rfl, rfl⟩ : x = 1 ∧ y = 0 := by omega
    exact absurd ((fullBoard_line_unique (h.trans h0.symm)).2 rfl) (by decide)
  · simp only [pow_one] at h1
    omega
  · exact absurd hw (Set.notMem_empty w)

/-- With the extra jump `(1, 2)` the position `(1, 2)` reaches `(0, 0)`, so it is not cold. -/
theorem grundy_fails : grundy (fullBoard 0) {(1, 2)} (1, 2) ≠ 0 := by
  have h : Move (fullBoard 0) {(1, 2)} (1, 2) (0, 0) :=
    ⟨present_fullBoard 0 _, Or.inr (Or.inr (Or.inr ⟨(1, 2), rfl, rfl, rfl⟩))⟩
  exact fun h' => h.grundy_ne ((grundy_origin _ _).trans h'.symm)

theorem levelPosition_holds : LevelPosition evenBoard ∅ 0 (3, 6) :=
  (evenBoard_cold _).2 (Or.inr (Or.inl ⟨by decide, evenExp_odd 1, rfl⟩))

theorem levelPosition_fails : ¬ LevelPosition evenBoard ∅ 0 (3, 4) := fun h => by
  rcases (evenBoard_cold _).1 h with h | h | h <;> simp only at h <;> omega

theorem levelBlock_holds : LevelBlock (fullBoard 1) ∅ 0 0 0 :=
  ⟨1, 1, by decide, by decide, present_fullBoard 1 _, grundy_holds⟩

theorem levelBlock_fails : ¬ LevelBlock evenBoard ∅ 0 3 4 := fun h =>
  levelPosition_fails ((levelBlock_zero_iff _ _ _ _ _).1 h)

theorem side_opp_holds : Side.opp .plus = .minus ∧ Side.opp .minus = .plus := ⟨rfl, rfl⟩

theorem side_opp_fails (s : Side) : Side.opp s ≠ s := by
  cases s <;> simp [Side.opp]

theorem side_signed_holds : Side.signed .plus 3 = 3 ∧ Side.signed .minus 3 = -3 := ⟨rfl, rfl⟩

theorem side_signed_fails : Side.signed .minus 3 ≠ 3 := by decide

/-- The block `(6, 3)` lies on the minus side, with smaller coordinate `3`. -/
theorem sideBlock_holds : SideBlock evenBoard ∅ 0 .minus 3 6 :=
  (sideBlock_evenBoard _ _ _).2 ⟨rfl, evenExp_odd 1⟩

theorem sideBlock_fails : ¬ SideBlock evenBoard ∅ 0 .plus 6 3 := fun h =>
  absurd ((sideBlock_evenBoard _ _ _).1 h).1 (by decide)

/-- Level `0` occupies the label `(3, 0)` of `evenBoard` in the block `(3, 6)`. -/
theorem occupies_holds : Occupies evenBoard ∅ 0 3 0 3 6 :=
  ⟨rfl, 0, 0, by decide, by decide, rfl, by simpa using levelPosition_holds⟩

/-- It does not occupy that label in the block `(0, 3)`. -/
theorem occupies_fails : ¬ Occupies evenBoard ∅ 0 3 0 0 3 := by
  rintro ⟨-, r, t, hr, ht, -, h⟩
  have hr0 : r = 0 := by simpa using hr
  have ht0 : t = 0 := by simpa using ht
  subst hr0 ht0
  rcases (evenBoard_cold _).1 h with h | h | h <;> simp only at h <;> omega

theorem labelCount_holds : labelCount (fullBoard 1) .plus (5 / 2) = 6 := by
  have h : ⌈(5 / 2 : ℝ)⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by decide)]
    norm_num
  rw [labelCount_fullBoard, h]
  rfl

theorem labelCount_fails : labelCount (fullBoard 1) .plus (5 / 2) ≠ 4 := by
  rw [labelCount_holds]
  decide

theorem labelsUnbounded_holds : LabelsUnbounded evenBoard := labelsUnbounded_evenBoard

theorem labelsUnbounded_fails : ¬ LabelsUnbounded (k := 0) (fun _ => ∅) := fun h => by
  obtain ⟨x, hx⟩ := ((h .plus).eventually (eventually_ge_atTop 1)).exists
  simp [labelCount] at hx

theorem jumpCount_holds : jumpCount {(1, 2), (5, 1)} 2 = 1 := by
  have : {w : ℕ+ × ℕ+ | w ∈ ({(1, 2), (5, 1)} : Set (ℕ+ × ℕ+)) ∧
      max ((w.1 : ℕ) : ℝ) ((w.2 : ℕ) : ℝ) ≤ 2} = {(1, 2)} := by
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · norm_num at h
    · rintro rfl
      exact ⟨Or.inl rfl, by norm_num⟩
  rw [jumpCount, this, Set.ncard_singleton]

theorem jumpCount_fails : jumpCount {(1, 2), (5, 1)} 2 ≠ 2 := by
  rw [jumpCount_holds]
  decide

/-- Slopes `λ_+ = 3` and `λ_- = 2`, used to test the two signs separately. -/
theorem alpha_holds :
    alpha (fun | .plus => 3 | .minus => 2) .plus = 3 / 5 ∧
      alpha (fun | .plus => 3 | .minus => 2) .minus = 4 / 5 := by
  constructor <;> norm_num [alpha, Side.opp]

theorem alpha_fails : alpha (fun | .plus => 3 | .minus => 2) .plus ≠ 4 / 5 := by
  rw [alpha_holds.1]
  norm_num

theorem mu_holds :
    mu (fun | .plus => 3 | .minus => 2) .plus = 3 / 10 ∧
      mu (fun | .plus => 3 | .minus => 2) .minus = 4 / 5 := by
  constructor <;> norm_num [mu, alpha, Side.opp]

theorem mu_fails : mu (fun | .plus => 3 | .minus => 2) .plus ≠ 4 / 5 := by
  rw [mu_holds.1]
  norm_num

theorem slopeProduct_holds : slopeProduct (fun | .plus => 3 | .minus => 2) = 6 := by
  norm_num [slopeProduct]

theorem slopeProduct_fails : slopeProduct (fun | .plus => 3 | .minus => 2) ≠ 5 := by
  norm_num [slopeProduct]

/-- `Q_+(1) - μ_+ = 1 - 2/3` for `h = 1` and slopes `2`. -/
theorem countError_holds : countError (fullBoard 0) (fun _ => 2) .plus 1 = 1 / 3 := by
  rw [countError, labelCount_fullBoard, mu_const 2 one_lt_two]
  norm_num

theorem countError_fails : countError (fullBoard 0) (fun _ => 2) .plus 1 ≠ 0 := by
  rw [countError_holds]
  norm_num

theorem discrepancy_holds : discrepancy (fullBoard 1) (fun _ => fullSlope 1) 7 = 0 :=
  (full_board_slopes 1).2.2 7

theorem discrepancy_fails : discrepancy (fullBoard 0) (fun _ => 2) 1 ≠ 0 := by
  have : Finite Side := Finite.of_surjective (fun b : Bool => if b then Side.plus else Side.minus)
    (fun s => by cases s; exacts [⟨true, rfl⟩, ⟨false, rfl⟩])
  have h := le_ciSup (Set.finite_range (fun q : Side × Fin (1 + 1) =>
    |countError (fullBoard 0) (fun _ => 2) q.1 (q.2 : ℕ)|)).bddAbove (.plus, 1)
  have h1 : countError (fullBoard 0) (fun _ => 2) .plus ((1 : Fin (1 + 1)) : ℕ) = 1 / 3 :=
    countError_holds
  simp only [h1] at h
  intro h0
  unfold discrepancy at h0
  rw [h0] at h
  norm_num at h

theorem gamma_holds : gamma (fullBoard 0) (fun _ => fullSlope 0) < ⊤ := gamma_fullBoard_lt_top 0

/-- With slopes `2` on the full board with `h = 1`, the sum of the two counts is at least
`t + t / 2`. -/
theorem gamma_fails : ¬ gamma (fullBoard 0) (fun _ => 2) < ⊤ := by
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (gamma (fullBoard 0) (fun _ => 2)).toReal)
  have h1 : ENNReal.ofReal |(labelCount (fullBoard 0) .plus ((2 - 1) * (n : ℝ)) : ℝ)
      + (labelCount (fullBoard 0) .minus ((1 - 1 / 2) * (n : ℝ)) : ℝ) - n|
      ≤ gamma (fullBoard 0) (fun _ => 2) := by
    unfold gamma
    exact le_iSup_of_le Side.plus (le_iSup_of_le (n : ℝ) (le_iSup_of_le (Nat.cast_nonneg n) le_rfl))
  rw [ENNReal.ofReal_le_iff_le_toReal h.ne] at h1
  have e1 : (2 - 1) * (n : ℝ) = n := by ring
  have e2 : (1 - 1 / 2) * (n : ℝ) = n / 2 := by ring
  rw [e1, e2, labelCount_fullBoard, labelCount_fullBoard, Nat.ceil_natCast] at h1
  have h2 := (le_abs_self _).trans h1
  have h4 := Nat.le_ceil ((n : ℝ) / 2)
  simp only [pow_zero, one_mul] at h2
  linarith

theorem forwardConst_holds : forwardConst 0 (fun _ => 2) = 81 := by
  have h : ∀ s, mu (fun _ => 2) s = 2 / 3 := fun s => by
    rw [mu_const 2 one_lt_two]
    norm_num
  rw [forwardConst, h, h]
  norm_num

theorem forwardConst_fails : forwardConst 0 (fun _ => 2) ≠ 0 := by
  rw [forwardConst_holds]
  norm_num

/-- Blocks with `b = 2 a` lie in the strip of slope `2`. -/
theorem blocksBounded_holds : BlocksBounded evenBoard ∅ 0 (fun _ => 2) :=
  ⟨0, fun s a b h => by simp [((sideBlock_evenBoard s a b).1 h).1]⟩

/-- They do not lie near the line of slope `3`. -/
theorem blocksSublinear_fails : ¬ BlocksSublinear evenBoard ∅ 0 (fun _ => 3) := fun h => by
  obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
  have h1 := hN .plus (2 * N + 1) (2 * (2 * N + 1)) (by omega)
    ((sideBlock_evenBoard _ _ _).2 ⟨rfl, evenExp_odd N⟩)
  have h2 := (neg_abs_le _).trans' (neg_le_neg h1)
  push_cast at h2
  have h3 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

theorem blocksSublinear_holds : BlocksSublinear evenBoard ∅ 0 (fun _ => 2) := fun ε hε =>
  ⟨0, fun s a b _ h => by
    have : (0 : ℝ) ≤ ε * a := by positivity
    simpa [((sideBlock_evenBoard s a b).1 h).1] using this⟩

theorem blocksWithin_holds : BlocksWithin evenBoard ∅ 0 (fun _ => 2) (fun _ => 1) :=
  ⟨0, fun s a b h => by simp [((sideBlock_evenBoard s a b).1 h).1]⟩

theorem blocksWithin_fails : ¬ BlocksWithin evenBoard ∅ 0 (fun _ => 3) (fun _ => 1) := by
  rintro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have h1 := hC .plus (2 * N + 1) (2 * (2 * N + 1))
    ((sideBlock_evenBoard _ _ _).2 ⟨rfl, evenExp_odd N⟩)
  have h2 := (neg_abs_le _).trans' (neg_le_neg h1)
  push_cast at h2
  have h3 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

theorem blocksBounded_fails : ¬ BlocksBounded evenBoard ∅ 0 (fun _ => 3) := fun ⟨C, hC⟩ =>
  blocksWithin_fails ⟨C, fun s a b h => by simpa using hC s a b h⟩

theorem meetsAllLines_holds : MeetsAllLines evenBoard ∅ 0 := meetsAllLines_evenBoard

/-- A board without any position meets no row. -/
theorem meetsAllLines_fails : ¬ MeetsAllLines (k := 0) (fun _ => ∅) ∅ 0 := fun h => by
  obtain ⟨j, hj⟩ := h.1 0
  have := (present_zero_iff _ _ _).1 ((levelBlock_zero_iff _ _ _ _ _).1 hj).1
  simp at this

theorem isErrorFunction_holds : IsErrorFunction (fun T : ℕ => max 1 (T : ℝ) ^ (1 / 2 : ℝ)) :=
  (sqrt_error_admissible 2 one_lt_two).1

/-- `T + 1` is not `o(T)`. -/
theorem isErrorFunction_fails : ¬ IsErrorFunction (fun T : ℕ => (T : ℝ) + 1) := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨n, hn, h1⟩ := ((h.def (by norm_num : (0 : ℝ) < 1 / 2)).and
    (eventually_ge_atTop 1)).exists
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)] at hn
  linarith

theorem sumCondition_holds : SumCondition (fun T : ℕ => max 1 (T : ℝ) ^ (1 / 2 : ℝ)) 4 :=
  (sqrt_error_admissible 4 (by norm_num)).2

/-- For `F = 1` and `Λ = 2` the sum at `T = 2 ^ n` is `n + 1`, which is not bounded. -/
theorem sumCondition_fails : ¬ SumCondition (fun _ => 1) 2 := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have hle : N ≤ 2 ^ max N m := (le_max_left N m).trans Nat.lt_two_pow_self.le
  have h1 := hN _ hle
  have hset : {i : ℕ | (2 : ℝ) ^ i ≤ ((2 ^ max N m : ℕ) : ℝ)} =
      (Finset.range (max N m + 1) : Set ℕ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    push_cast
    exact pow_le_pow_iff_right₀ one_lt_two
  have hsum : (∑ᶠ (i : ℕ) (_ : (2 : ℝ) ^ i ≤ ((2 ^ max N m : ℕ) : ℝ)), (1 : ℝ)) =
      (max N m : ℕ) + 1 := by
    have h2 : (∑ᶠ (i : ℕ) (_ : i ∈ {i : ℕ | (2 : ℝ) ^ i ≤ ((2 ^ max N m : ℕ) : ℝ)}), (1 : ℝ)) =
        (max N m : ℕ) + 1 := by
      rw [hset, finsum_mem_coe_finset]
      simp
    exact h2
  rw [hsum, Real.norm_of_nonneg (by positivity)] at h1
  have h3 : (m : ℝ) ≤ ((max N m : ℕ) : ℝ) := by exact_mod_cast le_max_right N m
  simp only [norm_one, mul_one] at h1
  linarith

/-- The diagonal `4` is kept, because the exponent of `2` in `4` is `2`. -/
theorem evenBoard_holds : (evenBoard 4).Nonempty := by
  have h := (present_evenBoard 0 4).2 (by
    have h2 := (evenExp_two_mul (m := 2) (by decide)).2
      (fun h => (evenExp_two_mul one_pos).1 h (evenExp_odd 0))
    simpa using h2)
  simpa using (present_zero_iff _ _ _).1 h

/-- The diagonal `-2` is deleted. -/
theorem evenBoard_fails : ¬ (evenBoard (-2)).Nonempty := fun h => by
  have h1 := (present_evenBoard 2 0).1 ((present_zero_iff _ _ _).2 (by simpa using h))
  exact (evenExp_two_mul one_pos).1 (by simpa using h1) (evenExp_odd 0)

theorem halfBoard_holds : (halfBoard (-3)).Nonempty ∧ (halfBoard 4).Nonempty := by
  constructor <;> simp [halfBoard, show Even (4 : ℤ) by decide]

theorem halfBoard_fails : ¬ (halfBoard 3).Nonempty := by
  simp [halfBoard, show ¬ Even (3 : ℤ) by decide]

theorem halfSlopes_holds : halfSlopes .minus ^ 2 = 3 ∧ (halfSlopes .plus - 1) ^ 2 = 4 / 3 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨h, ?_⟩
  simp only [halfSlopes, add_sub_cancel_left, div_pow, h]
  norm_num

theorem halfSlopes_fails : halfSlopes .minus ≠ 2 := fun h => by
  have := halfSlopes_holds.1
  rw [h] at this
  norm_num at this

theorem fullSlope_holds : fullSlope 0 = (1 + Real.sqrt 5) / 2 := by
  norm_num [fullSlope]

theorem fullSlope_fails : fullSlope 0 ≠ 2 := fun h => by
  have := (fullSlope_root 0).1
  rw [h] at this
  norm_num at this

/-- The point `(2, 1)` lies on the line `x = 2 y`. -/
theorem lineDist_holds : lineDist 2 2 1 = 0 := by
  norm_num [lineDist]

/-- The point `(1, 1)` is not on the lines `y = 0` and `x = 0`; its distance from them is `1`. -/
theorem lineDist_fails : lineDist 0 1 1 ≠ 0 := by
  norm_num [lineDist]

/-- If every pair of positive integers is an extra jump, then for `h = 1` the only cold position is
the origin. -/
theorem cold_of_all_jumps {x y : ℕ} (h : LevelPosition (fullBoard 0) Set.univ 0 (x, y)) :
    x = 0 ∧ y = 0 := by
  by_contra hne
  have hm : Move (fullBoard 0) Set.univ (x, y) (0, 0) := by
    refine ⟨present_fullBoard 0 _, ?_⟩
    rcases Nat.eq_zero_or_pos x with hx | hx
    · exact Or.inr (Or.inl ⟨hx.symm, by simp only; omega⟩)
    rcases Nat.eq_zero_or_pos y with hy | hy
    · exact Or.inl ⟨hx, hy.symm⟩
    · exact Or.inr (Or.inr (Or.inr ⟨(⟨x, hx⟩, ⟨y, hy⟩), Set.mem_univ _, by simp, by simp⟩))
  exact hm.grundy_ne ((grundy_origin _ _).trans h.2.symm)

theorem nearLines_holds : NearLines 0 Set.univ 0 (fullSlope 0) :=
  ⟨0, fun x y h => by
    obtain ⟨rfl, rfl⟩ := cold_of_all_jumps h
    simp [lineDist]⟩

/-- The cold positions of the classical game do not stay near the two axes. -/
theorem nearLines_fails : ¬ NearLines 0 ∅ 0 0 := by
  rintro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := exists_nat_gt C
  obtain ⟨x, y, hx, hy, h⟩ := classical_cold_far N
  have h1 := hC x y h
  have hx' : (N : ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (N : ℝ) ≤ y := by exact_mod_cast hy
  simp only [lineDist, zero_mul, sub_zero, Nat.abs_cast, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Real.sqrt_one, div_one] at h1
  have := (le_min hy' hx').trans h1
  linarith

theorem slopesConverge_holds : SlopesConverge 0 Set.univ 0 (fullSlope 0) := fun _ _ =>
  ⟨0, fun x y h0 _ h => by
    obtain ⟨rfl, rfl⟩ := cold_of_all_jumps h
    simp at h0⟩

/-- The slopes of the cold positions of the classical game do not converge to `1 / 2`. -/
theorem slopesConverge_fails : ¬ SlopesConverge 0 ∅ 0 (1 / 2) := fun h => by
  obtain ⟨N, hN⟩ := h (1 / 4) (by norm_num)
  obtain ⟨x, y, hx, hy, hc⟩ := classical_cold_far (N + 1)
  have hpos : 0 < min x y := lt_min (by omega) (by omega)
  have h1 := (le_abs_self _).trans (hN x y hpos (le_min (by omega) (by omega)) hc)
  have h2 : (1 : ℝ) ≤ ((max x y : ℕ) : ℝ) / ((min x y : ℕ) : ℝ) := by
    rw [one_le_div (by exact_mod_cast hpos)]
    exact_mod_cast min_le_max
  linarith

theorem jumpsBelow_holds : JumpsBelow {(1, 1)} (fun R => 2 * R) := jumpsBelow_example.1

theorem jumpsBelow_fails : ¬ JumpsBelow {(1, 2), (5, 1)} (fun _ => 0) := fun h => by
  have := h 2
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, jumpCount_holds] at this
  exact absurd this (by decide)

theorem jumpsSymmetric_holds : JumpsSymmetric {(1, 2), (2, 1)} := by
  intro u v h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢
  tauto

theorem jumpsSymmetric_fails : ¬ JumpsSymmetric {(1, 2)} := fun h => by
  have := h 1 2 rfl
  simp at this

/-- `x / 2 - y ≤ -1` and not `x < 3`, at the point `(4, 3)`. -/
theorem holds_holds :
    LinFormula.Holds (.and (.le (1 / 2) (-1) (-1)) (.not (.lt 1 0 3))) 4 3 := by
  norm_num [LinFormula.Holds]

/-- The inequality `<` is strict. -/
theorem holds_fails : ¬ LinFormula.Holds (.or (.lt 1 0 4) (.lt 0 1 3)) 4 3 := by
  norm_num [LinFormula.Holds]

theorem ratCode_holds : ratCode (-6 / 4) = (-3, 2) := by
  norm_num [ratCode]

theorem ratCode_fails : ratCode (1 / 2) ≠ ratCode 2 := by
  norm_num [ratCode]

theorem word_holds :
    LinFormula.word (.not (.lt 1 0 3)) =
      [Sum.inl (true, (1, 1), (0, 1), (3, 1)), Sum.inr 0] := rfl

theorem word_fails : LinFormula.word (.le 1 0 3) ≠ LinFormula.word (.lt 1 0 3) := by
  simp [LinFormula.word]

/-- One instance of the question in part 7 with answer yes, and one with answer no. -/
theorem level_formula_examples :
    (∃ x y : ℕ, LevelPosition (fullBoard 0) {w | w ∈ [((1 : ℕ+), (2 : ℕ+))]} 0 (x, y) ∧
      LinFormula.Holds (.le 1 1 0) x y) ∧
    ¬ ∃ x y : ℕ, LevelPosition (fullBoard 0) {w | w ∈ [((1 : ℕ+), (2 : ℕ+))]} 0 (x, y) ∧
      LinFormula.Holds (.and (.le 1 0 1)
        (.and (.le (-1) 0 (-1)) (.and (.le 0 1 2) (.le 0 (-1) (-2)))))
        x y := by
  constructor
  · exact ⟨0, 0, ⟨present_fullBoard 0 _, grundy_origin _ _⟩, by norm_num [LinFormula.Holds]⟩
  · rintro ⟨x, y, h, h1, h2, h3, h4⟩
    norm_num [LinFormula.Holds] at h1 h2 h3 h4
    obtain rfl : x = 1 := by omega
    obtain rfl : y = 2 := by omega
    have e : {w | w ∈ [((1 : ℕ+), (2 : ℕ+))]} = ({(1, 2)} : Set (ℕ+ × ℕ+)) := by
      ext w
      simp
    rw [e] at h
    exact grundy_fails h.2

end BoundedStripsWythoffGamesDeletedDiagonals.Sanity
