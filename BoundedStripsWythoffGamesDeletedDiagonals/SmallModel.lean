/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.WordEval
public import BoundedStripsWythoffGamesDeletedDiagonals.FullBoard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# A bounded search suffices

The proof of Theorem 24 in the form of a small-model bound, for the full board and a finite jump
set. The slope `λ` is irrational, with an explicit positive lower bound for `|A + B λ|` when the
integers `A` and `B` are not both zero. So beyond an explicit threshold every inequality has a
constant truth value on the level-`g` positions of one side. Each side has a level-`g` position
beyond the threshold with explicitly bounded coordinates.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals

variable {k : ℕ}

/-! ### Irrationality of the slope -/

/-- `1 + 4 h²` is not a square, in the form used for the slope: `h A² + A B - h B² ≠ 0`. -/
theorem slopeForm_ne_zero {h A B : ℤ} (hh : 0 < h) (hAB : ¬ (A = 0 ∧ B = 0)) :
    h * A ^ 2 + A * B - h * B ^ 2 ≠ 0 := by
  intro h0
  have h1 : (2 * h * A + B) ^ 2 = B ^ 2 * (4 * h ^ 2 + 1) := by linear_combination 4 * h * h0
  by_cases hB : B = 0
  · subst hB
    have h2 : h * A ^ 2 = 0 := by linear_combination h0
    rcases mul_eq_zero.1 h2 with h3 | h3
    · omega
    · exact hAB ⟨pow_eq_zero_iff (two_ne_zero) |>.1 h3, rfl⟩
  · have h2 : B ∣ 2 * h * A + B := by
      rw [← Int.pow_dvd_pow_iff two_ne_zero]
      exact ⟨_, h1⟩
    obtain ⟨q, hq⟩ := h2
    rw [hq, mul_pow] at h1
    have h3 : q ^ 2 = 4 * h ^ 2 + 1 := mul_left_cancel₀ (pow_ne_zero 2 hB) h1
    have h4 : |q| ^ 2 = 4 * h ^ 2 + 1 := by rw [sq_abs, h3]
    have h5 := abs_nonneg q
    rcases le_or_gt |q| (2 * h) with h6 | h6
    · nlinarith
    · have h7 : 2 * h + 1 ≤ |q| := h6
      nlinarith

/-- A lower bound for `|A + B λ|` from the integer `h (A + B λ) (A - B / λ)`. -/
theorem one_le_slope_form (k : ℕ) {A B : ℤ} (hAB : ¬ (A = 0 ∧ B = 0)) :
    1 ≤ 2 ^ k * (|(A : ℝ)| + |(B : ℝ)|) * |(A : ℝ) + B * fullSlope k| := by
  obtain ⟨hroot, hl⟩ := fullSlope_root k
  set l := fullSlope k
  have hl0 : 0 < l := by linarith
  have hh : (0 : ℝ) < 2 ^ k := by positivity
  have h1 : (1 : ℝ) ≤ |((2 ^ k * A ^ 2 + A * B - 2 ^ k * B ^ 2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (slopeForm_ne_zero (by positivity) hAB)
  have h2 : ((2 ^ k * A ^ 2 + A * B - 2 ^ k * B ^ 2 : ℤ) : ℝ) =
      2 ^ k * ((A : ℝ) - B / l) * (A + B * l) := by
    have h3 : (2 : ℝ) ^ k * (l - 1 / l) = 1 := by
      field_simp
      linarith
    push_cast
    have h4 : 2 ^ k * ((A : ℝ) - B / l) * (A + B * l) =
        2 ^ k * A ^ 2 + A * B * (2 ^ k * (l - 1 / l)) - 2 ^ k * B ^ 2 := by
      field_simp
      ring
    rw [h4, h3]
    ring
  rw [h2, abs_mul, abs_mul, abs_of_pos hh] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hh.le) (abs_nonneg _))
  refine (abs_sub _ _).trans (add_le_add_right ?_ _)
  rw [abs_div, abs_of_pos hl0]
  exact div_le_self (abs_nonneg _) hl.le

/-- Beyond the threshold the sign of `A m + B n - C` is that of `A + B λ`, when `n` is within `c` of
`λ m`. -/
theorem sign_beyond (k : ℕ) {A B C : ℤ} (hAB : ¬ (A = 0 ∧ B = 0)) {c m n : ℕ}
    (hn : |(n : ℝ) - fullSlope k * m| ≤ c)
    (hm : 2 ^ k * (A.natAbs + B.natAbs) * ((A.natAbs + B.natAbs) * c + C.natAbs) < m) :
    (0 < (A : ℝ) + B * fullSlope k → C < A * m + B * n) ∧
      ((A : ℝ) + B * fullSlope k < 0 → A * m + B * n < C) := by
  have h1 := one_le_slope_form k hAB
  set σ := (A : ℝ) + B * fullSlope k with hσ
  have hA : ((A.natAbs : ℕ) : ℝ) = |(A : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hB : ((B.natAbs : ℕ) : ℝ) = |(B : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hC : ((C.natAbs : ℕ) : ℝ) = |(C : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hm' : 2 ^ k * (|(A : ℝ)| + |(B : ℝ)|) * ((|(A : ℝ)| + |(B : ℝ)|) * c + |(C : ℝ)|) < m := by
    rw [← hA, ← hB, ← hC]
    exact_mod_cast hm
  set S := |(A : ℝ)| + |(B : ℝ)| with hS
  have hA0 := abs_nonneg (A : ℝ)
  have hB0 := abs_nonneg (B : ℝ)
  have hC0 := abs_nonneg (C : ℝ)
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hσ0 : 0 < |σ| := by
    by_contra h
    have : |σ| = 0 := le_antisymm (not_lt.1 h) (abs_nonneg _)
    rw [this, mul_zero] at h1
    linarith
  have h2 : S * c + |(C : ℝ)| < |σ| * m := by
    have h3 := mul_lt_mul_of_pos_left hm' hσ0
    have h4 : 0 ≤ S * c + |(C : ℝ)| := by positivity
    have h5 := mul_le_mul_of_nonneg_right h1 h4
    linarith
  have h3 : |(B : ℝ) * (n - fullSlope k * m)| ≤ S * c := by
    rw [abs_mul]
    exact mul_le_mul (by linarith) hn (abs_nonneg _) (by positivity)
  have e : (A : ℝ) * m + B * n = σ * m + B * (n - fullSlope k * m) := by rw [hσ]; ring
  have h4 := abs_le.1 h3
  have h5 := le_abs_self (C : ℝ)
  have h6 := neg_abs_le (C : ℝ)
  constructor
  · intro h
    rw [abs_of_pos h] at h2
    have : (C : ℝ) < A * m + B * n := by rw [e]; linarith [h4.1]
    exact_mod_cast this
  · intro h
    rw [abs_of_neg h] at h2
    have : (A : ℝ) * m + B * n < C := by rw [e]; linarith [h4.2]
    exact_mod_cast this

/-- Two points beyond the threshold satisfy the same inequalities. -/
theorem same_truth_beyond (k : ℕ) {A B C : ℤ} {c m n m' n' : ℕ}
    (hn : |(n : ℝ) - fullSlope k * m| ≤ c) (hn' : |(n' : ℝ) - fullSlope k * m'| ≤ c)
    (hm : 2 ^ k * (A.natAbs + B.natAbs) * ((A.natAbs + B.natAbs) * c + C.natAbs) < m)
    (hm' : 2 ^ k * (A.natAbs + B.natAbs) * ((A.natAbs + B.natAbs) * c + C.natAbs) < m') :
    (A * m + B * n < C ↔ A * m' + B * n' < C) ∧ (A * m + B * n ≤ C ↔ A * m' + B * n' ≤ C) := by
  by_cases hAB : A = 0 ∧ B = 0
  · obtain ⟨rfl, rfl⟩ := hAB
    simp
  · obtain ⟨h1, h2⟩ := sign_beyond k hAB hn hm
    obtain ⟨h3, h4⟩ := sign_beyond k hAB hn' hm'
    have hne : (A : ℝ) + B * fullSlope k ≠ 0 := by
      intro h
      have := one_le_slope_form k hAB
      rw [h, abs_zero, mul_zero] at this
      linarith
    rcases lt_or_gt_of_ne hne with h | h
    · have h5 := h2 h
      have h6 := h4 h
      constructor <;> constructor <;> intro <;> omega
    · have h5 := h1 h
      have h6 := h3 h
      constructor <;> constructor <;> intro <;> omega

/-! ### Formulas -/

/-- The position of side `s` with smaller coordinate `m` and larger coordinate `n`. -/
def Side.place : Side → ℕ → ℕ → ℕ × ℕ
  | .plus, m, n => (m, n)
  | .minus, m, n => (n, m)

theorem atom_same (s : Side) (t : Atom) {c m n m' n' : ℕ}
    (hn : |(n : ℝ) - fullSlope k * m| ≤ c) (hn' : |(n' : ℝ) - fullSlope k * m'| ≤ c)
    (hm : tokenBound (2 ^ k) c (Sum.inl t) < m) (hm' : tokenBound (2 ^ k) c (Sum.inl t) < m') :
    t.True (s.place m n).1 (s.place m n).2 ↔ t.True (s.place m' n').1 (s.place m' n').2 := by
  simp only [tokenBound, Atom.size_eq, Atom.off_eq] at hm hm'
  unfold Atom.True
  cases s
  · obtain ⟨h1, h2⟩ := same_truth_beyond k hn hn' hm hm'
    simp only [Side.place]
    rw [h1, h2]
  · rw [Nat.add_comm t.A.natAbs] at hm hm'
    obtain ⟨h1, h2⟩ := same_truth_beyond k hn hn' hm hm'
    simp only [Side.place]
    rw [add_comm (t.A * _), add_comm (t.A * _), h1, h2]

/-- Beyond the threshold of its word, a formula has the same truth value at all points of one side
that are within `c` of the line. -/
theorem holds_same (s : Side) (φ : LinFormula) {c m n m' n' : ℕ}
    (hn : |(n : ℝ) - fullSlope k * m| ≤ c) (hn' : |(n' : ℝ) - fullSlope k * m'| ≤ c)
    (hm : wordBound (2 ^ k) c φ.word < m) (hm' : wordBound (2 ^ k) c φ.word < m') :
    φ.Holds (s.place m n).1 (s.place m n).2 ↔ φ.Holds (s.place m' n').1 (s.place m' n').2 := by
  induction φ with
  | le a b c =>
    rw [holds_le_iff, holds_le_iff]
    simp only [LinFormula.word, wordBound, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at hm hm'
    exact atom_same s _ hn hn' hm hm'
  | lt a b c =>
    rw [holds_lt_iff, holds_lt_iff]
    simp only [LinFormula.word, wordBound, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at hm hm'
    exact atom_same s _ hn hn' hm hm'
  | not φ ih =>
    simp only [LinFormula.word, wordBound, List.map_append, List.sum_append] at hm hm'
    exact not_congr (ih (by unfold wordBound; omega) (by unfold wordBound; omega))
  | and φ ψ ih₁ ih₂ =>
    simp only [LinFormula.word, wordBound, List.map_append, List.sum_append] at hm hm'
    exact and_congr (ih₁ (by unfold wordBound; omega) (by unfold wordBound; omega))
      (ih₂ (by unfold wordBound; omega) (by unfold wordBound; omega))
  | or φ ψ ih₁ ih₂ =>
    simp only [LinFormula.word, wordBound, List.map_append, List.sum_append] at hm hm'
    exact or_congr (ih₁ (by unfold wordBound; omega) (by unfold wordBound; omega))
      (ih₂ (by unfold wordBound; omega) (by unfold wordBound; omega))

/-! ### The bound -/

theorem fullSlope_lt_two (k : ℕ) : fullSlope k < 2 := by
  obtain ⟨hroot, hl⟩ := fullSlope_root k
  have hh : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  by_contra h
  push Not at h
  have h1 : 0 ≤ 2 ^ k * fullSlope k * (fullSlope k - 2) :=
    mul_nonneg (by positivity) (by linarith)
  have h2 : 0 ≤ (2 ^ k - 1) * fullSlope k := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 < 2 ^ k * (fullSlope k - 1) := mul_pos (by linarith) (by linarith)
  linarith

/-- A natural number that bounds the deviation `|b - λ a|` of the level-`g` blocks when `J` has at
most `j` elements. -/
def blockBound (k g j : ℕ) : ℕ := 6 * (rankConst k + 2 ^ k + 1) * (1 + g + j)

/-- A natural number that bounds the deviation of the positions of value `g`. -/
def positionBound (k g j : ℕ) : ℕ := 2 ^ k * blockBound k g j + 2 * 2 ^ k

theorem positionBound_cast (k g j : ℕ) :
    ((positionBound k g j : ℕ) : ℝ) = 2 ^ k * blockBound k g j + 2 * 2 ^ k := by
  unfold positionBound
  push_cast
  ring

/-- From any starting row on, a row with its level-`g` block strictly beyond the diagonal comes
after at most this many steps, when `J` has at most `j` elements. The same holds for columns. -/
def rowGap (k g j : ℕ) : ℕ := (2 * 2 ^ k + 1) * (2 ^ k + ((2 ^ k + 1) * (g + j) + 2 ^ k))

/-- The bound for the coordinates in the search. -/
def searchBound (k g j : ℕ) (w : List Token) : ℕ :=
  2 ^ k * (2 * (wordBound (2 ^ k) (positionBound k g j) w + 1 + rowGap k g j) +
    blockBound k g j + 2)

theorem forwardConst_fullSlope_le (k : ℕ) :
    forwardConst k (fun _ => fullSlope k) ≤ 6 * (rankConst k + 2 ^ k + 1) := by
  have h1 := half_lt_fullSlope k
  have h2 := fullSlope_lt_two k
  have h3 := (fullSlope_root k).2
  unfold forwardConst
  rw [mu_fullSlope, mu_fullSlope, min_self, min_self, div_le_iff₀ (by nlinarith)]
  have h4 : ((rankConst k : ℕ) : ℝ) = 1 + 2 ^ k * (2 * 2 ^ k + 1) * (2 * 2 ^ k + 3) := by
    unfold rankConst
    push_cast
    ring
  rw [h4]
  set c : ℝ := 1 + 2 ^ k * (2 * 2 ^ k + 1) * (2 * 2 ^ k + 3) + 2 ^ k + 1 with hc
  have hc0 : 0 < c := by positivity
  have h5 : c * (2 * fullSlope k - 1) ≤ c * 3 := mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have h6 : c * (1 / 2) ≤ c * (2 ^ k * (fullSlope k - 1)) := mul_le_mul_of_nonneg_left h1.le hc0.le
  linarith

/-- Theorem 13 on the full board with a natural-number constant. -/
theorem block_near {J : JumpSet} (hJ : J.Finite) {j : ℕ} (hj : J.ncard ≤ j) (g : ℕ) (s : Side)
    (a b : ℕ) (hb : SideBlock (fullBoard k) J g s a b) :
    |(b : ℝ) - fullSlope k * a| ≤ blockBound k g j := by
  have h1 := forward_fullBoard J g s a b hb
  have h2 : (jumpCount J (b : ℝ) : ℝ) ≤ j := by exact_mod_cast (jumpCount_le_ncard hJ _).trans hj
  have h3 := forwardConst_nonneg k (lam := fun _ => fullSlope k) (fun _ => (fullSlope_root k).2)
  refine h1.trans ?_
  unfold blockBound
  push_cast
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hj0 : (0 : ℝ) ≤ jumpCount J (b : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul (forwardConst_fullSlope_le k) (by linarith) (by linarith) (by positivity)

/-- Every position of value `g` is `s.place m n` for a side `s`, with `n` near `λ m`. -/
theorem position_near {J : JumpSet} (hJ : J.Finite) {j : ℕ} (hj : J.ncard ≤ j) {g x y : ℕ}
    (h : LevelPosition (fullBoard k) J g (x, y)) :
    ∃ (s : Side) (m n : ℕ), (x, y) = s.place m n ∧ m ≤ n ∧
      |(n : ℝ) - fullSlope k * m| ≤ positionBound k g j := by
  obtain ⟨s, hs⟩ := exists_sideBlock_of_position h
  have h1 := block_near hJ hj g s _ _ hs
  have h2 := position_block_estimate k (fullSlope_root k).2 (min x y) (max x y)
  have hh : (0 : ℝ) < 2 ^ k := by positivity
  have h3 : |((max x y : ℕ) : ℝ) - fullSlope k * ((min x y : ℕ) : ℝ)| ≤ positionBound k g j := by
    rw [positionBound_cast]
    have h4 := mul_le_mul_of_nonneg_left (abs_le.1 h1).1 hh.le
    have h5 := mul_le_mul_of_nonneg_left (abs_le.1 h1).2 hh.le
    have h6 := mul_le_mul_of_nonneg_left (fullSlope_lt_two k).le hh.le
    rw [abs_le] at h2 ⊢
    constructor <;> linarith [h2.1, h2.2]
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy, max_eq_right hxy] at h3
    exact ⟨.plus, x, y, rfl, hxy, h3⟩
  · rw [min_eq_right hxy, max_eq_left hxy] at h3
    exact ⟨.minus, y, x, rfl, hxy, h3⟩

/-- Lemma 9 supplies a position of value `g` on side `s` just beyond any threshold `X`. -/
theorem exists_position_beyond {J : JumpSet} (hJ : J.Finite) {j : ℕ} (hj : J.ncard ≤ j) (g : ℕ)
    (s : Side) (X : ℕ) :
    ∃ m n : ℕ, LevelPosition (fullBoard k) J g (s.place m n) ∧ X < m ∧ m ≤ n ∧
      n ≤ 2 ^ k * (2 * (X + 1 + rowGap k g j) + blockBound k g j + 2) ∧
      |(n : ℝ) - fullSlope k * m| ≤ positionBound k g j := by
  obtain ⟨p, lab, hP⟩ :=
    exists_sidePoints (meetsAllLines_of_finite (labelsUnbounded_fullBoard k) hJ g)
  obtain ⟨i, hi1, hi2, hi3⟩ := hP.exists_strict_row hJ s (X + 1)
  have hgap : i ≤ X + 1 + rowGap k g j := by
    refine hi2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hj g)) _) _)) _)
  have hsb : SideBlock (fullBoard k) J g s i (p s i) := (hP.sideBlock_iff s i _).2 ⟨hi3.le, rfl⟩
  have h1 := (abs_le.1 (block_near hJ hj g s _ _ hsb)).2
  have h2 : p s i ≤ 2 * i + blockBound k g j := by
    have h3 : fullSlope k * (i : ℝ) ≤ 2 * i :=
      mul_le_mul_of_nonneg_right (fullSlope_lt_two k).le (Nat.cast_nonneg i)
    have h4 : (p s i : ℝ) ≤ 2 * i + blockBound k g j := by linarith
    exact_mod_cast h4
  have hk := Nat.two_pow_pos k
  have h3 : 2 ^ k * (i + 1) ≤ 2 ^ k * p s i := Nat.mul_le_mul_left _ hi3
  have h4 : 2 ^ k * (p s i + 1) ≤
      2 ^ k * (2 * (X + 1 + rowGap k g j) + blockBound k g j + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at h3 h4
  have h5 : i ≤ 2 ^ k * i := Nat.le_mul_of_pos_left _ hk
  have key : ∀ r t : ℕ, r < 2 ^ k → t < 2 ^ k →
      LevelPosition (fullBoard k) J g (s.place (2 ^ k * i + r) (2 ^ k * p s i + t)) →
      ∃ m n : ℕ, LevelPosition (fullBoard k) J g (s.place m n) ∧ X < m ∧ m ≤ n ∧
        n ≤ 2 ^ k * (2 * (X + 1 + rowGap k g j) + blockBound k g j + 2) ∧
        |(n : ℝ) - fullSlope k * m| ≤ positionBound k g j := by
    intro r t hr ht hp
    refine ⟨_, _, hp, by omega, by omega, by omega, ?_⟩
    have hlt : 2 ^ k * i + r < 2 ^ k * p s i + t := by omega
    -- the estimate for this position
    have h6 := position_block_estimate k (fullSlope_root k).2 (2 ^ k * i + r) (2 ^ k * p s i + t)
    rw [Nat.mul_add_div hk, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt ht, add_zero,
      add_zero] at h6
    have h7 := block_near hJ hj g s _ _ hsb
    have hh : (0 : ℝ) < 2 ^ k := by positivity
    have h8 := mul_le_mul_of_nonneg_left (abs_le.1 h7).1 hh.le
    have h9 := mul_le_mul_of_nonneg_left (abs_le.1 h7).2 hh.le
    have h10 := mul_le_mul_of_nonneg_left (fullSlope_lt_two k).le hh.le
    rw [positionBound_cast]
    rw [abs_le] at h6 ⊢
    constructor <;> linarith [h6.1, h6.2]
  cases s
  · obtain ⟨-, r, t, hr, ht, hp⟩ := hsb
    exact key r t hr ht hp
  · obtain ⟨-, r, t, hr, ht, hp⟩ := hsb
    exact key t r ht hr hp

/-- The small-model bound: a formula that holds at some position of value `g` holds at one whose
coordinates are at most `searchBound`. -/
theorem exists_small_solution {J : JumpSet} (hJ : J.Finite) {j : ℕ} (hj : J.ncard ≤ j) (g : ℕ)
    (φ : LinFormula) (h : ∃ x y, LevelPosition (fullBoard k) J g (x, y) ∧ φ.Holds x y) :
    ∃ x < searchBound k g j φ.word + 1, ∃ y < searchBound k g j φ.word + 1,
      LevelPosition (fullBoard k) J g (x, y) ∧ φ.Holds x y := by
  obtain ⟨x, y, hp, hφ⟩ := h
  obtain ⟨s, m, n, hxy, hmn, hn⟩ := position_near hJ hj hp
  set X := wordBound (2 ^ k) (positionBound k g j) φ.word with hX
  have hplace : ∀ m n : ℕ, m ≤ n → n ≤ searchBound k g j φ.word →
      LevelPosition (fullBoard k) J g (s.place m n) →
      φ.Holds (s.place m n).1 (s.place m n).2 →
      ∃ x < searchBound k g j φ.word + 1, ∃ y < searchBound k g j φ.word + 1,
        LevelPosition (fullBoard k) J g (x, y) ∧ φ.Holds x y := by
    intro m n h1 h2 h3 h4
    cases s
    · exact ⟨m, by omega, n, by omega, h3, h4⟩
    · exact ⟨n, by omega, m, by omega, h3, h4⟩
  have hφ' : φ.Holds (s.place m n).1 (s.place m n).2 := by rwa [← hxy]
  rcases lt_or_ge X m with h1 | h1
  · -- beyond the threshold: move to the position supplied by Lemma 9
    obtain ⟨m', n', hp', hX', hmn', hb', hn'⟩ := exists_position_beyond (k := k) hJ hj g s X
    exact hplace m' n' hmn' hb' hp' ((holds_same s φ hn hn' h1 hX').1 hφ')
  · refine hplace m n hmn ?_ (hxy ▸ hp) hφ'
    have h2 := (abs_le.1 hn).2
    have h3 : fullSlope k * (m : ℝ) ≤ 2 * m :=
      mul_le_mul_of_nonneg_right (fullSlope_lt_two k).le (Nat.cast_nonneg m)
    have h4 : n ≤ 2 * m + positionBound k g j := by
      have : (n : ℝ) ≤ 2 * m + positionBound k g j := by linarith
      exact_mod_cast this
    have h5 : 2 * X ≤ 2 ^ k * (2 * X) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
    have h6 : searchBound k g j φ.word = 2 ^ k * (2 * X) + 2 ^ k * (2 * (1 + rowGap k g j)) +
        2 ^ k * blockBound k g j + 2 * 2 ^ k := by
      unfold searchBound
      ring
    unfold positionBound at h4
    omega

end BoundedStripsWythoffGamesDeletedDiagonals
