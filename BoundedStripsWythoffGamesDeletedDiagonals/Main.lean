/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import BoundedStripsWythoffGamesDeletedDiagonals.Decidable
public import BoundedStripsWythoffGamesDeletedDiagonals.ErrorConverse
public import BoundedStripsWythoffGamesDeletedDiagonals.EvenCount
public import BoundedStripsWythoffGamesDeletedDiagonals.FullBoard
public import BoundedStripsWythoffGamesDeletedDiagonals.HalfBoard
public import BoundedStripsWythoffGamesDeletedDiagonals.PowerError
public import BoundedStripsWythoffGamesDeletedDiagonals.Rank
public import BoundedStripsWythoffGamesDeletedDiagonals.Sufficiency

/-!
# The theorem in one statement

The conjunction of the eight parts. Each conjunct is one of the theorems proved in the other
modules.
-/

@[expose] public section

open Filter Asymptotics
open scoped ENNReal

namespace BoundedStripsWythoffGamesDeletedDiagonals

-- The statement names its hypotheses as the separate theorems do; the linter would drop the names.
set_option linter.unusedVariables false in
/-- The whole theorem: the conjunction of its eight parts. Each conjunct is the statement of the
library theorem that proves the part named in the comment, with the same hypotheses. -/
theorem wythoff_strip_theorem :
    -- Part 1
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L) (J : JumpSet)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) (s : Side) (a b : ℕ)
    (hb : SideBlock L J g s a b),
      |(b : ℝ) - lam s * (a : ℝ)| ≤
      forwardConst k lam * (1 + (g : ℝ) + (jumpCount J (b : ℝ) : ℝ) + discrepancy L lam b)) ∧
    -- Part 2
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (g : ℕ) (e : ℤ) (c : Fin (2 ^ k)) (hc : c ∈ L e),
      ∃! B : ℕ × ℕ, Occupies L J g e c B.1 B.2) ∧
    -- Part 3(a)
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ)
    (hQ : ∀ s, countError L lam s =O[atTop] (fun _ : ℕ => (1 : ℝ))),
      BlocksBounded L J g lam) ∧
    -- Part 3(b)
    ((∀ s, mu (fun _ => 2) s = 2 / 3) ∧
    LabelsUnbounded evenBoard ∧
    (∀ s a b, SideBlock evenBoard ∅ 0 s a b → b = 2 * a) ∧
    (∀ s, ∀ C : ℝ, ∃ D : ℕ, C < |(labelCount evenBoard s (D : ℝ) : ℝ) - 2 / 3 * (D : ℝ)|)) ∧
    -- Part 3(c), criterion
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ),
      BlocksBounded L J g lam ↔ gamma L lam < ⊤) ∧
    -- Part 3(c), sufficiency with constants
    (∀ (k : ℕ) (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s),
      ∃ C' : ℝ, ∀ (L : Board k), LabelsUnbounded L → gamma L lam < ⊤ →
      ∀ J : JumpSet, J.Finite → ∀ (g : ℕ) (s : Side) (a b : ℕ), SideBlock L J g s a b →
        |(b : ℝ) - lam s * (a : ℝ)| ≤
          C' * (1 + (g : ℝ) + (J.ncard : ℝ) + (gamma L lam).toReal)) ∧
    -- Part 3(c), necessity with constants
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) (K₀ : ℝ)
    (hK : ∀ s a b, SideBlock L J g s a b → |(b : ℝ) - lam s * (a : ℝ)| ≤ K₀),
      gamma L lam ≤
      ENNReal.ofReal (4 * K₀ / (min (lam .plus) (lam .minus) - 1) + 2 ^ k + 3)) ∧
    -- Part 3(c), independence of `g` and `J`
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (J J' : JumpSet) (hJ : J.Finite) (hJ' : J'.Finite)
    (g g' : ℕ),
      BlocksBounded L J g lam ↔ BlocksBounded L J' g' lam) ∧
    -- Part 4
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ),
      (∀ s, countError L lam s =o[atTop] (fun D : ℕ => (D : ℝ))) ↔ BlocksSublinear L J g lam) ∧
    -- Part 5, forward implication
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L) (J : JumpSet)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) (F : ℕ → ℝ) (hF : IsErrorFunction F)
    (hM : (fun T : ℕ => (jumpCount J (T : ℝ) : ℝ)) =O[atTop] F)
    (hQ : ∀ s, countError L lam s =O[atTop] F),
      MeetsAllLines L J g ∧ BlocksWithin L J g lam F) ∧
    -- Part 5, reverse implication
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L) (J : JumpSet)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) (F : ℕ → ℝ) (hF : IsErrorFunction F)
    (hS : SumCondition F (slopeProduct lam))
    (hM : (fun T : ℕ => (jumpCount J (T : ℝ) : ℝ)) =O[atTop] F)
    (hR : MeetsAllLines L J g) (hb : BlocksWithin L J g lam F) (s : Side),
      countError L lam s =O[atTop] F) ∧
    -- Part 5, the example `max(1, T) ^ c`
    (∀ (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) (Lam : ℝ) (hLam : 1 < Lam),
      IsErrorFunction (fun T : ℕ => max 1 (T : ℝ) ^ c) ∧
      SumCondition (fun T : ℕ => max 1 (T : ℝ) ^ c) Lam) ∧
    -- Part 5, failure for `F = 1`
    (IsErrorFunction (fun _ => 1) ∧
    LabelsUnbounded evenBoard ∧
    (fun T : ℕ => (jumpCount ∅ (T : ℝ) : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) ∧
    MeetsAllLines evenBoard ∅ 0 ∧
    BlocksWithin evenBoard ∅ 0 (fun _ => 2) (fun _ => 1) ∧
    (∀ s, ¬ countError evenBoard (fun _ => 2) s =O[atTop] (fun _ : ℕ => (1 : ℝ)))) ∧
    -- Part 6, slopes
    (∀ (k : ℕ),
      (∀ lam : Side → ℝ, (∀ s, 1 < lam s) →
      ((∀ s, mu lam s = 2 ^ k) ↔ ∀ s, lam s = fullSlope k)) ∧
    1 < fullSlope k ∧
    ∀ T : ℕ, discrepancy (fullBoard k) (fun _ => fullSlope k) T = 0) ∧
    -- Part 6, bounded distance
    (∀ (k : ℕ) (f : ℕ → ℕ) (hf : Monotone f),
      (∀ J : JumpSet, JumpsBelow J f → NearLines k J 0 (fullSlope k)) ↔ ∃ K : ℕ, ∀ R, f R ≤ K) ∧
    -- Part 6, convergence of slopes
    (∀ (k : ℕ) (f : ℕ → ℕ) (hf : Monotone f),
      (∀ J : JumpSet, JumpsBelow J f → SlopesConverge k J 0 (fullSlope k)) ↔
      (fun R : ℕ => (f R : ℝ)) =o[atTop] (fun R : ℕ => (R : ℝ))) ∧
    -- Part 6, failure of bounded distance on all levels
    (∀ (k : ℕ) (f : ℕ → ℕ) (hf : Monotone f)
    (hu : ¬ ∃ K : ℕ, ∀ R, f R ≤ K),
      ∃ J : JumpSet, JumpsSymmetric J ∧ JumpsBelow J f ∧
      ∀ g, ¬ NearLines k J g (fullSlope k)) ∧
    -- Part 6, failure of convergence on all levels
    (∀ (k : ℕ) (f : ℕ → ℕ) (hf : Monotone f)
    (hu : ¬ (fun R : ℕ => (f R : ℝ)) =o[atTop] (fun R : ℕ => (R : ℝ))),
      ∃ J : JumpSet, JumpsSymmetric J ∧ JumpsBelow J f ∧
      ∀ g, ¬ SlopesConverge k J g (fullSlope k)) ∧
    -- Part 7
    (∃ decide : ℕ × List (ℕ+ × ℕ+) × ℕ × List Token → Bool, Computable decide ∧
      ∀ (k : ℕ) (J : List (ℕ+ × ℕ+)) (g : ℕ) (φ : LinFormula),
        decide (k, J, g, φ.word) = true ↔
          ∃ x y : ℕ, LevelPosition (fullBoard k) {w | w ∈ J} g (x, y) ∧ φ.Holds x y) ∧
    -- Part 8
    ((∀ s, 1 < halfSlopes s) ∧ LabelsUnbounded halfBoard ∧
    mu halfSlopes .plus = 1 / 2 ∧ mu halfSlopes .minus = 1 ∧
    ∀ T : ℕ, discrepancy halfBoard halfSlopes T ≤ 1 / 2) := by
  exact ⟨@forward_estimate, @occupancy, @bounded_error_forward, bounded_error_converse_fails,
    @exact_criterion, exact_criterion_upper, @exact_criterion_lower, @exact_criterion_independent,
    @sublinear_error_iff, @general_error_forward, @general_error_converse, power_error_admissible,
    general_error_converse_fails, full_board_slopes, full_board_bounded_iff, full_board_slopes_iff,
    full_board_bounded_violation, full_board_slopes_violation, level_formula_decidable,
    half_board_example⟩

end BoundedStripsWythoffGamesDeletedDiagonals
