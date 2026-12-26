/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The example of part 8

On `halfBoard` one has `Q_+(D) = ⌈D/2⌉` and `Q_-(D) = D` for natural `D`. The slopes
`λ_+ = 1 + 2 / √3` and `λ_- = √3` give the densities `μ_+ = 1/2` and `μ_- = 1`.
-/

@[expose] public section

open Filter

namespace BoundedStripsWythoffGamesDeletedDiagonals

theorem labelCount_halfBoard_plus (D : ℕ) :
    2 * labelCount halfBoard .plus (D : ℝ) = D + D % 2 := by
  rw [labelCount_natCast]
  induction D with
  | zero => simp
  | succ D ih =>
    have h1 : (halfBoard (Side.plus.signed D)).card = if D % 2 = 0 then 1 else 0 := by
      have h2 : ((Side.plus.signed D) ≤ 0 ∨ Even (Side.plus.signed D)) ↔ D % 2 = 0 := by
        simp only [Side.signed, Int.even_iff]
        omega
      unfold halfBoard
      by_cases h : D % 2 = 0
      · rw [ite_eq_left h, ite_eq_left (h2.2 h)]
        simp
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (h2.1 h'))]
        simp
    rw [Finset.sum_range_succ, mul_add, ih, h1]
    split_ifs with h <;> omega

theorem labelCount_halfBoard_minus (D : ℕ) : labelCount halfBoard .minus (D : ℝ) = D := by
  rw [labelCount_natCast]
  have h1 : ∀ e : ℕ, (halfBoard (Side.minus.signed e)).card = 1 := by
    intro e
    unfold halfBoard
    rw [ite_eq_left (Or.inl (by simp [Side.signed]))]
    simp
  simp [h1]

/-- Part 8, example. On `halfBoard` (`h = 1`, the diagonal `e` is kept exactly when `e ≤ 0` or `e`
is even), the slopes `λ_+ = 1 + 2 / √3` and `λ_- = √3` are greater than `1` and give `μ_+ = 1/2`,
`μ_- = 1` and `Δ(T) ≤ 1/2` for all `T`. Both label counts of this board are unbounded. -/
theorem half_board_example :
    (∀ s, 1 < halfSlopes s) ∧ LabelsUnbounded halfBoard ∧
    mu halfSlopes .plus = 1 / 2 ∧ mu halfSlopes .minus = 1 ∧
    ∀ T : ℕ, discrepancy halfBoard halfSlopes T ≤ 1 / 2 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hplus : mu halfSlopes .plus = 1 / 2 := by
    unfold mu alpha
    simp only [halfSlopes, Side.opp]
    generalize Real.sqrt 3 = r at hs h1
    have h2 : r ≠ 0 := by linarith
    have h3 : r + 1 ≠ 0 := by linarith
    have h4 : r + 2 ≠ 0 := by linarith
    have e1 : 1 - 1 / ((1 + 2 / r) * r) = (r + 1) / (r + 2) := by
      have : (1 + 2 / r) * r = r + 2 := by field_simp
      rw [this]
      field_simp
      ring
    rw [e1]
    field_simp
    nlinarith
  have hminus : mu halfSlopes .minus = 1 := by
    unfold mu alpha
    simp only [halfSlopes, Side.opp]
    generalize Real.sqrt 3 = r at hs h1
    have h2 : r ≠ 0 := by linarith
    have h3 : r + 1 ≠ 0 := by linarith
    have h4 : r + 2 ≠ 0 := by linarith
    have h5 : r - 1 ≠ 0 := by linarith
    have e1 : 1 - 1 / (r * (1 + 2 / r)) = (r + 1) / (r + 2) := by
      have : r * (1 + 2 / r) = r + 2 := by field_simp
      rw [this]
      field_simp
      ring
    have e2 : 1 - 1 / (1 + 2 / r) = 2 / (r + 2) := by
      have : 1 + 2 / r = (r + 2) / r := by field_simp
      rw [this]
      field_simp
      ring
    rw [e1, e2]
    field_simp
    nlinarith
  refine ⟨?_, ?_, hplus, hminus, fun T => ?_⟩
  · rintro (_ | _)
    · have : 0 < 2 / Real.sqrt 3 := by positivity
      simp only [halfSlopes]
      linarith
    · exact h1
  · refine labelsUnbounded_of _ fun s n => ⟨2 * n, by omega, ?_⟩
    have h : s.signed (2 * n) ≤ 0 ∨ Even (s.signed (2 * n)) := by
      cases s
      · right
        simp [Side.signed]
      · left
        simp only [Side.signed]
        omega
    unfold halfBoard
    rw [ite_eq_left h]
    exact Finset.univ_nonempty
  · have : Nonempty Side := ⟨.plus⟩
    refine ciSup_le ?_
    rintro ⟨_ | _, D, _⟩
    · simp only [countError, hplus]
      have h2 := labelCount_halfBoard_plus D
      have h3 : D % 2 ≤ 1 := by omega
      have h2' : (2 : ℝ) * labelCount halfBoard .plus (D : ℝ) = D + (D % 2 : ℕ) := by
        exact_mod_cast h2
      have h3' : ((D % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h3
      have h4 : (0 : ℝ) ≤ ((D % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith
    · simp only [countError, hminus, labelCount_halfBoard_minus]
      norm_num

end BoundedStripsWythoffGamesDeletedDiagonals
