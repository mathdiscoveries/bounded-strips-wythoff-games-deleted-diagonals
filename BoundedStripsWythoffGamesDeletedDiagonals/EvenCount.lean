/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.EvenBoard
public import BoundedStripsWythoffGamesDeletedDiagonals.FullSlopes
public import BoundedStripsWythoffGamesDeletedDiagonals.Necessity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The label counts of the even board

Theorem 18(2) of the written proof. With part (1), in the module `EvenBoard`, it shows that bounded
strips do not force a bounded counting error.
-/

@[expose] public section

open Filter Asymptotics

namespace BoundedStripsWythoffGamesDeletedDiagonals

theorem card_evenBoard (s : Side) (e : ℕ) [Decidable (EvenExp e)] :
    (evenBoard (s.signed e)).card = if EvenExp e then 1 else 0 := by
  have h1 : (s.signed e).natAbs = e := by cases s <;> simp [Side.signed]
  have h2 : (s.signed e = 0 ∨ Even (padicValNat 2 (s.signed e).natAbs)) ↔ EvenExp e := by
    rw [h1]
    refine ⟨?_, Or.inr⟩
    rintro (h | h)
    · rw [h] at h1
      simp only [Int.natAbs_zero] at h1
      rw [← h1]
      simp [EvenExp]
    · exact h
  unfold evenBoard
  by_cases h : EvenExp e
  · rw [ite_eq_left h, ite_eq_left_of_eq_true]
    · simp
    · exact eq_true (h2.2 h)
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (h2.1 h'))]
    simp

/-- The recursion for the count. Below `4 D + 2` there are `2 D + 1` odd numbers, and the even numbers
counted there are the numbers `4 m` with `m < D + 1` counted. -/
theorem labelCount_evenBoard_rec (s : Side) (D : ℕ) :
    labelCount evenBoard s ((4 * D + 2 : ℕ) : ℝ) =
      labelCount evenBoard s ((D + 1 : ℕ) : ℝ) + (2 * D + 1) := by
  classical
  have h0 : EvenExp 0 := by simp [EvenExp]
  simp only [labelCount_natCast, card_evenBoard]
  induction D with
  | zero =>
    have h1 : EvenExp 1 := evenExp_odd 0
    rw [show 4 * 0 + 2 = 0 + 1 + 1 by norm_num, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, ite_eq_left h0, ite_eq_left (by simpa using h1)]
  | succ D ih =>
    have e1 : ¬ EvenExp (4 * D + 2) := by
      rw [show 4 * D + 2 = 2 * (2 * D + 1) by ring, evenExp_two_mul (by omega)]
      exact not_not.2 (evenExp_odd D)
    have e2 : EvenExp (4 * D + 3) := by
      rw [show 4 * D + 3 = 2 * (2 * D + 1) + 1 by ring]
      exact evenExp_odd _
    have e3 : EvenExp (4 * D + 4) ↔ EvenExp (D + 1) := by
      rw [show 4 * D + 4 = 2 * (2 * (D + 1)) by ring, evenExp_two_mul (by omega),
        evenExp_two_mul (by omega), not_not]
    have e4 : EvenExp (4 * D + 5) := by
      rw [show 4 * D + 5 = 2 * (2 * D + 2) + 1 by ring]
      exact evenExp_odd _
    rw [show 4 * (D + 1) + 2 = 4 * D + 2 + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ _ (D + 1)]
    simp only [e1, e2, e3, e4, ite_true, ite_false]
    ring

/-- The values `Q_s(D_n) - (2/3) D_n = (n + 1) / 3` along `D_0 = 1`, `D_{n+1} = 4 D_n - 2`. -/
theorem exists_evenBoard_error (s : Side) (n : ℕ) :
    ∃ D : ℕ, (labelCount evenBoard s ((D + 1 : ℕ) : ℝ) : ℝ) - 2 / 3 * ((D + 1 : ℕ) : ℝ) =
      ((n : ℝ) + 1) / 3 := by
  classical
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    have h0 : EvenExp 0 := by simp [EvenExp]
    rw [labelCount_natCast]
    simp only [card_evenBoard]
    rw [Finset.sum_range_succ, Finset.sum_range_zero, ite_eq_left h0]
    norm_num
  | succ n ih =>
    obtain ⟨D, hD⟩ := ih
    refine ⟨4 * D + 1, ?_⟩
    have h1 := labelCount_evenBoard_rec s D
    rw [show 4 * D + 1 + 1 = 4 * D + 2 by ring, h1]
    push_cast at hD ⊢
    linarith

theorem mu_two (s : Side) : mu (fun _ => 2) s = 2 / 3 := by
  rw [mu_const 2 (by norm_num)]
  norm_num

/-- Part 3(b). The converse of part 3(a) is false in general. On `evenBoard` (`h = 1`, the
diagonal `e` is kept exactly when `e = 0` or the exponent of `2` in `|e|` is even), with `J`
empty, `g = 0` and `λ_+ = λ_- = 2`, one has `μ_+ = μ_- = 2/3`, both label counts are unbounded,
every level-`0` block has `b = 2 a` exactly, and `Q_s(D) - (2/3) D` is unbounded for both signs.
-/
theorem bounded_error_converse_fails :
    (∀ s, mu (fun _ => 2) s = 2 / 3) ∧
    LabelsUnbounded evenBoard ∧
    (∀ s a b, SideBlock evenBoard ∅ 0 s a b → b = 2 * a) ∧
    (∀ s, ∀ C : ℝ, ∃ D : ℕ, C < |(labelCount evenBoard s (D : ℝ) : ℝ) - 2 / 3 * (D : ℝ)|) := by
  refine ⟨mu_two, labelsUnbounded_evenBoard, fun s a b h => ((sideBlock_evenBoard s a b).1 h).1,
    fun s C => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * C)
  obtain ⟨D, hD⟩ := exists_evenBoard_error s n
  refine ⟨D + 1, ?_⟩
  rw [hD]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  linarith

/-- The remark after Theorem 18: `Γ ≤ 4` on this board, by the necessity bound with `K₀ = 0`. -/
theorem gamma_evenBoard_le : gamma evenBoard (fun _ => 2) ≤ 4 := by
  have h := exact_criterion_lower evenBoard labelsUnbounded_evenBoard ∅ Set.finite_empty
    (fun _ => 2) (fun _ => one_lt_two) 0 0
    (fun s a b h => by simp [((sideBlock_evenBoard s a b).1 h).1])
  refine h.trans (le_of_eq ?_)
  norm_num

/-- Part 5, failure for `F = 1`. The constant function `F = 1` satisfies the conditions of the
forward implication, but the reverse implication fails for it in general: on `evenBoard` with `J`
empty, `g = 0` and `λ_+ = λ_- = 2`, every row and every column contains a level-`0` block and `b =
λ_s a + O(1)` on both sides, while `Q_s(D) = μ_s D + O(1)` fails for both signs. -/
theorem general_error_converse_fails :
    IsErrorFunction (fun _ => 1) ∧
    LabelsUnbounded evenBoard ∧
    (fun T : ℕ => (jumpCount ∅ (T : ℝ) : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) ∧
    MeetsAllLines evenBoard ∅ 0 ∧
    BlocksWithin evenBoard ∅ 0 (fun _ => 2) (fun _ => 1) ∧
    (∀ s, ¬ countError evenBoard (fun _ => 2) s =O[atTop] (fun _ : ℕ => (1 : ℝ))) := by
  refine ⟨⟨fun _ _ _ => le_rfl, fun _ => le_rfl, ?_, isBigO_refl _ _⟩, labelsUnbounded_evenBoard,
    ?_, meetsAllLines_evenBoard, ⟨0, fun s a b h => ?_⟩, fun s h => ?_⟩
  · exact isLittleO_const_left.2 (Or.inr
      (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop))
  · have : (fun T : ℕ => (jumpCount ∅ (T : ℝ) : ℝ)) = fun _ => 0 := by
      funext T
      simp [jumpCount]
    rw [this]
    exact isBigO_zero _ _
  · rw [((sideBlock_evenBoard s a b).1 h).1]
    simp
  · obtain ⟨C, hC, hCb⟩ := bound_of_isBigO_nat_atTop h
    obtain ⟨D, hD⟩ := bounded_error_converse_fails.2.2.2 s C
    have h1 := @hCb D one_ne_zero
    rw [Real.norm_eq_abs, norm_one, mul_one, countError, mu_two] at h1
    linarith

end BoundedStripsWythoffGamesDeletedDiagonals
