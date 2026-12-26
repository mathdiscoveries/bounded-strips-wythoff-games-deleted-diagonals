/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Set

/-!
# Counting lemmas

Two facts about finite sets that Section 3 of the written proof uses: counting along a relation, and
a lower bound for a sum of natural numbers when no value is taken more than `h` times.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals

/-- Counting along a relation; used wherever the written proof says that one object determines another. -/
theorem card_le_of_rel {α β : Type} {s : Finset α} {t : Finset β} (r : α → β → Prop)
    (h1 : ∀ a ∈ s, ∃ b ∈ t, r a b) (h2 : ∀ a ∈ s, ∀ a' ∈ s, ∀ b, r a b → r a' b → a = a') :
    s.card ≤ t.card := by
  classical
  refine Finset.card_le_card_of_forall_subsingleton r h1 fun b _ => ?_
  rintro a ⟨ha, hr⟩ a' ⟨ha', hr'⟩
  exact h2 a ha a' ha' b hr hr'

/-- The lower bound for the sums in the proof of Lemma 9. For `h ≥ 1` it says that a sum of `q`
natural numbers, with at most `h` of them equal to any one value, is at least `q² / (2h) - q / 2`.
The case `h = 1` covers distinct values. -/
theorem sq_card_le_sum {α : Type} (h : ℕ) (s : Finset α) (f : α → ℕ)
    (hf : ∀ v, (s.filter (fun x => f x = v)).card ≤ h) :
    s.card * s.card ≤ 2 * h * ∑ x ∈ s, f x + h * s.card := by
  classical
  induction hn : ∑ x ∈ s, f x using Nat.strong_induction_on generalizing s f with
  | _ n ih =>
    subst hn
    set z := s.filter (fun x => f x = 0) with hz
    set r := s.filter (fun x => ¬ f x = 0) with hr
    have hcard : z.card + r.card = s.card := Finset.card_filter_add_card_filter_not _
    have hz0 : z.card ≤ h := hf 0
    rcases Nat.eq_zero_or_pos r.card with h0 | h0
    · have h1 : s.card ≤ h := by omega
      calc s.card * s.card ≤ h * s.card := Nat.mul_le_mul_right _ h1
        _ ≤ _ := Nat.le_add_left _ _
    · have hsum : ∑ x ∈ s, f x = ∑ x ∈ r, (f x - 1) + r.card := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun x => f x = 0) f,
          Finset.sum_eq_zero (fun x hx => (Finset.mem_filter.1 hx).2), zero_add,
          Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have := (Finset.mem_filter.1 hx).2
        omega
      have hfib : ∀ v, (r.filter (fun x => f x - 1 = v)).card ≤ h := by
        intro v
        refine (Finset.card_le_card ?_).trans (hf (v + 1))
        intro x hx
        simp only [hr, Finset.mem_filter] at hx ⊢
        exact ⟨hx.1.1, by omega⟩
      have h1 := ih _ (by omega) r (fun x => f x - 1) hfib rfl
      rw [hsum, ← hcard]
      set S := ∑ x ∈ r, (f x - 1)
      nlinarith [Nat.mul_le_mul_right r.card hz0, Nat.mul_le_mul_right z.card hz0]

end BoundedStripsWythoffGamesDeletedDiagonals
