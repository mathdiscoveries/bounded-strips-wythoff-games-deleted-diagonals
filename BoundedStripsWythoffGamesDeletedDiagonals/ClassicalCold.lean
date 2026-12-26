/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-!
# Cold positions of the classical game reach far in both coordinates

For `h = 1`, the full board and no extra jumps, every row has a cold position, and there are cold
positions whose two coordinates are both large. The examples in `Sanity.lean` use this.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals

/-- Every position is on the full board. -/
theorem present_fullBoard (k : ℕ) (p : ℕ × ℕ) : Present (fullBoard k) p :=
  ⟨⟨(p.1 % 2 ^ k) ^^^ (p.2 % 2 ^ k), Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos k))
    (Nat.mod_lt _ (Nat.two_pow_pos k))⟩, Finset.mem_univ _, rfl⟩

/-- Two positions of equal value never lie in one row or one column of a full board. -/
theorem fullBoard_line_unique {k : ℕ} {J : JumpSet} {x x' y y' : ℕ}
    (h : grundy (fullBoard k) J (x, y) = grundy (fullBoard k) J (x', y')) :
    (x = x' → y = y') ∧ (y = y' → x = x') := by
  constructor
  · rintro rfl
    rcases lt_trichotomy y y' with h1 | h1 | h1
    · exact absurd h (Move.grundy_ne (p := (x, y'))
        ⟨present_fullBoard k _, Or.inr (Or.inl ⟨rfl, h1⟩)⟩)
    · exact h1
    · exact absurd h.symm (Move.grundy_ne (p := (x, y))
        ⟨present_fullBoard k _, Or.inr (Or.inl ⟨rfl, h1⟩)⟩)
  · rintro rfl
    rcases lt_trichotomy x x' with h1 | h1 | h1
    · exact absurd h (Move.grundy_ne (p := (x', y))
        ⟨present_fullBoard k _, Or.inl ⟨h1, rfl⟩⟩)
    · exact h1
    · exact absurd h.symm (Move.grundy_ne (p := (x, y))
        ⟨present_fullBoard k _, Or.inl ⟨h1, rfl⟩⟩)

/-- Every row of the classical game has a cold position. -/
theorem classical_row_cold (x : ℕ) : ∃ y, grundy (fullBoard 0) ∅ (x, y) = 0 := by
  by_contra hno
  push Not at hno
  have hmove : ∀ y, ∃ r : ℕ × Bool, r.1 < x ∧
      (r.2 = true → grundy (fullBoard 0) ∅ (r.1, y) = 0) ∧
      (r.2 = false → ∃ z, y = z + (x - r.1) ∧ grundy (fullBoard 0) ∅ (r.1, z) = 0) := by
    intro y
    obtain ⟨⟨a, b⟩, ⟨_, h | h | ⟨u, hu, h1, h2⟩ | ⟨w, hw, _⟩⟩, h0⟩ :=
      exists_move_of_lt (Nat.pos_of_ne_zero (hno y))
    · simp only at h
      exact ⟨(a, true), h.1, fun _ => h.2 ▸ h0, by simp⟩
    · simp only at h
      exact absurd (h.1 ▸ h0) (hno b)
    · simp only [pow_zero, one_mul] at h1 h2
      exact ⟨(a, false), by simp only; omega, by simp, fun _ => ⟨b, by simp only; omega, h0⟩⟩
    · exact absurd hw (Set.notMem_empty w)
  choose f hf1 hf2 hf3 using hmove
  have hmaps : ∀ y ∈ Finset.range (x * 2 + 1),
      f y ∈ Finset.range x ×ˢ (Finset.univ : Finset Bool) := fun y _ =>
    Finset.mem_product.2 ⟨Finset.mem_range.2 (hf1 y), Finset.mem_univ _⟩
  obtain ⟨y, -, y', -, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) hmaps
  apply hne
  cases hb : (f y).2 with
  | true =>
    have h1 := hf2 y hb
    have h2 := hf2 y' (he ▸ hb)
    rw [← he] at h2
    exact (fullBoard_line_unique (h1.trans h2.symm)).1 rfl
  | false =>
    obtain ⟨z, h1, h1'⟩ := hf3 y hb
    obtain ⟨z', h2, h2'⟩ := hf3 y' (he ▸ hb)
    rw [← he] at h2 h2'
    have := (fullBoard_line_unique (h1'.trans h2'.symm)).1 rfl
    omega

/-- Cold positions of the classical game with both coordinates at least `N`. -/
theorem classical_cold_far (N : ℕ) :
    ∃ x y, N ≤ x ∧ N ≤ y ∧ LevelPosition (fullBoard 0) ∅ 0 (x, y) := by
  choose f hf using classical_row_cold
  by_contra hno
  push Not at hno
  have hmaps : ∀ i ∈ Finset.range (N + 1), f (N + i) ∈ Finset.range N := by
    intro i _
    by_contra h
    exact hno (N + i) (f (N + i)) (by omega) (by simpa using h) ⟨present_fullBoard 0 _, hf _⟩
  obtain ⟨i, -, j, -, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) hmaps
  have := (fullBoard_line_unique ((hf (N + i)).trans (hf (N + j)).symm)).2 he
  omega

end BoundedStripsWythoffGamesDeletedDiagonals
