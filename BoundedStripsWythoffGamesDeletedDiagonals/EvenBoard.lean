/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum

/-!
# The cold positions of `evenBoard`

Let `h = 1` and let there be no extra jumps. On the board that keeps the diagonal `e` exactly when
`e = 0` or the exponent of `2` in `|e|` is even, the cold positions are `(0, 0)`, `(a, 2a)` and
`(2a, a)`, where `a ≥ 1` has an even exponent of `2`.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals

/-- The exponent of `2` in `m` is even. -/
def EvenExp (m : ℕ) : Prop := Even (padicValNat 2 m)

/-- Doubling changes the parity of the exponent, so the numbers `a` and the numbers `2a` with
`EvenExp a` partition the positive integers. -/
theorem evenExp_two_mul {m : ℕ} (hm : 0 < m) : EvenExp (2 * m) ↔ ¬ EvenExp m := by
  unfold EvenExp
  rw [padicValNat.mul (by norm_num) hm.ne', padicValNat.self (by norm_num), add_comm,
    Nat.even_add_one]

/-- Odd numbers have exponent `0`. They supply infinitely many labels and infinitely many cold
positions. -/
theorem evenExp_odd (n : ℕ) : EvenExp (2 * n + 1) := by
  unfold EvenExp
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]
  exact Even.zero

/-- The set of positions that is shown to be the cold set. -/
def EvenCold (p : ℕ × ℕ) : Prop :=
  (p.1 = 0 ∧ p.2 = 0) ∨ (0 < p.1 ∧ EvenExp p.1 ∧ p.2 = 2 * p.1) ∨
    (0 < p.2 ∧ EvenExp p.2 ∧ p.1 = 2 * p.2)

/-- `EvenCold` is symmetric; this halves the case analysis below. -/
theorem EvenCold.swap {x y : ℕ} (h : EvenCold (x, y)) : EvenCold (y, x) := by
  rcases h with ⟨h1, h2⟩ | h | h
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- Which positions `evenBoard` keeps. -/
theorem present_evenBoard (x y : ℕ) :
    Present evenBoard (x, y) ↔ EvenExp ((y : ℤ) - (x : ℤ)).natAbs := by
  rw [present_zero_iff]
  unfold evenBoard EvenExp
  split_ifs with h
  · refine ⟨fun _ => ?_, fun _ => ⟨0, Finset.mem_univ _⟩⟩
    rcases h with h | h
    · rw [h]
      simp
    · exact h
  · simp only [Finset.not_nonempty_empty, false_iff]
    exact fun h' => h (Or.inr h')

/-- The set `EvenCold` consists of positions of the board. -/
theorem EvenCold.present {p : ℕ × ℕ} (h : EvenCold p) : Present evenBoard p := by
  obtain ⟨x, y⟩ := p
  rw [present_evenBoard]
  rcases h with ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
  · simp only at h1 h2
    subst h1 h2
    simp [EvenExp]
  · simp only at h1 h2
    have : ((y : ℤ) - (x : ℤ)).natAbs = x := by omega
    rwa [this]
  · simp only at h1 h2
    have : ((y : ℤ) - (x : ℤ)).natAbs = y := by omega
    rwa [this]

/-- Existence of a move into `EvenCold`, for positions with `x ≤ y`. -/
theorem evenCold_reach {x y : ℕ} (hxy : x ≤ y) (hA : EvenExp (y - x)) (hn : ¬ EvenCold (x, y)) :
    ∃ q : ℕ × ℕ, EvenCold q ∧ ((q.1 < x ∧ q.2 = y) ∨ (q.1 = x ∧ q.2 < y) ∨
      ∃ u, 0 < u ∧ x = q.1 + u ∧ y = q.2 + u) := by
  by_cases h0 : x = 0
  · have hy : y ≠ 0 := fun h => hn (Or.inl ⟨h0, h⟩)
    exact ⟨(0, 0), Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨h0.symm, by simp; omega⟩)⟩
  by_cases h1 : x = y
  · exact ⟨(0, 0), Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr ⟨x, by omega, by simp, by simp [h1]⟩)⟩
  by_cases hx : EvenExp x
  · rcases lt_trichotomy (2 * x) y with h2 | h2 | h2
    · exact ⟨(x, 2 * x), Or.inr (Or.inl ⟨by simp; omega, hx, rfl⟩), Or.inr (Or.inl ⟨rfl, h2⟩)⟩
    · exact absurd (Or.inr (Or.inl ⟨by simp; omega, hx, h2.symm⟩)) hn
    · refine ⟨(y - x, 2 * (y - x)), Or.inr (Or.inl ⟨by simp; omega, hA, rfl⟩),
        Or.inr (Or.inr ⟨x - (y - x), by omega, ?_, ?_⟩)⟩ <;> simp only <;> omega
  · obtain ⟨m, rfl | rfl⟩ : ∃ m, x = 2 * m ∨ x = 2 * m + 1 := ⟨x / 2, by omega⟩
    · have hm : 0 < m := by omega
      have hAm : EvenExp m := by
        by_contra h
        exact hx ((evenExp_two_mul hm).2 h)
      exact ⟨(2 * m, m), Or.inr (Or.inr ⟨hm, hAm, rfl⟩), Or.inr (Or.inl ⟨rfl, by simp; omega⟩)⟩
    · exact absurd (evenExp_odd m) hx

/-- The cold positions of `evenBoard` with no extra jumps. -/
theorem evenBoard_cold (p : ℕ × ℕ) : LevelPosition evenBoard ∅ 0 p ↔ EvenCold p := by
  have key : ∀ m, 0 < m → EvenExp m → ¬ EvenExp (2 * m) := fun m hm h h' =>
    (evenExp_two_mul hm).1 h' h
  have main : ∀ p, Present evenBoard p → (grundy evenBoard ∅ p = 0 ↔ EvenCold p) := by
    refine cold_iff EvenCold ?_ ?_
    · rintro ⟨x, y⟩ ⟨x', y'⟩ hp hq hq'
      have hlt := hq.sum_lt
      rcases hq with ⟨_, h | h | ⟨u, hu, h1, h2⟩ | ⟨w, hw, _⟩⟩
      · rcases hp with hp | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
        rcases hq' with hq' | ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩ <;> simp only at * <;> try omega
        exact key x' b0 b1 (by rwa [← b2, h.2])
      · rcases hp with hp | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
        rcases hq' with hq' | ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩ <;> simp only at * <;> try omega
        exact key y' b0 b1 (by rwa [← b2, h.1])
      · rcases hp with hp | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
        rcases hq' with hq' | ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩ <;> simp only at * <;> omega
      · exact absurd hw (Set.notMem_empty w)
    · rintro ⟨x, y⟩ hp hn
      rw [present_evenBoard] at hp
      rcases le_total x y with hxy | hxy
      · have he : ((y : ℤ) - (x : ℤ)).natAbs = y - x := by omega
        rw [he] at hp
        obtain ⟨q, hq, hm⟩ := evenCold_reach hxy hp hn
        refine ⟨q, ⟨hq.present, ?_⟩, hq⟩
        rcases hm with hm | hm | ⟨u, hu, h1, h2⟩
        · exact Or.inl hm
        · exact Or.inr (Or.inl hm)
        · exact Or.inr (Or.inr (Or.inl ⟨u, hu, by simpa using h1, by simpa using h2⟩))
      · have he : ((y : ℤ) - (x : ℤ)).natAbs = x - y := by omega
        rw [he] at hp
        obtain ⟨⟨a, b⟩, hq, hm⟩ := evenCold_reach hxy hp (fun h => hn h.swap)
        refine ⟨(b, a), ⟨hq.swap.present, ?_⟩, hq.swap⟩
        rcases hm with hm | hm | ⟨u, hu, h1, h2⟩
        · exact Or.inr (Or.inl ⟨hm.2, hm.1⟩)
        · exact Or.inl ⟨hm.2, hm.1⟩
        · exact Or.inr (Or.inr (Or.inl ⟨u, hu, by simpa using h2, by simpa using h1⟩))
  constructor
  · rintro ⟨h1, h2⟩
    exact (main p h1).1 h2
  · intro h
    exact ⟨h.present, (main p h.present).2 h⟩

/-- The level-`0` blocks of `evenBoard`, on either side. -/
theorem sideBlock_evenBoard (s : Side) (a b : ℕ) :
    SideBlock evenBoard ∅ 0 s a b ↔ b = 2 * a ∧ EvenExp a := by
  have h00 : EvenExp 0 := by simp [EvenExp]
  have hswap : EvenCold (b, a) ↔ EvenCold (a, b) := ⟨EvenCold.swap, EvenCold.swap⟩
  have main : a ≤ b ∧ EvenCold (a, b) ↔ b = 2 * a ∧ EvenExp a := by
    constructor
    · rintro ⟨h, ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h0, _, h2⟩⟩ <;> simp only at *
      · subst h1 h2
        exact ⟨rfl, h00⟩
      · exact ⟨h2, h1⟩
      · omega
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      rcases Nat.eq_zero_or_pos a with h | h
      · exact Or.inl ⟨h, by simp; omega⟩
      · exact Or.inr (Or.inl ⟨h, h2, h1⟩)
  cases s
  · simp only [SideBlock, levelBlock_zero_iff, evenBoard_cold]
    exact main
  · simp only [SideBlock, levelBlock_zero_iff, evenBoard_cold, hswap]
    exact main

/-- Every row and every column of `evenBoard` contains a cold position. -/
theorem meetsAllLines_evenBoard : MeetsAllLines evenBoard ∅ 0 := by
  have row : ∀ i, ∃ j, EvenCold (i, j) := by
    intro i
    rcases Nat.eq_zero_or_pos i with h | h
    · exact ⟨0, Or.inl ⟨h, rfl⟩⟩
    by_cases hi : EvenExp i
    · exact ⟨2 * i, Or.inr (Or.inl ⟨h, hi, rfl⟩)⟩
    · obtain ⟨m, rfl | rfl⟩ : ∃ m, i = 2 * m ∨ i = 2 * m + 1 := ⟨i / 2, by omega⟩
      · have hm : 0 < m := by omega
        refine ⟨m, Or.inr (Or.inr ⟨hm, ?_, rfl⟩)⟩
        by_contra h'
        exact hi ((evenExp_two_mul hm).2 h')
      · exact absurd (evenExp_odd m) hi
  constructor
  · intro i
    obtain ⟨j, hj⟩ := row i
    exact ⟨j, (levelBlock_zero_iff _ _ _ _ _).2 ((evenBoard_cold _).2 hj)⟩
  · intro j
    obtain ⟨i, hi⟩ := row j
    exact ⟨i, (levelBlock_zero_iff _ _ _ _ _).2 ((evenBoard_cold _).2 hi.swap)⟩

/-- `evenBoard` meets the standing assumption. -/
theorem labelsUnbounded_evenBoard : LabelsUnbounded evenBoard := by
  refine labelsUnbounded_of _ fun s n => ⟨2 * n + 1, by omega, ?_⟩
  have h : (s.signed (2 * n + 1)).natAbs = 2 * n + 1 := by
    cases s <;> simp only [Side.signed] <;> omega
  unfold evenBoard
  rw [ite_eq_left_of_eq_true]
  · exact ⟨0, Finset.mem_univ _⟩
  · rw [h]
    exact eq_true (Or.inr (evenExp_odd n))

end BoundedStripsWythoffGamesDeletedDiagonals
