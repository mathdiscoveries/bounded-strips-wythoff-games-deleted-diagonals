/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BoundedStripsWythoffGamesDeletedDiagonals.Defs

/-!
# First facts about Grundy values

The recursion equation of `grundy`, the two defining properties of the least excluded number for the
finite sets that occur, and the shape of positions on a board with `h = 1`.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals

variable {k : ℕ} {L : Board k} {J : JumpSet}

/-- Every move goes down in both coordinates, weakly; this makes follower sets finite. -/
theorem Move.le {p q : ℕ × ℕ} (h : Move L J p q) : q.1 ≤ p.1 ∧ q.2 ≤ p.2 := by
  rcases h with ⟨_, h | h | ⟨u, hu, h1, h2⟩ | ⟨w, _, h1, h2⟩⟩
  · exact ⟨h.1.le, h.2.le⟩
  · exact ⟨h.1.le, h.2.le⟩
  · exact ⟨h1 ▸ Nat.le_add_right _ _, h2 ▸ Nat.le_add_right _ _⟩
  · exact ⟨h1 ▸ Nat.le_add_right _ _, h2 ▸ Nat.le_add_right _ _⟩

/-- The measure on which the recursion for `grundy` runs. -/
theorem Move.sum_lt {p q : ℕ × ℕ} (h : Move L J p q) : q.1 + q.2 < p.1 + p.2 := by
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  rcases h with ⟨_, h | h | ⟨u, hu, h1, h2⟩ | ⟨w, _, h1, h2⟩⟩
  · omega
  · omega
  · have := Nat.mul_pos hk hu
    omega
  · have := Nat.mul_pos hk w.1.pos
    omega

/-- The set whose least excluded number is taken in the definition of `grundy`. -/
def followerValues (L : Board k) (J : JumpSet) (p : ℕ × ℕ) : Set ℕ :=
  {n | ∃ q, Move L J p q ∧ grundy L J q = n}

/-- The recursion equation in terms of `followerValues`. -/
theorem grundy_eq (p : ℕ × ℕ) : grundy L J p = mex (followerValues L J p) := by
  rw [grundy]
  congr 1
  ext n
  simp [followerValues]

/-- Needed so that `mex` is applied only to sets that miss some number. -/
theorem followerValues_finite (p : ℕ × ℕ) : (followerValues L J p).Finite := by
  have h : ((Set.Iic p.1 ×ˢ Set.Iic p.2).image (grundy L J)).Finite :=
    ((Set.finite_Iic _).prod (Set.finite_Iic _)).image _
  refine h.subset ?_
  rintro n ⟨q, hq, rfl⟩
  exact ⟨q, ⟨hq.le.1, hq.le.2⟩, rfl⟩

/-- First defining property of the least excluded number. -/
theorem mex_notMem {S : Set ℕ} (hS : S.Finite) : mex S ∉ S :=
  Nat.sInf_mem hS.infinite_compl.nonempty

/-- Second defining property of the least excluded number. -/
theorem mem_of_lt_mex {S : Set ℕ} {n : ℕ} (h : n < mex S) : n ∈ S := by
  by_contra hn
  exact absurd (Nat.sInf_le (s := Sᶜ) hn) (not_le.mpr h)

/-- The least excluded number is determined by its two defining properties. -/
theorem mex_eq {S : Set ℕ} {n : ℕ} (h1 : n ∉ S) (h2 : ∀ m < n, m ∈ S) : mex S = n := by
  apply le_antisymm (Nat.sInf_le h1)
  by_contra h
  have h3 : sInf Sᶜ ∈ Sᶜ := Nat.sInf_mem ⟨n, h1⟩
  exact h3 (h2 _ (not_le.mp h))

/-- A move never joins two positions of equal value. -/
theorem Move.grundy_ne {p q : ℕ × ℕ} (h : Move L J p q) : grundy L J q ≠ grundy L J p := by
  intro e
  have := mex_notMem (followerValues_finite (L := L) (J := J) p)
  rw [← grundy_eq] at this
  exact this ⟨q, h, e⟩

/-- Every smaller value is reached in one move. -/
theorem exists_move_of_lt {p : ℕ × ℕ} {n : ℕ} (h : n < grundy L J p) :
    ∃ q, Move L J p q ∧ grundy L J q = n := by
  rw [grundy_eq] at h
  exact mem_of_lt_mex h

/-- The usual way to compute a value from the values of the followers. -/
theorem grundy_eq_of {p : ℕ × ℕ} {n : ℕ} (h1 : ∀ q, Move L J p q → grundy L J q ≠ n)
    (h2 : ∀ m < n, ∃ q, Move L J p q ∧ grundy L J q = m) : grundy L J p = n := by
  rw [grundy_eq]
  exact mex_eq (fun ⟨q, hq, e⟩ => h1 q hq e) h2

/-- The kernel test: a set of positions that no move joins, and into which every other present
position has a move, is the set of cold positions. It is used for explicit boards. -/
theorem cold_iff (P : ℕ × ℕ → Prop)
    (h1 : ∀ p q, P p → Move L J p q → ¬ P q)
    (h2 : ∀ p, Present L p → ¬ P p → ∃ q, Move L J p q ∧ P q) (p : ℕ × ℕ) (hp : Present L p) :
    grundy L J p = 0 ↔ P p := by
  induction hn : p.1 + p.2 using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    subst hn
    constructor
    · intro h0
      by_contra hP
      obtain ⟨q, hq, hPq⟩ := h2 p hp hP
      exact hq.grundy_ne (((ih _ hq.sum_lt q hq.1 rfl).2 hPq).trans h0.symm)
    · intro hP
      refine grundy_eq_of (fun q hq h0 => ?_) (fun m hm => absurd hm (Nat.not_lt_zero m))
      exact h1 p q hP hq ((ih _ hq.sum_lt q hq.1 rfl).1 h0)

/-- For `h = 1` the board is `ℕ × ℕ` with entire signed diagonals deleted. -/
theorem present_zero_iff (L : Board 0) (x y : ℕ) :
    Present L (x, y) ↔ (L ((y : ℤ) - (x : ℤ))).Nonempty := by
  unfold Present
  simp only [pow_zero, Nat.div_one, Nat.mod_one, Nat.xor_self]
  constructor
  · rintro ⟨c, hc, -⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hc, by have := c.isLt; simp at this; omega⟩

/-- For `h = 1` a block is a single position. -/
theorem levelBlock_zero_iff (L : Board 0) (J : JumpSet) (g i j : ℕ) :
    LevelBlock L J g i j ↔ LevelPosition L J g (i, j) := by
  unfold LevelBlock
  constructor
  · rintro ⟨r, t, hr, ht, h⟩
    have hr0 : r = 0 := by simpa using hr
    have ht0 : t = 0 := by simpa using ht
    simpa [hr0, ht0] using h
  · intro h
    exact ⟨0, 0, by simp, by simp, by simpa using h⟩

/-- The origin has no followers. Used for examples. -/
theorem grundy_origin (L : Board k) (J : JumpSet) : grundy L J (0, 0) = 0 :=
  grundy_eq_of (fun q hq => by have := hq.sum_lt; simp at this)
    (fun m hm => absurd hm (Nat.not_lt_zero m))

/-- `Q_s` is nondecreasing. -/
theorem labelCount_mono (L : Board k) (s : Side) : Monotone (labelCount L s) := by
  intro x y h
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.ceil_mono h))

/-- `Q_s` at natural arguments, without the ceiling. -/
theorem labelCount_natCast (L : Board k) (s : Side) (n : ℕ) :
    labelCount L s (n : ℝ) = ∑ e ∈ Finset.range n, (L (s.signed e)).card := by
  simp [labelCount]

/-- A convenient test for the standing assumption on explicit boards. -/
theorem labelsUnbounded_of (L : Board k)
    (h : ∀ s : Side, ∀ n : ℕ, ∃ e, n ≤ e ∧ (L (s.signed e)).Nonempty) : LabelsUnbounded L := by
  intro s
  refine Filter.tendsto_atTop_atTop_of_monotone (labelCount_mono L s) (fun b => ?_)
  induction b with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨e, he, hne⟩ := h s ⌈x⌉₊
    refine ⟨((e + 1 : ℕ) : ℝ), ?_⟩
    rw [labelCount_natCast, Finset.sum_range_succ, ← labelCount_natCast]
    have h1 := labelCount_mono L s ((Nat.le_ceil x).trans (Nat.cast_le.mpr he))
    have h2 := hne.card_pos
    omega

end BoundedStripsWythoffGamesDeletedDiagonals
