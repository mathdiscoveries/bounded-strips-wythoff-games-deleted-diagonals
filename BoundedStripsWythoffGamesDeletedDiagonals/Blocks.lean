/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Reduction to blocks

Sections 1 and 2 of the written proof, up to Lemma 5. `blockValue L J (i, j, c)` is defined by the
block recurrence, and `grundy_eq_blockValue` says that it is the Grundy value of every present
position of block `(i, j)` whose remainders have XOR `c`. `BlockSystem` collects the properties of
block values that the later sections use; it is stable under exchanging the two coordinates.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals

variable {k : ℕ} {L : Board k} {J : JumpSet}

/-- One step of the block recurrence, from the triple `τ = (i, j, c)` to the triple `σ`: the label
of `σ` is allowed, and `σ` lies earlier in the same row, or earlier in the same column, or earlier on
the same labelled diagonal, or one jump of `J` back with the same label, or in the same block with a
smaller label. -/
def BlockStep (L : Board k) (J : JumpSet) (τ σ : ℕ × ℕ × Fin (2 ^ k)) : Prop :=
  σ.2.2 ∈ L ((σ.2.1 : ℤ) - (σ.1 : ℤ)) ∧
    ((σ.1 = τ.1 ∧ σ.2.1 < τ.2.1) ∨
     (σ.1 < τ.1 ∧ σ.2.1 = τ.2.1) ∨
     (∃ u : ℕ, 0 < u ∧ τ.1 = σ.1 + u ∧ τ.2.1 = σ.2.1 + u ∧ σ.2.2 = τ.2.2) ∨
     (∃ w ∈ J, τ.1 = σ.1 + (w.1 : ℕ) ∧ τ.2.1 = σ.2.1 + (w.2 : ℕ) ∧ σ.2.2 = τ.2.2) ∨
     (σ.1 = τ.1 ∧ σ.2.1 = τ.2.1 ∧ σ.2.2 < τ.2.2))

/-- The measure on which the block recurrence runs. -/
theorem BlockStep.measure_lt {τ σ : ℕ × ℕ × Fin (2 ^ k)} (h : BlockStep L J τ σ) :
    2 ^ k * (σ.1 + σ.2.1) + (σ.2.2 : ℕ) < 2 ^ k * (τ.1 + τ.2.1) + (τ.2.2 : ℕ) := by
  have hc := σ.2.2.isLt
  have key : σ.1 + σ.2.1 < τ.1 + τ.2.1 →
      2 ^ k * (σ.1 + σ.2.1) + (σ.2.2 : ℕ) < 2 ^ k * (τ.1 + τ.2.1) + (τ.2.2 : ℕ) := by
    intro h1
    have h2 : 2 ^ k * (σ.1 + σ.2.1 + 1) ≤ 2 ^ k * (τ.1 + τ.2.1) := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add_one] at h2
    omega
  rcases h with ⟨_, h | h | ⟨u, hu, h1, h2, _⟩ | ⟨w, _, h1, h2, _⟩ | ⟨h1, h2, h3⟩⟩
  · exact key (by omega)
  · exact key (by omega)
  · exact key (by omega)
  · have := w.1.pos
    exact key (by omega)
  · rw [h1, h2]
    exact Nat.add_lt_add_left h3 _

/-- The function `v` of Proposition 2, defined by the block recurrence. -/
noncomputable def blockValue (L : Board k) (J : JumpSet) (τ : ℕ × ℕ × Fin (2 ^ k)) : ℕ :=
  mex {n | ∃ σ, ∃ _h : BlockStep L J τ σ, blockValue L J σ = n}
termination_by 2 ^ k * (τ.1 + τ.2.1) + (τ.2.2 : ℕ)
decreasing_by exact _h.measure_lt

/-- Needed so that `mex` is applied only to sets that miss some number. -/
theorem blockStep_finite (τ : ℕ × ℕ × Fin (2 ^ k)) :
    {n | ∃ σ, BlockStep L J τ σ ∧ blockValue L J σ = n}.Finite := by
  have h : ((Set.Iic τ.1 ×ˢ (Set.Iic τ.2.1 ×ˢ (Set.univ : Set (Fin (2 ^ k))))).image
      (blockValue L J)).Finite :=
    ((Set.finite_Iic _).prod ((Set.finite_Iic _).prod Set.finite_univ)).image _
  refine h.subset ?_
  rintro n ⟨σ, hσ, rfl⟩
  refine ⟨σ, ⟨?_, ?_, Set.mem_univ _⟩, rfl⟩ <;>
  · simp only [Set.mem_Iic]
    rcases hσ with ⟨_, h | h | ⟨u, hu, h1, h2, _⟩ | ⟨w, _, h1, h2, _⟩ | ⟨h1, h2, h3⟩⟩ <;> omega

theorem blockValue_eq (τ : ℕ × ℕ × Fin (2 ^ k)) :
    blockValue L J τ = mex {n | ∃ σ, BlockStep L J τ σ ∧ blockValue L J σ = n} := by
  rw [blockValue]
  congr 1
  ext n
  simp

/-- Values differ along a step of the recurrence. With the last kind of step this is Proposition
2(a). -/
theorem BlockStep.value_ne {τ σ : ℕ × ℕ × Fin (2 ^ k)} (h : BlockStep L J τ σ) :
    blockValue L J σ ≠ blockValue L J τ := by
  intro e
  have h1 := mex_notMem (blockStep_finite (L := L) (J := J) τ)
  rw [← blockValue_eq] at h1
  exact h1 ⟨σ, h, e⟩

/-- Every smaller value occurs along a step of the recurrence; the source of Lemma 5. -/
theorem exists_blockStep_of_lt {τ : ℕ × ℕ × Fin (2 ^ k)} {n : ℕ} (h : n < blockValue L J τ) :
    ∃ σ, BlockStep L J τ σ ∧ blockValue L J σ = n := by
  rw [blockValue_eq] at h
  exact mem_of_lt_mex h

/-- Lemma 1, the part that says that the label of the block itself is not reached, for columns. -/
theorem xor_cancel_right {a b c : ℕ} (h : a ^^^ c = b ^^^ c) : a = b := by
  have := congrArg (· ^^^ c) h
  simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this

/-- Lemma 1, the same for rows. -/
theorem xor_cancel_left {a b c : ℕ} (h : c ^^^ a = c ^^^ b) : a = b := by
  rw [Nat.xor_comm c a, Nat.xor_comm c b] at h
  exact xor_cancel_right h

/-- Lemma 1, the part that says which labels are reached inside a block. -/
theorem xor_reach {r t c : ℕ} (h : c < r ^^^ t) :
    (∃ r' < r, r' ^^^ t = c) ∨ (∃ t' < t, r ^^^ t' = c) := by
  rcases Nat.lt_xor_cases h with h | h
  · exact Or.inl ⟨c ^^^ t, h, by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
  · exact Or.inr ⟨c ^^^ r, h, by rw [Nat.xor_comm c r, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]⟩

/-- The label of a pair of remainders. By Lemma 1 it is below `h`. -/
def xorLabel (k r t : ℕ) (hr : r < 2 ^ k) (ht : t < 2 ^ k) : Fin (2 ^ k) :=
  ⟨r ^^^ t, Nat.xor_lt_two_pow hr ht⟩

/-- Presence in block coordinates. -/
theorem present_block {i j r t : ℕ} (hr : r < 2 ^ k) (ht : t < 2 ^ k) :
    Present L (2 ^ k * i + r, 2 ^ k * j + t) ↔ xorLabel k r t hr ht ∈ L ((j : ℤ) - (i : ℤ)) := by
  have hk := Nat.two_pow_pos k
  unfold Present
  simp only [Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt ht, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt ht]
  constructor
  · rintro ⟨c, hc, h⟩
    rwa [show xorLabel k r t hr ht = c from Fin.ext h.symm]
  · intro h
    exact ⟨_, h, rfl⟩

/-- Proposition 2(b), the block recurrence: the Grundy value of a present position depends only on
its block and on the XOR of its remainders. -/
theorem grundy_eq_blockValue {i j r t : ℕ} (hr : r < 2 ^ k) (ht : t < 2 ^ k)
    (hp : xorLabel k r t hr ht ∈ L ((j : ℤ) - (i : ℤ))) :
    grundy L J (2 ^ k * i + r, 2 ^ k * j + t) = blockValue L J (i, j, xorLabel k r t hr ht) := by
  have hk := Nat.two_pow_pos k
  induction hn : (2 ^ k * i + r) + (2 ^ k * j + t) using Nat.strong_induction_on
    generalizing i j r t with
  | _ n ih =>
    subst hn
    have mulLt : ∀ {a b : ℕ}, a < b → ∀ {s s' : ℕ}, s < 2 ^ k → 2 ^ k * a + s < 2 ^ k * b + s' := by
      intro a b hab s s' hs
      have : 2 ^ k * (a + 1) ≤ 2 ^ k * b := Nat.mul_le_mul_left _ hab
      rw [Nat.mul_add_one] at this
      omega
    refine grundy_eq_of ?_ ?_
    · rintro ⟨x, y⟩ hq
      have hlt := hq.sum_lt
      obtain ⟨i', r', hr', rfl⟩ : ∃ i' r', r' < 2 ^ k ∧ x = 2 ^ k * i' + r' :=
        ⟨x / 2 ^ k, x % 2 ^ k, Nat.mod_lt _ hk, (Nat.div_add_mod _ _).symm⟩
      obtain ⟨j', t', ht', rfl⟩ : ∃ j' t', t' < 2 ^ k ∧ y = 2 ^ k * j' + t' :=
        ⟨y / 2 ^ k, y % 2 ^ k, Nat.mod_lt _ hk, (Nat.div_add_mod _ _).symm⟩
      have hp' := (present_block hr' ht').1 hq.1
      rw [ih _ hlt hr' ht' hp' rfl]
      have same : ∀ {a b s s' : ℕ}, s < 2 ^ k → s' < 2 ^ k → 2 ^ k * a + s = 2 ^ k * b + s' →
          a = b ∧ s = s' := by
        intro a b s s' hs hs' h
        have h1 := congrArg (· / 2 ^ k) h
        have h2 := congrArg (· % 2 ^ k) h
        simp only [Nat.mul_add_div hk, Nat.div_eq_of_lt hs, Nat.div_eq_of_lt hs', add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs'] at h1 h2
        exact ⟨h1, h2⟩
      have quot_le : ∀ {a b s s' : ℕ}, s' < 2 ^ k → 2 ^ k * a + s < 2 ^ k * b + s' → a ≤ b := by
        intro a b s s' hs' h
        by_contra hab
        have := mulLt (not_le.mp hab) (s' := s) hs'
        omega
      have inner : ∀ {c c' : Fin (2 ^ k)}, c ≠ c' → c ∈ L ((j : ℤ) - (i : ℤ)) →
          c' ∈ L ((j : ℤ) - (i : ℤ)) → blockValue L J (i, j, c') ≠ blockValue L J (i, j, c) := by
        intro c c' hne hc hc'
        rcases lt_or_gt_of_ne hne with h | h
        · exact (BlockStep.value_ne (L := L) (J := J) (τ := (i, j, c')) (σ := (i, j, c))
            ⟨hc, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h⟩)))⟩).symm
        · exact BlockStep.value_ne (L := L) (J := J) (τ := (i, j, c)) (σ := (i, j, c'))
            ⟨hc', Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h⟩)))⟩
      rcases hq with ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨u, hu, h1, h2⟩ | ⟨w, hw, h1, h2⟩⟩
      · simp only at h1 h2
        obtain ⟨rfl, rfl⟩ := same ht' ht h2
        rcases (quot_le hr h1).lt_or_eq with h | rfl
        · exact BlockStep.value_ne ⟨hp', Or.inr (Or.inl ⟨h, rfl⟩)⟩
        · refine inner ?_ hp hp'
          intro h
          have h3 := congrArg Fin.val h
          simp only [xorLabel] at h3
          have := xor_cancel_right h3
          omega
      · simp only at h1 h2
        obtain ⟨rfl, rfl⟩ := same hr' hr h1
        rcases (quot_le ht h2).lt_or_eq with h | rfl
        · exact BlockStep.value_ne ⟨hp', Or.inl ⟨rfl, h⟩⟩
        · refine inner ?_ hp hp'
          intro h
          have h3 := congrArg Fin.val h
          simp only [xorLabel] at h3
          have := xor_cancel_left h3
          omega
      · simp only at h1 h2
        obtain ⟨rfl, rfl⟩ := same hr hr' (h1.trans (by ring : _ = 2 ^ k * (i' + u) + r'))
        obtain ⟨rfl, rfl⟩ := same ht ht' (h2.trans (by ring : _ = 2 ^ k * (j' + u) + t'))
        exact BlockStep.value_ne ⟨hp', Or.inr (Or.inr (Or.inl ⟨u, hu, rfl, rfl, rfl⟩))⟩
      · simp only at h1 h2
        obtain ⟨rfl, rfl⟩ := same hr hr' (h1.trans (by ring : _ = 2 ^ k * (i' + (w.1 : ℕ)) + r'))
        obtain ⟨rfl, rfl⟩ := same ht ht' (h2.trans (by ring : _ = 2 ^ k * (j' + (w.2 : ℕ)) + t'))
        exact BlockStep.value_ne ⟨hp', Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw, rfl, rfl, rfl⟩)))⟩
    · intro m hm
      obtain ⟨⟨i', j', c⟩, ⟨hc, hs⟩, hv⟩ := exists_blockStep_of_lt hm
      simp only at hc hs
      -- it suffices to name remainders with the right label and a legal move
      have reach : ∀ {r' t' : ℕ} (hr' : r' < 2 ^ k) (ht' : t' < 2 ^ k), r' ^^^ t' = (c : ℕ) →
          ((2 ^ k * i' + r' < 2 ^ k * i + r ∧ 2 ^ k * j' + t' = 2 ^ k * j + t) ∨
            (2 ^ k * i' + r' = 2 ^ k * i + r ∧ 2 ^ k * j' + t' < 2 ^ k * j + t) ∨
            (∃ u : ℕ, 0 < u ∧ 2 ^ k * i + r = 2 ^ k * i' + r' + 2 ^ k * u ∧
              2 ^ k * j + t = 2 ^ k * j' + t' + 2 ^ k * u) ∨
            (∃ w ∈ J, 2 ^ k * i + r = 2 ^ k * i' + r' + 2 ^ k * (w.1 : ℕ) ∧
              2 ^ k * j + t = 2 ^ k * j' + t' + 2 ^ k * (w.2 : ℕ))) →
          ∃ q, Move L J (2 ^ k * i + r, 2 ^ k * j + t) q ∧ grundy L J q = m := by
        intro r' t' hr' ht' he hmv
        have hl : xorLabel k r' t' hr' ht' = c := Fin.ext he
        have hp' : xorLabel k r' t' hr' ht' ∈ L ((j' : ℤ) - (i' : ℤ)) := hl ▸ hc
        have hmove : Move L J (2 ^ k * i + r, 2 ^ k * j + t) (2 ^ k * i' + r', 2 ^ k * j' + t') :=
          ⟨(present_block hr' ht').2 hp', hmv⟩
        refine ⟨_, hmove, ?_⟩
        rw [ih _ hmove.sum_lt hr' ht' hp' rfl, hl, hv]
      have cancel : ∀ a b : ℕ, a ^^^ (a ^^^ b) = b := fun a b => by
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rcases hs with ⟨rfl, h⟩ | ⟨h, rfl⟩ | ⟨u, hu, rfl, rfl, h⟩ | ⟨w, hw, rfl, rfl, h⟩ |
        ⟨rfl, rfl, h⟩
      · have ht' : r ^^^ (c : ℕ) < 2 ^ k := Nat.xor_lt_two_pow hr c.isLt
        exact reach hr ht' (cancel _ _) (Or.inr (Or.inl ⟨rfl, mulLt h ht'⟩))
      · have hr' : t ^^^ (c : ℕ) < 2 ^ k := Nat.xor_lt_two_pow ht c.isLt
        exact reach hr' ht (by rw [Nat.xor_comm, cancel]) (Or.inl ⟨mulLt h hr', rfl⟩)
      · exact reach hr ht (congrArg Fin.val h).symm
          (Or.inr (Or.inr (Or.inl ⟨u, hu, by ring, by ring⟩)))
      · exact reach hr ht (congrArg Fin.val h).symm
          (Or.inr (Or.inr (Or.inr ⟨w, hw, by ring, by ring⟩)))
      · rcases xor_reach (show (c : ℕ) < r ^^^ t from h) with ⟨r', h1, h2⟩ | ⟨t', h1, h2⟩
        · exact reach (h1.trans hr) ht h2 (Or.inl ⟨by omega, rfl⟩)
        · exact reach hr (h1.trans ht) h2 (Or.inr (Or.inl ⟨rfl, by omega⟩))

/-- The triple `(i, j, c)` has an allowed label and value `g`: a level-`g` triple. -/
def LevelTriple (L : Board k) (J : JumpSet) (g i j : ℕ) (c : Fin (2 ^ k)) : Prop :=
  c ∈ L ((j : ℤ) - (i : ℤ)) ∧ blockValue L J (i, j, c) = g

/-- Level blocks in terms of level triples, as in the consequences of Proposition 2. -/
theorem levelBlock_iff (g i j : ℕ) :
    LevelBlock L J g i j ↔ ∃ c, LevelTriple L J g i j c := by
  constructor
  · rintro ⟨r, t, hr, ht, hp, hg⟩
    have hp' := (present_block hr ht).1 hp
    exact ⟨_, hp', by rw [← grundy_eq_blockValue hr ht hp', hg]⟩
  · rintro ⟨c, hc, hg⟩
    have h0 : 0 < 2 ^ k := Nat.two_pow_pos k
    have hl : xorLabel k (c : ℕ) 0 c.isLt h0 = c := Fin.ext (Nat.xor_zero _)
    refine ⟨c, 0, c.isLt, h0, (present_block c.isLt h0).2 (by rw [hl]; exact hc),
      ?_⟩
    rw [grundy_eq_blockValue c.isLt h0 (by rw [hl]; exact hc), hl, hg]

/-- Occupied labels in terms of level triples, as in the consequences of Proposition 2. -/
theorem occupies_iff (g : ℕ) (e : ℤ) (c : Fin (2 ^ k)) (i j : ℕ) :
    Occupies L J g e c i j ↔ (j : ℤ) = (i : ℤ) + e ∧ LevelTriple L J g i j c := by
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨r, t, hr, ht, he, hp, hg⟩
    have hl : xorLabel k r t hr ht = c := Fin.ext he
    have hp' := (present_block hr ht).1 hp
    exact ⟨hl ▸ hp', by rw [← hl, ← grundy_eq_blockValue hr ht hp', hg]⟩
  · rintro ⟨hc, hg⟩
    have h0 : 0 < 2 ^ k := Nat.two_pow_pos k
    have hl : xorLabel k (c : ℕ) 0 c.isLt h0 = c := Fin.ext (Nat.xor_zero _)
    refine ⟨c, 0, c.isLt, h0, Nat.xor_zero _, (present_block c.isLt h0).2 (by rw [hl]; exact hc),
      ?_⟩
    rw [grundy_eq_blockValue c.isLt h0 (by rw [hl]; exact hc), hl, hg]

/-- Lemma 3 (truncation), for any two jump sets with the same pairs up to `T`. -/
theorem blockValue_congr {J J' : JumpSet} {T : ℕ}
    (hJ : ∀ w : ℕ+ × ℕ+, (w.1 : ℕ) ≤ T → (w.2 : ℕ) ≤ T → (w ∈ J ↔ w ∈ J'))
    (τ : ℕ × ℕ × Fin (2 ^ k)) (h1 : τ.1 ≤ T) (h2 : τ.2.1 ≤ T) :
    blockValue L J τ = blockValue L J' τ := by
  induction hn : 2 ^ k * (τ.1 + τ.2.1) + (τ.2.2 : ℕ) using Nat.strong_induction_on
    generalizing τ with
  | _ n ih =>
    subst hn
    have hstep : ∀ σ, BlockStep L J τ σ ↔ BlockStep L J' τ σ := by
      intro σ
      unfold BlockStep
      refine and_congr_right fun _ => or_congr_right (or_congr_right (or_congr_right
        (or_congr_left ⟨?_, ?_⟩)))
      · rintro ⟨w, hw, e1, e2, e3⟩
        exact ⟨w, (hJ w (by omega) (by omega)).1 hw, e1, e2, e3⟩
      · rintro ⟨w, hw, e1, e2, e3⟩
        exact ⟨w, (hJ w (by omega) (by omega)).2 hw, e1, e2, e3⟩
    rw [blockValue_eq, blockValue_eq]
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun σ => ?_
    rw [hstep σ]
    refine and_congr_right fun hσ => ?_
    have hle : σ.1 ≤ τ.1 ∧ σ.2.1 ≤ τ.2.1 := by
      rcases hσ with ⟨_, h | h | ⟨u, hu, h1, h2, _⟩ | ⟨w, _, h1, h2, _⟩ | ⟨h1, h2, h3⟩⟩ <;> omega
    rw [ih _ hσ.measure_lt σ (hle.1.trans h1) (hle.2.trans h2) rfl]

/-- Lemma 3 for level triples. -/
theorem levelTriple_congr {J J' : JumpSet} {T : ℕ}
    (hJ : ∀ w : ℕ+ × ℕ+, (w.1 : ℕ) ≤ T → (w.2 : ℕ) ≤ T → (w ∈ J ↔ w ∈ J'))
    {g i j : ℕ} {c : Fin (2 ^ k)} (h1 : i ≤ T) (h2 : j ≤ T) :
    LevelTriple L J g i j c ↔ LevelTriple L J' g i j c := by
  unfold LevelTriple
  rw [blockValue_congr hJ (i, j, c) h1 h2]

/-- What the later sections use about block values: Lemma 4 for all levels at once, and Lemma 5. The
function `w i j c` stands for the value of the triple `(i, j, c)`. -/
structure BlockSystem (L : Board k) (J : JumpSet) (w : ℕ → ℕ → Fin (2 ^ k) → ℕ) : Prop where
  /-- In one row, equal values at allowed labels occur only once. -/
  row : ∀ {i j j' : ℕ} {c c' : Fin (2 ^ k)}, c ∈ L ((j : ℤ) - (i : ℤ)) →
    c' ∈ L ((j' : ℤ) - (i : ℤ)) → w i j c = w i j' c' → j = j' ∧ c = c'
  /-- In one column, equal values at allowed labels occur only once. -/
  col : ∀ {i i' j : ℕ} {c c' : Fin (2 ^ k)}, c ∈ L ((j : ℤ) - (i : ℤ)) →
    c' ∈ L ((j : ℤ) - (i' : ℤ)) → w i j c = w i' j c' → i = i' ∧ c = c'
  /-- On one labelled diagonal, equal values occur only once. -/
  diag : ∀ {i j i' j' : ℕ} {c : Fin (2 ^ k)}, c ∈ L ((j : ℤ) - (i : ℤ)) →
    (j : ℤ) - (i : ℤ) = (j' : ℤ) - (i' : ℤ) → w i j c = w i' j' c → i = i'
  /-- A value `g` below the value of an allowed triple is found at one of the five places of the
  block recurrence. -/
  reason : ∀ {i j : ℕ} {c : Fin (2 ^ k)} {g : ℕ}, c ∈ L ((j : ℤ) - (i : ℤ)) → g < w i j c →
    (∃ j' c', j' < j ∧ c' ∈ L ((j' : ℤ) - (i : ℤ)) ∧ w i j' c' = g) ∨
    (∃ i' c', i' < i ∧ c' ∈ L ((j : ℤ) - (i' : ℤ)) ∧ w i' j c' = g) ∨
    (∃ i' j' : ℕ, i' < i ∧ (j : ℤ) - (i : ℤ) = (j' : ℤ) - (i' : ℤ) ∧ w i' j' c = g) ∨
    (∃ c', c' < c ∧ c' ∈ L ((j : ℤ) - (i : ℤ)) ∧ w i j c' = g) ∨
    (∃ q ∈ J, ∃ i' j' : ℕ, i = i' + (q.1 : ℕ) ∧ j = j' + (q.2 : ℕ) ∧ c ∈ L ((j' : ℤ) - (i' : ℤ)) ∧
      w i' j' c = g)

/-- Lemmas 4 and 5 for the block values of a game. -/
theorem blockSystem_blockValue (L : Board k) (J : JumpSet) :
    BlockSystem L J (fun i j c => blockValue L J (i, j, c)) where
  row := by
    intro i j j' c c' hc hc' h
    rcases lt_trichotomy j j' with h1 | rfl | h1
    · exact absurd h (BlockStep.value_ne ⟨hc, Or.inl ⟨rfl, h1⟩⟩)
    · refine ⟨rfl, ?_⟩
      rcases lt_trichotomy c c' with h2 | h2 | h2
      · exact absurd h (BlockStep.value_ne ⟨hc, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h2⟩)))⟩)
      · exact h2
      · exact absurd h.symm
          (BlockStep.value_ne ⟨hc', Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h2⟩)))⟩)
    · exact absurd h.symm (BlockStep.value_ne ⟨hc', Or.inl ⟨rfl, h1⟩⟩)
  col := by
    intro i i' j c c' hc hc' h
    rcases lt_trichotomy i i' with h1 | rfl | h1
    · exact absurd h (BlockStep.value_ne ⟨hc, Or.inr (Or.inl ⟨h1, rfl⟩)⟩)
    · refine ⟨rfl, ?_⟩
      rcases lt_trichotomy c c' with h2 | h2 | h2
      · exact absurd h (BlockStep.value_ne ⟨hc, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h2⟩)))⟩)
      · exact h2
      · exact absurd h.symm
          (BlockStep.value_ne ⟨hc', Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h2⟩)))⟩)
    · exact absurd h.symm (BlockStep.value_ne ⟨hc', Or.inr (Or.inl ⟨h1, rfl⟩)⟩)
  diag := by
    intro i j i' j' c hc he h
    rcases lt_trichotomy i i' with h1 | h1 | h1
    · exact absurd h (BlockStep.value_ne ⟨hc, Or.inr (Or.inr (Or.inl
        ⟨i' - i, by omega, by simp only; omega, by simp only; omega, rfl⟩))⟩)
    · exact h1
    · exact absurd h.symm (BlockStep.value_ne ⟨by simp only; rwa [← he], Or.inr (Or.inr (Or.inl
        ⟨i - i', by omega, by simp only; omega, by simp only; omega, rfl⟩))⟩)
  reason := by
    intro i j c g hc h
    obtain ⟨⟨i', j', c'⟩, ⟨hc', hs⟩, hv⟩ := exists_blockStep_of_lt h
    simp only at hc' hs
    rcases hs with ⟨rfl, h9⟩ | ⟨h9, rfl⟩ | ⟨u, hu, rfl, rfl, rfl⟩ | ⟨q, hq, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, h9⟩
    · exact Or.inl ⟨j', c', h9, hc', hv⟩
    · exact Or.inr (Or.inl ⟨i', c', h9, hc', hv⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i', j', by omega, by push_cast; ring, hv⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hq, i', j', rfl, rfl, hc', hv⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c', h9, hc', hv⟩)))

/-- The board of the transposed game. -/
def Board.transpose (L : Board k) : Board k := fun e => L (-e)

/-- The jump set of the transposed game. -/
def transposeJumps (J : JumpSet) : JumpSet := {q | (q.2, q.1) ∈ J}

/-- Transposition: exchanging the coordinates gives a system for the transposed board and jumps. -/
theorem BlockSystem.transpose {w : ℕ → ℕ → Fin (2 ^ k) → ℕ} (h : BlockSystem L J w) :
    BlockSystem L.transpose (transposeJumps J) (fun i j c => w j i c) := by
  have e : ∀ a b : ℕ, -((a : ℤ) - (b : ℤ)) = (b : ℤ) - (a : ℤ) := fun a b => by ring
  constructor
  · intro i j j' c c' hc hc' hw
    simp only [Board.transpose, e] at hc hc'
    exact h.col hc hc' hw
  · intro i i' j c c' hc hc' hw
    simp only [Board.transpose, e] at hc hc'
    exact h.row hc hc' hw
  · intro i j i' j' c hc he hw
    simp only [Board.transpose, e] at hc
    have := h.diag hc (by omega) hw
    omega
  · intro i j c g hc hg
    simp only [Board.transpose, e] at hc ⊢
    rcases h.reason hc hg with h | h | ⟨i', j', h1, h2, h3⟩ | h | ⟨q, hq, i', j', h1, h2, h3⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨j', i', by omega, by omega, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(q.2, q.1), hq, j', i', h2, h1, h3⟩)))

end BoundedStripsWythoffGamesDeletedDiagonals
