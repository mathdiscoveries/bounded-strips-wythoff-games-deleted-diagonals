/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.GrundyPrimrec
public import BoundedStripsWythoffGamesDeletedDiagonals.SmallModel
public import Mathlib.Computability.Partrec

/-!
# Part 7: the search is a computable function

The search of Theorem 24 runs over all positions with coordinates up to `searchBound`. The file
shows that it is primitive recursive in all data and combines this with the small-model bound.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals

/-- The input of the search: `k`, the list of jumps, `g` and the word of the formula. -/
abbrev SearchInput : Type := ℕ × List (ℕ+ × ℕ+) × ℕ × List Token

/-- The search bound for an input. -/
def SearchInput.bound (a : SearchInput) : ℕ :=
  searchBound a.1 a.2.2.1 a.2.1.length a.2.2.2 + 1

/-- What the search tests at the position with coordinates `x` and `y`. -/
def SearchInput.Test (a : SearchInput) (x y : ℕ) : Prop :=
  codeValue (a.1, a.2.1) (Nat.pair x y) = a.2.2.1 ∧ evalWord a.2.2.2 x y = true

/-- The statement that the search decides. -/
def SearchInput.Found (a : SearchInput) : Prop :=
  ∃ x < a.bound, ∃ y < a.bound, a.Test x y

theorem primrec_searchBound : Primrec SearchInput.bound := by
  have hk : Primrec fun a : SearchInput => a.1 := Primrec.fst
  have hh : Primrec fun a : SearchInput => 2 ^ a.1 := primrec_two_pow.comp hk
  have hg : Primrec fun a : SearchInput => a.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec fun a : SearchInput => a.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  have hw : Primrec fun a : SearchInput => a.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hmul {u v : SearchInput → ℕ} (hu : Primrec u) (hv : Primrec v) :
      Primrec fun q => u q * v q := Primrec.nat_mul.comp hu hv
  have hadd {u v : SearchInput → ℕ} (hu : Primrec u) (hv : Primrec v) :
      Primrec fun q => u q + v q := Primrec.nat_add.comp hu hv
  have hc (n : ℕ) : Primrec fun _ : SearchInput => n := Primrec.const n
  have hrank : Primrec fun a : SearchInput => rankConst a.1 :=
    hadd (hc 1) (hmul (hmul hh (hadd (hmul (hc 2) hh) (hc 1))) (hadd (hmul (hc 2) hh) (hc 3)))
  have hblock : Primrec fun a : SearchInput => blockBound a.1 a.2.2.1 a.2.1.length :=
    hmul (hmul (hc 6) (hadd (hadd hrank hh) (hc 1))) (hadd (hadd (hc 1) hg) hj)
  have hpos : Primrec fun a : SearchInput => positionBound a.1 a.2.2.1 a.2.1.length :=
    hadd (hmul hh hblock) (hmul (hc 2) hh)
  have hgap : Primrec fun a : SearchInput => rowGap a.1 a.2.2.1 a.2.1.length :=
    hmul (hadd (hmul (hc 2) hh) (hc 1))
      (hadd hh (hadd (hmul (hadd hh (hc 1)) (hadd hg hj)) hh))
  have hword : Primrec fun a : SearchInput =>
      wordBound (2 ^ a.1) (positionBound a.1 a.2.2.1 a.2.1.length) a.2.2.2 :=
    primrec_wordBound.comp (hh.pair hpos) hw
  exact hadd (hmul hh (hadd (hadd (hmul (hc 2) (hadd (hadd hword (hc 1)) hgap)) hblock) (hc 2)))
    (hc 1)

theorem primrecPred_found : PrimrecPred SearchInput.Found := by
  have htest : PrimrecRel fun (y : ℕ) (b : ℕ × SearchInput) => b.2.Test b.1 y := by
    have ha : Primrec fun z : ℕ × ℕ × SearchInput => z.2.2 := Primrec.snd.comp Primrec.snd
    have hx : Primrec fun z : ℕ × ℕ × SearchInput => z.2.1 := Primrec.fst.comp Primrec.snd
    have hy : Primrec fun z : ℕ × ℕ × SearchInput => z.1 := Primrec.fst
    have hr : Primrec fun z : ℕ × ℕ × SearchInput => z.2.2.2 := Primrec.snd.comp ha
    have hg : Primrec fun z : ℕ × ℕ × SearchInput => z.2.2.2.2 := Primrec.snd.comp hr
    have hk : Primrec fun z : ℕ × ℕ × SearchInput => (z.2.2.1, z.2.2.2.1) :=
      (Primrec.fst.comp ha).pair (Primrec.fst.comp hr)
    have hw : Primrec fun z : ℕ × ℕ × SearchInput => z.2.2.2.2.2 := Primrec.snd.comp hg
    have hxy : Primrec fun z : ℕ × ℕ × SearchInput => Nat.pair z.2.1 z.1 :=
      Primrec₂.natPair.comp hx hy
    have h1 := primrec_codeValue.comp hk hxy
    have h2 := primrec_evalWord.comp hw (hx.pair hy)
    exact (PrimrecRel.comp Primrec.eq h1 (Primrec.fst.comp hg)).and
      (PrimrecRel.comp Primrec.eq h2 (Primrec.const true))
  have hrow : PrimrecRel fun (x : ℕ) (a : SearchInput) => ∃ y < a.bound, a.Test x y :=
    primrecPred_exists_lt htest (primrec_searchBound.comp Primrec.snd)
  exact primrecPred_exists_lt hrow primrec_searchBound

/-- Part 7, decidability. One computable function `decide` takes as input `k`, a finite list `J`
of pairs of positive integers, `g`, and a finite Boolean combination `φ` of linear inequalities
with rational coefficients, written as a word. It answers `true` exactly when the full board with
`h = 2 ^ k` and the jump set listed in `J` has a position `(x, y)` of Grundy value `g` at which
`φ` holds. -/
theorem level_formula_decidable :
    ∃ decide : ℕ × List (ℕ+ × ℕ+) × ℕ × List Token → Bool, Computable decide ∧
      ∀ (k : ℕ) (J : List (ℕ+ × ℕ+)) (g : ℕ) (φ : LinFormula),
        decide (k, J, g, φ.word) = true ↔
          ∃ x y : ℕ, LevelPosition (fullBoard k) {w | w ∈ J} g (x, y) ∧ φ.Holds x y := by
  classical
  refine ⟨fun a => Decidable.decide (SearchInput.Found a), primrecPred_found.decide.to_comp,
    fun k J g φ => ?_⟩
  rw [decide_eq_true_iff]
  have hfin : (listJumps J).Finite := J.finite_toSet
  have hcard : (listJumps J).ncard ≤ J.length := by
    have h1 : listJumps J = (J.toFinset : Set (ℕ+ × ℕ+)) := by
      ext w
      simp [listJumps]
    rw [h1, Set.ncard_coe_finset]
    exact J.toFinset_card_le
  have htest : ∀ x y, SearchInput.Test (k, J, g, φ.word) x y ↔
      LevelPosition (fullBoard k) (listJumps J) g (x, y) ∧ φ.Holds x y := by
    intro x y
    unfold SearchInput.Test codeValue
    simp only [Nat.unpair_pair]
    rw [evalWord_word]
    exact and_congr_left fun _ => ⟨fun h => ⟨present_fullBoard k _, h⟩, fun h => h.2⟩
  constructor
  · rintro ⟨x, -, y, -, h⟩
    exact ⟨x, y, (htest x y).1 h⟩
  · intro h
    obtain ⟨x, hx, y, hy, h'⟩ := exists_small_solution hfin hcard g φ h
    exact ⟨x, hx, y, hy, (htest x y).2 h'⟩

end BoundedStripsWythoffGamesDeletedDiagonals
