/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.ClassicalCold
public import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Push

/-!
# Grundy values of the full board are primitive recursive

For part 7 the Grundy value of a position must be computed uniformly in `k`, the finite list of
jumps and the position. A position is coded by `Nat.pair`; every move lowers the code, so the value
is found by recursion on the code.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals

/-- The jump set listed in `J`. -/
def listJumps (J : List (ℕ+ × ℕ+)) : JumpSet := {w | w ∈ J}

/-- `Move` on the full board, with bounded quantifiers only. The data `a = (k, J)` are the exponent
and the list of jumps. -/
def BoundedMove (a : ℕ × List (ℕ+ × ℕ+)) (p q : ℕ × ℕ) : Prop :=
  (q.1 < p.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 < p.2) ∨
    (∃ u < p.1 + 1, 0 < u ∧ p.1 = q.1 + 2 ^ a.1 * u ∧ p.2 = q.2 + 2 ^ a.1 * u) ∨
    (∃ w ∈ a.2, p.1 = q.1 + 2 ^ a.1 * (w.1 : ℕ) ∧ p.2 = q.2 + 2 ^ a.1 * (w.2 : ℕ))

theorem move_iff_bounded (a : ℕ × List (ℕ+ × ℕ+)) (p q : ℕ × ℕ) :
    Move (fullBoard a.1) (listJumps a.2) p q ↔ BoundedMove a p q := by
  constructor
  · rintro ⟨-, h | h | ⟨u, hu, h1, h2⟩ | ⟨w, hw, h1, h2⟩⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (Or.inl ⟨u, ?_, hu, h1, h2⟩))
      have := Nat.le_mul_of_pos_left u (Nat.two_pow_pos a.1)
      omega
    · exact Or.inr (Or.inr (Or.inr ⟨w, hw, h1, h2⟩))
  · intro h
    refine ⟨present_fullBoard _ _, ?_⟩
    rcases h with h | h | ⟨u, -, hu, h1, h2⟩ | ⟨w, hw, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨u, hu, h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, hw, h1, h2⟩))

theorem primrec_two_pow : Primrec fun n : ℕ => 2 ^ n :=
  (Primrec.nat_rec₁ (f := fun _ IH => 2 * IH) 1
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂).of_eq fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, ← ih, mul_comm]

/-- Bounded existence for a primitive recursive relation, with parameters in any `Primcodable` type.
The bound may be a primitive recursive function of the parameters. -/
theorem primrecPred_exists_lt {β : Type*} [Primcodable β] {R : ℕ → β → Prop} (hR : PrimrecRel R)
    {f : β → ℕ} (hf : Primrec f) : PrimrecPred fun b => ∃ x < f b, R x b :=
  PrimrecPred.of_eq (PrimrecRel.comp (PrimrecRel.exists_mem_list hR)
    (Primrec.list_range.comp hf) Primrec.id) fun b => by simp

/-- Positive integers are coded by their predecessors. -/
theorem primrec_pnat_coe : Primrec fun n : ℕ+ => (n : ℕ) :=
  (Primrec.succ.comp Primrec.encode).of_eq fun n => by
    have h : Encodable.encode n = n.natPred := rfl
    rw [h, Nat.succ_eq_add_one, PNat.natPred_add_one]

/-- The relation of `BoundedMove`, as a relation of all its data, is primitive recursive. -/
theorem primrecPred_boundedMove :
    PrimrecPred fun x : (ℕ × List (ℕ+ × ℕ+)) × (ℕ × ℕ) × (ℕ × ℕ) =>
      BoundedMove x.1 x.2.1 x.2.2 := by
  have hp1 : Primrec fun x : (ℕ × List (ℕ+ × ℕ+)) × (ℕ × ℕ) × (ℕ × ℕ) => x.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hp2 : Primrec fun x : (ℕ × List (ℕ+ × ℕ+)) × (ℕ × ℕ) × (ℕ × ℕ) => x.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hq1 : Primrec fun x : (ℕ × List (ℕ+ × ℕ+)) × (ℕ × ℕ) × (ℕ × ℕ) => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hq2 : Primrec fun x : (ℕ × List (ℕ+ × ℕ+)) × (ℕ × ℕ) × (ℕ × ℕ) => x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hh : Primrec fun x : (ℕ × List (ℕ+ × ℕ+)) × (ℕ × ℕ) × (ℕ × ℕ) => 2 ^ x.1.1 :=
    primrec_two_pow.comp (Primrec.fst.comp Primrec.fst)
  have hdiag : PrimrecRel fun (u : ℕ) (x : (ℕ × List (ℕ+ × ℕ+)) × (ℕ × ℕ) × (ℕ × ℕ)) =>
      0 < u ∧ x.2.1.1 = x.2.2.1 + 2 ^ x.1.1 * u ∧ x.2.1.2 = x.2.2.2 + 2 ^ x.1.1 * u := by
    have hu : Primrec fun y : ℕ × ((ℕ × List (ℕ+ × ℕ+)) × (ℕ × ℕ) × (ℕ × ℕ)) =>
        2 ^ y.2.1.1 * y.1 := Primrec.nat_mul.comp (hh.comp Primrec.snd) Primrec.fst
    exact (Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst).and
      ((Primrec.eq.comp (hp1.comp Primrec.snd)
        (Primrec.nat_add.comp (hq1.comp Primrec.snd) hu)).and
      (Primrec.eq.comp (hp2.comp Primrec.snd)
        (Primrec.nat_add.comp (hq2.comp Primrec.snd) hu)))
  have hjump : PrimrecRel fun (w : ℕ+ × ℕ+) (x : (ℕ × List (ℕ+ × ℕ+)) × (ℕ × ℕ) × (ℕ × ℕ)) =>
      x.2.1.1 = x.2.2.1 + 2 ^ x.1.1 * (w.1 : ℕ) ∧ x.2.1.2 = x.2.2.2 + 2 ^ x.1.1 * (w.2 : ℕ) := by
    have hw1 : Primrec fun y : (ℕ+ × ℕ+) × ((ℕ × List (ℕ+ × ℕ+)) × (ℕ × ℕ) × (ℕ × ℕ)) =>
        2 ^ y.2.1.1 * (y.1.1 : ℕ) := Primrec.nat_mul.comp (hh.comp Primrec.snd)
          (primrec_pnat_coe.comp (Primrec.fst.comp Primrec.fst))
    have hw2 : Primrec fun y : (ℕ+ × ℕ+) × ((ℕ × List (ℕ+ × ℕ+)) × (ℕ × ℕ) × (ℕ × ℕ)) =>
        2 ^ y.2.1.1 * (y.1.2 : ℕ) := Primrec.nat_mul.comp (hh.comp Primrec.snd)
          (primrec_pnat_coe.comp (Primrec.snd.comp Primrec.fst))
    exact (Primrec.eq.comp (hp1.comp Primrec.snd)
        (Primrec.nat_add.comp (hq1.comp Primrec.snd) hw1)).and
      (Primrec.eq.comp (hp2.comp Primrec.snd)
        (Primrec.nat_add.comp (hq2.comp Primrec.snd) hw2))
  have hdiag' := primrecPred_exists_lt hdiag (Primrec.succ.comp hp1)
  have hjump' := PrimrecRel.comp (PrimrecRel.exists_mem_list hjump)
    (Primrec.snd.comp Primrec.fst) Primrec.id
  exact ((Primrec.nat_lt.comp hq1 hp1).and (Primrec.eq.comp hq2 hp2)).or
    (((Primrec.eq.comp hq1 hp1).and (Primrec.nat_lt.comp hq2 hp2)).or (hdiag'.or hjump'))

/-- The value of the position with code `n`. -/
noncomputable def codeValue (a : ℕ × List (ℕ+ × ℕ+)) (n : ℕ) : ℕ :=
  grundy (fullBoard a.1) (listJumps a.2) (Nat.unpair n)

/-- Every move lowers the code of the position. -/
theorem Move.pair_lt {k : ℕ} {L : Board k} {J : JumpSet} {p q : ℕ × ℕ} (h : Move L J p q) :
    Nat.pair q.1 q.2 < Nat.pair p.1 p.2 := by
  obtain ⟨h1, h2⟩ := h.le
  have h3 := h.sum_lt
  rcases h1.lt_or_eq with h4 | h4
  · refine (Nat.pair_lt_pair_left q.2 h4).trans_le ?_
    rcases h2.lt_or_eq with h5 | h5
    · exact (Nat.pair_lt_pair_right p.1 h5).le
    · rw [h5]
  · rw [h4]
    exact Nat.pair_lt_pair_right p.1 (by omega)

/-- The list `l` holds the values of the positions with codes below `l.length`. The value `v` occurs
among the followers of the position with code `l.length`. -/
def FollowerIn (a : ℕ × List (ℕ+ × ℕ+)) (l : List ℕ) (v : ℕ) : Prop :=
  ∃ m < l.length, BoundedMove a (Nat.unpair l.length) (Nat.unpair m) ∧ l[m]? = some v

theorem followerIn_iff (a : ℕ × List (ℕ+ × ℕ+)) (n v : ℕ) :
    FollowerIn a ((List.range n).map (codeValue a)) v ↔
      v ∈ followerValues (fullBoard a.1) (listJumps a.2) (Nat.unpair n) := by
  unfold FollowerIn
  simp only [List.length_map, List.length_range]
  constructor
  · rintro ⟨m, hm, h1, h2⟩
    refine ⟨Nat.unpair m, (move_iff_bounded a _ _).2 h1, ?_⟩
    simpa [hm, codeValue] using h2
  · rintro ⟨q, hq, hv⟩
    have h1 := hq.pair_lt
    rw [Nat.pair_unpair] at h1
    refine ⟨Nat.pair q.1 q.2, h1, ?_, ?_⟩
    · rw [Nat.unpair_pair]
      exact (move_iff_bounded a _ _).1 hq
    · simp [h1, codeValue, hv]

/-- The value of a position is at most its code, because it has at most that many followers. -/
theorem codeValue_le (a : ℕ × List (ℕ+ × ℕ+)) (n : ℕ) : codeValue a n ≤ n := by
  classical
  by_contra hlt
  push Not at hlt
  have h1 : Finset.range (n + 1) ⊆ (Finset.range n).image (codeValue a) := by
    intro v hv
    have h2 : v < codeValue a n := by
      have := Finset.mem_range.1 hv
      omega
    obtain ⟨q, hq, hv'⟩ := exists_move_of_lt h2
    have h3 := hq.pair_lt
    rw [Nat.pair_unpair] at h3
    exact Finset.mem_image.2 ⟨_, Finset.mem_range.2 h3,
      by rw [codeValue, Nat.unpair_pair]; exact hv'⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
  simp at h2

theorem findIdx_range_eq {P : ℕ → Prop} [DecidablePred P] {n m : ℕ} (hm : m ≤ n) (h1 : ¬ P m)
    (h2 : ∀ v < m, P v) : (List.range (n + 1)).findIdx (fun v => !decide (P v)) = m := by
  rw [List.findIdx_eq (by simpa using Nat.lt_succ_of_le hm)]
  constructor
  · simpa using h1
  · intro j hj
    simpa using h2 j hj

/-- The Grundy values of the full board are primitive recursive in `k`, `J` and the code. -/
theorem primrec_codeValue : Primrec₂ codeValue := by
  classical
  have hrel : PrimrecRel fun (m : ℕ) (b : ((ℕ × List (ℕ+ × ℕ+)) × List ℕ) × ℕ) =>
      BoundedMove b.1.1 (Nat.unpair b.1.2.length) (Nat.unpair m) ∧ b.1.2[m]? = some b.2 := by
    have hl : Primrec fun y : ℕ × (((ℕ × List (ℕ+ × ℕ+)) × List ℕ) × ℕ) => y.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    refine PrimrecPred.and ?_ ?_
    · exact primrecPred_boundedMove.comp
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
          ((Primrec.unpair.comp (Primrec.list_length.comp hl)).pair
            (Primrec.unpair.comp Primrec.fst)))
    · exact Primrec.eq.comp (Primrec.list_getElem?.comp hl Primrec.fst)
        (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
  have hfol : PrimrecPred fun b : ((ℕ × List (ℕ+ × ℕ+)) × List ℕ) × ℕ =>
      FollowerIn b.1.1 b.1.2 b.2 :=
    primrecPred_exists_lt hrel (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
  have hg : Primrec₂ fun (a : ℕ × List (ℕ+ × ℕ+)) (l : List ℕ) =>
      some ((List.range (l.length + 1)).findIdx fun v => !decide (FollowerIn a l v)) := by
    refine Primrec.option_some.comp ?_
    exact Primrec.list_findIdx (f := fun b : (ℕ × List (ℕ+ × ℕ+)) × List ℕ =>
        List.range (b.2.length + 1)) (p := fun b v => !decide (FollowerIn b.1 b.2 v))
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)))
      (Primrec.not.comp hfol.decide)
  refine Primrec.nat_strong_rec codeValue hg fun a n => ?_
  congr 1
  rw [List.length_map, List.length_range]
  have hval : codeValue a n = mex (followerValues (fullBoard a.1) (listJumps a.2)
    (Nat.unpair n)) := grundy_eq _
  refine findIdx_range_eq (codeValue_le a n) ?_ ?_
  · rw [followerIn_iff, hval]
    exact mex_notMem (followerValues_finite _)
  · intro v hv
    rw [followerIn_iff]
    rw [hval] at hv
    exact mem_of_lt_mex hv

end BoundedStripsWythoffGamesDeletedDiagonals
