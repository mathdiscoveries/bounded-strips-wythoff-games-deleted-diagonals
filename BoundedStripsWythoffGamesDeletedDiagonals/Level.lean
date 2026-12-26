/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Blocks
public import BoundedStripsWythoffGamesDeletedDiagonals.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Lemmas 4 and 6 to 9

One level `g` of a block system is described by the function `π` that sends a row to the column of
its level-`g` triple, together with the label `γ` of that triple (`RowMap`). The plus points are the
rows `i` with `i ≤ π i`. All lemmas are stated for the plus side; the minus side is the plus side of
the transposed system.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals

variable {k : ℕ} {L : Board k} {w : ℕ → ℕ → Fin (2 ^ k) → ℕ} {g : ℕ} {π : ℕ → ℕ}
  {γ : ℕ → Fin (2 ^ k)}

/-- `Q_+(D)` for a natural number `D`. -/
def plusLabels (L : Board k) (D : ℕ) : ℕ := ∑ e ∈ Finset.range D, (L (e : ℤ)).card

/-- The side labels `(e, c)` of the plus side with `e < D`. -/
def labelSet (L : Board k) (D : ℕ) : Finset (Σ _ : ℕ, Fin (2 ^ k)) :=
  (Finset.range D).sigma (fun e => L (e : ℤ))

theorem card_labelSet (L : Board k) (D : ℕ) : (labelSet L D).card = plusLabels L D :=
  Finset.card_sigma _ _

theorem mem_labelSet {D : ℕ} {x : Σ _ : ℕ, Fin (2 ^ k)} :
    x ∈ labelSet L D ↔ x.1 < D ∧ x.2 ∈ L (x.1 : ℤ) := by
  simp [labelSet]

/-- Row `i` has its level-`g` triple in column `π i`, with label `γ i`, for every `i`. -/
structure RowMap (L : Board k) (w : ℕ → ℕ → Fin (2 ^ k) → ℕ) (g : ℕ) (π : ℕ → ℕ)
    (γ : ℕ → Fin (2 ^ k)) : Prop where
  /-- The label is allowed. -/
  mem : ∀ i, γ i ∈ L ((π i : ℤ) - (i : ℤ))
  /-- The value is `g`. -/
  val : ∀ i, w i (π i) (γ i) = g

section
variable {J : JumpSet} (hw : BlockSystem L J w) (hr : RowMap L w g π γ)
include hw hr

/-- Lemma 4 for rows. -/
theorem RowMap.eq_of {i j : ℕ} {c : Fin (2 ^ k)} (hc : c ∈ L ((j : ℤ) - (i : ℤ)))
    (h : w i j c = g) : j = π i ∧ c = γ i :=
  hw.row hc (hr.mem i) (h.trans (hr.val i).symm)

/-- Lemma 4 for columns. -/
theorem RowMap.inj {i i' : ℕ} (h : π i = π i') : i = i' :=
  (hw.col (hr.mem i) (h ▸ hr.mem i') ((hr.val i).trans (by rw [h]; exact (hr.val i').symm))).1

/-- Lemma 4 for labels. -/
theorem RowMap.label_inj {i i' : ℕ} (h : (π i : ℤ) - (i : ℤ) = (π i' : ℤ) - (i' : ℤ))
    (hγ : γ i = γ i') : i = i' :=
  hw.diag (hr.mem i) h ((hr.val i).trans (by rw [hγ]; exact (hr.val i').symm))

end

/-- The index: the number of plus points with smaller coordinate below `t`. -/
def pointCount (π : ℕ → ℕ) (t : ℕ) : ℕ := ((Finset.range t).filter (fun i => i ≤ π i)).card

/-- Lemma 6(a), for a row without a level-`g` triple and an arbitrary jump set. The jump set enters
through its pairs with both entries at most `i + n`. -/
theorem plusLabels_le_of_empty_row {J : JumpSet} (hw : BlockSystem L J w) {i n : ℕ}
    {JT : Finset (ℕ+ × ℕ+)}
    (hJT : ∀ q ∈ J, (q.1 : ℕ) ≤ i + n → (q.2 : ℕ) ≤ i + n → q ∈ JT)
    (hno : ∀ (j : ℕ) (c : Fin (2 ^ k)), c ∈ L ((j : ℤ) - (i : ℤ)) → w i j c ≠ g) :
    plusLabels L n ≤ g + (2 ^ k + 1) * i + JT.card := by
  classical
  rw [← card_labelSet]
  have hL : ∀ {x : Σ _ : ℕ, Fin (2 ^ k)}, x ∈ labelSet L n →
      x.2 ∈ L (((i + x.1 : ℕ) : ℤ) - (i : ℤ)) := by
    intro x hx
    rw [show ((i + x.1 : ℕ) : ℤ) - (i : ℤ) = x.1 by push_cast; ring]
    exact (mem_labelSet.1 hx).2
  -- the target: values below `g`, pairs (row, label), rows, and jumps
  let Y : Finset ((ℕ ⊕ (ℕ × Fin (2 ^ k))) ⊕ (ℕ ⊕ (ℕ+ × ℕ+))) :=
    ((Finset.range g).disjSum (Finset.range i ×ˢ Finset.univ)).disjSum
      ((Finset.range i).disjSum JT)
  have hY : Y.card = g + (2 ^ k + 1) * i + JT.card := by
    simp only [Y, Finset.card_disjSum, Finset.card_product, Finset.card_range, Finset.card_univ,
      Fintype.card_fin]
    ring
  rw [← hY]
  let r : (Σ _ : ℕ, Fin (2 ^ k)) → ((ℕ ⊕ (ℕ × Fin (2 ^ k))) ⊕ (ℕ ⊕ (ℕ+ × ℕ+))) → Prop :=
    fun x y => match y with
    | .inl (.inl v) => w i (i + x.1) x.2 = v
    | .inl (.inr (i', c)) => x.2 = c ∧ ∃ c', c' ∈ L (((i + x.1 : ℕ) : ℤ) - (i' : ℤ)) ∧
        w i' (i + x.1) c' = g
    | .inr (.inl i') => ∃ j' : ℕ, ((i + x.1 : ℕ) : ℤ) - (i : ℤ) = (j' : ℤ) - (i' : ℤ) ∧
        x.2 ∈ L ((j' : ℤ) - (i' : ℤ)) ∧ w i' j' x.2 = g
    | .inr (.inr q) => ∃ i' j' : ℕ, i = i' + (q.1 : ℕ) ∧ i + x.1 = j' + (q.2 : ℕ) ∧
        x.2 ∈ L ((j' : ℤ) - (i' : ℤ)) ∧ w i' j' x.2 = g
  refine card_le_of_rel r ?_ ?_
  · intro x hx
    have hxL := hL hx
    rcases lt_trichotomy (w i (i + x.1) x.2) g with h | h | h
    · exact ⟨.inl (.inl _), by simpa [Y] using h, rfl⟩
    · exact absurd h (hno _ _ hxL)
    · rcases hw.reason hxL h with ⟨j', c', _, h2, h3⟩ | ⟨i', c', h1, h2, h3⟩ |
        ⟨i', j', h1, h2, h3⟩ | ⟨c', _, h2, h3⟩ | ⟨q, hq, i', j', h1, h2, h3, h4⟩
      · exact absurd h3 (hno _ _ h2)
      · exact ⟨.inl (.inr (i', x.2)), by simpa [Y] using h1, rfl, c', h2, h3⟩
      · exact ⟨.inr (.inl i'), by simpa [Y] using h1, j', h2, h2 ▸ hxL, h3⟩
      · exact absurd h3 (hno _ _ h2)
      · refine ⟨.inr (.inr q), ?_, i', j', h1, h2, h3, h4⟩
        have := (mem_labelSet.1 hx).1
        simpa [Y] using hJT q hq (by omega) (by omega)
  · rintro ⟨e, c⟩ hx ⟨e', c'⟩ hx' y h h'
    have hxL := hL hx
    have hxL' := hL hx'
    simp only at hxL hxL'
    rcases y with (v | ⟨i', c₀⟩) | (i' | q)
    · obtain ⟨h1, h2⟩ := hw.row hxL hxL' (h.trans h'.symm)
      obtain rfl : e = e' := by omega
      rw [h2]
    · obtain ⟨h1, c1, h2, h3⟩ := h
      obtain ⟨h1', c1', h2', h3'⟩ := h'
      have := (hw.row h2 h2' (h3.trans h3'.symm)).1
      obtain rfl : e = e' := by simp only at this; omega
      simp only at h1 h1'
      rw [h1, h1']
    · obtain ⟨j', h1, h2, h3⟩ := h
      obtain ⟨j'', h1', h2', h3'⟩ := h'
      obtain ⟨h4, h5⟩ := hw.row h2 h2' (h3.trans h3'.symm)
      obtain rfl : e = e' := by simp only at h1 h1'; omega
      simp only at h5
      rw [h5]
    · obtain ⟨a, j', h0, h1, h2, h3⟩ := h
      obtain ⟨a', j'', h0', h1', h2', h3'⟩ := h'
      obtain rfl : a = a' := by omega
      obtain ⟨h4, h5⟩ := hw.row h2 h2' (h3.trans h3'.symm)
      obtain rfl : e = e' := by simp only at h1 h1'; omega
      simp only at h5
      rw [h5]

variable {J : Finset (ℕ+ × ℕ+)}

section
variable (hw : BlockSystem L (J : JumpSet) w) (hr : RowMap L w g π γ)
include hw hr

/-- Lemma 7, the count of the rows at which the number of straddling points can grow. -/
theorem card_grow_le {e : ℕ} {c : Fin (2 ^ k)} (hc : c ∈ L (e : ℤ)) (R : ℕ)
    (hvac : ∀ i < R, π i = i + e → γ i ≠ c) :
    ((Finset.range R).filter (fun r => r + e < π r ∧ ∀ i < r, π i ≠ r + e)).card ≤
      g + J.card := by
  classical
  let Y : Finset (ℕ ⊕ (ℕ+ × ℕ+)) := (Finset.range g).disjSum J
  have hY : Y.card = g + J.card := by simp [Y, Finset.card_disjSum]
  rw [← hY]
  have hL : ∀ r : ℕ, c ∈ L (((r + e : ℕ) : ℤ) - (r : ℤ)) := by
    intro r
    rwa [show ((r + e : ℕ) : ℤ) - (r : ℤ) = e by push_cast; ring]
  let rel : ℕ → (ℕ ⊕ (ℕ+ × ℕ+)) → Prop := fun r y => match y with
    | .inl v => w r (r + e) c = v
    | .inr q => ∃ i' j' : ℕ, r = i' + (q.1 : ℕ) ∧ r + e = j' + (q.2 : ℕ) ∧
        c ∈ L ((j' : ℤ) - (i' : ℤ)) ∧ w i' j' c = g
  refine card_le_of_rel rel ?_ ?_
  · intro r hr'
    obtain ⟨h1, h2, h3⟩ := by simpa using hr'
    rcases lt_trichotomy (w r (r + e) c) g with h | h | h
    · exact ⟨.inl _, by simpa [Y] using h, rfl⟩
    · have := (hr.eq_of hw (hL r) h).1
      omega
    · rcases hw.reason (hL r) h with ⟨j', c', h4, h5, h6⟩ | ⟨i', c', h4, h5, h6⟩ |
        ⟨i', j', h4, h5, h6⟩ | ⟨c', _, h5, h6⟩ | ⟨q, hq, i', j', h4, h5, h6, h7⟩
      · have := (hr.eq_of hw h5 h6).1
        omega
      · exact absurd (hr.eq_of hw h5 h6).1.symm (h3 i' h4)
      · obtain ⟨h7, h8⟩ := hr.eq_of hw (h5 ▸ hL r) h6
        exact absurd h8.symm (hvac i' (by omega) (by omega))
      · have := (hr.eq_of hw h5 h6).1
        omega
      · exact ⟨.inr q, by simpa [Y] using hq, i', j', h4, h5, h6, h7⟩
  · intro r _ r' _ y h h'
    rcases y with v | q
    · exact hw.diag (hL r) (by push_cast; ring) (h.trans h'.symm)
    · obtain ⟨a, b, h1, h2, h3, h4⟩ := h
      obtain ⟨a', b', h1', h2', h3', h4'⟩ := h'
      have := hw.diag h3 (by omega) (h4.trans h4'.symm)
      omega

/-- Lemma 7 (straddling points). -/
theorem card_straddle_le {e : ℕ} {c : Fin (2 ^ k)} (hc : c ∈ L (e : ℤ)) (R : ℕ)
    (hvac : ∀ i < R, π i = i + e → γ i ≠ c) :
    ((Finset.range R).filter (fun i => R + e ≤ π i)).card ≤ g + J.card := by
  classical
  refine le_trans ?_ (card_grow_le hw hr hc R hvac)
  clear hvac
  induction R with
  | zero => simp
  | succ R ih =>
    let G : ℕ → Prop := fun r => r + e < π r ∧ ∀ i < r, π i ≠ r + e
    change _ ≤ ((Finset.range (R + 1)).filter G).card
    change _ ≤ ((Finset.range R).filter G).card at ih
    have hsplit : ((Finset.range (R + 1)).filter G).card =
        ((Finset.range R).filter G).card + if G R then 1 else 0 := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    have hsplit' : ((Finset.range (R + 1)).filter (fun i => R + 1 + e ≤ π i)).card =
        ((Finset.range R).filter (fun i => R + 1 + e ≤ π i)).card +
          if R + 1 + e ≤ π R then 1 else 0 := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    rw [hsplit, hsplit']
    have hsub : (Finset.range R).filter (fun i => R + 1 + e ≤ π i) ⊆
        (Finset.range R).filter (fun i => R + e ≤ π i) := by
      intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, by omega⟩
    by_cases h1 : R + 1 + e ≤ π R
    · rw [ite_eq_left h1]
      by_cases h2 : ∀ i < R, π i ≠ R + e
      · rw [ite_eq_left (show G R from ⟨by omega, h2⟩)]
        have := Finset.card_le_card hsub
        omega
      · push Not at h2
        obtain ⟨i₀, h3, h4⟩ := h2
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.2
          ⟨i₀, by simp [h3, h4], by simp [h3, h4]⟩)
        omega
    · rw [ite_eq_right h1]
      have := Finset.card_le_card hsub
      omega

/-- The labels in the proof of Lemma 8: those below the diagonal of row `i` that no plus point of an
earlier row carries. -/
theorem card_passed_le {i : ℕ} (hi : i ≤ π i) (V : Finset (Σ _ : ℕ, Fin (2 ^ k)))
    (hV : ∀ x ∈ V, x.1 < π i - i ∧ x.2 ∈ L (x.1 : ℤ) ∧ ∀ i' < i, π i' = i' + x.1 → γ i' ≠ x.2) :
    V.card ≤ (2 ^ k + 1) * (g + J.card) := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x₁, hx₁, hmin⟩ := V.exists_min_image (fun x => x.1) hne
  have hstr := card_straddle_le hw hr (hV x₁ hx₁).2.1 i (hV x₁ hx₁).2.2
  set St := (Finset.range i).filter (fun i' => i + x₁.1 ≤ π i') with hSt
  let Y : Finset ((ℕ ⊕ (ℕ+ × ℕ+)) ⊕ (ℕ × Fin (2 ^ k))) :=
    ((Finset.range g).disjSum J).disjSum (St ×ˢ Finset.univ)
  have hY : Y.card = g + J.card + St.card * 2 ^ k := by
    simp [Y, Finset.card_disjSum, Finset.card_product]
  have hbound : Y.card ≤ (2 ^ k + 1) * (g + J.card) := by
    rw [hY]
    have := Nat.mul_le_mul_right (2 ^ k) hstr
    linarith
  refine le_trans ?_ hbound
  have hL : ∀ {x}, x ∈ V → x.2 ∈ L (((i + x.1 : ℕ) : ℤ) - (i : ℤ)) := by
    intro x hx
    rw [show ((i + x.1 : ℕ) : ℤ) - (i : ℤ) = x.1 by push_cast; ring]
    exact (hV x hx).2.1
  let rel : (Σ _ : ℕ, Fin (2 ^ k)) → ((ℕ ⊕ (ℕ+ × ℕ+)) ⊕ (ℕ × Fin (2 ^ k))) → Prop :=
    fun x y => match y with
    | .inl (.inl v) => w i (i + x.1) x.2 = v
    | .inl (.inr q) => ∃ i' j' : ℕ, i = i' + (q.1 : ℕ) ∧ i + x.1 = j' + (q.2 : ℕ) ∧
        x.2 ∈ L ((j' : ℤ) - (i' : ℤ)) ∧ w i' j' x.2 = g
    | .inr (i', c) => π i' = i + x.1 ∧ x.2 = c
  refine card_le_of_rel rel ?_ ?_
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := hV x hx
    rcases lt_trichotomy (w i (i + x.1) x.2) g with h | h | h
    · exact ⟨.inl (.inl _), by simpa [Y] using h, rfl⟩
    · have := (hr.eq_of hw (hL hx) h).1
      omega
    · rcases hw.reason (hL hx) h with ⟨j', c', h4, h5, h6⟩ | ⟨i', c', h4, h5, h6⟩ |
        ⟨i', j', h4, h5, h6⟩ | ⟨c', _, h5, h6⟩ | ⟨q, hq, i', j', h4, h5, h6, h7⟩
      · have := (hr.eq_of hw h5 h6).1
        omega
      · have h7 := (hr.eq_of hw h5 h6).1
        refine ⟨.inr (i', x.2), ?_, h7.symm, rfl⟩
        have := hmin x hx
        simp only [Y, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, and_true, hSt,
          Finset.mem_filter, Finset.mem_range]
        exact ⟨h4, by omega⟩
      · obtain ⟨h7, h8⟩ := hr.eq_of hw (h5 ▸ hL hx) h6
        exact absurd h8.symm (h3 i' h4 (by omega))
      · have := (hr.eq_of hw h5 h6).1
        omega
      · exact ⟨.inl (.inr q), by simpa [Y] using hq, i', j', h4, h5, h6, h7⟩
  · rintro ⟨e, c⟩ hx ⟨e', c'⟩ hx' y h h'
    have hxL := hL hx
    have hxL' := hL hx'
    simp only at hxL hxL'
    rcases y with (v | q) | ⟨i', c₀⟩
    · obtain ⟨h1, h2⟩ := hw.row hxL hxL' (h.trans h'.symm)
      obtain rfl : e = e' := by omega
      rw [h2]
    · obtain ⟨a, j', h0, h1, h2, h3⟩ := h
      obtain ⟨a', j'', h0', h1', h2', h3'⟩ := h'
      obtain rfl : a = a' := by omega
      obtain ⟨h4, h5⟩ := hw.row h2 h2' (h3.trans h3'.symm)
      obtain rfl : e = e' := by simp only at h1 h1'; omega
      simp only at h5
      rw [h5]
    · obtain ⟨h1, h2⟩ := h
      obtain ⟨h1', h2'⟩ := h'
      simp only at h1 h2 h1' h2'
      obtain rfl : e = e' := by omega
      rw [h2, h2']

/-- Lemma 8 (few vacant labels are passed). -/
theorem plusLabels_le {i : ℕ} (hi : i ≤ π i) :
    plusLabels L (π i - i) ≤ pointCount π i + (2 ^ k + 1) * (g + J.card) := by
  classical
  rw [← card_labelSet, ← Finset.card_filter_add_card_filter_not
    (fun x : Σ _ : ℕ, Fin (2 ^ k) => ∃ i' < i, π i' = i' + x.1 ∧ γ i' = x.2)]
  refine add_le_add ?_ (card_passed_le hw hr hi _ ?_)
  · refine card_le_of_rel (fun x i' => π i' = i' + x.1 ∧ γ i' = x.2) ?_ ?_
    · intro x hx
      obtain ⟨-, i', h1, h2, h3⟩ := Finset.mem_filter.1 hx
      exact ⟨i', by simp only [Finset.mem_filter, Finset.mem_range]; omega, h2, h3⟩
    · rintro ⟨e, c⟩ _ ⟨e', c'⟩ _ i' ⟨h1, h2⟩ ⟨h1', h2'⟩
      simp only at h1 h2 h1' h2'
      obtain rfl : e = e' := by omega
      rw [← h2, ← h2']
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    push Not at h2
    exact ⟨(mem_labelSet.1 h1).1, (mem_labelSet.1 h1).2, fun i' h h' => h2 i' h h'⟩

/-- Lemma 9 (packing), the bound for columns, multiplied by `2h + 1`. -/
theorem card_columns_le (x n : ℕ) (E : Finset ℕ)
    (hE : ∀ i ∈ E, i ≤ π i ∧ x ≤ π i ∧ π i < x + n) :
    (2 * 2 ^ k + 1) * E.card ≤
      2 * 2 ^ k * n + (2 * 2 ^ k + 1) * ((2 ^ k + 1) * (g + J.card) + 2 ^ k) := by
  classical
  have hh : 0 < 2 ^ k := Nat.two_pow_pos k
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨m, hm, hmax⟩ := E.exists_max_image (fun i => π i - i) hne
  obtain ⟨hm1, hm2, hm3⟩ := hE m hm
  set d := π m - m with hd
  set Lo := E.filter (fun i => i < m) with hLo
  set Hi := E.filter (fun i => ¬ i < m) with hHi
  have hEc : Lo.card + Hi.card = E.card := Finset.card_filter_add_card_filter_not _
  -- the points from `m` on, with `m` itself
  have hHic : Hi.card ≤ 2 ^ k + (2 ^ k + 1) * (g + J.card) := by
    rw [← Finset.card_filter_add_card_filter_not (s := Hi) (fun i => π i - i = d)]
    refine add_le_add ?_ ?_
    · refine (card_le_of_rel (t := (Finset.univ : Finset (Fin (2 ^ k)))) (fun i c => γ i = c)
        (fun i _ => ⟨γ i, Finset.mem_univ _, rfl⟩) ?_).trans_eq (by simp)
      intro a ha a' ha' c h h'
      simp only [hHi, Finset.mem_filter] at ha ha'
      have h1 := (hE a ha.1.1).1
      have h2 := (hE a' ha'.1.1).1
      exact hr.label_inj hw (by omega) (h.trans h'.symm)
    · refine le_trans (le_of_eq ?_) (card_passed_le hw hr hm1
        ((Hi.filter (fun i => ¬ π i - i = d)).image
          (fun i => (⟨π i - i, γ i⟩ : Σ _ : ℕ, Fin (2 ^ k))))
        ?_)
      · refine (Finset.card_image_of_injOn ?_).symm
        intro a ha a' ha' h
        simp only [Finset.coe_filter, hHi, Finset.mem_filter, Set.mem_ofPred_eq] at ha ha'
        have h1 := (hE a ha.1.1).1
        have h2 := (hE a' ha'.1.1).1
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact hr.label_inj hw (by omega) h.2
      · intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
        simp only [hHi, Finset.mem_filter] at ha
        have h1 := (hE a ha.1.1).1
        have h2 := hmax a ha.1.1
        have h3 := hr.mem a
        refine ⟨by simp only; omega, ?_, ?_⟩
        · simp only
          rwa [show ((π a - a : ℕ) : ℤ) = (π a : ℤ) - (a : ℤ) by omega]
        · intro i' hi' h4 h5
          simp only at h4 h5
          have := hr.label_inj hw (by omega) h5
          omega
  -- the points before `m`
  have hLoc : (2 * 2 ^ k + 1) * Lo.card ≤ 2 * 2 ^ k * n := by
    rcases Nat.eq_zero_or_pos Lo.card with h0 | h0
    · simp [h0]
    have hmem : ∀ i ∈ Lo, i < m ∧ i ≤ π i ∧ x ≤ π i ∧ π i - i ≤ d := by
      intro i hi
      simp only [hLo, Finset.mem_filter] at hi
      exact ⟨hi.2, (hE i hi.1).1, (hE i hi.1).2.1, hmax i hi.1⟩
    have hu := sq_card_le_sum 1 Lo (fun i => m - i - 1) (by
      intro v
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      have h1 := Finset.mem_filter.1 ha
      have h2 := Finset.mem_filter.1 hb
      have h3 := hmem a h1.1
      have h4 := hmem b h2.1
      omega)
    have hv := sq_card_le_sum (2 ^ k) Lo (fun i => d - (π i - i)) (by
      intro v
      refine (card_le_of_rel (t := (Finset.univ : Finset (Fin (2 ^ k)))) (fun i c => γ i = c)
        (fun i _ => ⟨γ i, Finset.mem_univ _, rfl⟩) ?_).trans_eq (by simp)
      intro a ha b hb c h h'
      have h1 := Finset.mem_filter.1 ha
      have h2 := Finset.mem_filter.1 hb
      have h3 := hmem a h1.1
      have h4 := hmem b h2.1
      exact hr.label_inj hw (by omega) (h.trans h'.symm))
    have hy := sq_card_le_sum 1 Lo (fun i => n - 1 - (π m - π i)) (by
      intro v
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      have h1 := Finset.mem_filter.1 ha
      have h2 := Finset.mem_filter.1 hb
      have h3 := hmem a h1.1
      have h4 := hmem b h2.1
      exact hr.inj hw (by omega))
    have hsum : ∑ i ∈ Lo, (m - i - 1) + ∑ i ∈ Lo, (d - (π i - i)) +
        ∑ i ∈ Lo, (n - 1 - (π m - π i)) + 2 * Lo.card = Lo.card * n := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← smul_eq_mul (Lo.card) n,
        ← Finset.sum_const, mul_comm 2, ← smul_eq_mul (Lo.card) 2, ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := hmem i hi
      omega
    set U := ∑ i ∈ Lo, (m - i - 1)
    set V := ∑ i ∈ Lo, (d - (π i - i))
    set Z := ∑ i ∈ Lo, (n - 1 - (π m - π i))
    set q := Lo.card
    set h := 2 ^ k
    have key : q * ((2 * h + 1) * q) ≤ q * (2 * h * n) := by nlinarith
    exact Nat.le_of_mul_le_mul_left key h0
  rw [← hEc, Nat.mul_add]
  have := Nat.mul_le_mul_left (2 * 2 ^ k + 1) hHic
  linarith

end

end BoundedStripsWythoffGamesDeletedDiagonals
