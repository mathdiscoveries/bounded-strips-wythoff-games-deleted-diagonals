/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Sides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Set

/-!
# The rank theorem

Lemma 9 for rows, Lemma 10 and Theorem 11 of the written proof, on both sides. The jump set is
finite throughout, and `B = g + |J|`.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals

variable {k : ℕ} {L : Board k} {J : JumpSet} {g : ℕ} {p : Side → ℕ → ℕ}
  {lab : Side → ℕ → Fin (2 ^ k)}

/-- The bound `K` of Lemma 10. -/
def fillBound (k B : ℕ) : ℕ := (2 * 2 ^ k + 1) * ((2 * 2 ^ k + 3) * B + 2 ^ k)

/-- The rank bound `R₀ = B + h K + h - 1` of Theorem 11. -/
def rankBound (k B : ℕ) : ℕ := B + 2 ^ k * fillBound k B + (2 ^ k - 1)

/-- Lemma 9 (packing), the bound for rows: among `n` consecutive rows from `x` on, the number of
points of side `s` is at least `n / (2h + 1) - (h + 1) B - h`. -/
theorem SidePoints.rows_ge (hP : SidePoints L J g p lab) (hJ : J.Finite) (s : Side) (x n : ℕ) :
    n ≤ (2 * 2 ^ k + 1) * (((Finset.Ico x (x + n)).filter (fun i => i ≤ p s i)).card +
      ((2 ^ k + 1) * (g + J.ncard) + 2 ^ k)) := by
  classical
  obtain ⟨F, hF, hFc⟩ := exists_finset_sideJumps hJ s.opp
  have hw := sideSystem L J s.opp
  rw [← hF] at hw
  have h1 := card_columns_le hw (hP.row s.opp) x n
    (((Finset.Ico x (x + n)).filter (fun i => ¬ i ≤ p s i)).image (p s)) (by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi
      rw [hP.inv]
      omega)
  rw [Finset.card_image_of_injective _ (fun _ _ h => hP.inj s h), hFc] at h1
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.Ico x (x + n))
    (fun i => i ≤ p s i)
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h2
  set a := ((Finset.Ico x (x + n)).filter (fun i => i ≤ p s i)).card
  set b := ((Finset.Ico x (x + n)).filter (fun i => ¬ i ≤ p s i)).card
  set D := (2 ^ k + 1) * (g + J.ncard) + 2 ^ k
  rw [← h2] at h1 ⊢
  nlinarith

/-- Lemma 9, last statement: there are infinitely many points on each side. -/
theorem SidePoints.exists_point_ge (hP : SidePoints L J g p lab) (hJ : J.Finite) (s : Side)
    (x : ℕ) : ∃ i, x ≤ i ∧ i ≤ p s i := by
  by_contra hno
  push Not at hno
  have h := hP.rows_ge hJ s x
    ((2 * 2 ^ k + 1) * ((2 ^ k + 1) * (g + J.ncard) + 2 ^ k) + 1)
  rw [Finset.filter_false_of_mem (fun i hi => by
    have := hno i (Finset.mem_Ico.1 hi).1
    omega)] at h
  simp only [Finset.card_empty, zero_add] at h
  omega

/-- Lemma 10 (a passed label fills soon). -/
theorem SidePoints.fill_le (hP : SidePoints L J g p lab) (hJ : J.Finite) (s : Side)
    {i e δ : ℕ} {c : Fin (2 ^ k)} (hδ : 1 ≤ δ) (hi : p s i = i + e + δ)
    (hc : c ∈ sideBoard L s (e : ℤ)) (hvac : ∀ i' < i + δ + 1, p s i' = i' + e → lab s i' ≠ c) :
    δ ≤ fillBound k (g + J.ncard) := by
  classical
  obtain ⟨F, hF, hFc⟩ := exists_finset_sideJumps hJ s
  have hw := sideSystem L J s
  rw [← hF] at hw
  have hr := hP.row s
  have h1 := hP.rows_ge hJ s (i + 1) δ
  set N := (Finset.Ico (i + 1) (i + 1 + δ)).filter (fun i' => i' ≤ p s i') with hN
  have hNc : N.card ≤ (2 ^ k + 1) * (g + J.ncard) + (g + J.ncard) := by
    rw [← Finset.card_filter_add_card_filter_not (s := N) (fun i' => p s i' - i' < p s i - i)]
    refine add_le_add ?_ ?_
    · rw [← hFc]
      refine le_trans (le_of_eq ?_) (card_passed_le hw hr (i := i) (by omega)
        ((N.filter (fun i' => p s i' - i' < p s i - i)).image
          (fun i' => (⟨p s i' - i', lab s i'⟩ : Σ _ : ℕ, Fin (2 ^ k)))) ?_)
      · refine (Finset.card_image_of_injOn ?_).symm
        intro a ha b hb h
        simp only [Finset.coe_filter, hN, Finset.mem_filter, Set.mem_ofPred_eq] at ha hb
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact hr.label_inj hw (by omega) h.2
      · intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
        simp only [hN, Finset.mem_filter, Finset.mem_Ico] at ha
        have h3 := hr.mem a
        refine ⟨by simp only; omega, ?_, ?_⟩
        · simp only
          rwa [show ((p s a - a : ℕ) : ℤ) = (p s a : ℤ) - (a : ℤ) by omega]
        · intro i' hi' h4 h5
          simp only at h4 h5
          have := hr.label_inj hw (by omega) h5
          omega
    · rw [← hFc]
      refine le_trans (Finset.card_le_card ?_) (card_straddle_le hw hr hc (i + δ + 1) hvac)
      intro a ha
      simp only [hN, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ha ⊢
      omega
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  linarith

/-- The counting step common to both parts of Theorem 11: the points before `R` when some label at
distance `e` is vacant before `R`. -/
theorem SidePoints.pointCount_le (hP : SidePoints L J g p lab) (hJ : J.Finite) (s : Side)
    {e R : ℕ} {c : Fin (2 ^ k)} (hc : c ∈ sideBoard L s (e : ℤ))
    (hvac : ∀ i < R, p s i = i + e → lab s i ≠ c) :
    pointCount (p s) R ≤ labelCount L s (e : ℝ) + rankBound k (g + J.ncard) := by
  classical
  obtain ⟨F, hF, hFc⟩ := exists_finset_sideJumps hJ s
  have hw := sideSystem L J s
  rw [← hF] at hw
  have hr := hP.row s
  set K := fillBound k (g + J.ncard) with hK
  rw [← plusLabels_sideBoard, ← card_labelSet]
  -- the four kinds of points
  let far := (Finset.range R).filter (fun i => R + e ≤ p s i)
  let Y : Finset (((Σ _ : ℕ, Fin (2 ^ k)) ⊕ Fin (2 ^ k)) ⊕ (ℕ ⊕ (ℕ × Fin (2 ^ k)))) :=
    ((labelSet (sideBoard L s) e).disjSum (Finset.univ.erase c)).disjSum
      (far.disjSum (Finset.range K ×ˢ Finset.univ))
  have hfar : far.card ≤ g + J.ncard := by
    rw [← hFc]
    exact card_straddle_le hw hr hc R hvac
  have hY : Y.card ≤ (labelSet (sideBoard L s) e).card + rankBound k (g + J.ncard) := by
    simp only [Y, Finset.card_disjSum, Finset.card_product, Finset.card_range,
      Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin, rankBound,
      ← hK]
    rw [mul_comm K]
    omega
  refine le_trans ?_ hY
  let rel : ℕ → (((Σ _ : ℕ, Fin (2 ^ k)) ⊕ Fin (2 ^ k)) ⊕ (ℕ ⊕ (ℕ × Fin (2 ^ k)))) → Prop :=
    fun i y => match y with
    | .inl (.inl x) => p s i = i + x.1 ∧ lab s i = x.2
    | .inl (.inr c') => p s i = i + e ∧ lab s i = c'
    | .inr (.inl i') => i = i'
    | .inr (.inr (δ, c')) => p s i = i + e + δ + 1 ∧ lab s i = c'
  refine card_le_of_rel rel ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hiR, hip⟩ := hi
    rcases lt_trichotomy (p s i) (i + e) with h | h | h
    · refine ⟨.inl (.inl ⟨p s i - i, lab s i⟩), ?_, by simp only; omega, rfl⟩
      simp only [Y, Finset.inl_mem_disjSum, mem_labelSet]
      refine ⟨by omega, ?_⟩
      have := hr.mem i
      rwa [show ((p s i - i : ℕ) : ℤ) = (p s i : ℤ) - (i : ℤ) by omega]
    · refine ⟨.inl (.inr (lab s i)), ?_, h, rfl⟩
      simp only [Y, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact hvac i hiR h
    · by_cases h2 : R + e ≤ p s i
      · exact ⟨.inr (.inl i), by simp [Y, far, hiR, h2], rfl⟩
      · obtain ⟨δ, hδ⟩ : ∃ δ, p s i = i + e + δ + 1 := ⟨p s i - i - e - 1, by omega⟩
        refine ⟨.inr (.inr (δ, lab s i)), ?_, hδ, rfl⟩
        have := hP.fill_le hJ s (i := i) (e := e) (δ := δ + 1) (by omega) (by omega) hc
          (fun i' hi' => hvac i' (by omega))
        simp only [Y, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_range,
          Finset.mem_univ, and_true]
        omega
  · intro a _ b _ y h h'
    rcases y with (x | c') | (i' | ⟨δ, c'⟩)
    · exact hr.label_inj hw (by have := h.1; have := h'.1; omega) (h.2.trans h'.2.symm)
    · exact hr.label_inj hw (by have := h.1; have := h'.1; omega) (h.2.trans h'.2.symm)
    · exact h.trans h'.symm
    · exact hr.label_inj hw (by have := h.1; have := h'.1; omega) (h.2.trans h'.2.symm)

/-- Theorem 11(2), both inequalities. -/
theorem SidePoints.rank (hP : SidePoints L J g p lab) (hJ : J.Finite) (s : Side) {i : ℕ}
    (hi : i ≤ p s i) :
    labelCount L s ((p s i - i : ℕ) : ℝ) ≤
        pointCount (p s) i + (2 ^ k + 1) * (g + J.ncard) ∧
      pointCount (p s) i ≤ labelCount L s ((p s i - i : ℕ) : ℝ) + rankBound k (g + J.ncard) := by
  obtain ⟨F, hF, hFc⟩ := exists_finset_sideJumps hJ s
  have hw := sideSystem L J s
  rw [← hF] at hw
  have hr := hP.row s
  constructor
  · rw [← plusLabels_sideBoard, ← hFc]
    exact plusLabels_le hw hr hi
  · refine hP.pointCount_le hJ s (c := lab s i) ?_ ?_
    · have := hr.mem i
      rwa [show ((p s i - i : ℕ) : ℤ) = (p s i : ℤ) - (i : ℤ) by omega]
    · intro i' hi' h h'
      have := hr.label_inj hw (by omega) h'
      omega

/-- Theorem 11(1), existence on one side. -/
theorem SidePoints.occupied (hP : SidePoints L J g p lab) (hJ : J.Finite) (s : Side) {e : ℕ}
    {c : Fin (2 ^ k)} (hc : c ∈ L (s.signed e)) : ∃ i, p s i = i + e ∧ lab s i = c := by
  classical
  by_contra hno
  push Not at hno
  rw [← sideBoard_natCast L s e] at hc
  have h1 : ∀ R, pointCount (p s) R ≤ labelCount L s (e : ℝ) + rankBound k (g + J.ncard) :=
    fun R => hP.pointCount_le hJ s hc (fun i _ => hno i)
  -- but the number of points is unbounded
  have h2 : ∀ N, ∃ R, N ≤ pointCount (p s) R := by
    intro N
    induction N with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ N ih =>
      obtain ⟨R, hR⟩ := ih
      obtain ⟨i, hi, hip⟩ := hP.exists_point_ge hJ s R
      refine ⟨i + 1, hR.trans_lt (Finset.card_lt_card ?_)⟩
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨i, by simp [hip], by simp; omega⟩
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
      omega
  obtain ⟨R, hR⟩ := h2 (labelCount L s (e : ℝ) + rankBound k (g + J.ncard) + 1)
  have := h1 R
  omega

/-- Part 2, occupancy. If `J` is finite, then for every `g` every allowed diagonal label `(e, c)`,
`c ∈ L e`, is occupied by level `g` in exactly one block. -/
theorem occupancy {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (g : ℕ) (e : ℤ) (c : Fin (2 ^ k)) (hc : c ∈ L e) :
    ∃! B : ℕ × ℕ, Occupies L J g e c B.1 B.2 := by
  obtain ⟨p, lab, hP⟩ := exists_sidePoints (meetsAllLines_of_finite hL hJ g)
  have hsys := blockSystem_blockValue L J
  refine existsUnique_of_exists_of_unique ?_ ?_
  · rcases le_total 0 e with h | h
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      obtain ⟨i, h1, h2⟩ := hP.occupied hJ .plus (e := n) (c := c) hc
      refine ⟨(i, p .plus i), (occupies_iff _ _ _ _ _).2 ⟨by simp only; omega, ?_⟩⟩
      rw [← h2]
      exact ⟨(hP.row .plus).mem i, (hP.row .plus).val i⟩
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
      obtain rfl : e = -(n : ℤ) := by omega
      obtain ⟨i, h1, h2⟩ := hP.occupied hJ .minus (e := n) (c := c) hc
      refine ⟨(p .minus i, i), (occupies_iff _ _ _ _ _).2 ⟨by simp only; omega, ?_⟩⟩
      rw [← h2]
      have h3 := (hP.row .minus).mem i
      simp only [sideBoard, Board.transpose, neg_sub] at h3
      exact ⟨h3, (hP.row .minus).val i⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h h'
    obtain ⟨h1, h2, h3⟩ := (occupies_iff _ _ _ _ _).1 h
    obtain ⟨h1', h2', h3'⟩ := (occupies_iff _ _ _ _ _).1 h'
    simp only at h1 h1' h2 h3 h3'
    have := hsys.diag h2 (by omega) (h3.trans h3'.symm)
    ext <;> simp only <;> omega

end BoundedStripsWythoffGamesDeletedDiagonals
