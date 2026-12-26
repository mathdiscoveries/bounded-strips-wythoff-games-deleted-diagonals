/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Forward
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Necessity in the exact criterion

Theorem 15 of the written proof. Let both label counts tend to infinity, let both slopes be greater
than `1`, and let `J` be finite. If `|b - λ_s a| ≤ K₀` for all level-`g` blocks of both sides, then
`Γ ≤ 4 K₀ / (λ_min - 1) + h + 3`.
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace BoundedStripsWythoffGamesDeletedDiagonals

variable {k : ℕ} {L : Board k} {J : JumpSet} {g : ℕ} {p : Side → ℕ → ℕ}
  {lab : Side → ℕ → Fin (2 ^ k)} {lam : Side → ℝ}

theorem labelCount_ceil (L : Board k) (s : Side) (x : ℝ) :
    labelCount L s x = labelCount L s ((⌈x⌉₊ : ℕ) : ℝ) := by
  unfold labelCount
  rw [Nat.ceil_natCast]

/-- By Theorem 11(1), `Q_s(D)` is the number of points of side `s` with difference below `D`. -/
theorem SidePoints.exists_points_finset (hP : SidePoints L J g p lab) (hJ : J.Finite) (s : Side)
    (D : ℕ) : ∃ E : Finset ℕ, (∀ i, i ∈ E ↔ i ≤ p s i ∧ p s i - i < D) ∧
      E.card = labelCount L s (D : ℝ) := by
  classical
  have hocc : ∀ x : {x // x ∈ labelSet (sideBoard L s) D},
      ∃ i, p s i = i + x.1.1 ∧ lab s i = x.1.2 := by
    rintro ⟨⟨e, c⟩, hx⟩
    refine hP.occupied hJ s ?_
    rw [← sideBoard_natCast L s]
    exact (mem_labelSet.1 hx).2
  choose f hf hf' using hocc
  refine ⟨Finset.univ.image f, fun i => ?_, ?_⟩
  · constructor
    · intro hi
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
      have h1 := hf x
      have h2 := (mem_labelSet.1 x.2).1
      omega
    · rintro ⟨hi, hd⟩
      have hm := (hP.row s).mem i
      rw [show (p s i : ℤ) - (i : ℤ) = ((p s i - i : ℕ) : ℤ) by omega] at hm
      refine Finset.mem_image.2 ⟨⟨⟨p s i - i, lab s i⟩, mem_labelSet.2 ⟨hd, hm⟩⟩,
        Finset.mem_univ _, ?_⟩
      refine (hP.row s).label_inj (sideSystem L J s) ?_ (hf' _)
      have h1 := hf ⟨⟨p s i - i, lab s i⟩, mem_labelSet.2 ⟨hd, hm⟩⟩
      simp only at h1
      omega
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_coe, card_labelSet,
      plusLabels_sideBoard]
    intro x y hxy
    have h1 := hf x
    have h2 := hf' x
    rw [hxy, hf y] at h1
    rw [hxy, hf' y] at h2
    apply Subtype.ext
    exact Sigma.ext (by omega) (heq_of_eq h2.symm)

/-- A finite set of natural numbers in a closed interval of length `r` has at most `r + 1`
members. -/
theorem card_le_of_closed (E : Finset ℕ) {u r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ E, u ≤ (i : ℝ) ∧ (i : ℝ) ≤ u + r) : (E.card : ℝ) ≤ r + 1 := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  have h1 : E ⊆ Finset.Icc (E.min' hne) (E.max' hne) := fun i hi =>
    Finset.mem_Icc.2 ⟨E.min'_le i hi, E.le_max' i hi⟩
  have h2 := Finset.card_le_card h1
  rw [Nat.card_Icc] at h2
  have h3 := (h _ (E.min'_mem hne)).1
  have h4 := (h _ (E.max'_mem hne)).2
  have h5 : E.min' hne ≤ E.max' hne := E.min'_le _ (E.max'_mem hne)
  have h6 : (E.card : ℝ) + E.min' hne ≤ E.max' hne + 1 := by
    exact_mod_cast (by omega : E.card + E.min' hne ≤ E.max' hne + 1)
  linarith

/-- The half-open case, which is the one in Theorem 15 and Lemma 19. -/
theorem card_le_of_interval (E : Finset ℕ) {u r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ E, u ≤ (i : ℝ) ∧ (i : ℝ) < u + r) : (E.card : ℝ) ≤ r + 1 :=
  card_le_of_closed E hr fun i hi => ⟨(h i hi).1, (h i hi).2.le⟩

/-- Two finite sets whose differences both have at most `r` members differ in size by at most
`r`. -/
theorem abs_card_sub_le (E F : Finset ℕ) {r : ℝ} (h1 : ((E \ F).card : ℝ) ≤ r)
    (h2 : ((F \ E).card : ℝ) ≤ r) : |(E.card : ℝ) - F.card| ≤ r := by
  have h3 := Finset.card_sdiff_add_card_inter E F
  have h4 := Finset.card_sdiff_add_card_inter F E
  rw [Finset.inter_comm] at h4
  have h3' : ((E \ F).card : ℝ) + (E ∩ F).card = E.card := by exact_mod_cast h3
  have h4' : ((F \ E).card : ℝ) + (E ∩ F).card = F.card := by exact_mod_cast h4
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (E \ F).card,
    Nat.cast_nonneg (α := ℝ) (F \ E).card]

/-- Theorem 15, the comparison of `Q_s((λ_s - 1) t)` with `A_s(t)`. -/
theorem SidePoints.labelCount_near_pointCount (hP : SidePoints L J g p lab) (hJ : J.Finite)
    (hlam : ∀ s, 1 < lam s) (s : Side) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ i, i ≤ p s i → |(p s i : ℝ) - lam s * i| ≤ K) (t : ℝ) :
    |(labelCount L s ((lam s - 1) * t) : ℝ) - pointCount (p s) ⌈t⌉₊| ≤ K / (lam s - 1) + 1 := by
  classical
  have hl : 0 < lam s - 1 := by linarith [hlam s]
  obtain ⟨E, hE, hEc⟩ := hP.exists_points_finset hJ s ⌈(lam s - 1) * t⌉₊
  rw [labelCount_ceil, ← hEc]
  have hr : 0 ≤ K / (lam s - 1) := by positivity
  have hd : ∀ i, i ≤ p s i → (p s i - i < ⌈(lam s - 1) * t⌉₊ ↔
      (p s i : ℝ) - i < (lam s - 1) * t) := fun i hi => by
    rw [Nat.lt_ceil, Nat.cast_sub hi]
  have hrK : (lam s - 1) * (K / (lam s - 1)) = K := mul_div_cancel₀ _ hl.ne'
  refine abs_card_sub_le _ _ (card_le_of_interval _ (u := t) hr ?_)
    (card_le_of_interval _ (u := t - K / (lam s - 1)) hr ?_)
  · intro i hi
    simp only [Finset.mem_sdiff, hE, Finset.mem_filter, Finset.mem_range, not_and] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    rw [hd i h1] at h2
    have h4 : t ≤ i := by
      by_contra h
      exact h3 (Nat.lt_ceil.2 (not_le.1 h)) h1
    refine ⟨h4, ?_⟩
    have h5 := (abs_le.1 (hK i h1)).1
    have h6 : (lam s - 1) * (i : ℝ) < (lam s - 1) * (t + K / (lam s - 1)) := by
      rw [mul_add, hrK]
      linarith
    exact lt_of_mul_lt_mul_left h6 hl.le
  · intro i hi
    simp only [Finset.mem_sdiff, hE, Finset.mem_filter, Finset.mem_range, not_and] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    have h4 := h3 h2
    rw [hd i h2] at h4
    refine ⟨?_, by rw [sub_add_cancel]; exact Nat.lt_ceil.1 h1⟩
    have h5 := (abs_le.1 (hK i h2)).2
    have h6 : (lam s - 1) * (t - K / (lam s - 1)) ≤ (lam s - 1) * (i : ℝ) := by
      rw [mul_sub, hrK]
      linarith
    exact le_of_mul_le_mul_left h6 hl

/-- Theorem 15, the comparison of `Q_s((1 - 1 / λ_s) t)` with `P_s(t)`. -/
theorem SidePoints.labelCount_near_farCount (hP : SidePoints L J g p lab) (hJ : J.Finite)
    (hlam : ∀ s, 1 < lam s) (s : Side) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ i, i ≤ p s i → |(p s i : ℝ) - lam s * i| ≤ K) (t : ℝ) :
    |(labelCount L s ((1 - 1 / lam s) * t) : ℝ) - farCount (p s) ⌈t⌉₊| ≤
      K / (lam s - 1) + 1 := by
  classical
  have hl : 0 < lam s - 1 := by linarith [hlam s]
  have hl0 : 0 < lam s := by linarith
  obtain ⟨E, hE, hEc⟩ := hP.exists_points_finset hJ s ⌈(1 - 1 / lam s) * t⌉₊
  rw [labelCount_ceil, ← hEc]
  have hr : 0 ≤ K / (lam s - 1) := by positivity
  have hd : ∀ i, i ≤ p s i → (p s i - i < ⌈(1 - 1 / lam s) * t⌉₊ ↔
      lam s * ((p s i : ℝ) - i) < (lam s - 1) * t) := fun i hi => by
    rw [Nat.lt_ceil, Nat.cast_sub hi, ← mul_lt_mul_iff_right₀ hl0]
    have : lam s * ((1 - 1 / lam s) * t) = (lam s - 1) * t := by field_simp
    rw [this]
  have hrK : (lam s - 1) * (K / (lam s - 1)) = K := mul_div_cancel₀ _ hl.ne'
  have himg : ∀ X : Finset ℕ, (X.card : ℝ) = (X.image (p s)).card := fun X => by
    rw [Finset.card_image_of_injective _ (fun _ _ h => hP.inj s h)]
  unfold farCount
  refine abs_card_sub_le _ _ ?_ ?_
  · rw [himg]
    refine card_le_of_interval _ (u := t) hr ?_
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    simp only [Finset.mem_sdiff, hE, Finset.mem_filter, Finset.mem_range, not_and] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    rw [hd i h1] at h2
    have h4 : t ≤ p s i := by
      by_contra h
      have h5 := Nat.lt_ceil.2 (not_le.1 h)
      exact h3 (by omega) h1 h5
    refine ⟨h4, ?_⟩
    have h5 := (abs_le.1 (hK i h1)).1
    have h6 : (lam s - 1) * (p s i : ℝ) < (lam s - 1) * (t + K / (lam s - 1)) := by
      rw [mul_add, hrK]
      linarith
    exact lt_of_mul_lt_mul_left h6 hl.le
  · rw [himg]
    refine card_le_of_interval _ (u := t - K / (lam s - 1)) hr ?_
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    simp only [Finset.mem_sdiff, hE, Finset.mem_filter, Finset.mem_range, not_and] at hi
    obtain ⟨⟨h1, h2, h2'⟩, h3⟩ := hi
    have h4 := h3 h2
    rw [hd i h2] at h4
    refine ⟨?_, by rw [sub_add_cancel]; exact Nat.lt_ceil.1 h2'⟩
    have h5 := (abs_le.1 (hK i h2)).2
    have h6 : (lam s - 1) * (t - K / (lam s - 1)) ≤ (lam s - 1) * (p s i : ℝ) := by
      rw [mul_sub, hrK]
      linarith
    exact le_of_mul_le_mul_left h6 hl

/-- Part 3(c), quantitative necessity. If `J` is finite and `|b - λ_s a| ≤ K₀` for all level-`g`
blocks of both sides, then `Γ ≤ 4 K₀ / (min λ_+ λ_- - 1) + h + 3` with `h = 2 ^ k`. -/
theorem exact_criterion_lower {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) (K₀ : ℝ)
    (hK : ∀ s a b, SideBlock L J g s a b → |(b : ℝ) - lam s * (a : ℝ)| ≤ K₀) :
    gamma L lam ≤
      ENNReal.ofReal (4 * K₀ / (min (lam .plus) (lam .minus) - 1) + 2 ^ k + 3) := by
  obtain ⟨p, lab, hP⟩ := exists_sidePoints (meetsAllLines_of_finite hL hJ g)
  have hK' : ∀ s i, i ≤ p s i → |(p s i : ℝ) - lam s * i| ≤ K₀ := fun s i hi =>
    hK s i _ ((hP.sideBlock_iff s i _).2 ⟨hi, rfl⟩)
  have hK0 : 0 ≤ K₀ := by
    obtain ⟨i, -, hi⟩ := hP.exists_point_ge hJ .plus 0
    exact (abs_nonneg _).trans (hK' _ i hi)
  refine iSup_le fun s => iSup_le fun t => iSup_le fun ht => ENNReal.ofReal_le_ofReal ?_
  have h1 := hP.labelCount_near_pointCount hJ hlam s hK0 (hK' s) t
  have h2 := hP.labelCount_near_farCount hJ hlam s.opp hK0 (hK' s.opp) t
  obtain ⟨h3, h4⟩ := hP.complement s ⌈t⌉₊
  have h3' : ((⌈t⌉₊ : ℕ) : ℝ) ≤ pointCount (p s) ⌈t⌉₊ + farCount (p s.opp) ⌈t⌉₊ := by
    exact_mod_cast h3
  have h4' : (pointCount (p s) ⌈t⌉₊ : ℝ) + farCount (p s.opp) ⌈t⌉₊ ≤ ⌈t⌉₊ + 2 ^ k := by
    exact_mod_cast h4
  have h5 := Nat.le_ceil t
  have h6 := Nat.ceil_lt_add_one ht
  have hlm := one_lt_lamMin hlam
  have h7 : ∀ s, K₀ / (lam s - 1) ≤ K₀ / (lamMin lam - 1) := fun s =>
    div_le_div_of_nonneg_left hK0 (by linarith) (by linarith [lamMin_le lam s])
  have h8 : 0 ≤ K₀ / (lamMin lam - 1) := div_nonneg hK0 (by linarith)
  have h9 : 4 * K₀ / (min (lam .plus) (lam .minus) - 1) = 4 * (K₀ / (lamMin lam - 1)) := by
    rw [mul_div_assoc]
    rfl
  have h10 := h7 s
  have h11 := h7 s.opp
  rw [h9]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end BoundedStripsWythoffGamesDeletedDiagonals
