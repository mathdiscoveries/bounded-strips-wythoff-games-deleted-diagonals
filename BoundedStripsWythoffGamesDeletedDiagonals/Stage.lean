/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Deviation
public import BoundedStripsWythoffGamesDeletedDiagonals.FullSlopes
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# One stage of the construction on the full board

The construction of Theorem 23(c), (d) adds, stage by stage, finitely many vectors to a finite jump
set. This file proves what one stage does: `exists_stage` gives the new set and its witness block.
-/

@[expose] public section

open Filter

namespace BoundedStripsWythoffGamesDeletedDiagonals

variable {k : ℕ}

theorem labelsUnbounded_fullBoard (k : ℕ) : LabelsUnbounded (fullBoard k) :=
  labelsUnbounded_of _ fun _ n => ⟨n, le_rfl, Finset.univ_nonempty⟩

/-- The last inequality of Lemma 22, `λ - 1 > 1 / (2 h)`. -/
theorem half_lt_fullSlope (k : ℕ) : 1 / 2 < 2 ^ k * (fullSlope k - 1) := by
  obtain ⟨h1, h2⟩ := fullSlope_root k
  have hh : (0 : ℝ) < 2 ^ k := by positivity
  have h3 : 2 ^ k * (fullSlope k - 1) * (fullSlope k + 1) = fullSlope k := by linarith
  nlinarith

/-- The width `w = ⌊min(f(R), R) / (16 h)⌋` of a stage. -/
def stageWidth (k : ℕ) (f : ℕ → ℕ) (R : ℕ) : ℕ := min (f R) R / (16 * 2 ^ k)

theorem stageWidth_le (k : ℕ) (f : ℕ → ℕ) (R : ℕ) :
    16 * 2 ^ k * stageWidth k f R ≤ f R ∧ 16 * 2 ^ k * stageWidth k f R ≤ R := by
  have h := Nat.mul_div_le (min (f R) R) (16 * 2 ^ k)
  exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩

theorem coe_toPNat' {n : ℕ} (h : 0 < n) : ((n.toPNat' : ℕ+) : ℕ) = n := by
  rw [Nat.toPNat'_coe, ite_eq_left h]

/-- The new vectors of one stage: the pairs `(i - P c, j - P c)` for the labels `c` and the numbers
`j` in the window `W`. -/
def stageVectors (k i : ℕ) (P : Fin (2 ^ k) → ℕ) (W : Finset ℕ) : Finset (ℕ+ × ℕ+) :=
  (Finset.univ ×ˢ W).image fun q => ((i - P q.1).toPNat', (q.2 - P q.1).toPNat')

theorem card_stageVectors_le (k i : ℕ) (P : Fin (2 ^ k) → ℕ) (W : Finset ℕ) :
    (stageVectors k i P W).card ≤ 2 ^ k * W.card := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- The numbers `j` with `|j - x| ≤ w`. -/
theorem exists_window {x : ℝ} {w : ℕ} :
    ∃ W : Finset ℕ, (∀ j, j ∈ W ↔ |(j : ℝ) - x| ≤ w) ∧ W.card ≤ 2 * w + 1 := by
  classical
  refine ⟨(Finset.range (⌈x + w⌉₊ + 1)).filter fun j => |(j : ℝ) - x| ≤ w, fun j => ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro h
    have h1 : (j : ℝ) ≤ x + w := by linarith [(abs_le.1 h).2]
    have h2 : (j : ℝ) ≤ (⌈x + w⌉₊ : ℕ) := h1.trans (Nat.le_ceil _)
    have : j ≤ ⌈x + w⌉₊ := by exact_mod_cast h2
    omega
  · have h := card_le_of_closed ((Finset.range (⌈x + w⌉₊ + 1)).filter
      fun j => |(j : ℝ) - x| ≤ w) (u := x - w) (r := 2 * w) (by positivity) (fun j hj => by
        have := abs_le.1 (Finset.mem_filter.1 hj).2
        constructor <;> linarith [this.1, this.2])
    exact_mod_cast h

/-- Lemma 9 as it is used on the full board: among a bounded number of consecutive rows (columns,
for the minus sign) there is one whose level-`g` block lies strictly beyond the diagonal. -/
theorem SidePoints.exists_strict_row {L : Board k} {J : JumpSet} {g : ℕ} {p : Side → ℕ → ℕ}
    {lab : Side → ℕ → Fin (2 ^ k)} (hP : SidePoints L J g p lab) (hJ : J.Finite) (s : Side)
    (x : ℕ) : ∃ i, x ≤ i ∧
      i ≤ x + (2 * 2 ^ k + 1) * (2 ^ k + ((2 ^ k + 1) * (g + J.ncard) + 2 ^ k)) ∧ i < p s i := by
  classical
  set m := (2 * 2 ^ k + 1) * (2 ^ k + ((2 ^ k + 1) * (g + J.ncard) + 2 ^ k)) with hm
  by_contra hno
  push Not at hno
  have h1 := hP.rows_ge hJ s x (m + 1)
  have h2 : ((Finset.Ico x (x + (m + 1))).filter (fun i => i ≤ p s i)).card ≤ 2 ^ k := by
    refine (card_le_of_rel (t := (Finset.univ : Finset (Fin (2 ^ k))))
      (fun i c => lab s i = c) (fun i _ => ⟨_, Finset.mem_univ _, rfl⟩) ?_).trans_eq (by simp)
    intro a ha b hb c h h'
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
    have h3 := hno a ha.1.1 (by omega)
    have h4 := hno b hb.1.1 (by omega)
    exact (hP.row s).label_inj (sideSystem _ J s) (by omega) (h.trans h'.symm)
  have h3 := h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 _))
  omega

/-- One stage of the construction in Theorem 23. From a finite symmetric set `J₀` it produces, for a
large `R` in a given infinite set, a finite symmetric set `J₁` that contains `J₀`, and a level-`g`
block `(i, j)` of the game with `J₁` for which `|j - λ i| > w`, where `w` is the width
`stageWidth k f R`. Every new vector has a component above `R`. -/
theorem exists_stage {f : ℕ → ℕ} (hf : Monotone f) (hu : ∀ K, ∃ R, K < f R) {S : ℕ → Prop}
    (hS : ∃ᶠ R in atTop, S R) {J₀ : JumpSet} (hJ₀ : J₀.Finite) (hsym : JumpsSymmetric J₀)
    (g N : ℕ) :
    ∃ (R : ℕ) (J₁ : JumpSet) (i j : ℕ), N ≤ R ∧ S R ∧ J₁.Finite ∧ JumpsSymmetric J₁ ∧ J₀ ⊆ J₁ ∧
      (∀ w ∈ J₁, w ∉ J₀ → R < max (w.1 : ℕ) (w.2 : ℕ)) ∧ J₁.ncard ≤ f R ∧
      2 * R ≤ i ∧ i ≤ 3 * R ∧ i < j ∧ LevelBlock (fullBoard k) J₁ g i j ∧
      (stageWidth k f R : ℝ) < |(j : ℝ) - fullSlope k * i| := by
  classical
  obtain ⟨p, lab, hP⟩ :=
    exists_sidePoints (meetsAllLines_of_finite (labelsUnbounded_fullBoard k) hJ₀ g)
  have hocc : ∀ c : Fin (2 ^ k), ∃ i, p .plus i = i + 0 ∧ lab .plus i = c := fun c =>
    hP.occupied hJ₀ .plus (e := 0) (c := c) (Finset.mem_univ _)
  choose P hP1 hP2 using hocc
  have hPval : ∀ c, blockValue (fullBoard k) J₀ (P c, P c, c) = g := by
    intro c
    have h := (hP.row .plus).val (P c)
    rwa [hP1, hP2] at h
  set X := ∑ c, P c with hX
  have hPX : ∀ c, P c ≤ X := fun c =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  set m := (2 * 2 ^ k + 1) * (2 ^ k + ((2 ^ k + 1) * (g + J₀.ncard) + 2 ^ k)) with hm
  obtain ⟨R₀, hR₀⟩ := hu (4 * J₀.ncard + 8 * 2 ^ k)
  obtain ⟨R, hR, hSR⟩ := frequently_atTop.1 hS (N + R₀ + (4 * 2 ^ k * X + 1) + m)
  have hfR : 4 * J₀.ncard + 8 * 2 ^ k < f R := hR₀.trans_le (hf (by omega))
  obtain ⟨i, hi1, hi2, hi3⟩ : ∃ i, 2 * R ≤ i ∧ i ≤ 3 * R ∧ i < p .plus i := by
    obtain ⟨i, h1, h2, h3⟩ := hP.exists_strict_row hJ₀ .plus (2 * R)
    exact ⟨i, h1, by omega, h3⟩
  set w := stageWidth k f R with hw
  obtain ⟨hw1, hw2⟩ := stageWidth_le k f R
  rw [← hw] at hw1 hw2
  obtain ⟨W, hW, hWc⟩ := exists_window (x := fullSlope k * i) (w := w)
  set V := stageVectors k i P W with hV
  set J₁ : JumpSet := J₀ ∪ (↑V ∪ Prod.swap '' (V : Set (ℕ+ × ℕ+))) with hJ₁
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hPi : ∀ c, 4 * 2 ^ k * P c < R := fun c =>
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (hPX c)) (by omega)
  have hPi' : ∀ c, P c < i := fun c => by
    have h1 := hPi c
    have h2 : P c ≤ 4 * 2 ^ k * P c := Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- (8.1): the second component is above `i`
  have h81 : ∀ c, ∀ j ∈ W, i < j - P c := by
    intro c j hj
    have h1 := (abs_le.1 ((hW j).1 hj)).1
    have h2 := half_lt_fullSlope k
    have h3 : (4 : ℝ) * 2 ^ k * P c < R := by exact_mod_cast hPi c
    have h4 : (16 : ℝ) * 2 ^ k * w ≤ R := by exact_mod_cast hw2
    have h5 : (2 : ℝ) * R ≤ i := by exact_mod_cast hi1
    have h6 : (0 : ℝ) < R := by
      have : 0 < R := by omega
      exact_mod_cast this
    have hh : (0 : ℝ) < 2 ^ k := by positivity
    have h7 : 1 / 2 * (i : ℝ) ≤ 2 ^ k * (fullSlope k - 1) * i :=
      mul_le_mul_of_nonneg_right h2.le (by linarith)
    have h8 := mul_le_mul_of_nonneg_left h1 hh.le
    have h9 : 0 < 2 ^ k * ((j : ℝ) - P c - i) := by linarith
    have h10 : (0 : ℝ) < (j : ℝ) - P c - i := pos_of_mul_pos_right h9 hh.le
    have h11 : i + P c < j := by
      have : (i : ℝ) + P c < j := by linarith
      exact_mod_cast this
    omega
  have hVmem : ∀ c, ∀ j ∈ W, ∃ u v : ℕ+, (u, v) ∈ V ∧ (u : ℕ) = i - P c ∧ (v : ℕ) = j - P c := by
    intro c j hj
    refine ⟨(i - P c).toPNat', (j - P c).toPNat', ?_, ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨(c, j), Finset.mem_product.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩
    · exact coe_toPNat' (Nat.sub_pos_of_lt (hPi' c))
    · exact coe_toPNat' ((Nat.zero_le _).trans_lt (h81 c j hj))
  have hVlarge : ∀ v ∈ V, i < (v.2 : ℕ) := by
    intro v hv
    obtain ⟨⟨c, j⟩, hcj, rfl⟩ := Finset.mem_image.1 hv
    have hj := (Finset.mem_product.1 hcj).2
    have h1 := h81 c j hj
    simp only
    rw [coe_toPNat' (by omega)]
    exact h1
  have hnew : ∀ v ∈ J₁, v ∉ J₀ → i < max (v.1 : ℕ) (v.2 : ℕ) := by
    rintro v (hv | hv | hv) hv0
    · exact absurd hv hv0
    · exact lt_max_of_lt_right (hVlarge v hv)
    · obtain ⟨v', hv', rfl⟩ := hv
      exact lt_max_of_lt_left (hVlarge v' hv')
  have hfin : J₁.Finite :=
    hJ₀.union ((Finset.finite_toSet V).union ((Finset.finite_toSet V).image _))
  have hcard : J₁.ncard ≤ f R := by
    have h1 : J₁.ncard ≤ J₀.ncard + (V.card + V.card) := by
      refine (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine (Set.ncard_union_le _ _).trans ?_
      rw [Set.ncard_image_of_injective _ Prod.swap_injective, Set.ncard_coe_finset]
    have h2 := (card_stageVectors_le k i P W).trans (Nat.mul_le_mul_left _ hWc)
    rw [← hV] at h2
    have h3 : 2 ^ k * (2 * w + 1) = 2 * (2 ^ k * w) + 2 ^ k := by ring
    have h4 : 16 * 2 ^ k * w = 16 * (2 ^ k * w) := by ring
    omega
  have hsym₁ : JumpsSymmetric J₁ := by
    rintro u v (h | h | h)
    · exact Or.inl (hsym u v h)
    · exact Or.inr (Or.inr ⟨(u, v), h, rfl⟩)
    · obtain ⟨⟨a, b⟩, h', h2⟩ := h
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact Or.inr (Or.inl h')
  have hsub : J₀ ⊆ J₁ := Set.subset_union_left
  -- the two games agree on the square of side `i`
  have htr : ∀ v : ℕ+ × ℕ+, (v.1 : ℕ) ≤ i → (v.2 : ℕ) ≤ i → (v ∈ J₁ ↔ v ∈ J₀) := by
    intro v h1 h2
    refine ⟨fun h => ?_, fun h => hsub h⟩
    by_contra h0
    have := hnew v h h0
    omega
  obtain ⟨p₁, lab₁, hP₁⟩ :=
    exists_sidePoints (meetsAllLines_of_finite (labelsUnbounded_fullBoard k) hfin g)
  have hj : i < p₁ .plus i := by
    by_contra hle
    have := hP₁.eq_of_truncate hP htr .plus (i := i) le_rfl (by omega)
    omega
  refine ⟨R, J₁, i, p₁ .plus i, by omega, hSR, hfin, hsym₁, hsub, fun v hv hv0 => ?_, hcard, hi1,
    hi2, hj, (hP₁.levelBlock_plus _ _).2 rfl, ?_⟩
  · have := hnew v hv hv0
    omega
  · by_contra hle
    push Not at hle
    have hjW := (hW (p₁ .plus i)).2 hle
    set c := lab₁ .plus i with hc
    obtain ⟨u, v, huv, hu', hv'⟩ := hVmem c _ hjW
    have h1 := h81 c _ hjW
    have h2 := hPi' c
    have hstep : BlockStep (fullBoard k) J₁ (i, p₁ .plus i, c) (P c, P c, c) := by
      refine ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr (Or.inl ⟨(u, v), ?_, ?_, ?_, rfl⟩)))⟩
      · exact Or.inr (Or.inl huv)
      · simp only
        omega
      · simp only
        omega
    refine hstep.value_ne ?_
    rw [blockValue_congr htr (P c, P c, c) h2.le h2.le, hPval]
    exact ((hP₁.row .plus).val i).symm

end BoundedStripsWythoffGamesDeletedDiagonals
