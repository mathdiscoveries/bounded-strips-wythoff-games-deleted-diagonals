/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Points and their indices, and facts about slopes

The points of one side are the `i` with `i ≤ p i`. The index of the point `i` is `pointCount p i`,
the number of points before it. The file turns statements about indices into bounds for the counting
functions `pointCount p` and `farCount p`. From (0.1) it proves that `α_s + α_{-s} / λ_{-s} = 1` and
`0 < α_s < 1`. In place of the other two identities of (0.1) it has `μ_s (λ_s - 1) = α_s`. It ends
with a contraction principle for finite families.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals

section Index

variable {p : ℕ → ℕ}

theorem pointCount_mono (p : ℕ → ℕ) : Monotone (pointCount p) := by
  intro a b h
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  omega

theorem pointCount_succ (p : ℕ → ℕ) (t : ℕ) :
    pointCount p (t + 1) = pointCount p t + if t ≤ p t then 1 else 0 := by
  unfold pointCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- The index grows strictly from one point to the next. -/
theorem pointCount_lt {i t : ℕ} (hi : i ≤ p i) (h : i < t) : pointCount p i < pointCount p t := by
  have h1 := pointCount_mono p (Nat.succ_le_of_lt h)
  have h2 := pointCount_succ p i
  rw [ite_eq_left hi] at h2
  simp only [Nat.succ_eq_add_one] at h1
  omega

theorem index_inj {i i' : ℕ} (hi : i ≤ p i) (hi' : i' ≤ p i')
    (h : pointCount p i = pointCount p i') : i = i' := by
  rcases lt_trichotomy i i' with h1 | h1 | h1
  · exact absurd h (pointCount_lt hi h1).ne
  · exact h1
  · exact absurd h (pointCount_lt hi' h1).ne'

/-- With infinitely many points every natural number is an index. -/
theorem exists_index (hinf : ∀ x, ∃ i, x ≤ i ∧ i ≤ p i) (n : ℕ) :
    ∃ i, i ≤ p i ∧ pointCount p i = n := by
  classical
  have hunb : ∀ N, ∃ t, N < pointCount p t := by
    intro N
    induction N with
    | zero =>
      obtain ⟨i, -, hi⟩ := hinf 0
      exact ⟨i + 1, (Nat.zero_le _).trans_lt (pointCount_lt hi (by omega : i < i + 1))⟩
    | succ N ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨i, hi, hip⟩ := hinf t
      have h1 := pointCount_mono p hi
      have h2 := pointCount_lt hip (by omega : i < i + 1)
      exact ⟨i + 1, by omega⟩
  have hfind := Nat.find_spec (hunb n)
  have hmin := @Nat.find_min _ _ (hunb n)
  obtain ⟨t, ht⟩ : ∃ t, Nat.find (hunb n) = t + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    rw [h0] at hfind
    simp [pointCount] at hfind
  rw [ht] at hfind
  have h1 := hmin (m := t) (by omega)
  rw [pointCount_succ] at hfind
  split_ifs at hfind with h
  · exact ⟨t, h, by omega⟩
  · omega

/-- If the indices of all points in a finite set of points are below `X`, the set has at most
`X + 1` members. -/
theorem card_points_le {E : Finset ℕ} (hE : ∀ i ∈ E, i ≤ p i) {X : ℝ} (hX : -1 ≤ X)
    (h : ∀ i ∈ E, (pointCount p i : ℝ) < X) : (E.card : ℝ) ≤ X + 1 := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  have hX0 : 0 < X := (Nat.cast_nonneg _).trans_lt (h i₀ hi₀)
  have h1 : (E.image (pointCount p)) ⊆ Finset.range ⌈X⌉₊ := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_range.2 (Nat.lt_ceil.2 (h i hi))
  have h2 := Finset.card_le_card h1
  rw [Finset.card_image_of_injOn fun a ha b hb hab => index_inj (hE a ha) (hE b hb) hab,
    Finset.card_range] at h2
  have h3 := Nat.ceil_lt_add_one hX0.le
  have h4 : (E.card : ℝ) ≤ (⌈X⌉₊ : ℝ) := by exact_mod_cast h2
  linarith

/-- If there are infinitely many points, a finite set that contains all points with index below `Y`
has at least `Y` members. -/
theorem le_card_points (hinf : ∀ x, ∃ i, x ≤ i ∧ i ≤ p i) {E : Finset ℕ} {Y : ℝ}
    (h : ∀ i, i ≤ p i → (pointCount p i : ℝ) < Y → i ∈ E) : Y ≤ (E.card : ℝ) := by
  classical
  have h1 : Finset.range ⌈Y⌉₊ ⊆ E.image (pointCount p) := by
    intro n hn
    obtain ⟨i, hi, hin⟩ := exists_index hinf n
    refine Finset.mem_image.2 ⟨i, h i hi ?_, hin⟩
    rw [hin]
    exact Nat.lt_ceil.1 (Finset.mem_range.1 hn)
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
  rw [Finset.card_range] at h2
  exact (Nat.le_ceil Y).trans (by exact_mod_cast h2)

theorem farCount_le {t : ℕ} {X : ℝ} (hX : -1 ≤ X)
    (h : ∀ i, i ≤ p i → p i < t → (pointCount p i : ℝ) < X) : (farCount p t : ℝ) ≤ X + 1 := by
  refine card_points_le (p := p) (fun i hi => ?_) hX fun i hi => ?_
  · exact (Finset.mem_filter.1 hi).2.1
  · exact h i (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2

theorem le_farCount (hinf : ∀ x, ∃ i, x ≤ i ∧ i ≤ p i) {t : ℕ} {Y : ℝ}
    (h : ∀ i, i ≤ p i → (pointCount p i : ℝ) < Y → p i < t) : Y ≤ (farCount p t : ℝ) := by
  refine le_card_points hinf fun i hi hY => ?_
  have := h i hi hY
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

end Index

/-! ### Slopes -/

instance side_nonempty : Nonempty Side := ⟨.plus⟩

instance side_finite : Finite Side :=
  Finite.of_injective (fun s : Side => match s with
    | .plus => true
    | .minus => false) (by rintro (_ | _) (_ | _) <;> simp)

section Slopes

variable {lam : Side → ℝ}

theorem slopeProduct_eq (lam : Side → ℝ) (s : Side) : slopeProduct lam = lam s * lam s.opp := by
  cases s <;> simp [slopeProduct, Side.opp, mul_comm]

theorem one_lt_slopeProduct (hlam : ∀ s, 1 < lam s) : 1 < slopeProduct lam := by
  have h1 := hlam .plus
  have h2 := hlam .minus
  unfold slopeProduct
  nlinarith

theorem alpha_pos (hlam : ∀ s, 1 < lam s) (s : Side) : 0 < alpha lam s := by
  have h1 := hlam s
  have h2 := hlam s.opp
  have h3 : 1 < lam s * lam s.opp := by nlinarith
  unfold alpha
  apply div_pos
  · rw [sub_pos, div_lt_one (by linarith)]
    exact h2
  · rw [sub_pos, div_lt_one (by linarith)]
    exact h3

theorem mu_pos (hlam : ∀ s, 1 < lam s) (s : Side) : 0 < mu lam s :=
  div_pos (alpha_pos hlam s) (by linarith [hlam s])

theorem mu_mul (hlam : ∀ s, 1 < lam s) (s : Side) : mu lam s * (lam s - 1) = alpha lam s :=
  div_mul_cancel₀ _ (by linarith [hlam s])

/-- The two densities add up to `1`: `α_s + α_{-s} / λ_{-s} = 1`. -/
theorem alpha_add (hlam : ∀ s, 1 < lam s) (s : Side) :
    alpha lam s + alpha lam s.opp / lam s.opp = 1 := by
  have h1 := hlam s
  have h2 := hlam s.opp
  have h3 : lam s * lam s.opp - 1 ≠ 0 := by nlinarith
  have h4 : lam s.opp * lam s - 1 ≠ 0 := by nlinarith
  have h5 : lam s ≠ 0 := by linarith
  have h6 : lam s.opp ≠ 0 := by linarith
  have e1 : alpha lam s = lam s * (lam s.opp - 1) / (lam s * lam s.opp - 1) := by
    unfold alpha
    field_simp
  have e2 : alpha lam s.opp = lam s.opp * (lam s - 1) / (lam s * lam s.opp - 1) := by
    unfold alpha
    rw [side_opp_opp]
    field_simp
  rw [e1, e2]
  field_simp
  ring

theorem alpha_lt_one (hlam : ∀ s, 1 < lam s) (s : Side) : alpha lam s < 1 := by
  have h1 := alpha_add hlam s
  have h2 : 0 < alpha lam s.opp / lam s.opp :=
    div_pos (alpha_pos hlam _) (by linarith [hlam s.opp])
  linarith

/-- The smaller of the two slopes. -/
noncomputable def lamMin (lam : Side → ℝ) : ℝ := min (lam .plus) (lam .minus)

/-- The smaller of the two label densities. -/
noncomputable def muMin (lam : Side → ℝ) : ℝ := min (mu lam .plus) (mu lam .minus)

theorem lamMin_le (lam : Side → ℝ) (s : Side) : lamMin lam ≤ lam s := by
  cases s
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem muMin_le (lam : Side → ℝ) (s : Side) : muMin lam ≤ mu lam s := by
  cases s
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem one_lt_lamMin (hlam : ∀ s, 1 < lam s) : 1 < lamMin lam := lt_min (hlam _) (hlam _)

theorem muMin_pos (hlam : ∀ s, 1 < lam s) : 0 < muMin lam := lt_min (mu_pos hlam _) (mu_pos hlam _)

end Slopes

/-- The contraction step of Theorems 13 and 17: if every bound `H` for a finite family improves to
`θ H + c` with `θ < 1`, then `c / (1 - θ)` is a bound. -/
theorem contraction {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → ℝ) {θ c : ℝ} (hθ : θ < 1)
    (h : ∀ H, (∀ i, |f i| ≤ H) → ∀ i, |f i| ≤ θ * H + c) (i : ι) : |f i| ≤ c / (1 - θ) := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => |f i|
  have h1 := h _ hi₀ i₀
  refine (hi₀ i).trans ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

end BoundedStripsWythoffGamesDeletedDiagonals
