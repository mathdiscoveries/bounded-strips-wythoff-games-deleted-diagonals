/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Deviation
public import BoundedStripsWythoffGamesDeletedDiagonals.ErrorForward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# The reverse implications of parts 4 and 5

The second half of Theorem 20, and Theorem 21(b). Both bound `U_s` by iterating Lemma 19(c) and
then apply Lemma 19(f).
-/

@[expose] public section

open Filter Asymptotics

namespace BoundedStripsWythoffGamesDeletedDiagonals

variable {k : ℕ} {L : Board k} {J : JumpSet} {g : ℕ} {p : Side → ℕ → ℕ}
  {lab : Side → ℕ → Fin (2 ^ k)} {lam : Side → ℝ}

/-- Lemma 19(d) when the steps grow at most linearly: then so does `U_s`, with a slope proportional
to that of the steps. -/
theorem countDev_linear (hlam : ∀ s, 1 < lam s) (p : Side → ℕ → ℕ) (s : Side) {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (h : ∀ t, 0 ≤ t →
      |countDev p lam s t - countDev p lam s (t / slopeProduct lam)| ≤ δ * t + C) {t : ℝ}
    (ht : 0 ≤ t) :
    |countDev p lam s t| ≤
      2 * δ * slopeProduct lam / (slopeProduct lam - 1) * t + (C / δ + 2) := by
  have hS := one_lt_slopeProduct hlam
  have hS0 : 0 < slopeProduct lam := by linarith
  have hS1 : 0 < slopeProduct lam - 1 := by linarith
  set A := 2 * δ * slopeProduct lam / (slopeProduct lam - 1) with hA
  have hA0 : 0 ≤ A := by positivity
  have hAe : A / slopeProduct lam + 2 * δ = A := by
    rw [hA]
    field_simp
    ring
  have key : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ (C / δ + 1) * slopeProduct lam ^ n →
      |countDev p lam s t| ≤ A * t + (C / δ + 2) := by
    intro n
    induction n with
    | zero =>
      intro t ht h1
      rw [pow_zero, mul_one] at h1
      have h2 := countDev_le hlam p s ht
      have h3 : 0 ≤ A * t := by positivity
      linarith
    | succ n ih =>
      intro t ht h1
      rcases le_total t (C / δ + 1) with h2 | h2
      · have h3 := countDev_le hlam p s ht
        have h4 : 0 ≤ A * t := by positivity
        linarith
      · have h3 := ih (t / slopeProduct lam) (by positivity) (by
          rw [div_le_iff₀ hS0, mul_assoc, ← pow_succ]
          exact h1)
        have h4 := h t ht
        have h5 : C ≤ δ * t := by
          have h6 : C / δ ≤ t := by linarith
          rw [div_le_iff₀ hδ] at h6
          linarith
        have h6 : A * (t / slopeProduct lam) = A / slopeProduct lam * t := by ring
        have h7 : A / slopeProduct lam * t + 2 * δ * t = A * t := by rw [← add_mul, hAe]
        rw [abs_le] at *
        constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t hS
  refine key n t ht (hn.le.trans ?_)
  have h1 : 0 ≤ C / δ := by positivity
  have h2 : 0 < slopeProduct lam ^ n := by positivity
  nlinarith

/-- Sublinear errors of the blocks give sublinear bounds, uniform in the point, and through Lemma
19(c) sublinear bounds for `U_s`. -/
theorem SidePoints.exists_sublinear (hP : SidePoints L J g p lab) (hlam : ∀ s, 1 < lam s)
    (hb : BlocksSublinear L J g lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ s t, 0 ≤ t → |countDev p lam s t| ≤ ε * t + B) ∧
      ∀ s i, i ≤ p s i → |(p s i : ℝ) - lam s * i| ≤ ε * i + B := by
  have hS := one_lt_slopeProduct hlam
  have hS1 : 0 < slopeProduct lam - 1 := by linarith
  set δ := ε * (slopeProduct lam - 1) / (4 * slopeProduct lam) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ ≤ ε := by
    rw [hδ, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨N, hN⟩ := hb δ hδ0
  set C := ∑ i ∈ Finset.range N, (|(p .plus i : ℝ) - lam .plus * i| +
    |(p .minus i : ℝ) - lam .minus * i|) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => by positivity
  have h1 : ∀ s i, i ≤ p s i → |(p s i : ℝ) - lam s * i| ≤ δ * i + C := by
    intro s i hi
    rcases lt_or_ge i N with h | h
    · have h2 := Finset.single_le_sum (f := fun i : ℕ => |(p .plus i : ℝ) - lam .plus * i| +
        |(p .minus i : ℝ) - lam .minus * i|) (fun _ _ => by positivity) (Finset.mem_range.2 h)
      have h3 : 0 ≤ δ * (i : ℝ) := by positivity
      have h4 := abs_nonneg ((p .plus i : ℝ) - lam .plus * i)
      have h5 := abs_nonneg ((p .minus i : ℝ) - lam .minus * i)
      cases s <;> linarith
    · have := hN s i _ h ((hP.sideBlock_iff s i _).2 ⟨hi, rfl⟩)
      linarith
  have h2 : ∀ s t, 0 ≤ t → |countDev p lam s t - countDev p lam s (t / slopeProduct lam)| ≤
      2 * δ * t + (2 * C + 2 * 2 ^ k + 4) := by
    intro s t ht
    have := hP.countDev_step hlam s ht (f := δ * t + C) (by positivity)
      (fun s i hi hit => (h1 s i hi).trans (by nlinarith))
    linarith
  set B := (2 * C + 2 * 2 ^ k + 4) / (2 * δ) + 2 with hB
  have hB0 : 0 ≤ (2 * C + 2 * 2 ^ k + 4) / (2 * δ) := by positivity
  refine ⟨B + C, by linarith, fun s t ht => ?_, fun s i hi => ?_⟩
  · have h3 := countDev_linear hlam p s (by positivity : 0 < 2 * δ)
      (by positivity : 0 ≤ 2 * C + 2 * 2 ^ k + 4) (h2 s) ht
    have h4 : 2 * (2 * δ) * slopeProduct lam / (slopeProduct lam - 1) = ε := by
      rw [hδ]
      field_simp
      norm_num
    rw [h4] at h3
    linarith
  · have h3 := mul_le_mul_of_nonneg_right hδε (Nat.cast_nonneg (α := ℝ) i)
    linarith [h1 s i hi]

/-- Theorem 20, the direction from the blocks to the label counts. -/
theorem countError_isLittleO_of (hL : LabelsUnbounded L) (hJ : J.Finite) (hlam : ∀ s, 1 < lam s)
    (g : ℕ) (hb : BlocksSublinear L J g lam) (s : Side) :
    countError L lam s =o[atTop] (fun D : ℕ => (D : ℝ)) := by
  obtain ⟨p, lab, hP⟩ := exists_sidePoints (meetsAllLines_of_finite hL hJ g)
  have hα := alpha_pos hlam s
  have hmu := mu_pos hlam s
  have hl : 0 < lam s - 1 := by linarith [hlam s]
  refine isLittleO_of_exists_le fun ε hε => ?_
  set r := 5 + 3 * mu lam s with hr
  set q := 2 / alpha lam s + 1 / (lam s - 1) with hq
  have hr0 : 0 < r := by positivity
  have hq0 : 0 < q := by positivity
  set δ := min ((lam s - 1) * ε / (4 * r)) (1 / (4 * q)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : r * (δ * 2) ≤ (lam s - 1) * ε / 2 := by
    have := min_le_left ((lam s - 1) * ε / (4 * r)) (1 / (4 * q))
    rw [← hδ, le_div_iff₀ (by positivity)] at this
    linarith
  have hδ2 : q * (δ * 2) ≤ 1 / 2 := by
    have := min_le_right ((lam s - 1) * ε / (4 * r)) (1 / (4 * q))
    rw [← hδ, le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨B, hB, h1, h2⟩ := hP.exists_sublinear hlam hb hδ0
  set R : ℝ := (rankBound k (g + J.ncard) : ℝ) with hR
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  set B' := B + R + 1 with hB'
  have hB0' : 0 ≤ B' := by positivity
  refine ⟨⌈2 * (r * B') / ε + 2 * (lam s - 1) * (q * B' + 1)⌉₊, fun D hD => ?_⟩
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hD1 := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hD)
  have hD2 : 2 * (r * B') ≤ ε * D := by
    have h3 : 0 ≤ 2 * (lam s - 1) * (q * B' + 1) := by positivity
    have h4 : 2 * (r * B') / ε ≤ D := by linarith
    rw [div_le_iff₀ hε] at h4
    linarith
  set x := (D : ℝ) / (lam s - 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxD : (lam s - 1) * x = D := mul_div_cancel₀ _ hl.ne'
  have hD3 : 2 * (q * B' + 1) ≤ x := by
    rw [hx, le_div_iff₀ hl]
    have h3 : 0 ≤ 2 * (r * B') / ε := by positivity
    linarith
  set E := δ * (2 * x) + B' with hE
  have hy0 : 0 ≤ δ * (2 * x) := by positivity
  have h3 := countError_le_of_dev (L := L) hlam s (W := E) (f := E) (y := 2 * x) (D := D)
    (by linarith) (fun t ht hty => (h1 s t ht).trans (by nlinarith))
    (fun i hi hiy => (h2 s i hi).trans (by nlinarith))
    (fun i hi _ => (hP.rank_abs hJ s i hi).trans (by linarith)) le_rfl (by
      have e : 2 * E / alpha lam s + 1 + E / (lam s - 1) = q * E + 1 := by
        rw [hq]
        ring
      rw [e, hE]
      have := mul_le_mul_of_nonneg_right hδ2 hx0
      linarith)
  refine h3.trans ?_
  have e : 3 * E + (2 + 3 * mu lam s) * E = r * E := by rw [hr]; ring
  rw [e, hE]
  have h4 := mul_le_mul_of_nonneg_right hδ1 hx0
  have h5 : (lam s - 1) * ε / 2 * x = ε / 2 * D := by rw [← hxD]; ring
  linarith

/-- Part 4, sublinear error. If `J` is finite, then for every `g` one has `Q_s(D) = μ_s D + o(D)`
for both signs if and only if `b = λ_s a + o(a)` on both sides. -/
theorem sublinear_error_iff {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) :
    (∀ s, countError L lam s =o[atTop] (fun D : ℕ => (D : ℝ))) ↔ BlocksSublinear L J g lam :=
  ⟨blocksSublinear_of hL hJ hlam g, countError_isLittleO_of hL hJ hlam g⟩

/-- Lemma 19(c), iterated. -/
theorem countDev_iterate (hlam : ∀ s, 1 < lam s) (p : Side → ℕ → ℕ) (s : Side) {φ : ℝ → ℝ}
    (h : ∀ t, 0 ≤ t → |countDev p lam s t - countDev p lam s (t / slopeProduct lam)| ≤ φ t)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    |countDev p lam s t| ≤ |countDev p lam s (t / slopeProduct lam ^ n)| +
      ∑ j ∈ Finset.range n, φ (t / slopeProduct lam ^ j) := by
  have hS := one_lt_slopeProduct hlam
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h (t / slopeProduct lam ^ n) (by positivity)
    rw [div_div, ← pow_succ] at h1
    rw [Finset.sum_range_succ]
    have h2 := abs_sub_abs_le_abs_sub (countDev p lam s (t / slopeProduct lam ^ n))
      (countDev p lam s (t / slopeProduct lam ^ (n + 1)))
    linarith

/-- Lemma 19(d) under the summability condition (G). -/
theorem countDev_le_of_sum (hlam : ∀ s, 1 < lam s) (p : Side → ℕ → ℕ) (s : Side) {F : ℕ → ℝ}
    (hF : Monotone F) (hF1 : ∀ T, 1 ≤ F T) {C C' : ℝ} (hC : 0 ≤ C)
    (h : ∀ t, 0 ≤ t →
      |countDev p lam s t - countDev p lam s (t / slopeProduct lam)| ≤ C * F ⌈t⌉₊)
    (hS : ∀ T : ℕ, |∑ᶠ (m : ℕ) (_ : slopeProduct lam ^ m ≤ (T : ℝ)),
      F ⌈(T : ℝ) / slopeProduct lam ^ m⌉₊| ≤ C' * F T) {Y : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (htY : t ≤ Y) : |countDev p lam s t| ≤ (2 + C * C') * F Y := by
  classical
  have hS1 := one_lt_slopeProduct hlam
  have hex : ∃ n : ℕ, t ≤ slopeProduct lam ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t hS1
    exact ⟨n, hn.le⟩
  set n := Nat.find hex
  have hn : t ≤ slopeProduct lam ^ n := Nat.find_spec hex
  have hpn : 0 < slopeProduct lam ^ n := by positivity
  have hfin : {m : ℕ | slopeProduct lam ^ m ≤ (Y : ℝ)}.Finite := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (Y : ℝ) hS1
    refine (Set.finite_Iio N).subset fun m hm => ?_
    by_contra h
    have := pow_le_pow_right₀ hS1.le (not_lt.mp h)
    simp only [Set.mem_ofPred_eq] at hm
    linarith
  have hsum : (∑ᶠ (m : ℕ) (_ : slopeProduct lam ^ m ≤ (Y : ℝ)),
      F ⌈(Y : ℝ) / slopeProduct lam ^ m⌉₊) =
      ∑ m ∈ hfin.toFinset, F ⌈(Y : ℝ) / slopeProduct lam ^ m⌉₊ :=
    finsum_mem_eq_finite_toFinset_sum _ hfin
  have h1 := countDev_iterate hlam p s h ht n
  have h2 := countDev_le hlam p s (t := t / slopeProduct lam ^ n) (by positivity)
  have h3 : t / slopeProduct lam ^ n ≤ 1 := by
    rw [div_le_one hpn]
    exact hn
  have h4 : ∑ j ∈ Finset.range n, C * F ⌈t / slopeProduct lam ^ j⌉₊ ≤
      C * ∑ m ∈ hfin.toFinset, F ⌈(Y : ℝ) / slopeProduct lam ^ m⌉₊ := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC
    refine (Finset.sum_le_sum (g := fun m => F ⌈(Y : ℝ) / slopeProduct lam ^ m⌉₊)
      fun j _ => hF (Nat.ceil_mono (div_le_div_of_nonneg_right htY (by positivity)))).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
      (fun m _ _ => by linarith [hF1 ⌈(Y : ℝ) / slopeProduct lam ^ m⌉₊])
    have := not_le.1 (Nat.find_min hex (Finset.mem_range.1 hj))
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    linarith
  have h5 := (le_abs_self _).trans (hS Y)
  rw [hsum] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 hC
  have h7 := hF1 Y
  linarith

/-- The end of the proof of Theorem 21(b): Lemma 19(f) with all errors bounded by multiples of
`F`. -/
theorem countError_isBigO_of_dev (hlam : ∀ s, 1 < lam s) (s : Side) {F : ℕ → ℝ}
    (hF : IsErrorFunction F) {E : ℝ} (hE : 1 ≤ E)
    (hdev : ∀ (Y : ℕ) (t : ℝ), 0 ≤ t → t ≤ Y → |countDev p lam s t| ≤ E * F Y)
    (h1 : ∀ i, i ≤ p s i → |(p s i : ℝ) - lam s * i| ≤ E * F i)
    (h2 : ∀ i, i ≤ p s i →
      |(pointCount (p s) i : ℝ) - labelCount L s ((p s i - i : ℕ) : ℝ)| ≤ E * F i) :
    countError L lam s =O[atTop] F := by
  obtain ⟨hmono, hF1, hFo, -⟩ := id hF
  have hE1 : 0 < E := by linarith
  have hl : 0 < lam s - 1 := by linarith [hlam s]
  have hα := alpha_pos hlam s
  have hmu := mu_pos hlam s
  set N := ⌈2 / (lam s - 1)⌉₊ with hN
  obtain ⟨A₂, hA₂, hA₂'⟩ := hF.doubling N
  set q := 2 / alpha lam s + 1 / (lam s - 1) with hq
  have hq0 : 0 < q := by positivity
  set w := q * (E * A₂) with hw
  have hw0 : 0 ≤ w := by positivity
  set c := 1 / (2 * (lam s - 1)) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨B₂, hB₂, hB₂'⟩ := exists_le_of_isLittleO hFo (by positivity : 0 < c / (w + 1))
  refine IsBigO.of_bound ((5 + 3 * mu lam s) * (E * A₂)) ?_
  filter_upwards [eventually_ge_atTop ⌈(w * B₂ + 1) / c⌉₊] with D hD
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hD1 := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hD)
  rw [div_le_iff₀ hc0] at hD1
  set x := (D : ℝ) / (lam s - 1) with hx
  have hcx : (D : ℝ) * c = x / 2 := by
    rw [hx, hc]
    field_simp
  set Y := N * D with hY
  have hYx : 2 * x ≤ (Y : ℝ) := by
    have h5 : 2 / (lam s - 1) ≤ N := Nat.le_ceil _
    have h6 := mul_le_mul_of_nonneg_right h5 hD0
    rw [hY, Nat.cast_mul]
    calc 2 * x = 2 / (lam s - 1) * D := by rw [hx]; ring
      _ ≤ _ := h6
  have hFY := hF1 Y
  have hFYD := hA₂' D Y le_rfl
  have hEY : E * F Y ≤ E * A₂ * F D := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hFYD hE1.le
  have hEY1 : 1 ≤ E * F Y := one_le_mul_of_one_le_of_one_le hE hFY
  have hcond : q * (E * F Y) + 1 ≤ x := by
    have h5 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB₂' D)) hw0
    have h6 := mul_le_mul_of_nonneg_left hEY hq0.le
    have h7 : w * (c / (w + 1)) ≤ c := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    have h8 := mul_le_mul_of_nonneg_right h7 hD0
    have h9 : q * (E * A₂ * F D) = w * F D := by rw [hw]; ring
    rw [h9] at h6
    linarith
  have hEF : ∀ i : ℕ, (i : ℝ) ≤ Y → E * F i ≤ E * F Y := fun i hi =>
    mul_le_mul_of_nonneg_left (hmono (Nat.cast_le (α := ℝ).1 hi)) hE1.le
  have h5 := countError_le_of_dev (L := L) hlam s (W := E * F Y) (f := E * F Y) (y := (Y : ℝ))
    (D := D) hEY1 (hdev Y) (fun i hi hiY => (h1 i hi).trans (hEF i hiY))
    (fun i hi hiY => (h2 i hi).trans (hEF i hiY)) hYx (by
      have e : 2 * (E * F Y) / alpha lam s + 1 + E * F Y / (lam s - 1) = q * (E * F Y) + 1 := by
        rw [hq]
        ring
      rw [e]
      exact hcond)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith [hF1 D] : 0 < F D)]
  refine h5.trans ?_
  have h6 := mul_le_mul_of_nonneg_left hEY (by positivity : 0 ≤ 5 + 3 * mu lam s)
  linarith

/-- Part 5, reverse implication. Let `F` and `J` be as in the forward implication, and suppose in
addition that the sum of `F(⌈T / Λ ^ m⌉)` over the integers `m ≥ 0` with `Λ ^ m ≤ T` is `O(F(T))`,
where `Λ = λ_+ λ_-`. If every row and every column contains a level-`g` block and `b = λ_s a +
O(F(a))` on both sides, then `Q_s(D) = μ_s D + O(F(D))` for both signs. -/
theorem general_error_converse {k : ℕ} (L : Board k) (hL : LabelsUnbounded L) (J : JumpSet)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) (F : ℕ → ℝ) (hF : IsErrorFunction F)
    (hS : SumCondition F (slopeProduct lam))
    (hM : (fun T : ℕ => (jumpCount J (T : ℝ) : ℝ)) =O[atTop] F)
    (hR : MeetsAllLines L J g) (hb : BlocksWithin L J g lam F) (s : Side) :
    countError L lam s =O[atTop] F := by
  obtain ⟨hmono, hF1, hFo, -⟩ := id hF
  obtain ⟨CM, hCM, hM'⟩ := exists_le_of_isBigO hF1 hM
  obtain ⟨CS, hCS, hS'⟩ := exists_le_of_isBigO hF1 hS
  obtain ⟨p, lab, hP⟩ := exists_sidePoints hR
  obtain ⟨C₀, hC₀⟩ := hb
  set C := |C₀| with hC
  have hC0 : 0 ≤ C := abs_nonneg _
  have h1 : ∀ s i, i ≤ p s i → |(p s i : ℝ) - lam s * i| ≤ C * F i := fun s i hi =>
    (hC₀ s i _ ((hP.sideBlock_iff s i _).2 ⟨hi, rfl⟩)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [hF1 i]))
  -- the larger coordinate is `O` of the smaller one
  obtain ⟨B, hB, hB'⟩ := exists_le_of_isLittleO hFo one_pos
  have hsum0 : 0 < lam .plus + lam .minus := by linarith [hlam .plus, hlam .minus]
  obtain ⟨A, hA, hA'⟩ := hF.of_linear (S := lam .plus + lam .minus + C) (B := C * B)
    (by positivity) (by positivity)
  have h2 : ∀ s i, i ≤ p s i → F (p s i) ≤ A * F i := by
    intro s i hi
    refine hA' i _ ?_
    have h3 := (abs_le.1 (h1 s i hi)).2
    have h4 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB' i)) hC0
    have h5 := mul_le_mul_of_nonneg_right (lam_le_sum hlam s) (Nat.cast_nonneg (α := ℝ) i)
    linarith
  set r₀ : ℝ := (rankConst k : ℝ) with hr₀
  have hr₀0 : 0 ≤ r₀ := Nat.cast_nonneg _
  set R := r₀ * (1 + g + CM * A) with hRd
  have hR0 : 0 ≤ R := by positivity
  have h3 : ∀ s i, i ≤ p s i →
      |(pointCount (p s) i : ℝ) - labelCount L s ((p s i - i : ℕ) : ℝ)| ≤ R * F i := by
    intro s i hi
    refine (hP.rank_any hL s i hi).trans ?_
    have h4 : (rankBound k (g + jumpCount J (p s i : ℝ)) : ℝ) ≤
        r₀ * (1 + (g + jumpCount J (p s i : ℝ))) := by
      rw [hr₀]
      exact_mod_cast rankBound_le k (g + jumpCount J (p s i : ℝ))
    refine h4.trans ?_
    rw [hRd, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr₀0
    have h5 := (le_abs_self _).trans (hM' (p s i))
    have h6 := mul_le_mul_of_nonneg_left (h2 s i hi) hCM
    have h7 := hF1 i
    have h8 : (g : ℝ) ≤ g * F i := le_mul_of_one_le_right (Nat.cast_nonneg g) h7
    linarith
  have h4 : ∀ t, 0 ≤ t → |countDev p lam s t - countDev p lam s (t / slopeProduct lam)| ≤
      (2 * C + 2 * 2 ^ k + 4) * F ⌈t⌉₊ := by
    intro t ht
    have h5 := hF1 ⌈t⌉₊
    have h6 := hP.countDev_step hlam s ht (f := C * F ⌈t⌉₊)
      (mul_nonneg hC0 (by linarith)) (fun s i hi hit => (h1 s i hi).trans
        (mul_le_mul_of_nonneg_left (hmono (Nat.lt_ceil.2 hit).le) hC0))
    have h7 : (2 * 2 ^ k + 4 : ℝ) ≤ (2 * 2 ^ k + 4) * F ⌈t⌉₊ :=
      le_mul_of_one_le_right (by positivity) h5
    linarith
  set K := 2 * C + 2 * 2 ^ k + 4 with hK
  have hK0 : 0 ≤ K := by positivity
  have hKS : 0 ≤ K * CS := mul_nonneg hK0 hCS
  have hscale : ∀ c, c ≤ 2 + K * CS + C + R → ∀ n, c * F n ≤ (2 + K * CS + C + R) * F n :=
    fun c hc n => mul_le_mul_of_nonneg_right hc (by linarith [hF1 n])
  exact countError_isBigO_of_dev hlam s hF (E := 2 + K * CS + C + R) (by linarith)
    (fun Y t ht htY => (countDev_le_of_sum hlam p s hmono hF1 hK0 h4 hS' ht htY).trans
      (hscale _ (by linarith) Y))
    (fun i hi => (h1 s i hi).trans (hscale _ (by linarith) i))
    (fun i hi => (h3 s i hi).trans (hscale _ (by linarith) i))

end BoundedStripsWythoffGamesDeletedDiagonals
