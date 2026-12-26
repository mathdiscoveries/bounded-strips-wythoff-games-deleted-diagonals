/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Necessity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# From the blocks back to the label counts

Lemma 19 of the written proof, and two facts for infinite jump sets used in Section 7: there are
infinitely many points on each side as soon as every row and column has a level-`g` block, and the
rank theorem holds at every point with `M(b)` in place of `|J|`.
-/

@[expose] public section

open Filter

namespace BoundedStripsWythoffGamesDeletedDiagonals

variable {k : ℕ} {L : Board k} {J : JumpSet} {g : ℕ} {p : Side → ℕ → ℕ}
  {lab : Side → ℕ → Fin (2 ^ k)} {lam : Side → ℝ}

/-- The first paragraph of the proof of Theorem 21(b): infinitely many points for every `J`. -/
theorem SidePoints.exists_point_ge_any (hP : SidePoints L J g p lab) (s : Side) (x : ℕ) :
    ∃ i, x ≤ i ∧ i ≤ p s i := by
  classical
  by_contra hno
  push Not at hno
  set n := x + ∑ i ∈ Finset.range x, (p s i + 1) with hn
  have hmaps : ∀ i ∈ Finset.range (n + 1), p s i ∈ Finset.range n := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    rcases lt_or_ge i x with h | h
    · have := Finset.single_le_sum (f := fun i => p s i + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 h)
      omega
    · have := hno i h
      omega
  have h := Finset.card_le_card_of_injOn (p s) hmaps (fun _ _ _ _ h => hP.inj s h)
  simp at h

theorem SidePoints.levelBlock_plus (hP : SidePoints L J g p lab) (i j : ℕ) :
    LevelBlock L J g i j ↔ j = p .plus i := by
  rw [levelBlock_iff]
  constructor
  · rintro ⟨c, h1, h2⟩
    exact ((hP.row .plus).eq_of (sideSystem L J .plus) h1 h2).1
  · rintro rfl
    exact ⟨lab .plus i, (hP.row .plus).mem i, (hP.row .plus).val i⟩

theorem SidePoints.levelBlock_minus (hP : SidePoints L J g p lab) (i j : ℕ) :
    LevelBlock L J g j i ↔ j = p .minus i := by
  rw [hP.levelBlock_plus]
  constructor
  · rintro rfl
    exact (hP.inv .plus j).symm
  · rintro rfl
    exact (hP.inv .minus i).symm

/-- Lemma 3 for the maps `p`: inside the square of side `T` they depend only on the pairs of `J`
with both entries at most `T`. -/
theorem SidePoints.eq_of_truncate {J' : JumpSet} {p' : Side → ℕ → ℕ}
    {lab' : Side → ℕ → Fin (2 ^ k)} (hP : SidePoints L J g p lab)
    (hP' : SidePoints L J' g p' lab') {T : ℕ}
    (hJ : ∀ w : ℕ+ × ℕ+, (w.1 : ℕ) ≤ T → (w.2 : ℕ) ≤ T → (w ∈ J ↔ w ∈ J')) (s : Side) {i : ℕ}
    (h1 : i ≤ T) (h2 : p s i ≤ T) : p' s i = p s i := by
  cases s
  · exact ((hP'.levelBlock_plus _ _).1
      ((levelBlock_congr hJ h1 h2).1 ((hP.levelBlock_plus _ _).2 rfl))).symm
  · exact ((hP'.levelBlock_minus _ _).1
      ((levelBlock_congr hJ h2 h1).1 ((hP.levelBlock_minus _ _).2 rfl))).symm

/-- The rank theorem for arbitrary `J`: at a point with larger coordinate `b`, the number `M(b)`
takes the place of `|J|`. -/
theorem SidePoints.rank_any (hP : SidePoints L J g p lab) (hL : LabelsUnbounded L) (s : Side)
    (a : ℕ) (ha : a ≤ p s a) :
    |(pointCount (p s) a : ℝ) - labelCount L s ((p s a - a : ℕ) : ℝ)| ≤
      rankBound k (g + jumpCount J (p s a : ℝ)) := by
  obtain ⟨p', lab', hP'⟩ := exists_sidePoints
    (meetsAllLines_of_finite hL (truncate_finite J (p s a)) g)
  have h1 : p' s a = p s a := hP.eq_of_truncate hP' mem_truncate_iff s ha le_rfl
  have h2 : pointCount (p' s) a = pointCount (p s) a := by
    unfold pointCount
    congr 1
    refine Finset.filter_congr fun i hi => ?_
    have hi' : i < a := Finset.mem_range.1 hi
    constructor
    · intro h
      by_contra hlt
      have := hP.eq_of_truncate hP' mem_truncate_iff s (i := i) (T := p s a) (by omega) (by omega)
      omega
    · intro h
      by_contra hlt
      have := hP'.eq_of_truncate hP (fun w h1 h2 => (mem_truncate_iff w h1 h2).symm) s (i := i)
        (T := p s a) (by omega) (by omega)
      omega
  have h := hP'.rank_abs (truncate_finite J (p s a)) s a (by omega)
  rwa [h1, h2, ncard_truncate] at h

/-- `U_s(t) = A_s(t) - α_s t`. -/
noncomputable def countDev (p : Side → ℕ → ℕ) (lam : Side → ℝ) (s : Side) (t : ℝ) : ℝ :=
  (pointCount (p s) ⌈t⌉₊ : ℝ) - alpha lam s * t

/-- Lemma 19(a). -/
theorem farCount_near_pointCount
    (hlam : ∀ s, 1 < lam s) (s : Side) {t f : ℝ} (hf : 0 ≤ f)
    (hK : ∀ i : ℕ, i ≤ p s i → (i : ℝ) < t → |(p s i : ℝ) - lam s * i| ≤ f) :
    |(farCount (p s) ⌈t⌉₊ : ℝ) - pointCount (p s) ⌈t / lam s⌉₊| ≤ f + 1 := by
  classical
  have hl := hlam s
  have hl0 : 0 < lam s := by linarith
  have hr : 0 ≤ f / lam s := by positivity
  have hrf : f / lam s ≤ f := div_le_self hf hl.le
  have hrK : lam s * (f / lam s) = f := mul_div_cancel₀ _ hl0.ne'
  have htK : lam s * (t / lam s) = t := mul_div_cancel₀ _ hl0.ne'
  unfold farCount pointCount
  refine abs_card_sub_le _ _ ?_ ?_
  · refine (card_le_of_interval _ (u := t / lam s) hr ?_).trans (by linarith)
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, not_and] at hi
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hi
    have h5 : t / lam s ≤ i := by
      by_contra h
      exact h4 (Nat.lt_ceil.2 (not_le.1 h)) h2
    have h6 := (abs_le.1 (hK i h2 (Nat.lt_ceil.1 h1))).1
    have h7 := Nat.lt_ceil.1 h3
    refine ⟨h5, lt_of_mul_lt_mul_left (a := lam s) ?_ hl0.le⟩
    rw [mul_add, hrK, htK]
    linarith
  · refine (card_le_of_interval _ (u := t / lam s - f / lam s) hr ?_).trans (by linarith)
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, not_and] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    have h4 := Nat.lt_ceil.1 h1
    have h5 : lam s * (i : ℝ) < t := by
      have := mul_lt_mul_of_pos_left h4 hl0
      rwa [htK] at this
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h6 : (i : ℝ) < t := by nlinarith
    have h7 : t ≤ p s i := by
      by_contra h
      exact h3 (Nat.lt_ceil.2 h6) h2 (Nat.lt_ceil.2 (not_le.1 h))
    have h8 := (abs_le.1 (hK i h2 h6)).2
    refine ⟨le_of_mul_le_mul_left (a := lam s) ?_ hl0, by linarith⟩
    rw [mul_sub, hrK, htK]
    linarith

/-- Lemma 19(b). -/
theorem SidePoints.countDev_add (hP : SidePoints L J g p lab) (hlam : ∀ s, 1 < lam s) (s : Side)
    {t f : ℝ} (ht : 0 ≤ t) (hf : 0 ≤ f)
    (hK : ∀ s, ∀ i : ℕ, i ≤ p s i → (i : ℝ) < t → |(p s i : ℝ) - lam s * i| ≤ f) :
    |countDev p lam s t + countDev p lam s.opp (t / lam s.opp)| ≤ f + 2 ^ k + 2 := by
  have h1 := farCount_near_pointCount hlam s.opp hf (hK s.opp)
  obtain ⟨h3, h4⟩ := hP.complement s ⌈t⌉₊
  have h3' : ((⌈t⌉₊ : ℕ) : ℝ) ≤ pointCount (p s) ⌈t⌉₊ + farCount (p s.opp) ⌈t⌉₊ := by
    exact_mod_cast h3
  have h4' : (pointCount (p s) ⌈t⌉₊ : ℝ) + farCount (p s.opp) ⌈t⌉₊ ≤ ⌈t⌉₊ + 2 ^ k := by
    exact_mod_cast h4
  have h5 := Nat.le_ceil t
  have h6 := Nat.ceil_lt_add_one ht
  have h7 : alpha lam s * t + alpha lam s.opp * (t / lam s.opp) = t := by
    calc _ = (alpha lam s + alpha lam s.opp / lam s.opp) * t := by ring
      _ = t := by rw [alpha_add hlam, one_mul]
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  unfold countDev
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2]

/-- Lemma 19(c). -/
theorem SidePoints.countDev_step (hP : SidePoints L J g p lab) (hlam : ∀ s, 1 < lam s) (s : Side)
    {t f : ℝ} (ht : 0 ≤ t) (hf : 0 ≤ f)
    (hK : ∀ s, ∀ i : ℕ, i ≤ p s i → (i : ℝ) < t → |(p s i : ℝ) - lam s * i| ≤ f) :
    |countDev p lam s t - countDev p lam s (t / slopeProduct lam)| ≤ 2 * f + 2 * 2 ^ k + 4 := by
  have hl := hlam s.opp
  have h0 : 0 < lam s.opp := by linarith
  have h1 := hP.countDev_add hlam s ht hf hK
  have h2 := hP.countDev_add hlam s.opp (t := t / lam s.opp) (by positivity) hf
    (fun s i h1 h2 => hK s i h1 (h2.trans_le (div_le_self ht hl.le)))
  rw [side_opp_opp, div_div, ← mul_comm (lam s), ← slopeProduct_eq] at h2
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem countDev_le (hlam : ∀ s, 1 < lam s) (p : Side → ℕ → ℕ) (s : Side) {t : ℝ} (ht : 0 ≤ t) :
    |countDev p lam s t| ≤ t + 1 := by
  have h1 : (pointCount (p s) ⌈t⌉₊ : ℝ) ≤ ⌈t⌉₊ := by
    have := (Finset.card_filter_le (Finset.range ⌈t⌉₊) (fun i => i ≤ p s i))
    rw [Finset.card_range] at this
    exact_mod_cast this
  have h2 : (0 : ℝ) ≤ pointCount (p s) ⌈t⌉₊ := Nat.cast_nonneg _
  have h3 := Nat.ceil_lt_add_one ht
  have h4 := alpha_pos hlam s
  have h5 := alpha_lt_one hlam s
  have h6 : 0 ≤ alpha lam s * t := by positivity
  have h7 : alpha lam s * t ≤ t := by nlinarith
  unfold countDev
  rw [abs_le]
  constructor <;> linarith

/-- Lemma 19(e): at a point, `Q_s(d) - μ_s d` is controlled by `U_s(a)`. -/
theorem countError_at_point (hlam : ∀ s, 1 < lam s) (s : Side) {a : ℕ} {W f : ℝ}
    (hW : |countDev p lam s a| ≤ W) (h1 : |(p s a : ℝ) - lam s * a| ≤ f)
    (h2 : |(pointCount (p s) a : ℝ) - labelCount L s ((p s a - a : ℕ) : ℝ)| ≤ f) :
    |(labelCount L s ((p s a - a : ℕ) : ℝ) : ℝ) - mu lam s * ((p s a : ℝ) - a)| ≤
      W + (1 + mu lam s) * f := by
  have hmu := mu_pos hlam s
  unfold countDev at hW
  rw [Nat.ceil_natCast, ← mu_mul hlam] at hW
  have h3 : |mu lam s * ((p s a : ℝ) - lam s * a)| ≤ mu lam s * f := by
    rw [abs_mul, abs_of_pos hmu]
    exact mul_le_mul_of_nonneg_left h1 hmu.le
  rw [abs_le] at *
  constructor <;> linarith [hW.1, hW.2, h2.1, h2.2, h3.1, h3.2]

/-- The points of one side are dense enough: a half-open interval of length `2 W / α_s + 1`
contains the smaller coordinate of a point when `|U_s| ≤ W` at both ends. -/
theorem exists_point_in_interval (hlam : ∀ s, 1 < lam s) (s : Side) {t W : ℝ}
    (h1 : |countDev p lam s t| ≤ W)
    (h2 : |countDev p lam s (t + (2 * W / alpha lam s + 1))| ≤ W) :
    ∃ i : ℕ, i ≤ p s i ∧ t ≤ i ∧ (i : ℝ) < t + (2 * W / alpha lam s + 1) := by
  classical
  have hα := alpha_pos hlam s
  have e : alpha lam s * (t + (2 * W / alpha lam s + 1)) =
      alpha lam s * t + 2 * W + alpha lam s := by
    field_simp
    ring
  unfold countDev at h1 h2
  rw [e] at h2
  have h3 : (pointCount (p s) ⌈t⌉₊ : ℝ) <
      pointCount (p s) ⌈t + (2 * W / alpha lam s + 1)⌉₊ := by
    rw [abs_le] at h1 h2
    linarith [h1.2, h2.1]
  have h4 : pointCount (p s) ⌈t⌉₊ < pointCount (p s) ⌈t + (2 * W / alpha lam s + 1)⌉₊ := by
    exact_mod_cast h3
  obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_notMem_of_card_lt_card h4
  simp only [Finset.mem_filter, Finset.mem_range, not_and] at hi hi'
  refine ⟨i, hi.2, ?_, Nat.lt_ceil.1 hi.1⟩
  by_contra h
  exact hi' (Nat.lt_ceil.2 (not_le.1 h)) hi.2

/-- Lemma 19(f). On `[0, y]` the numbers `|U_s|` are at most `W`, and the two errors at the points
with `a ≤ y` are at most `f`. -/
theorem countError_le_of_dev (hlam : ∀ s, 1 < lam s) (s : Side) {W f y : ℝ} (hf : 1 ≤ f)
    (hW : ∀ t, 0 ≤ t → t ≤ y → |countDev p lam s t| ≤ W)
    (h1 : ∀ i : ℕ, i ≤ p s i → (i : ℝ) ≤ y → |(p s i : ℝ) - lam s * i| ≤ f)
    (h2 : ∀ i : ℕ, i ≤ p s i → (i : ℝ) ≤ y →
      |(pointCount (p s) i : ℝ) - labelCount L s ((p s i - i : ℕ) : ℝ)| ≤ f)
    {D : ℕ} (hy : 2 * (D / (lam s - 1)) ≤ y)
    (hx : 2 * W / alpha lam s + 1 + f / (lam s - 1) ≤ D / (lam s - 1)) :
    |countError L lam s D| ≤ 3 * W + (2 + 3 * mu lam s) * f := by
  have hα := alpha_pos hlam s
  have hα1 := alpha_lt_one hlam s
  have hmu := mu_pos hlam s
  have hl : 0 < lam s - 1 := by linarith [hlam s]
  set x := (D : ℝ) / (lam s - 1) with hxd
  set l := 2 * W / alpha lam s + 1 with hld
  set u := f / (lam s - 1) with hu
  have hxD : (lam s - 1) * x = D := mul_div_cancel₀ _ hl.ne'
  have huf : (lam s - 1) * u = f := mul_div_cancel₀ _ hl.ne'
  have hu0 : 0 ≤ u := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0 le_rfl (by linarith))
  have hl0 : 0 ≤ l := by positivity
  have hαl : mu lam s * ((lam s - 1) * l) = 2 * W + alpha lam s := by
    rw [← mul_assoc, mu_mul hlam, hld]
    field_simp
  -- a point just above
  obtain ⟨i, hi, hi1, hi2⟩ := exists_point_in_interval hlam s (t := x + u)
    (hW _ (by linarith) (by linarith)) (hW _ (by linarith) (by linarith))
  have hiy : (i : ℝ) ≤ y := by linarith
  have e1 := countError_at_point (L := L) hlam s (hW i (Nat.cast_nonneg i) hiy) (h1 i hi hiy)
    (h2 i hi hiy)
  have e2 := abs_le.1 (h1 i hi hiy)
  have e3 := mul_le_mul_of_nonneg_left hi1 hl.le
  have e4 := mul_le_mul_of_nonneg_left hi2.le hl.le
  rw [mul_add, hxD, huf] at e3
  rw [mul_add, mul_add, hxD, huf] at e4
  have e5 : (labelCount L s (D : ℝ) : ℝ) ≤ labelCount L s ((p s i - i : ℕ) : ℝ) := by
    have : (D : ℝ) ≤ ((p s i - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub hi]
      linarith [e2.1]
    exact_mod_cast labelCount_mono L s this
  have e6 : mu lam s * ((p s i : ℝ) - i) ≤ mu lam s * (D + 2 * f + (lam s - 1) * l) :=
    mul_le_mul_of_nonneg_left (by linarith [e2.2]) hmu.le
  -- a point just below
  obtain ⟨j, hj, hj1, hj2⟩ := exists_point_in_interval hlam s (t := x - u - l)
    (hW _ (by linarith) (by linarith)) (hW _ (by linarith) (by linarith))
  have hjy : (j : ℝ) ≤ y := by linarith
  have f1 := countError_at_point (L := L) hlam s (hW j (Nat.cast_nonneg j) hjy) (h1 j hj hjy)
    (h2 j hj hjy)
  have f2 := abs_le.1 (h1 j hj hjy)
  have f3 := mul_le_mul_of_nonneg_left hj1 hl.le
  have f4 := mul_le_mul_of_nonneg_left hj2.le hl.le
  rw [mul_sub, mul_sub, hxD, huf] at f3
  rw [mul_add, mul_sub, mul_sub, hxD, huf] at f4
  have f5 : (labelCount L s ((p s j - j : ℕ) : ℝ) : ℝ) ≤ labelCount L s (D : ℝ) := by
    have : ((p s j - j : ℕ) : ℝ) ≤ (D : ℝ) := by
      rw [Nat.cast_sub hj]
      linarith [f2.2]
    exact_mod_cast labelCount_mono L s this
  have f6 : mu lam s * (D - 2 * f - (lam s - 1) * l) ≤ mu lam s * ((p s j : ℝ) - j) :=
    mul_le_mul_of_nonneg_left (by linarith [f2.1]) hmu.le
  rw [mul_add, mul_add, hαl] at e6
  rw [mul_sub, mul_sub, hαl] at f6
  unfold countError
  rw [abs_le] at e1 f1 ⊢
  constructor <;> linarith [e1.1, e1.2, f1.1, f1.2]

end BoundedStripsWythoffGamesDeletedDiagonals
