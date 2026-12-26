/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Necessity
public import BoundedStripsWythoffGamesDeletedDiagonals.NearlyLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Sufficiency in the exact criterion

Theorem 17 of the written proof, and with it the remaining statements of part 3(c).
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace BoundedStripsWythoffGamesDeletedDiagonals

/-- Step 1 of Theorem 17 on one side. The function `Q` stands for the label count. It is
nondecreasing, vanishes at `0` and satisfies (QL) with density `m` and additive error `c`. The proof
compares `(l - 1) (b - t)` with `z + (l - 1) z'`, where `z = (l - 1) a - y`, `z' = d - y` and
`y = (1 - 1 / l) t`. -/
theorem farCount_near {p : ℕ → ℕ} (hinf : ∀ x, ∃ i, x ≤ i ∧ i ≤ p i) {Q : ℝ → ℝ}
    (hmono : Monotone Q) (hQ0 : Q 0 = 0) {l m H R₀ c : ℝ} (hl : 1 < l) (hm : 0 < m) (hH : 0 ≤ H)
    (hR : 0 ≤ R₀) (hc : 0 < c)
    (hQL : ∀ x x', 0 ≤ x' → x' ≤ x → |Q x - Q x' - m * (x - x')| ≤ m / 3 * (x - x') + c)
    {t : ℕ} (hA : ∀ u ≤ t, |(pointCount p u : ℝ) - Q ((l - 1) * u)| ≤ H)
    (hrank : ∀ i, i ≤ p i → |(pointCount p i : ℝ) - Q ((p i - i : ℕ) : ℝ)| ≤ R₀) :
    |(farCount p t : ℝ) - Q ((1 - 1 / l) * t)| ≤ 2 / (l + 1) * H + R₀ + c + 1 := by
  have hl0 : 0 < l := by linarith
  have hl1 : 0 < l - 1 := by linarith
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  set y := (1 - 1 / l) * (t : ℝ) with hy
  have hly : l * y = (l - 1) * t := by
    rw [hy]
    field_simp
  have hy0 : 0 ≤ y := by
    have : 0 ≤ l * y := by rw [hly]; positivity
    exact nonneg_of_mul_nonneg_right this hl0
  set θ := 2 / (l + 1) * H with hθ
  have hθH : (l + 1) * θ = 2 * H := by
    rw [hθ]
    field_simp
  have hθ0 : 0 ≤ θ := by positivity
  have hQy : 0 ≤ Q y := hQ0 ▸ hmono hy0
  have hcast : ∀ i, i ≤ p i → ((p i - i : ℕ) : ℝ) = (p i : ℝ) - i := fun i hi =>
    Nat.cast_sub hi
  rw [abs_le]
  constructor
  · -- every point with index below `q - m₀` has `b < t`
    have h := le_farCount hinf (t := t) (Y := Q y - (θ + R₀ + c)) (by
      intro i hi hn
      have hn0 : (0 : ℝ) ≤ pointCount p i := Nat.cast_nonneg _
      have hit : i < t := by
        by_contra hge
        push Not at hge
        have h1 : (pointCount p t : ℝ) ≤ pointCount p i := by
          exact_mod_cast pointCount_mono p hge
        have h2 := (abs_le.1 (hA t le_rfl)).1
        rw [← hly] at h2
        have h3 := (abs_le.1 (hQL (l * y) y hy0 (by nlinarith))).1
        have h4 := (abs_le.1 (hQL y 0 le_rfl hy0)).2
        rw [hQ0] at h4
        have h5 : 2 * m / 3 * ((l - 1) * y) < H - θ - R₀ := by linarith
        have h6 : θ + R₀ < 4 * m / 3 * y := by linarith
        have h7 := mul_lt_mul_of_pos_left h6 hl1
        have h8 : (l - 1) * (4 * m / 3 * y) = 2 * (2 * m / 3 * ((l - 1) * y)) := by ring
        nlinarith [mul_nonneg hl0.le hR]
      have h1 := (abs_le.1 (hA i hit.le)).1
      have h2 := (abs_le.1 (hrank i hi)).1
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hd0 : (0 : ℝ) ≤ ((p i - i : ℕ) : ℝ) := Nat.cast_nonneg _
      -- `z'` is negative
      have hz' : ((p i - i : ℕ) : ℝ) < y := by
        by_contra h
        have := hmono (not_lt.1 h)
        linarith
      have h3 := (abs_le.1 (hQL y _ hd0 hz'.le)).2
      have h4 : θ < 4 * m / 3 * (y - ((p i - i : ℕ) : ℝ)) := by linarith
      -- the bound for `z`
      have hz : 2 * m / 3 * ((l - 1) * i - y) ≤ (l - 1) / 2 * θ := by
        rcases le_total ((l - 1) * (i : ℝ)) y with h5 | h5
        · have h6 : 0 ≤ (l - 1) / 2 * θ := by positivity
          have h7 : 2 * m / 3 * ((l - 1) * i - y) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          linarith
        · have h6 := (abs_le.1 (hQL _ y hy0 h5)).1
          linarith
      rw [hcast i hi] at h4
      have h5 := mul_lt_mul_of_pos_left h4 hl1
      have h6 : 4 * m / 3 * ((l - 1) * ((p i : ℝ) - t)) < 0 := by
        have e : 4 * m / 3 * ((l - 1) * ((p i : ℝ) - t)) =
            2 * (2 * m / 3 * ((l - 1) * i - y)) -
              (l - 1) * (4 * m / 3 * (y - ((p i : ℝ) - i))) := by
          rw [mul_sub (l - 1), ← hly]
          ring
        rw [e]
        linarith
      have h7 : (p i : ℝ) - t < 0 := by
        by_contra h
        push Not at h
        exact absurd h6 (not_lt.2 (by positivity))
      exact_mod_cast sub_neg.1 h7)
    linarith
  · -- every point with `b < t` has index below `q + m₀`
    have h := farCount_le (p := p) (t := t) (X := Q y + (θ + R₀ + c)) (by linarith) (by
      intro i hi hit
      by_contra hn
      push Not at hn
      have h1 := (abs_le.1 (hA i (by omega))).2
      have h2 := (abs_le.1 (hrank i hi)).2
      have hi0 : (0 : ℝ) ≤ (l - 1) * i := by positivity
      have hz' : y < ((p i - i : ℕ) : ℝ) := by
        by_contra h
        have := hmono (not_lt.1 h)
        linarith
      have h3 := (abs_le.1 (hQL _ y hy0 hz'.le)).2
      have h4 : θ ≤ 4 * m / 3 * (((p i - i : ℕ) : ℝ) - y) := by linarith
      have hz : 2 * m / 3 * (y - (l - 1) * i) ≤ (l - 1) / 2 * θ := by
        rcases le_total y ((l - 1) * (i : ℝ)) with h5 | h5
        · have h6 : 0 ≤ (l - 1) / 2 * θ := by positivity
          have h7 : 2 * m / 3 * (y - (l - 1) * i) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          linarith
        · have h6 := (abs_le.1 (hQL y _ hi0 h5)).1
          linarith
      rw [hcast i hi] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 hl1.le
      have h6 : 0 ≤ 4 * m / 3 * ((l - 1) * ((p i : ℝ) - t)) := by
        have e : 4 * m / 3 * ((l - 1) * ((p i : ℝ) - t)) =
            (l - 1) * (4 * m / 3 * (((p i : ℝ) - i) - y)) -
              2 * (2 * m / 3 * (y - (l - 1) * i)) := by
          rw [mul_sub (l - 1), ← hly]
          ring
        rw [e]
        linarith
      have h7 : (p i : ℝ) - t < 0 := sub_neg.2 (by exact_mod_cast hit)
      have h8 : 0 < 4 * m / 3 * (l - 1) := by positivity
      nlinarith)
    linarith

variable {k : ℕ} {L : Board k} {J : JumpSet} {g : ℕ} {p : Side → ℕ → ℕ}
  {lab : Side → ℕ → Fin (2 ^ k)} {lam : Side → ℝ}

/-- Theorem 17, Steps 1 to 3, in terms of a rank bound `R₀`, a bound `G` for `|C_s(t)|` and the
additive error `c` in (QL). -/
theorem SidePoints.sufficiency (hP : SidePoints L J g p lab)
    (hinf : ∀ s x, ∃ i, x ≤ i ∧ i ≤ p s i) (hlam : ∀ s, 1 < lam s) {R₀ G c : ℝ} (hR : 0 ≤ R₀)
    (hc : 0 < c) (hrank : ∀ s i, i ≤ p s i →
      |(pointCount (p s) i : ℝ) - labelCount L s ((p s i - i : ℕ) : ℝ)| ≤ R₀)
    (hG : ∀ s t, 0 ≤ t → |balance L lam s t| ≤ G)
    (hQL : ∀ s x x', 0 ≤ x' → x' ≤ x →
        |(labelCount L s x : ℝ) - labelCount L s x' - mu lam s * (x - x')| ≤
          mu lam s / 3 * (x - x') + c) (s : Side) (a : ℕ) (ha : a ≤ p s a) :
    2 * muMin lam / 3 * |(p s a : ℝ) - lam s * a| ≤
      (lamMin lam + 1) / (lamMin lam - 1) * (R₀ + c + G + 2 ^ k + 1) + R₀ + c := by
  have hlm := one_lt_lamMin hlam
  have hcontr : ∀ q : Side × Fin (a + 1),
      |(pointCount (p q.1) q.2 : ℝ) - labelCount L q.1 ((lam q.1 - 1) * ((q.2 : ℕ) : ℝ))| ≤
        (R₀ + c + G + 2 ^ k + 1) / (1 - 2 / (lamMin lam + 1)) := by
    refine contraction _ (by rw [div_lt_one (by linarith)]; linarith) ?_
    rintro H hH ⟨s, t, ht⟩
    simp only
    have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH (s, ⟨t, ht⟩))
    have h1 := farCount_near (p := p s.opp) (hinf s.opp)
      (Q := fun x => (labelCount L s.opp x : ℝ))
      (fun x y hxy => by
        simp only
        exact_mod_cast labelCount_mono L s.opp hxy) (by simp [labelCount])
      (hlam s.opp) (mu_pos hlam s.opp) hH0 hR hc (hQL s.opp) (t := t)
      (fun u hu => hH (s.opp, ⟨u, by omega⟩)) (hrank s.opp)
    have h2 := hG s t (Nat.cast_nonneg t)
    unfold balance at h2
    obtain ⟨h3, h4⟩ := hP.complement s t
    have h3' : (t : ℝ) ≤ pointCount (p s) t + farCount (p s.opp) t := by exact_mod_cast h3
    have h4' : (pointCount (p s) t : ℝ) + farCount (p s.opp) t ≤ t + 2 ^ k := by exact_mod_cast h4
    have h5 : 2 / (lam s.opp + 1) * H ≤ 2 / (lamMin lam + 1) * H :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by linarith)
        (by linarith [lamMin_le lam s.opp])) hH0
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h1 := hcontr (s, ⟨a, by omega⟩)
  simp only at h1
  have h2 := hrank s a ha
  have e1 : (R₀ + c + G + 2 ^ k + 1) / (1 - 2 / (lamMin lam + 1)) =
      (lamMin lam + 1) / (lamMin lam - 1) * (R₀ + c + G + 2 ^ k + 1) := by
    have h3 : lamMin lam - 1 ≠ 0 := by linarith
    have h4 : lamMin lam + 1 ≠ 0 := by linarith
    have h5 : 1 - 2 / (lamMin lam + 1) = (lamMin lam - 1) / (lamMin lam + 1) := by
      field_simp
      ring
    rw [h5]
    field_simp
  rw [e1] at h1
  have hl1 : 0 < lam s - 1 := by linarith [hlam s]
  have hmu := mu_pos hlam s
  have h3 : 2 * mu lam s / 3 * |((p s a : ℝ) - a) - (lam s - 1) * a| ≤
      (lamMin lam + 1) / (lamMin lam - 1) * (R₀ + c + G + 2 ^ k + 1) + R₀ + c := by
    have hd0 : (0 : ℝ) ≤ ((p s a - a : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) ≤ (lam s - 1) * a := by positivity
    rw [← Nat.cast_sub ha]
    rcases le_total ((lam s - 1) * (a : ℝ)) ((p s a - a : ℕ) : ℝ) with h4 | h4
    · have h5 := hQL s _ _ ha0 h4
      rw [abs_of_nonneg (sub_nonneg.2 h4)]
      rw [abs_le] at h1 h2 h5
      linarith [h1.1, h1.2, h2.1, h2.2, h5.1, h5.2]
    · have h5 := hQL s _ _ hd0 h4
      rw [abs_of_nonpos (sub_nonpos.2 h4)]
      rw [abs_le] at h1 h2 h5
      linarith [h1.1, h1.2, h2.1, h2.2, h5.1, h5.2]
  have h4 : ((p s a : ℝ) - a) - (lam s - 1) * a = (p s a : ℝ) - lam s * a := by ring
  rw [h4] at h3
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) h3
  linarith [muMin_le lam s]

/-- Part 3(c), quantitative sufficiency. For given `h = 2 ^ k` and `λ_+, λ_- > 1` there is one
constant `C'` such that, for every board with both label counts unbounded and `Γ` finite, every
finite `J` and every `g`, all level-`g` blocks satisfy `|b - λ_s a| ≤ C' (1 + g + |J| + Γ)`. -/
theorem exact_criterion_upper (k : ℕ) (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) :
    ∃ C' : ℝ, ∀ (L : Board k), LabelsUnbounded L → gamma L lam < ⊤ →
      ∀ J : JumpSet, J.Finite → ∀ (g : ℕ) (s : Side) (a b : ℕ), SideBlock L J g s a b →
        |(b : ℝ) - lam s * (a : ℝ)| ≤
          C' * (1 + (g : ℝ) + (J.ncard : ℝ) + (gamma L lam).toReal) := by
  obtain ⟨c₂, hc₂, hQL⟩ := exists_nearly_linear k hlam
  have hlm := one_lt_lamMin hlam
  have hmu := muMin_pos hlam
  set ρ : ℝ := (lamMin lam + 1) / (lamMin lam - 1) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) (by linarith)
  set r : ℝ := (rankConst k : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  refine ⟨3 / (2 * muMin lam) * (ρ * (r + c₂ + 1 + 2 ^ k + 1) + r + c₂),
    fun L hL hΓ J hJ g s a b hb => ?_⟩
  obtain ⟨p, lab, hP⟩ := exists_sidePoints (meetsAllLines_of_finite hL hJ g)
  obtain ⟨ha, rfl⟩ := (hP.sideBlock_iff s a b).1 hb
  set Γ : ℝ := (gamma L lam).toReal with hΓ'
  have hΓ0 : 0 ≤ Γ := ENNReal.toReal_nonneg
  have hbal : ∀ s t, 0 ≤ t → |balance L lam s t| ≤ max Γ 1 := fun s t ht =>
    (abs_balance_le hΓ s ht).trans (le_max_left _ _)
  have hG1 : 1 ≤ max Γ 1 := le_max_right _ _
  have h := hP.sufficiency (fun s x => hP.exists_point_ge hJ s x) hlam
    (R₀ := rankBound k (g + J.ncard)) (Nat.cast_nonneg _) (by positivity : 0 < c₂ * max Γ 1)
    (hP.rank_abs hJ) hbal (hQL L _ hG1 hbal) s a ha
  set S : ℝ := 1 + (g : ℝ) + (J.ncard : ℝ) + Γ with hS
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hj : (0 : ℝ) ≤ J.ncard := Nat.cast_nonneg _
  have hS1 : 1 ≤ S := by linarith
  have h1 : (rankBound k (g + J.ncard) : ℝ) ≤ r * S := by
    have h2 : (rankBound k (g + J.ncard) : ℝ) ≤ r * (1 + (g + J.ncard)) := by
      rw [hr]
      exact_mod_cast rankBound_le k (g + J.ncard)
    exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) hr0)
  have h2 : max Γ 1 ≤ S := max_le (by linarith) hS1
  have h3 : c₂ * max Γ 1 ≤ c₂ * S := mul_le_mul_of_nonneg_left h2 (by linarith)
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have h4 : (2 : ℝ) ^ k ≤ 2 ^ k * S := le_mul_of_one_le_right hk.le hS1
  have h5 : ρ * (rankBound k (g + J.ncard) + c₂ * max Γ 1 + max Γ 1 + 2 ^ k + 1) ≤
      ρ * ((r + c₂ + 1 + 2 ^ k + 1) * S) := mul_le_mul_of_nonneg_left (by linarith) hρ0
  have h6 : 2 * muMin lam / 3 * |(p s a : ℝ) - lam s * a| ≤
      (ρ * (r + c₂ + 1 + 2 ^ k + 1) + r + c₂) * S := by linarith
  have e : 3 / (2 * muMin lam) * (ρ * (r + c₂ + 1 + 2 ^ k + 1) + r + c₂) * S =
      (ρ * (r + c₂ + 1 + 2 ^ k + 1) + r + c₂) * S / (2 * muMin lam / 3) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity), mul_comm]
  exact h6

/-- Part 3(c), exact criterion. If `J` is finite, then for every `g` one has `b = λ_s a + O(1)` on
both sides if and only if `Γ` is finite. -/
theorem exact_criterion {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) :
    BlocksBounded L J g lam ↔ gamma L lam < ⊤ := by
  constructor
  · rintro ⟨K, hK⟩
    exact (exact_criterion_lower L hL J hJ lam hlam g K hK).trans_lt ENNReal.ofReal_lt_top
  · intro h
    obtain ⟨C, hC⟩ := exact_criterion_upper k lam hlam
    exact ⟨_, hC L hL h J hJ g⟩

/-- Part 3(c), independence. On a fixed board and for fixed slopes, whether the level-`g` blocks
lie in bounded strips around the two lines depends neither on `g` nor on the finite set `J`. -/
theorem exact_criterion_independent {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (J J' : JumpSet) (hJ : J.Finite) (hJ' : J'.Finite)
    (g g' : ℕ) :
    BlocksBounded L J g lam ↔ BlocksBounded L J' g' lam :=
  (exact_criterion L hL J hJ lam hlam g).trans (exact_criterion L hL J' hJ' lam hlam g').symm

end BoundedStripsWythoffGamesDeletedDiagonals
