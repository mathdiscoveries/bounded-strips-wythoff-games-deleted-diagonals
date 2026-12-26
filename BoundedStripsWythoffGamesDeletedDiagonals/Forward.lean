/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# The forward estimate

Theorem 13 and Corollary 14 of the written proof, which give part 1 of the theorem, and part 3(a).
-/

@[expose] public section

open Filter Asymptotics

namespace BoundedStripsWythoffGamesDeletedDiagonals

/-- Step 1 of Theorem 13 on one side. Here `m` is the density `μ`, `l` is the slope, and `m (l - 1)`
is `α`. For `u ≤ t` the number `pointCount p u` differs from `m (l - 1) u` by at most `H`. The index
of a point with difference `d ≤ t` differs from `m d` by at most `E`, and the index of a point with
difference at least `t` is at least `m t - E`. -/
theorem farCount_estimate {p : ℕ → ℕ} (hinf : ∀ x, ∃ i, x ≤ i ∧ i ≤ p i) {l m H E : ℝ}
    (hl : 1 < l) (hm : 0 < m) (hH : 0 ≤ H) (hE : 0 ≤ E) {t : ℕ}
    (hA : ∀ u ≤ t, |(pointCount p u : ℝ) - m * (l - 1) * u| ≤ H)
    (hd : ∀ i, i ≤ p i → p i - i ≤ t →
      |(pointCount p i : ℝ) - m * ((p i - i : ℕ) : ℝ)| ≤ E)
    (hd' : ∀ i, i ≤ p i → t ≤ p i - i → m * t - E ≤ pointCount p i) :
    |(farCount p t : ℝ) - m * (l - 1) * t / l| ≤ H / l + E + 1 := by
  have hl0 : 0 < l := by linarith
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hml : 0 < m * (l - 1) := mul_pos hm (by linarith)
  have hcast : ∀ i, i ≤ p i → ((p i - i : ℕ) : ℝ) = (p i : ℝ) - i := fun i hi =>
    Nat.cast_sub hi
  rw [abs_le]
  constructor
  · -- lower bound
    have h := le_farCount hinf (t := t) (Y := m * (l - 1) * t / l - H / l - E) (by
      intro i hi hn
      have hn' : l * (pointCount p i : ℝ) < m * (l - 1) * t - H - l * E := by
        have := mul_lt_mul_of_pos_left hn hl0
        have e : l * (m * (l - 1) * t / l - H / l - E) = m * (l - 1) * t - H - l * E := by
          field_simp
        linarith
      have hn0 : (0 : ℝ) ≤ pointCount p i := Nat.cast_nonneg _
      have hlE : 0 ≤ l * E := by positivity
      have hln : (pointCount p i : ℝ) ≤ l * pointCount p i := by nlinarith
      have hit : i < t := by
        by_contra hge
        push Not at hge
        have h1 : (pointCount p t : ℝ) ≤ pointCount p i := by
          exact_mod_cast pointCount_mono p hge
        have h2 := (abs_le.1 (hA t le_rfl)).1
        linarith
      have h3 := (abs_le.1 (hA i hit.le)).1
      have hdt : p i - i < t := by
        by_contra hge
        push Not at hge
        have h4 := hd' i hi hge
        have h5 : l * (m * t - E) ≤ l * pointCount p i := mul_le_mul_of_nonneg_left h4 hl0.le
        have h6 : 0 ≤ m * t := by positivity
        nlinarith
      have h7 := (abs_le.1 (hd i hi hdt.le)).1
      rw [hcast i hi] at h7
      have h8 : m * (l - 1) * (p i : ℝ) < m * (l - 1) * t := by nlinarith
      exact_mod_cast lt_of_mul_lt_mul_left h8 hml.le)
    linarith
  · -- upper bound
    have h := farCount_le (p := p) (t := t) (X := m * (l - 1) * t / l + H / l + E)
      (by have : 0 ≤ m * (l - 1) * t / l + H / l + E := by positivity
          linarith) (by
      intro i hi hit
      have h3 := (abs_le.1 (hA i (by omega))).2
      have h7 := (abs_le.1 (hd i hi (by omega))).2
      rw [hcast i hi] at h7
      have h9 : (p i : ℝ) < t := by exact_mod_cast hit
      have h8 : l * (pointCount p i : ℝ) < m * (l - 1) * t + H + l * E := by nlinarith
      have e : l * (m * (l - 1) * t / l + H / l + E) = m * (l - 1) * t + H + l * E := by
        field_simp
      rw [← e] at h8
      exact lt_of_mul_lt_mul_left h8 hl0.le)
    linarith

variable {k : ℕ} {L : Board k} {J : JumpSet} {g : ℕ} {p : Side → ℕ → ℕ}
  {lab : Side → ℕ → Fin (2 ^ k)} {lam : Side → ℝ}

theorem countError_le_discrepancy (L : Board k) (lam : Side → ℝ) (s : Side) {D T : ℕ}
    (h : D ≤ T) : |countError L lam s D| ≤ discrepancy L lam T :=
  le_ciSup (f := fun q : Side × Fin (T + 1) => |countError L lam q.1 (q.2 : ℕ)|)
    (Set.finite_range _).bddAbove (s, ⟨D, Nat.lt_succ_of_le h⟩)

theorem discrepancy_nonneg (L : Board k) (lam : Side → ℝ) (T : ℕ) : 0 ≤ discrepancy L lam T :=
  (abs_nonneg _).trans (countError_le_discrepancy L lam .plus (Nat.zero_le T))

/-- Theorem 13 with a rank bound `R₀` and a bound `E₀` for the errors of `Q_s` up to `T`. The proof
is the contraction argument, Steps 1 to 3. -/
theorem SidePoints.forward (hP : SidePoints L J g p lab)
    (hinf : ∀ s x, ∃ i, x ≤ i ∧ i ≤ p s i) (hlam : ∀ s, 1 < lam s) {R₀ E₀ : ℝ} (hR : 0 ≤ R₀)
    {T : ℕ} (hrank : ∀ s i, i ≤ p s i →
      |(pointCount (p s) i : ℝ) - labelCount L s ((p s i - i : ℕ) : ℝ)| ≤ R₀)
    (hE : ∀ s, ∀ D ≤ T, |countError L lam s D| ≤ E₀) (s : Side) (a : ℕ) (ha : a ≤ p s a)
    (haT : p s a ≤ T) :
    |(p s a : ℝ) - lam s * a| ≤ (R₀ + E₀ + 2 ^ k + 1) * (2 * lamMin lam - 1) /
      ((lamMin lam - 1) * muMin lam) := by
  have hE0 : 0 ≤ E₀ := (abs_nonneg _).trans (hE .plus 0 (Nat.zero_le T))
  have hlm := one_lt_lamMin hlam
  have hlm0 : 0 < lamMin lam := by linarith
  have hd : ∀ s, ∀ i, i ≤ p s i → p s i - i ≤ T →
      |(pointCount (p s) i : ℝ) - mu lam s * ((p s i - i : ℕ) : ℝ)| ≤ R₀ + E₀ := by
    intro s i hi hiT
    have h1 := hrank s i hi
    have h2 := hE s _ hiT
    unfold countError at h2
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- the contraction
  have hcontr : ∀ q : Side × Fin (T + 1),
      |(pointCount (p q.1) q.2 : ℝ) - alpha lam q.1 * ((q.2 : ℕ) : ℝ)| ≤
        (R₀ + E₀ + 2 ^ k + 1) / (1 - 1 / lamMin lam) := by
    refine contraction _ (by rw [div_lt_one hlm0]; exact hlm) ?_
    rintro H hH ⟨s, t, ht⟩
    simp only
    have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH (s, ⟨t, ht⟩))
    have htT : t ≤ T := Nat.le_of_lt_succ ht
    have h1 := farCount_estimate (p := p s.opp) (hinf s.opp) (hlam s.opp) (mu_pos hlam s.opp) hH0
      (E := R₀ + E₀) (by linarith) (t := t)
      (by
        intro u hu
        rw [mu_mul hlam]
        exact hH (s.opp, ⟨u, by omega⟩))
      (fun i hi hit => hd _ i hi (hit.trans htT))
      (by
        intro i hi hit
        have h1 := (abs_le.1 (hrank _ i hi)).1
        have h2 := (abs_le.1 (hE s.opp t htT)).1
        have h3 : (labelCount L s.opp (t : ℝ) : ℝ) ≤
            labelCount L s.opp ((p s.opp i - i : ℕ) : ℝ) := by
          exact_mod_cast labelCount_mono L s.opp (by exact_mod_cast hit)
        unfold countError at h2
        linarith)
    rw [mu_mul hlam] at h1
    obtain ⟨h2, h3⟩ := hP.complement s t
    have h2' : (t : ℝ) ≤ pointCount (p s) t + farCount (p s.opp) t := by exact_mod_cast h2
    have h3' : (pointCount (p s) t : ℝ) + farCount (p s.opp) t ≤ t + 2 ^ k := by exact_mod_cast h3
    have h4 : alpha lam s * t + alpha lam s.opp * t / lam s.opp = t := by
      have := alpha_add hlam s
      calc _ = (alpha lam s + alpha lam s.opp / lam s.opp) * t := by ring
        _ = t := by rw [this, one_mul]
    have h5 : H / lam s.opp ≤ 1 / lamMin lam * H := by
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_left hH0 hlm0 (lamMin_le lam _)
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  -- Step 3
  have h1 := hcontr (s, ⟨a, by omega⟩)
  have h2 := hd s a ha (by omega)
  simp only at h1
  rw [Nat.cast_sub ha] at h2
  rw [← mu_mul hlam] at h1
  set W := (R₀ + E₀ + 2 ^ k + 1) with hW
  have hW0 : 0 < W := by positivity
  have hmu := muMin_pos hlam
  have hmus := muMin_le lam s
  have h3 : mu lam s * |(p s a : ℝ) - lam s * a| ≤
      W * (2 * lamMin lam - 1) / (lamMin lam - 1) := by
    have e1 : W / (1 - 1 / lamMin lam) + W = W * (2 * lamMin lam - 1) / (lamMin lam - 1) := by
      have : lamMin lam - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hk : (0 : ℝ) < 2 ^ k := by positivity
    have e2 : mu lam s * |(p s a : ℝ) - lam s * a| = |mu lam s * ((p s a : ℝ) - lam s * a)| := by
      rw [abs_mul, abs_of_pos (mu_pos hlam s)]
    rw [← e1, e2]
    rw [abs_le] at *
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  rw [← div_div, le_div_iff₀ hmu, mul_comm]
  exact (mul_le_mul_of_nonneg_right hmus (abs_nonneg _)).trans h3

/-- The number `c_h = 1 + h (2 h + 1) (2 h + 3)` of Theorem 11. -/
def rankConst (k : ℕ) : ℕ := 1 + 2 ^ k * (2 * 2 ^ k + 1) * (2 * 2 ^ k + 3)

/-- The last inequality of Theorem 11: `R₀ ≤ c_h (1 + B)`. -/
theorem rankBound_le (k B : ℕ) : rankBound k B ≤ rankConst k * (1 + B) := by
  unfold rankBound fillBound rankConst
  have h : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ k = m + 1 := ⟨2 ^ k - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel]
  nlinarith [Nat.zero_le (m * B), Nat.zero_le (m ^ 2 * B), Nat.zero_le (m ^ 3 * B),
    Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3)]

theorem le_rankBound (k B : ℕ) : (2 ^ k + 1) * B ≤ rankBound k B := by
  unfold rankBound fillBound
  have h : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ k = m + 1 := ⟨2 ^ k - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel]
  nlinarith [Nat.zero_le (m * B), Nat.zero_le (m ^ 2 * B), Nat.zero_le (m ^ 3 * B),
    Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3)]

/-- Theorem 11(2) as an estimate in the real numbers. -/
theorem SidePoints.rank_abs (hP : SidePoints L J g p lab) (hJ : J.Finite) (s : Side) (i : ℕ)
    (hi : i ≤ p s i) :
    |(pointCount (p s) i : ℝ) - labelCount L s ((p s i - i : ℕ) : ℝ)| ≤
      rankBound k (g + J.ncard) := by
  obtain ⟨h1, h2⟩ := hP.rank hJ s hi
  have h3 := h1.trans (Nat.add_le_add_left (le_rankBound k (g + J.ncard)) _)
  rw [abs_le]
  constructor
  · have : (labelCount L s ((p s i - i : ℕ) : ℝ) : ℝ) ≤
      pointCount (p s) i + rankBound k (g + J.ncard) := by exact_mod_cast h3
    linarith
  · have : (pointCount (p s) i : ℝ) ≤
      labelCount L s ((p s i - i : ℕ) : ℝ) + rankBound k (g + J.ncard) := by exact_mod_cast h2
    linarith

/-- Theorem 13, for finite `J`. -/
theorem forward_finite (hL : LabelsUnbounded L) (hJ : J.Finite) (hlam : ∀ s, 1 < lam s) (g : ℕ)
    (s : Side) (a b : ℕ) (hb : SideBlock L J g s a b) :
    |(b : ℝ) - lam s * (a : ℝ)| ≤
      forwardConst k lam * (1 + (g : ℝ) + (J.ncard : ℝ) + discrepancy L lam b) := by
  obtain ⟨p, lab, hP⟩ := exists_sidePoints (meetsAllLines_of_finite hL hJ g)
  obtain ⟨ha, rfl⟩ := (hP.sideBlock_iff s a b).1 hb
  have h := hP.forward (fun s x => hP.exists_point_ge hJ s x) hlam
    (R₀ := rankBound k (g + J.ncard)) (Nat.cast_nonneg _) (hP.rank_abs hJ)
    (fun s D hD => countError_le_discrepancy L lam s hD) s a ha le_rfl
  refine h.trans ?_
  have hlm := one_lt_lamMin hlam
  have hmu := muMin_pos hlam
  have hD := discrepancy_nonneg L lam (p s a)
  have h1 : (rankBound k (g + J.ncard) : ℝ) ≤
      (1 + 2 ^ k * (2 * 2 ^ k + 1) * (2 * 2 ^ k + 3)) * (1 + (g + J.ncard)) := by
    exact_mod_cast rankBound_le k (g + J.ncard)
  unfold forwardConst
  change _ ≤ ((1 + 2 ^ k * (2 * 2 ^ k + 1) * (2 * 2 ^ k + 3)) + 2 ^ k + 1)
      * (2 * lamMin lam - 1) / ((lamMin lam - 1) * muMin lam) * _
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by nlinarith [mul_pos (sub_pos.2 hlm) hmu])
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  set c : ℝ := 1 + 2 ^ k * (2 * 2 ^ k + 1) * (2 * 2 ^ k + 3)
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hc : (1 : ℝ) ≤ c := le_add_of_nonneg_right (by positivity)
  have hg : (0 : ℝ) ≤ (g : ℝ) + J.ncard := by positivity
  nlinarith [mul_nonneg hk.le hg, mul_nonneg hk.le hD, mul_nonneg (sub_nonneg.2 hc) hD]

/-- The pairs of `J` with both entries at most `T`. -/
def truncate (J : JumpSet) (T : ℕ) : JumpSet :=
  {w | w ∈ J ∧ max ((w.1 : ℕ) : ℝ) ((w.2 : ℕ) : ℝ) ≤ (T : ℝ)}

theorem truncate_finite (J : JumpSet) (T : ℕ) : (truncate J T).Finite := jumps_le_finite J T

theorem ncard_truncate (J : JumpSet) (T : ℕ) : (truncate J T).ncard = jumpCount J (T : ℝ) := rfl

theorem mem_truncate_iff {J : JumpSet} {T : ℕ} (w : ℕ+ × ℕ+) (h1 : (w.1 : ℕ) ≤ T)
    (h2 : (w.2 : ℕ) ≤ T) : w ∈ J ↔ w ∈ truncate J T :=
  ⟨fun h => ⟨h, max_le (by exact_mod_cast h1) (by exact_mod_cast h2)⟩, fun h => h.1⟩

/-- Lemma 3 for level blocks. -/
theorem levelBlock_congr {J J' : JumpSet} {T : ℕ}
    (hJ : ∀ w : ℕ+ × ℕ+, (w.1 : ℕ) ≤ T → (w.2 : ℕ) ≤ T → (w ∈ J ↔ w ∈ J')) {i j : ℕ}
    (h1 : i ≤ T) (h2 : j ≤ T) : LevelBlock L J g i j ↔ LevelBlock L J' g i j := by
  rw [levelBlock_iff, levelBlock_iff]
  exact exists_congr fun c => levelTriple_congr hJ h1 h2

theorem sideBlock_congr {J J' : JumpSet} {T : ℕ}
    (hJ : ∀ w : ℕ+ × ℕ+, (w.1 : ℕ) ≤ T → (w.2 : ℕ) ≤ T → (w ∈ J ↔ w ∈ J')) {s : Side} {a b : ℕ}
    (hb : b ≤ T) : SideBlock L J g s a b ↔ SideBlock L J' g s a b := by
  cases s
  · exact and_congr_right fun h => levelBlock_congr hJ (h.trans hb) hb
  · exact and_congr_right fun h => levelBlock_congr hJ hb (h.trans hb)

/-- Part 1, forward estimate. For every board with both label counts unbounded, every jump set `J`
(finite or infinite), all slopes `λ_+, λ_- > 1` and every `g`, every level-`g` block of side `s`
with smaller coordinate `a` and larger coordinate `b` satisfies `|b - λ_s a| ≤ C (1 + g + M(b) +
Δ(b))`. The constant `C = forwardConst k lam` is explicit and depends only on `h = 2 ^ k`, `λ_+`
and `λ_-`, not on the board, `J` or `g`. -/
theorem forward_estimate {k : ℕ} (L : Board k) (hL : LabelsUnbounded L) (J : JumpSet)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) (s : Side) (a b : ℕ)
    (hb : SideBlock L J g s a b) :
    |(b : ℝ) - lam s * (a : ℝ)| ≤
      forwardConst k lam * (1 + (g : ℝ) + (jumpCount J (b : ℝ) : ℝ) + discrepancy L lam b) := by
  rw [← ncard_truncate]
  exact forward_finite hL (truncate_finite J b) hlam g s a b
    ((sideBlock_congr mem_truncate_iff le_rfl).1 hb)

theorem forwardConst_nonneg (k : ℕ) (hlam : ∀ s, 1 < lam s) : 0 ≤ forwardConst k lam := by
  have hlm := one_lt_lamMin hlam
  have hmu := muMin_pos hlam
  change 0 ≤ ((1 + 2 ^ k * (2 * 2 ^ k + 1) * (2 * 2 ^ k + 3)) + 2 ^ k + 1)
      * (2 * lamMin lam - 1) / ((lamMin lam - 1) * muMin lam)
  exact div_nonneg (mul_nonneg (by positivity) (by linarith))
    (mul_nonneg (by linarith) hmu.le)

/-- An eventual bound for `Q_s - μ_s D` on both sides gives a bound for all `D`. -/
theorem exists_countError_le {F : ℕ → ℝ} (hF : ∀ T, 1 ≤ F T)
    (hQ : ∀ s, countError L lam s =O[atTop] F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s D, |countError L lam s D| ≤ C * F D := by
  have h1 : ∀ s, ∃ C : ℝ, 0 ≤ C ∧ ∀ D, |countError L lam s D| ≤ C * F D := by
    intro s
    obtain ⟨C, hC, hCb⟩ := bound_of_isBigO_nat_atTop (hQ s)
    refine ⟨C, hC.le, fun D => ?_⟩
    have := @hCb D (by linarith [hF D])
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith [hF D] : 0 < F D)] at this
  obtain ⟨C₁, h₁, h₁'⟩ := h1 .plus
  obtain ⟨C₂, h₂, h₂'⟩ := h1 .minus
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  rintro (_ | _) D
  · nlinarith [h₁' D, hF D]
  · nlinarith [h₂' D, hF D]

/-- `Δ(T) ≤ C F(T)` when `|Q_s(D) - μ_s D| ≤ C F(D)` for all `D` and `F` is nondecreasing. -/
theorem discrepancy_le {F : ℕ → ℝ} (hF : Monotone F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s D, |countError L lam s D| ≤ C * F D) (T : ℕ) : discrepancy L lam T ≤ C * F T := by
  refine ciSup_le fun q => (h _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (hF (Nat.le_of_lt_succ q.2.2)) hC

/-- Part 3(a). If `J` is finite and `Q_s(D) = μ_s D + O(1)` for both signs, then `b = λ_s a +
O(1)` on both sides, for every `g`. -/
theorem bounded_error_forward {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ)
    (hQ : ∀ s, countError L lam s =O[atTop] (fun _ : ℕ => (1 : ℝ))) :
    BlocksBounded L J g lam := by
  obtain ⟨C, hC, hCb⟩ := exists_countError_le (fun _ => le_rfl) hQ
  refine ⟨forwardConst k lam * (1 + g + J.ncard + C * 1), fun s a b hb => ?_⟩
  refine (forward_finite hL hJ hlam g s a b hb).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (forwardConst_nonneg k hlam)
  have := discrepancy_le (F := fun _ => 1) (fun _ _ _ => le_rfl) hC hCb b
  linarith

end BoundedStripsWythoffGamesDeletedDiagonals
