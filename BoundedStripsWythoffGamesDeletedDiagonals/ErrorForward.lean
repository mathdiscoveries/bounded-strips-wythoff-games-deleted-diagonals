/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Forward
import BoundedStripsWythoffGamesDeletedDiagonals.NearlyLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Set

/-!
# Error functions, and the forward implications of parts 4 and 5

The file collects the facts about error functions `F` used in Theorems 20 and 21, and proves
Theorem 21(a) and one half of Theorem 20.
-/

@[expose] public section

open Filter Asymptotics

namespace BoundedStripsWythoffGamesDeletedDiagonals

variable {k : ℕ} {L : Board k} {J : JumpSet} {g : ℕ} {lam : Side → ℝ}

/-- `f(n) = o(n)` gives `|f(n)| ≤ ε n + C` for all `n`. -/
theorem exists_le_of_isLittleO {f : ℕ → ℝ} (h : f =o[atTop] fun n : ℕ => (n : ℝ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |f n| ≤ ε * n + C := by
  obtain ⟨C, hC, hCb⟩ := exists_bound_of_eventually (f := fun n : ℕ => |f n| - ε * n) (by
    filter_upwards [h.bound hε] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hn
    linarith)
  exact ⟨C, hC, fun n => by linarith [hCb n]⟩

/-- Bounds `|f(n)| ≤ ε n` for all large `n`, one for every `ε > 0`, give `f(n) = o(n)`. -/
theorem isLittleO_of_exists_le {f : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |f n| ≤ ε * n) :
    f =o[atTop] fun n : ℕ => (n : ℝ) := by
  refine isLittleO_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := h ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  exact hN n hn

/-- `f = O(F)` with `F ≥ 1` gives `|f(n)| ≤ C F(n)` for all `n`. -/
theorem exists_le_of_isBigO {f F : ℕ → ℝ} (hF : ∀ T, 1 ≤ F T) (h : f =O[atTop] F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |f n| ≤ C * F n := by
  obtain ⟨C, hC, hCb⟩ := bound_of_isBigO_nat_atTop h
  refine ⟨C, hC.le, fun n => ?_⟩
  have := @hCb n (by linarith [hF n])
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith [hF n] : 0 < F n)] at this

/-- (7.1), the consequence of the doubling property: `F(T') ≤ C F(T)` whenever `T' ≤ A T`. -/
theorem IsErrorFunction.doubling {F : ℕ → ℝ} (hF : IsErrorFunction F) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T T' : ℕ, T' ≤ A * T → F T' ≤ C * F T := by
  obtain ⟨hmono, h1, -, h2⟩ := hF
  obtain ⟨C, hC, hCb⟩ := exists_le_of_isBigO h1 h2
  have h3 : ∀ n T : ℕ, F (2 ^ n * T) ≤ C ^ n * F T := by
    intro n T
    induction n with
    | zero => simp
    | succ n ih =>
      have h4 := (le_abs_self _).trans (hCb (2 ^ n * T))
      rw [pow_succ, mul_comm (2 ^ n) 2, mul_assoc, pow_succ, mul_comm (C ^ n) C, mul_assoc]
      exact h4.trans (mul_le_mul_of_nonneg_left ih hC)
  refine ⟨C ^ A, pow_nonneg hC _, fun T T' h => (hmono ?_).trans (h3 A T)⟩
  exact h.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)

/-- (7.1) in the form used for blocks: `F(b) = O(F(a))` when `b ≤ S a + B`. The case `a = 0` is
absorbed by the constant. -/
theorem IsErrorFunction.of_linear {F : ℕ → ℝ} (hF : IsErrorFunction F) {S B : ℝ} (hS : 0 ≤ S)
    (hB : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℕ, (b : ℝ) ≤ S * a + B → F b ≤ C * F a := by
  obtain ⟨hmono, hF1, -, -⟩ := id hF
  set N := ⌈S + B⌉₊ with hN
  have hN' : S + B ≤ N := Nat.le_ceil _
  obtain ⟨A, hA, hA'⟩ := hF.doubling N
  have hFN := hF1 N
  refine ⟨A + F N, by linarith, fun a b h3 => ?_⟩
  have hFa := hF1 a
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h4 : b ≤ N := by
      rw [Nat.cast_zero, mul_zero, zero_add] at h3
      exact_mod_cast (by linarith : (b : ℝ) ≤ N)
    have h5 := hmono h4
    nlinarith
  · have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have h4 : b ≤ N * a := by
      have h6 : (b : ℝ) ≤ N * a := by
        have h7 := mul_le_mul_of_nonneg_right hN' (Nat.cast_nonneg (α := ℝ) a)
        nlinarith
      exact_mod_cast h6
    have h5 := hA' a b h4
    nlinarith

theorem lam_le_sum (hlam : ∀ s, 1 < lam s) (s : Side) : lam s ≤ lam .plus + lam .minus := by
  have h1 := hlam .plus
  have h2 := hlam .minus
  cases s <;> linarith

/-- Theorem 20, the direction from the label counts to the blocks. -/
theorem blocksSublinear_of (hL : LabelsUnbounded L) (hJ : J.Finite) (hlam : ∀ s, 1 < lam s)
    (g : ℕ) (hQ : ∀ s, countError L lam s =o[atTop] (fun D : ℕ => (D : ℝ))) :
    BlocksSublinear L J g lam := by
  intro ε hε
  set K := forwardConst k lam
  have hK : 0 ≤ K := forwardConst_nonneg k hlam
  set S := lam .plus + lam .minus with hS
  have hS0 : 0 < S := by linarith [hlam .plus, hlam .minus]
  set η := min (1 / 2) (ε / (4 * S)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η * (4 * S) ≤ ε := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have hδ : 0 < η / (K + 1) := by positivity
  have hKδ : K * (η / (K + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨C₁, hC₁, h₁⟩ := exists_le_of_isLittleO (hQ .plus) hδ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_le_of_isLittleO (hQ .minus) hδ
  have hΔ : ∀ T : ℕ, discrepancy L lam T ≤ η / (K + 1) * T + (C₁ + C₂) := by
    intro T
    have h := discrepancy_le (L := L) (lam := lam)
      (F := fun T : ℕ => η / (K + 1) * T + (C₁ + C₂)) (fun a b hab => by
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        exact add_le_add_left (mul_le_mul_of_nonneg_left this hδ.le) _) zero_le_one (by
        rintro (_ | _) D
        · linarith [h₁ D]
        · linarith [h₂ D]) T
    linarith
  set C := K * (1 + g + J.ncard + (C₁ + C₂)) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨⌈4 * C / ε⌉₊, fun s a b hab hb => ?_⟩
  have h1 := forward_finite hL hJ hlam g s a b hb
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h2 : |(b : ℝ) - lam s * a| ≤ η * b + C := by
    refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add_right (hΔ b) _) hK).trans ?_)
    have := mul_le_mul_of_nonneg_right hKδ hb0
    rw [hC]
    linarith
  have h3 := (abs_le.1 h2).2
  have h4 : η * (b : ℝ) ≤ b / 2 := by nlinarith
  have h5 : (b : ℝ) ≤ 2 * (S * a) + 2 * C := by
    have := mul_le_mul_of_nonneg_right (lam_le_sum hlam s) ha0
    linarith
  have h6 : 4 * C ≤ ε * a := by
    have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hab)
    rw [div_le_iff₀ hε] at this
    linarith
  have h7 := mul_le_mul_of_nonneg_left h5 hη0.le
  have h8 := mul_le_mul_of_nonneg_right hη2 ha0
  have h9 := mul_le_mul_of_nonneg_right hη1 hC0
  linarith

/-- Part 5, forward implication. Let `F` be nondecreasing with `F ≥ 1`, `F(T) = o(T)` and `F(2T) =
O(F(T))`, and let `M(T) = O(F(T))`; `J` may be infinite. If `Q_s(D) = μ_s D + O(F(D))` for both
signs, then for every `g` every row and every column contains a level-`g` block, and `b = λ_s a +
O(F(a))` on both sides. -/
theorem general_error_forward {k : ℕ} (L : Board k) (hL : LabelsUnbounded L) (J : JumpSet)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) (F : ℕ → ℝ) (hF : IsErrorFunction F)
    (hM : (fun T : ℕ => (jumpCount J (T : ℝ) : ℝ)) =O[atTop] F)
    (hQ : ∀ s, countError L lam s =O[atTop] F) :
    MeetsAllLines L J g ∧ BlocksWithin L J g lam F := by
  obtain ⟨hmono, hF1, hFo, -⟩ := id hF
  obtain ⟨CM, hCM, hM'⟩ := exists_le_of_isBigO hF1 hM
  obtain ⟨CQ, hCQ, hQ'⟩ := exists_countError_le hF1 hQ
  constructor
  · refine meetsAllLines_of fun s i => ?_
    obtain ⟨A, hA, hA'⟩ := hF.doubling 2
    have hmu := mu_pos hlam s
    set c := CM * A + CQ with hc
    have hc0 : 0 ≤ c := by positivity
    obtain ⟨B, hB, hB'⟩ := exists_le_of_isLittleO hFo (ε := mu lam s / (2 * (c + 1)))
      (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_gt
      ((i : ℝ) + 2 * (g + (2 ^ k + 1) * i + c * B) / mu lam s)
    have hpos : 0 ≤ 2 * ((g : ℝ) + (2 ^ k + 1) * i + c * B) / mu lam s := by positivity
    have hin : i ≤ n := by exact_mod_cast (by linarith : (i : ℝ) ≤ n)
    have h1 := (le_abs_self _).trans (hM' (i + n))
    have h2 := hA' n (i + n) (by omega)
    have h3 := (abs_le.1 (hQ' s n)).1
    have h4 := (le_abs_self _).trans (hB' n)
    have h5 : c * F n ≤ mu lam s / 2 * n + c * B := by
      refine (mul_le_mul_of_nonneg_left h4 hc0).trans ?_
      have h6 : c * (mu lam s / (2 * (c + 1))) ≤ mu lam s / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h7 := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg (α := ℝ) n)
      linarith
    have h6 : (g : ℝ) + (2 ^ k + 1) * i + c * B < mu lam s / 2 * n := by
      have h8 : 2 * ((g : ℝ) + (2 ^ k + 1) * i + c * B) / mu lam s < n := by
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        linarith
      rw [div_lt_iff₀ hmu] at h8
      linarith
    unfold countError at h3
    have h7 : (jumpCount J ((i + n : ℕ) : ℝ) : ℝ) ≤ CM * A * F n := by
      rw [mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hCM)
    refine ⟨n, ?_⟩
    have h8 : (g : ℝ) + (2 ^ k + 1) * i + jumpCount J ((i + n : ℕ) : ℝ) < labelCount L s n := by
      linarith
    exact_mod_cast h8
  · set K := forwardConst k lam
    have hK : 0 ≤ K := forwardConst_nonneg k hlam
    set C₁ := K * (1 + g + CM + CQ) with hC₁
    have hC₁0 : 0 ≤ C₁ := by positivity
    have h1 : ∀ s a b, SideBlock L J g s a b → |(b : ℝ) - lam s * a| ≤ C₁ * F b := by
      intro s a b hb
      refine (forward_estimate L hL J lam hlam g s a b hb).trans ?_
      rw [hC₁, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hK
      have h2 := (le_abs_self _).trans (hM' b)
      have h3 := discrepancy_le hmono hCQ hQ' b
      have h4 := hF1 b
      have h5 : (g : ℝ) ≤ g * F b := le_mul_of_one_le_right (Nat.cast_nonneg g) h4
      linarith
    obtain ⟨B, hB, hB'⟩ := exists_le_of_isLittleO hFo (ε := 1 / (2 * (C₁ + 1))) (by positivity)
    set S := lam .plus + lam .minus with hS
    have hS0 : 0 < S := by linarith [hlam .plus, hlam .minus]
    have h2 : ∀ s a b, SideBlock L J g s a b → (b : ℝ) ≤ 2 * S * a + 2 * (C₁ * B) := by
      intro s a b hb
      have h3 := (abs_le.1 (h1 s a b hb)).2
      have h4 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB' b)) hC₁0
      have h5 : C₁ * (1 / (2 * (C₁ + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h6 := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) b)
      have h7 := mul_le_mul_of_nonneg_right (lam_le_sum hlam s) (Nat.cast_nonneg (α := ℝ) a)
      linarith
    obtain ⟨A, hA, hA'⟩ := hF.of_linear (by positivity : 0 ≤ 2 * S)
      (by positivity : 0 ≤ 2 * (C₁ * B))
    refine ⟨C₁ * A, fun s a b hb => (h1 s a b hb).trans ?_⟩
    rw [mul_assoc C₁]
    exact mul_le_mul_of_nonneg_left (hA' a b (h2 s a b hb)) hC₁0

end BoundedStripsWythoffGamesDeletedDiagonals
