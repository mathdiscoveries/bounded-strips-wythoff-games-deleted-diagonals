/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Forward
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Label counts are nearly linear when `Γ` is finite

Lemma 16 of the written proof.
-/

@[expose] public section

open Filter Asymptotics
open scoped ENNReal

namespace BoundedStripsWythoffGamesDeletedDiagonals

variable {k : ℕ} {L : Board k} {lam : Side → ℝ}

/-- The signed quantity `C_s(t)`. The supremum of `|C_s(t)|` over both signs and all real `t ≥ 0` is
`Γ`. -/
noncomputable def balance (L : Board k) (lam : Side → ℝ) (s : Side) (t : ℝ) : ℝ :=
  (labelCount L s ((lam s - 1) * t) : ℝ)
      + (labelCount L s.opp ((1 - 1 / lam s.opp) * t) : ℝ) - t

theorem abs_balance_le (h : gamma L lam < ⊤) (s : Side) {t : ℝ} (ht : 0 ≤ t) :
    |balance L lam s t| ≤ (gamma L lam).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal h.ne]
  exact le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le ht le_rfl))

/-- A real sequence that is eventually nonpositive has a nonnegative upper bound. -/
theorem exists_bound_of_eventually {f : ℕ → ℝ} (h : ∀ᶠ n in atTop, f n ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, f n ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨∑ n ∈ Finset.range N, |f n|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun n => ?_⟩
  rcases lt_or_ge n N with h1 | h1
  · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun n => |f n|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 h1))
  · exact (hN n h1).trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- The constant `κ` of Lemma 16, for powers of `r`: `n + 1 ≤ ε r ^ n + κ` for all `n`. -/
theorem exists_linear_le_pow {r ε : ℝ} (hr : 1 < r) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (n : ℝ) + 1 ≤ ε * r ^ n + C := by
  have h1 : (fun n : ℕ => (n : ℝ) + 1) =o[atTop] fun n : ℕ => r ^ n := by
    refine IsLittleO.add ?_ ?_
    · simpa using isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 hr
    · simpa using isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 0 hr
  obtain ⟨C, hC, hCb⟩ := exists_bound_of_eventually
    (f := fun n : ℕ => (n : ℝ) + 1 - ε * r ^ n) (by
      filter_upwards [h1.bound hε] with n hn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)] at hn
      linarith)
  exact ⟨C, hC, fun n => by linarith [hCb n]⟩

/-- Between `x'` and `x` there are at most `x - x' + 1` differences, each with at most `h`
labels. -/
theorem labelCount_sub_le (L : Board k) (s : Side) {x x' : ℝ} (h0 : 0 ≤ x') (h : x' ≤ x) :
    (labelCount L s x : ℝ) - labelCount L s x' ≤ 2 ^ k * (x - x' + 1) := by
  have h1 : ⌈x'⌉₊ ≤ ⌈x⌉₊ := Nat.ceil_mono h
  have h2 : labelCount L s x ≤ labelCount L s x' + (⌈x⌉₊ - ⌈x'⌉₊) * 2 ^ k := by
    unfold labelCount
    rw [← Finset.sum_range_add_sum_Ico _ h1, ← Nat.card_Ico, ← smul_eq_mul (_ : ℕ)]
    refine Nat.add_le_add_left (Finset.sum_le_card_nsmul _ _ _ fun e _ => ?_) _
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have h3 : (labelCount L s x : ℝ) ≤ labelCount L s x' + ((⌈x⌉₊ : ℝ) - ⌈x'⌉₊) * 2 ^ k := by
    rw [← Nat.cast_sub h1]
    exact_mod_cast h2
  have h4 := Nat.ceil_lt_add_one (h0.trans h)
  have h5 := Nat.le_ceil x'
  have h6 : ((⌈x⌉₊ : ℝ) - ⌈x'⌉₊) * 2 ^ k ≤ (x - x' + 1) * 2 ^ k :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- The function `Ψ_s(t) = Q_s((λ_s - 1) t) - α_s t` of Lemma 16. -/
noncomputable def psiFun (L : Board k) (lam : Side → ℝ) (s : Side) (t : ℝ) : ℝ :=
  labelCount L s ((lam s - 1) * t) - alpha lam s * t

theorem balance_eq (hlam : ∀ s, 1 < lam s) (s : Side) (t : ℝ) :
    balance L lam s t = psiFun L lam s t + psiFun L lam s.opp (t / lam s.opp) := by
  have h0 : lam s.opp ≠ 0 := by linarith [hlam s.opp]
  have h1 : (lam s.opp - 1) * (t / lam s.opp) = (1 - 1 / lam s.opp) * t := by field_simp
  have h2 : alpha lam s * t + alpha lam s.opp * (t / lam s.opp) = t := by
    calc _ = (alpha lam s + alpha lam s.opp / lam s.opp) * t := by ring
      _ = t := by rw [alpha_add hlam, one_mul]
  unfold balance psiFun
  rw [h1]
  linarith

/-- Inequality (5.1). -/
theorem psiFun_step (hlam : ∀ s, 1 < lam s) {G : ℝ}
    (hG : ∀ s t, 0 ≤ t → |balance L lam s t| ≤ G) (s : Side) {t : ℝ} (ht : 0 ≤ t) :
    |psiFun L lam s t - psiFun L lam s (t / slopeProduct lam)| ≤ 2 * G := by
  have h0 : 0 < lam s.opp := by linarith [hlam s.opp]
  have h1 := hG s t ht
  have h2 := hG s.opp (t / lam s.opp) (by positivity)
  rw [balance_eq hlam] at h1 h2
  rw [side_opp_opp, div_div, ← mul_comm (lam s), ← slopeProduct_eq] at h2
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Inequality (5.1), iterated. -/
theorem psiFun_iterate (hlam : ∀ s, 1 < lam s) {G : ℝ}
    (hG : ∀ s t, 0 ≤ t → |balance L lam s t| ≤ G) (s : Side) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    |psiFun L lam s t - psiFun L lam s (t / slopeProduct lam ^ n)| ≤ 2 * G * n := by
  have hS := one_lt_slopeProduct hlam
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := psiFun_step hlam hG s (t := t / slopeProduct lam ^ n) (by positivity)
    rw [div_div, ← pow_succ] at h1
    push_cast
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, ih.1, ih.2]

/-- Inequality (5.2). -/
theorem psiFun_lipschitz (L : Board k) (hlam : ∀ s, 1 < lam s) (s : Side) {t t' : ℝ}
    (h0 : 0 ≤ t') (h : t' ≤ t) :
    |psiFun L lam s t - psiFun L lam s t'| ≤ 2 ^ k * lam s * (t - t') + 2 ^ k := by
  have hl := hlam s
  have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h1 : (lam s - 1) * t' ≤ (lam s - 1) * t := mul_le_mul_of_nonneg_left h (by linarith)
  have h2 := labelCount_sub_le L s (mul_nonneg (by linarith : 0 ≤ lam s - 1) h0) h1
  have h3 : (labelCount L s ((lam s - 1) * t') : ℝ) ≤ labelCount L s ((lam s - 1) * t) := by
    exact_mod_cast labelCount_mono L s h1
  have h4 := alpha_pos hlam s
  have h5 := alpha_lt_one hlam s
  have hd : 0 ≤ t - t' := sub_nonneg.2 h
  have h6 : 0 ≤ alpha lam s * (t - t') := by positivity
  have h7 : alpha lam s * (t - t') ≤ t - t' := by nlinarith
  have h8 : t - t' ≤ 2 ^ k * lam s * (t - t') := by
    have : 1 ≤ 2 ^ k * lam s := by nlinarith
    nlinarith
  have h9 : 0 ≤ 2 ^ k * (t - t') := by positivity
  unfold psiFun
  rw [abs_le]
  constructor <;> nlinarith

/-- Lemma 16. The constant depends only on `h` and the slopes. -/
theorem exists_nearly_linear (k : ℕ) (hlam : ∀ s, 1 < lam s) :
    ∃ c₂ : ℝ, 1 ≤ c₂ ∧ ∀ (L : Board k) (G : ℝ), 1 ≤ G →
      (∀ s t, 0 ≤ t → |balance L lam s t| ≤ G) → ∀ s x x', 0 ≤ x' → x' ≤ x →
        |(labelCount L s x : ℝ) - labelCount L s x' - mu lam s * (x - x')| ≤
          mu lam s / 3 * (x - x') + c₂ * G := by
  have hS := one_lt_slopeProduct hlam
  have hS0 : 0 < slopeProduct lam := by linarith
  set ε : ℝ := min (alpha lam .plus) (alpha lam .minus) / 12 with hε
  have hε0 : 0 < ε := div_pos (lt_min (alpha_pos hlam _) (alpha_pos hlam _)) (by norm_num)
  have hεs : ∀ s, 4 * ε ≤ alpha lam s / 3 := by
    rintro (_ | _)
    · linarith [min_le_left (alpha lam .plus) (alpha lam .minus)]
    · linarith [min_le_right (alpha lam .plus) (alpha lam .minus)]
  obtain ⟨κ, hκ, hκb⟩ := exists_linear_le_pow hS hε0
  set M : ℝ := 2 ^ k * (lam .plus + lam .minus) with hM
  have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hMs : ∀ s, 2 ^ k * lam s ≤ M := by
    have h1 := hlam .plus
    have h2 := hlam .minus
    rintro (_ | _) <;> rw [hM] <;> exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hM0 : 0 ≤ M := le_trans (by have := hlam .plus; positivity) (hMs .plus)
  refine ⟨M + 2 ^ k + 4 * κ, by linarith, fun L G hG hGb s x x' hx' hx => ?_⟩
  have hl : 0 < lam s - 1 := by linarith [hlam s]
  -- pass to the variable `t = x / (λ - 1)`
  set t := x / (lam s - 1) with ht
  set t' := x' / (lam s - 1) with ht'
  have ext : (lam s - 1) * t = x := mul_div_cancel₀ _ hl.ne'
  have ext' : (lam s - 1) * t' = x' := mul_div_cancel₀ _ hl.ne'
  have ht0' : 0 ≤ t' := by positivity
  have htt : t' ≤ t := div_le_div_of_nonneg_right hx hl.le
  have key : |psiFun L lam s t - psiFun L lam s t'| ≤
      4 * ε * (t - t') + (M + 2 ^ k + 4 * κ) * G := by
    -- the least power of `Λ` that brings the scaled distance down to at most `G`
    have hex : ∃ n : ℕ, t - t' ≤ G * slopeProduct lam ^ n := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t - t') hS
      have : 0 < slopeProduct lam ^ n := by positivity
      exact ⟨n, by nlinarith⟩
    classical
    set n := Nat.find hex with hn
    have hn1 : t - t' ≤ G * slopeProduct lam ^ n := Nat.find_spec hex
    have hpn : 0 < slopeProduct lam ^ n := by positivity
    have h1 := psiFun_iterate hlam hGb s (ht0'.trans htt) n
    have h2 := psiFun_iterate hlam hGb s ht0' n
    have h3 := psiFun_lipschitz L hlam s (t := t / slopeProduct lam ^ n)
      (t' := t' / slopeProduct lam ^ n) (by positivity) (div_le_div_of_nonneg_right htt hpn.le)
    have h4 : t / slopeProduct lam ^ n - t' / slopeProduct lam ^ n ≤ G := by
      rw [← sub_div, div_le_iff₀ hpn]
      exact hn1
    have h5 : 2 ^ k * lam s * (t / slopeProduct lam ^ n - t' / slopeProduct lam ^ n) ≤ M * G := by
      refine (mul_le_mul_of_nonneg_left h4 (by have := hlam s; positivity)).trans ?_
      exact mul_le_mul_of_nonneg_right (hMs s) (by linarith)
    have h6 : 4 * G * n ≤ 4 * ε * (t - t') + 4 * κ * G := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, Nat.cast_zero, mul_zero]
        have := sub_nonneg.2 htt
        positivity
      · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have h7 : ¬ t - t' ≤ G * slopeProduct lam ^ m := Nat.find_min hex (by omega)
        have h8 := hκb m
        rw [hm]
        push_cast
        nlinarith
    have h7 : (2 : ℝ) ^ k ≤ 2 ^ k * G := by nlinarith
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have e1 : psiFun L lam s t - psiFun L lam s t' =
      (labelCount L s x : ℝ) - labelCount L s x' - mu lam s * (x - x') := by
    unfold psiFun
    rw [ext, ext', ← mu_mul hlam, ← ext, ← ext']
    ring
  rw [← e1]
  refine key.trans (add_le_add_left ?_ _)
  have h1 := mul_le_mul_of_nonneg_right (hεs s) (sub_nonneg.2 htt)
  refine h1.trans (le_of_eq ?_)
  rw [← mu_mul hlam, ← ext, ← ext']
  ring

end BoundedStripsWythoffGamesDeletedDiagonals
