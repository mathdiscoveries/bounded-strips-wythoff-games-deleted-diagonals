/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BoundedStripsWythoffGamesDeletedDiagonals.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The error functions `max(1, T) ^ c`

For `0 < c < 1` these functions satisfy all conditions on an error function, together with the
summability condition for every `Λ > 1`.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals

open Filter Asymptotics

/-- Part 5, example. For `0 < c < 1` the function `F(T) = max(1, T) ^ c` satisfies all conditions
on `F`, and it satisfies the summability condition for every `Λ > 1`. -/
theorem power_error_admissible (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) (Lam : ℝ) (hLam : 1 < Lam) :
    IsErrorFunction (fun T : ℕ => max 1 (T : ℝ) ^ c) ∧
      SumCondition (fun T : ℕ => max 1 (T : ℝ) ^ c) Lam := by
  have hpos : ∀ T : ℕ, (0 : ℝ) < max 1 (T : ℝ) := fun T => lt_max_of_lt_left one_pos
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b h
    exact Real.rpow_le_rpow (hpos a).le (max_le_max le_rfl (Nat.cast_le.mpr h)) hc₀.le
  · intro T
    exact Real.one_le_rpow (le_max_left _ _) hc₀.le
  · have h1 : Tendsto (fun T : ℕ => (T : ℝ) ^ (-(1 - c))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    refine (isLittleO_iff_tendsto' ?_).2 (h1.congr' ?_)
    · filter_upwards [eventually_ge_atTop 1] with T hT h0
      have : (1 : ℝ) ≤ T := by exact_mod_cast hT
      linarith
    · filter_upwards [eventually_ge_atTop 1] with T hT
      have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      rw [max_eq_right hT1, neg_sub, Real.rpow_sub_one (by linarith)]
  · refine IsBigO.of_bound ((2 : ℝ) ^ c) (Eventually.of_forall fun T => ?_)
    have h2 : max 1 (((2 * T : ℕ) : ℕ) : ℝ) ≤ 2 * max 1 (T : ℝ) := by
      push_cast
      have h3 := le_max_left (1 : ℝ) (T : ℝ)
      have h4 := le_max_right (1 : ℝ) (T : ℝ)
      exact max_le (by linarith) (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos _).le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (hpos _).le _),
      ← Real.mul_rpow (by norm_num) (hpos T).le]
    exact Real.rpow_le_rpow (hpos _).le h2 hc₀.le
  · have hL0 : (0 : ℝ) < Lam := by linarith
    have hr0 : 0 ≤ Lam ^ (-c) := Real.rpow_nonneg hL0.le _
    have hr1 : Lam ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hLam (by linarith)
    refine IsBigO.of_bound ((2 : ℝ) ^ c * (1 - Lam ^ (-c))⁻¹) ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hfin : {m : ℕ | Lam ^ m ≤ (T : ℝ)}.Finite := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T : ℝ) hLam
      refine (Set.finite_Iio n).subset fun m hm => ?_
      by_contra h
      have := pow_le_pow_right₀ hLam.le (not_lt.mp h)
      simp only [Set.mem_ofPred_eq] at hm
      linarith
    have hsum : (∑ᶠ (m : ℕ) (_ : Lam ^ m ≤ (T : ℝ)), max 1 ((⌈(T : ℝ) / Lam ^ m⌉₊ : ℕ) : ℝ) ^ c)
        = ∑ m ∈ hfin.toFinset, max 1 ((⌈(T : ℝ) / Lam ^ m⌉₊ : ℕ) : ℝ) ^ c :=
      finsum_mem_eq_finite_toFinset_sum _ hfin
    have hterm : ∀ m ∈ hfin.toFinset, max 1 ((⌈(T : ℝ) / Lam ^ m⌉₊ : ℕ) : ℝ) ^ c ≤
        (2 : ℝ) ^ c * (T : ℝ) ^ c * (Lam ^ (-c)) ^ m := by
      intro m hm
      have hm' : Lam ^ m ≤ (T : ℝ) := by simpa using hm
      have hLm : 0 < Lam ^ m := pow_pos hL0 m
      have h1 : 1 ≤ (T : ℝ) / Lam ^ m := (one_le_div hLm).mpr hm'
      have h2 := Nat.ceil_lt_add_one (zero_le_one.trans h1)
      have h3 : max 1 ((⌈(T : ℝ) / Lam ^ m⌉₊ : ℕ) : ℝ) ≤ 2 * ((T : ℝ) / Lam ^ m) :=
        max_le (by linarith) (by linarith)
      calc max 1 ((⌈(T : ℝ) / Lam ^ m⌉₊ : ℕ) : ℝ) ^ c
          ≤ (2 * ((T : ℝ) / Lam ^ m)) ^ c := Real.rpow_le_rpow (hpos _).le h3 hc₀.le
        _ = (2 : ℝ) ^ c * (T : ℝ) ^ c * (Lam ^ (-c)) ^ m := by
          rw [Real.mul_rpow (by norm_num) (by positivity), Real.div_rpow (by positivity) hLm.le,
            ← Real.rpow_natCast Lam m, ← Real.rpow_natCast (Lam ^ (-c)) m, ← Real.rpow_mul hL0.le,
            ← Real.rpow_mul hL0.le, div_eq_mul_inv, ← Real.rpow_neg hL0.le, mul_assoc]
          congr 3
          ring
    have hgeo : ∑ m ∈ hfin.toFinset, (Lam ^ (-c)) ^ m ≤ (1 - Lam ^ (-c))⁻¹ := by
      rw [← tsum_geometric_of_lt_one hr0 hr1]
      exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun m _ => pow_nonneg hr0 m)
    rw [hsum, Real.norm_of_nonneg (Finset.sum_nonneg fun m _ => Real.rpow_nonneg (hpos _).le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (hpos _).le _), max_eq_right hT1]
    calc _ ≤ ∑ m ∈ hfin.toFinset, (2 : ℝ) ^ c * (T : ℝ) ^ c * (Lam ^ (-c)) ^ m :=
          Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ c * (T : ℝ) ^ c * ∑ m ∈ hfin.toFinset, (Lam ^ (-c)) ^ m := by
          rw [Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ c * (T : ℝ) ^ c * (1 - Lam ^ (-c))⁻¹ :=
          mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = _ := by ring

end BoundedStripsWythoffGamesDeletedDiagonals
