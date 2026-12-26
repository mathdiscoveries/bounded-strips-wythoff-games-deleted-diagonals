/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BoundedStripsWythoffGamesDeletedDiagonals.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Set

/-!
# The slopes of the full board

On the full board `Q_s(D) = h D` for natural `D`. The only slopes greater than `1` with
`μ_+ = μ_- = h` are `λ_+ = λ_- = (1 + √(1 + 4 h²)) / (2 h)`.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals

/-- `Q_s(x) = h ⌈x⌉` on the full board, for real `x ≥ 0` (and `0` for negative `x`). -/
theorem labelCount_fullBoard (k : ℕ) (s : Side) (x : ℝ) :
    labelCount (fullBoard k) s x = 2 ^ k * ⌈x⌉₊ := by
  simp [labelCount, fullBoard, mul_comm]

/-- `λ` is the positive root of `h λ² - λ - h = 0`. -/
theorem fullSlope_root (k : ℕ) :
    (2 : ℝ) ^ k * fullSlope k ^ 2 - fullSlope k - 2 ^ k = 0 ∧ 1 < fullSlope k := by
  have hh : (0 : ℝ) < 2 ^ k := by positivity
  have hs : Real.sqrt (1 + 4 * ((2 : ℝ) ^ k) ^ 2) ^ 2 = 1 + 4 * ((2 : ℝ) ^ k) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hlt : 2 * (2 : ℝ) ^ k < Real.sqrt (1 + 4 * ((2 : ℝ) ^ k) ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  unfold fullSlope
  generalize Real.sqrt (1 + 4 * ((2 : ℝ) ^ k) ^ 2) = r at *
  constructor
  · field_simp
    linear_combination hs
  · rw [lt_div_iff₀ (by positivity)]
    linarith

/-- Equal slopes `l > 1` give `μ_s = l / (l² - 1)`. -/
theorem mu_const (l : ℝ) (hl : 1 < l) (s : Side) : mu (fun _ => l) s = l / (l ^ 2 - 1) := by
  have h1 : l - 1 ≠ 0 := by linarith
  have h2 : l ≠ 0 := by linarith
  have h3 : l ^ 2 - 1 ≠ 0 := by nlinarith
  have h4 : l * l - 1 ≠ 0 := by nlinarith
  unfold mu alpha
  field_simp

/-- The value of `μ_s` at the slopes of the full board; used in part 6 and for examples. -/
theorem mu_fullSlope (k : ℕ) (s : Side) : mu (fun _ => fullSlope k) s = 2 ^ k := by
  obtain ⟨hroot, hgt⟩ := fullSlope_root k
  rw [mu_const _ hgt, div_eq_iff (by nlinarith)]
  linarith

/-- The counting error vanishes on the full board; this gives `Δ = 0` there. -/
theorem countError_fullBoard (k : ℕ) (s : Side) (D : ℕ) :
    countError (fullBoard k) (fun _ => fullSlope k) s D = 0 := by
  rw [countError, mu_fullSlope, labelCount_fullBoard]
  simp

/-- `Γ` is finite on the full board; an explicit example for part 3(c). -/
theorem gamma_fullBoard_le (k : ℕ) :
    gamma (fullBoard k) (fun _ => fullSlope k) ≤ ENNReal.ofReal (2 * 2 ^ k) := by
  obtain ⟨hroot, hgt⟩ := fullSlope_root k
  have hh : (0 : ℝ) < 2 ^ k := by positivity
  unfold gamma
  refine iSup_le fun s => iSup_le fun t => iSup_le fun ht => ENNReal.ofReal_le_ofReal ?_
  rw [labelCount_fullBoard, labelCount_fullBoard]
  set l := fullSlope k
  have hl0 : l ≠ 0 := by linarith
  have hinv : 0 ≤ 1 - 1 / l := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hgt.le
  have hid : (2 : ℝ) ^ k * ((l - 1) * t) + 2 ^ k * ((1 - 1 / l) * t) = t := by
    have h1 : (2 : ℝ) ^ k * (l - 1) + 2 ^ k * (1 - 1 / l) = 1 := by
      field_simp
      linear_combination hroot
    linear_combination t * h1
  have a1 := Nat.le_ceil ((l - 1) * t)
  have a2 := Nat.ceil_lt_add_one (mul_nonneg (by linarith : 0 ≤ l - 1) ht)
  have b1 := Nat.le_ceil ((1 - 1 / l) * t)
  have b2 := Nat.ceil_lt_add_one (mul_nonneg hinv ht)
  push_cast
  rw [abs_le]
  constructor <;> nlinarith

/-- Part 6, slopes. For slopes greater than `1`, `μ_+ = μ_- = h` holds exactly when
`λ_+ = λ_- = (1 + √(1 + 4 h²)) / (2 h)`, where `h = 2 ^ k`. This number is greater than `1`, and on
the full board `Δ(T) = 0` for these slopes and all `T`. -/
theorem full_board_slopes (k : ℕ) :
    (∀ lam : Side → ℝ, (∀ s, 1 < lam s) →
      ((∀ s, mu lam s = 2 ^ k) ↔ ∀ s, lam s = fullSlope k)) ∧
    1 < fullSlope k ∧
    ∀ T : ℕ, discrepancy (fullBoard k) (fun _ => fullSlope k) T = 0 := by
  obtain ⟨hroot, hgt⟩ := fullSlope_root k
  have hh : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨fun lam hlam => ⟨fun h => ?_, fun h => ?_⟩, hgt, fun T => ?_⟩
  · have hp := h .plus
    have hm := h .minus
    have h1 := hlam .plus
    have h2 := hlam .minus
    simp only [mu, alpha, Side.opp] at hp hm
    set x := lam .plus
    set y := lam .minus
    have hxy : 1 < x * y := by nlinarith
    have e1 : (1 - 1 / y) / (1 - 1 / (x * y)) = x * (y - 1) / (x * y - 1) := by
      have : x * y - 1 ≠ 0 := by linarith
      have : x ≠ 0 := by linarith
      have : y ≠ 0 := by linarith
      field_simp
    have e2 : (1 - 1 / x) / (1 - 1 / (y * x)) = y * (x - 1) / (x * y - 1) := by
      have : x * y - 1 ≠ 0 := by linarith
      have : y * x - 1 ≠ 0 := by linarith
      have : x ≠ 0 := by linarith
      have : y ≠ 0 := by linarith
      rw [mul_comm x y]
      field_simp
    rw [e1, div_div, div_eq_iff (by nlinarith [mul_pos (sub_pos.2 hxy) (sub_pos.2 h1)])] at hp
    rw [e2, div_div, div_eq_iff (by nlinarith [mul_pos (sub_pos.2 hxy) (sub_pos.2 h2)])] at hm
    have hP : 0 < 2 ^ k * (x * y - 1) := mul_pos hh (by linarith)
    have hxe : x = y := by
      have key : (x - y) * (2 ^ k * (x * y - 1) + 1) = 0 := by linear_combination hm - hp
      rcases mul_eq_zero.mp key with h3 | h3
      · linarith
      · linarith
    have hq : 2 ^ k * (x ^ 2 - 1) = x := by
      have key : (x - 1) * (2 ^ k * (x ^ 2 - 1) - x) = 0 := by
        rw [← hxe] at hp
        linear_combination -hp
      rcases mul_eq_zero.mp key with h3 | h3
      · linarith
      · linarith
    have hone : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hx : x = fullSlope k := by
      have key : (x - fullSlope k) * (2 ^ k * (x + fullSlope k) - 1) = 0 := by
        linear_combination hq - hroot
      rcases mul_eq_zero.mp key with h3 | h3
      · linarith
      · nlinarith
    intro s
    cases s
    · exact hx
    · exact hxe.symm.trans hx
  · have : lam = fun _ => fullSlope k := funext h
    rw [this]
    exact mu_fullSlope k
  · have h0 : ∀ q : Side × Fin (T + 1),
        |countError (fullBoard k) (fun _ => fullSlope k) q.1 (q.2 : ℕ)| = 0 := by
      intro q
      rw [countError_fullBoard, abs_zero]
    unfold discrepancy
    simp [h0]

end BoundedStripsWythoffGamesDeletedDiagonals
