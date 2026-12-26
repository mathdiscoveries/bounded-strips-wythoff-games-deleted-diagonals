/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Stage
public import BoundedStripsWythoffGamesDeletedDiagonals.ErrorForward
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# The full board

Theorem 23 of the written proof: which allowances `f` for the jump set keep the positions of the
full board near the two lines, and which keep their slopes convergent.
-/

@[expose] public section

open Filter Asymptotics

namespace BoundedStripsWythoffGamesDeletedDiagonals

variable {k : ℕ}

/-! ### From blocks to positions -/

/-- A position of value `g` lies in a level-`g` block; the side is read off from its coordinates. -/
theorem exists_sideBlock_of_position {L : Board k} {J : JumpSet} {g x y : ℕ}
    (h : LevelPosition L J g (x, y)) :
    ∃ s, SideBlock L J g s (min x y / 2 ^ k) (max x y / 2 ^ k) := by
  have hk := Nat.two_pow_pos k
  have hb : LevelBlock L J g (x / 2 ^ k) (y / 2 ^ k) :=
    ⟨x % 2 ^ k, y % 2 ^ k, Nat.mod_lt _ hk, Nat.mod_lt _ hk, by
      rwa [Nat.div_add_mod, Nat.div_add_mod]⟩
  rcases le_total x y with h1 | h1
  · rw [min_eq_left h1, max_eq_right h1]
    exact ⟨.plus, Nat.div_le_div_right h1, hb⟩
  · rw [min_eq_right h1, max_eq_left h1]
    exact ⟨.minus, Nat.div_le_div_right h1, hb⟩

/-- Inequality (4.1): the deviation of a position is `h` times the deviation of its block, up to
`h l`. -/
theorem position_block_estimate (k : ℕ) {l : ℝ} (hl : 1 < l) (m n : ℕ) :
    |((n : ℝ) - l * m) - 2 ^ k * (((n / 2 ^ k : ℕ) : ℝ) - l * ((m / 2 ^ k : ℕ) : ℝ))| ≤
      2 ^ k * l := by
  have hk := Nat.two_pow_pos k
  have h1 : (n : ℝ) = 2 ^ k * ((n / 2 ^ k : ℕ) : ℝ) + ((n % 2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n (2 ^ k)).symm
  have h2 : (m : ℝ) = 2 ^ k * ((m / 2 ^ k : ℕ) : ℝ) + ((m % 2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod m (2 ^ k)).symm
  have h3 : ((n % 2 ^ k : ℕ) : ℝ) < 2 ^ k := by exact_mod_cast Nat.mod_lt n hk
  have h4 : ((m % 2 ^ k : ℕ) : ℝ) < 2 ^ k := by exact_mod_cast Nat.mod_lt m hk
  have h5 : (0 : ℝ) ≤ ((n % 2 ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ ((m % 2 ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : ((n : ℝ) - l * m) - 2 ^ k * (((n / 2 ^ k : ℕ) : ℝ) - l * ((m / 2 ^ k : ℕ) : ℝ)) =
      ((n % 2 ^ k : ℕ) : ℝ) - l * ((m % 2 ^ k : ℕ) : ℝ) := by
    nth_rewrite 1 [h1]
    nth_rewrite 1 [h2]
    ring
  have hh : (0 : ℝ) < 2 ^ k := by positivity
  have h7 : l * ((m % 2 ^ k : ℕ) : ℝ) ≤ l * 2 ^ k :=
    mul_le_mul_of_nonneg_left h4.le (by linarith)
  have h8 : 0 ≤ l * ((m % 2 ^ k : ℕ) : ℝ) := mul_nonneg (by linarith) h6
  have h9 : (2 : ℝ) ^ k ≤ 2 ^ k * l := le_mul_of_one_le_right hh.le hl.le
  rw [e, abs_le]
  constructor <;> linarith

/-- Corollary 14 on the full board, where `Δ = 0`. -/
theorem forward_fullBoard (J : JumpSet) (g : ℕ) (s : Side) (a b : ℕ)
    (hb : SideBlock (fullBoard k) J g s a b) :
    |(b : ℝ) - fullSlope k * a| ≤
      forwardConst k (fun _ => fullSlope k) * (1 + g + jumpCount J (b : ℝ)) := by
  have h := forward_estimate (fullBoard k) (labelsUnbounded_fullBoard k) J (fun _ => fullSlope k)
    (fun _ => (fullSlope_root k).2) g s a b hb
  rwa [(full_board_slopes k).2.2 b, add_zero] at h

/-- Theorem 23(a): with a bounded allowance the positions stay near the lines. -/
theorem nearLines_of_bounded {f : ℕ → ℕ} {K : ℕ} (hK : ∀ R, f R ≤ K) {J : JumpSet}
    (hJ : JumpsBelow J f) (g : ℕ) : NearLines k J g (fullSlope k) := by
  have hl := (fullSlope_root k).2
  have hC := forwardConst_nonneg k (lam := fun _ => fullSlope k) (fun _ => hl)
  refine ⟨2 ^ k * (forwardConst k (fun _ => fullSlope k) * (1 + g + K)) + 2 ^ k * fullSlope k,
    fun x y h => ?_⟩
  obtain ⟨s, hs⟩ := exists_sideBlock_of_position h
  have h1 := forward_fullBoard J g s _ _ hs
  have h2 : (jumpCount J ((max x y / 2 ^ k : ℕ) : ℝ) : ℝ) ≤ K := by
    exact_mod_cast (hJ _).trans (hK _)
  have h3 : |((max x y / 2 ^ k : ℕ) : ℝ) - fullSlope k * ((min x y / 2 ^ k : ℕ) : ℝ)| ≤
      forwardConst k (fun _ => fullSlope k) * (1 + g + K) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  have h4 := position_block_estimate k hl (min x y) (max x y)
  have hh : (0 : ℝ) < 2 ^ k := by positivity
  have h5 : |((max x y : ℕ) : ℝ) - fullSlope k * ((min x y : ℕ) : ℝ)| ≤
      2 ^ k * (forwardConst k (fun _ => fullSlope k) * (1 + g + K)) + 2 ^ k * fullSlope k := by
    have h6 := mul_le_mul_of_nonneg_left (abs_le.1 h3).1 hh.le
    have h7 := mul_le_mul_of_nonneg_left (abs_le.1 h3).2 hh.le
    rw [abs_le] at h4 ⊢
    constructor <;> linarith [h4.1, h4.2]
  have h6 : min |(y : ℝ) - fullSlope k * x| |(x : ℝ) - fullSlope k * y| ≤
      |((max x y : ℕ) : ℝ) - fullSlope k * ((min x y : ℕ) : ℝ)| := by
    rcases le_total x y with h7 | h7
    · rw [min_eq_left h7, max_eq_right h7]
      exact min_le_left _ _
    · rw [min_eq_right h7, max_eq_left h7]
      exact min_le_right _ _
  have h7 : 1 ≤ Real.sqrt (1 + fullSlope k ^ 2) :=
    Real.one_le_sqrt.2 (by linarith [sq_nonneg (fullSlope k)])
  unfold lineDist
  refine (div_le_self (le_min (abs_nonneg _) (abs_nonneg _)) h7).trans (h6.trans h5)

/-- Theorem 23(b): with a sublinear allowance the slopes converge. -/
theorem slopesConverge_of_sublinear {f : ℕ → ℕ}
    (hf : (fun R : ℕ => (f R : ℝ)) =o[atTop] (fun R : ℕ => (R : ℝ))) {J : JumpSet}
    (hJ : JumpsBelow J f) (g : ℕ) : SlopesConverge k J g (fullSlope k) := by
  intro ε hε
  have hl := (fullSlope_root k).2
  set l := fullSlope k with hld
  set K := forwardConst k (fun _ => l) with hKd
  have hK : 0 ≤ K := forwardConst_nonneg k (lam := fun _ => l) (fun _ => hl)
  have hh : (0 : ℝ) < 2 ^ k := by positivity
  have hl0 : 0 < l := by linarith
  set η := min (1 / 2) (ε / (4 * l)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η * (4 * l) ≤ ε := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have hKδ : K * (η / (K + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨B, hB, hB'⟩ := exists_le_of_isLittleO hf (by positivity : 0 < η / (K + 1))
  set C := K * (1 + g + B) with hC
  have hC0 : 0 ≤ C := by positivity
  -- blocks
  have hblock : ∀ s a b, SideBlock (fullBoard k) J g s a b →
      |(b : ℝ) - l * a| ≤ ε / 2 * a + 2 * C := by
    intro s a b hb
    have h1 := forward_fullBoard J g s a b hb
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have h2 : |(b : ℝ) - l * a| ≤ η * b + C := by
      refine h1.trans ?_
      have h3 : (jumpCount J (b : ℝ) : ℝ) ≤ η / (K + 1) * b + B := by
        have h4 : (jumpCount J (b : ℝ) : ℝ) ≤ f b := by exact_mod_cast hJ b
        exact h4.trans ((le_abs_self _).trans (hB' b))
      have h4 := mul_le_mul_of_nonneg_left h3 hK
      have h5 := mul_le_mul_of_nonneg_right hKδ hb0
      rw [hC]
      linarith
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have h3 := (abs_le.1 h2).2
    have h4 : η * (b : ℝ) ≤ b / 2 := by nlinarith
    have h5 : (b : ℝ) ≤ 2 * (l * a) + 2 * C := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hη0.le
    have h7 := mul_le_mul_of_nonneg_right hη2 ha0
    have h8 := mul_le_mul_of_nonneg_right hη1 hC0
    linarith
  set D := 2 ^ k * (2 * C) + 2 ^ k * l with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨⌈2 * D / ε⌉₊, fun x y hpos hN h => ?_⟩
  obtain ⟨s, hs⟩ := exists_sideBlock_of_position h
  have h1 := hblock s _ _ hs
  have h2 := position_block_estimate k hl (min x y) (max x y)
  set m := min x y with hm
  set n := max x y with hn
  have hm0 : (0 : ℝ) < (m : ℕ) := by exact_mod_cast hpos
  have h3 : (2 : ℝ) ^ k * ((m / 2 ^ k : ℕ) : ℝ) ≤ (m : ℕ) := by
    exact_mod_cast Nat.mul_div_le m (2 ^ k)
  have h4 : |((n : ℕ) : ℝ) - l * (m : ℕ)| ≤ ε / 2 * (m : ℕ) + D := by
    have h6 := mul_le_mul_of_nonneg_left (abs_le.1 h1).1 hh.le
    have h7 := mul_le_mul_of_nonneg_left (abs_le.1 h1).2 hh.le
    have h8 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ε / 2)
    rw [abs_le] at h2 ⊢
    constructor <;> linarith [h2.1, h2.2]
  have h5 : D ≤ ε / 2 * (m : ℕ) := by
    have h6 := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 hN)
    rw [div_le_iff₀ hε] at h6
    linarith
  have e : ((n : ℕ) : ℝ) / (m : ℕ) - l = (((n : ℕ) : ℝ) - l * (m : ℕ)) / (m : ℕ) := by
    field_simp
  rw [e, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
  linarith

/-! ### The limit of the stages -/

/-- What one stage hands over: the finite symmetric set and a bound that the next `R` must reach. -/
structure StageState where
  /-- The jump set built so far. -/
  jumps : JumpSet
  /-- The next stage uses only vectors with a component above a number at least `bound`. -/
  bound : ℕ
  /-- The set is finite. -/
  fin : jumps.Finite
  /-- The set is symmetric. -/
  symm : JumpsSymmetric jumps

/-- The relation between a state, the next state, and the row, column and radius of the stage. -/
def StageStep (k : ℕ) (f : ℕ → ℕ) (S : ℕ → Prop) (g : ℕ) (σ τ : StageState) (R i j : ℕ) : Prop :=
  σ.bound ≤ R ∧ S R ∧ σ.jumps ⊆ τ.jumps ∧
    (∀ w ∈ τ.jumps, w ∉ σ.jumps → R < max (w.1 : ℕ) (w.2 : ℕ)) ∧ τ.jumps.ncard ≤ f R ∧
    2 * R ≤ i ∧ i ≤ 3 * R ∧ i < j ∧ LevelBlock (fullBoard k) τ.jumps g i j ∧
    (stageWidth k f R : ℝ) < |(j : ℝ) - fullSlope k * i| ∧ τ.bound = R + j + 1

theorem exists_stageStep {f : ℕ → ℕ} (hf : Monotone f) (hu : ∀ K, ∃ R, K < f R) {S : ℕ → Prop}
    (hS : ∃ᶠ R in atTop, S R) (g : ℕ) (σ : StageState) :
    ∃ τ R i j, StageStep k f S g σ τ R i j := by
  obtain ⟨R, J₁, i, j, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    exists_stage (k := k) hf hu hS σ.fin σ.symm g σ.bound
  exact ⟨⟨J₁, R + j + 1, h3, h4⟩, R, i, j, h1, h2, h5, h6, h7, h8, h9, h10, h11, h12, rfl⟩

/-- The limit of the construction in Theorem 23(c), (d). One symmetric `J` within the allowance has,
for every level `g` and arbitrarily large `R` in the given infinite set, a level-`g` block `(i, j)`
with `2 R ≤ i ≤ 3 R`, `i < j` and `|j - λ i| > w`, where `w` is the width `stageWidth k f R`. -/
theorem exists_limit_set {f : ℕ → ℕ} (hf : Monotone f) (hu : ∀ K, ∃ R, K < f R) {S : ℕ → Prop}
    (hS : ∃ᶠ R in atTop, S R) :
    ∃ J : JumpSet, JumpsSymmetric J ∧ JumpsBelow J f ∧ ∀ g N : ℕ, ∃ R i j : ℕ, N ≤ R ∧ S R ∧
      2 * R ≤ i ∧ i ≤ 3 * R ∧ i < j ∧ LevelBlock (fullBoard k) J g i j ∧
      (stageWidth k f R : ℝ) < |(j : ℝ) - fullSlope k * i| := by
  classical
  choose next rad row col hstep using
    fun g σ => exists_stageStep (k := k) hf hu hS g σ
  let σ₀ : StageState := ⟨∅, 1, Set.finite_empty, fun _ _ h => h.elim⟩
  let lev : ℕ → ℕ := fun m => (Nat.unpair m).1
  let σ : ℕ → StageState := fun m => Nat.rec σ₀ (fun m σ => next (lev m) σ) m
  let R : ℕ → ℕ := fun m => rad (lev m) (σ m)
  have hσ : ∀ m, StageStep k f S (lev m) (σ m) (σ (m + 1)) (R m) (row (lev m) (σ m))
      (col (lev m) (σ m)) := fun m => hstep (lev m) (σ m)
  have hbound : ∀ m, (σ m).bound ≤ R m := fun m => (hσ m).1
  have hbound' : ∀ m, R m < (σ (m + 1)).bound := fun m => by
    have := (hσ m).2.2.2.2.2.2.2.2.2.2
    omega
  have hbmono : Monotone fun m => (σ m).bound :=
    monotone_nat_of_le_succ fun m => ((hbound m).trans_lt (hbound' m)).le
  have hge : ∀ m, m ≤ (σ m).bound := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => exact Nat.succ_le_of_lt (ih.trans_lt ((hbound m).trans_lt (hbound' m)))
  have hsub : Monotone fun m => (σ m).jumps := monotone_nat_of_le_succ fun m => (hσ m).2.2.1
  -- vectors added from stage `m` on have a component above `(σ m).bound`
  have hlate : ∀ m n, ∀ w ∈ (σ n).jumps, w ∉ (σ m).jumps →
      (σ m).bound < max (w.1 : ℕ) (w.2 : ℕ) := by
    intro m n
    induction n with
    | zero => exact fun w hw _ => (hw : w ∈ (∅ : JumpSet)).elim
    | succ n ih =>
      intro w hw hwm
      by_cases h : w ∈ (σ n).jumps
      · exact ih w h hwm
      · have hmn : m ≤ n := by
          by_contra hlt
          exact hwm (hsub (by omega : n + 1 ≤ m) hw)
        exact ((hbmono hmn).trans (hbound n)).trans_lt ((hσ n).2.2.2.1 w hw h)
  let J : JumpSet := ⋃ m, (σ m).jumps
  have hJ : ∀ m, ∀ w : ℕ+ × ℕ+, max (w.1 : ℕ) (w.2 : ℕ) ≤ (σ m).bound →
      (w ∈ J ↔ w ∈ (σ m).jumps) := by
    intro m w hw
    constructor
    · intro h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      by_contra hno
      have := hlate m n w hn hno
      omega
    · exact fun h => Set.mem_iUnion.2 ⟨m, h⟩
  refine ⟨J, ?_, ?_, ?_⟩
  · intro u v h
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 h
    exact Set.mem_iUnion.2 ⟨m, (σ m).symm u v hm⟩
  · -- the allowance
    have hcount : ∀ m R', R' ≤ (σ m).bound → (σ m).jumps.ncard ≤ f R' → jumpCount J (R' : ℝ) ≤
        f R' := by
      intro m R' h1 h2
      refine le_trans (Set.ncard_le_ncard ?_ (σ m).fin) h2
      rintro w ⟨hw, hw'⟩
      have h3 : max (w.1 : ℕ) (w.2 : ℕ) ≤ R' := by exact_mod_cast hw'
      exact (hJ m w (h3.trans h1)).1 hw
    have key : ∀ m R', R' < R m → jumpCount J (R' : ℝ) ≤ f R' := by
      intro m
      induction m with
      | zero =>
        intro R' hR'
        have h0 : jumpCount J (R' : ℝ) = 0 := by
          unfold jumpCount
          convert Set.ncard_empty (ℕ+ × ℕ+)
          rw [Set.eq_empty_iff_forall_notMem]
          rintro w ⟨hw, hw'⟩
          have h3 : max (w.1 : ℕ) (w.2 : ℕ) ≤ R' := by exact_mod_cast hw'
          obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hw
          by_cases h1 : w ∈ (σ 1).jumps
          · have := (hσ 0).2.2.2.1 w h1 (fun h => (h : w ∈ (∅ : JumpSet)).elim)
            omega
          · have h4 := hlate 1 n w hn h1
            have h5 := hbound' 0
            simp only [zero_add] at h5
            omega
        rw [h0]
        exact Nat.zero_le _
      | succ m ih =>
        intro R' hR'
        rcases lt_or_ge R' (R m) with h | h
        · exact ih R' h
        · -- between `R m` and `R (m + 1)` only the vectors of the first stages count
          have hcard := (hσ m).2.2.2.2.1.trans (hf h)
          refine le_trans (Set.ncard_le_ncard ?_ (σ (m + 1)).fin) hcard
          rintro w ⟨hw, hw'⟩
          have h3 : max (w.1 : ℕ) (w.2 : ℕ) ≤ R' := by exact_mod_cast hw'
          by_contra hno
          obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hw
          by_cases h1 : w ∈ (σ (m + 2)).jumps
          · have := (hσ (m + 1)).2.2.2.1 w h1 hno
            omega
          · have h4 := hlate (m + 2) n w hn h1
            have h5 := hbound' (m + 1)
            simp only [show m + 1 + 1 = m + 2 from rfl] at h5
            omega
    intro R'
    exact key (R' + 1) R' ((hge (R' + 1)).trans (hbound (R' + 1)))
  · intro g N
    set m := Nat.pair g N with hm
    have hlev : lev m = g := by simp [lev, hm]
    obtain ⟨-, h2, -, -, -, h6, h7, h8, h9, h10, h11⟩ := hσ m
    rw [hlev] at h6 h7 h8 h9 h10 h11
    refine ⟨R m, _, _, (Nat.right_le_pair g N).trans ((hge m).trans (hbound m)), h2, h6, h7, h8,
      ?_, h10⟩
    refine (levelBlock_congr (T := (σ (m + 1)).bound) (fun w hw1 hw2 => ?_) ?_ ?_).2 h9
    · exact hJ (m + 1) w (max_le hw1 hw2)
    · omega
    · omega

/-- Inequality (4.1) at a witness block `(i, j)`: a lower bound for `|j - λ i|` gives one for
`|y - λ x|` at a position `(x, y)` of the block. -/
theorem exists_position_of_block {J : JumpSet} {g i j : ℕ} (hij : i < j)
    (h : LevelBlock (fullBoard k) J g i j) {w : ℝ} (hw : w < |(j : ℝ) - fullSlope k * i|) :
    ∃ x y : ℕ, LevelPosition (fullBoard k) J g (x, y) ∧ x < y ∧ 2 ^ k * i ≤ x ∧
      x < 2 ^ k * (i + 1) ∧
      2 ^ k * w - 2 ^ k * fullSlope k ≤ |(y : ℝ) - fullSlope k * x| := by
  obtain ⟨r, t, hr, ht, hp⟩ := h
  have hk := Nat.two_pow_pos k
  have h1 : (2 ^ k * i + r) / 2 ^ k = i := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hr, add_zero]
  have h2 : (2 ^ k * j + t) / 2 ^ k = j := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt ht, add_zero]
  have h3 : 2 ^ k * (i + 1) ≤ 2 ^ k * j := Nat.mul_le_mul_left _ hij
  refine ⟨_, _, hp, by rw [Nat.mul_succ] at h3; omega, Nat.le_add_right _ _, by
    rw [Nat.mul_succ]; omega, ?_⟩
  have h4 := position_block_estimate k (fullSlope_root k).2 (2 ^ k * i + r) (2 ^ k * j + t)
  rw [h1, h2] at h4
  have hh : (0 : ℝ) < 2 ^ k := by positivity
  have h5 : 2 ^ k * w ≤ |2 ^ k * ((j : ℝ) - fullSlope k * i)| := by
    rw [abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left hw.le hh.le
  have h6 := abs_sub_abs_le_abs_sub (2 ^ k * ((j : ℝ) - fullSlope k * i))
    (((2 ^ k * j + t : ℕ) : ℝ) - fullSlope k * ((2 ^ k * i + r : ℕ) : ℝ))
  rw [abs_sub_comm] at h4
  linarith

/-- Part 6, failure of bounded distance on all levels at once. If the nondecreasing function `f`
is unbounded, then one symmetric `J` with `M ≤ f` has, for every `g`, positions of Grundy value
`g` at unbounded distance from the two lines. -/
theorem full_board_bounded_violation (k : ℕ) (f : ℕ → ℕ) (hf : Monotone f)
    (hu : ¬ ∃ K : ℕ, ∀ R, f R ≤ K) :
    ∃ J : JumpSet, JumpsSymmetric J ∧ JumpsBelow J f ∧
      ∀ g, ¬ NearLines k J g (fullSlope k) := by
  push Not at hu
  obtain ⟨J, h1, h2, h3⟩ := exists_limit_set (k := k) hf hu (S := fun _ => True)
    (Eventually.frequently (Eventually.of_forall fun _ => trivial))
  refine ⟨J, h1, h2, fun g => ?_⟩
  rintro ⟨C, hC⟩
  have hl := (fullSlope_root k).2
  set l := fullSlope k with hld
  have hh : (0 : ℝ) < 2 ^ k := by positivity
  set q := Real.sqrt (1 + l ^ 2) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  obtain ⟨W, hW⟩ := exists_nat_gt ((C * q) + l * 2 ^ k)
  obtain ⟨R₀, hR₀⟩ := hu (16 * 2 ^ k * W)
  obtain ⟨M, hM⟩ := exists_nat_gt (C * q / (l - 1))
  obtain ⟨R, i, j, hR, -, hi1, -, hij, hb, hw⟩ := h3 g (R₀ + 16 * 2 ^ k * W + M + 1)
  have hwid : W ≤ stageWidth k f R := by
    unfold stageWidth
    rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
    exact le_min (hR₀.le.trans (hf (by omega))) (by omega)
  obtain ⟨x, y, hp, hxy, hx1, -, hd⟩ := exists_position_of_block hij hb hw
  have h4 := hC x y hp
  unfold lineDist at h4
  rw [div_le_iff₀ hq0] at h4
  have hwid' : (W : ℝ) ≤ stageWidth k f R := by exact_mod_cast hwid
  rcases min_le_iff.1 h4 with h5 | h5
  · have h6 : 2 ^ k * (W : ℝ) ≤ 2 ^ k * stageWidth k f R := mul_le_mul_of_nonneg_left hwid' hh.le
    have h7 : (W : ℝ) ≤ 2 ^ k * W :=
      le_mul_of_one_le_left (Nat.cast_nonneg W) (one_le_pow₀ (by norm_num))
    linarith
  · have h6 : M < y := by
      have : i ≤ 2 ^ k * i := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
      omega
    have h7 : (M : ℝ) < y := by exact_mod_cast h6
    have h8 : (x : ℝ) < y := by exact_mod_cast hxy
    have h9 : C * q < (l - 1) * y := by
      have h10 := hM.trans h7
      rw [div_lt_iff₀ (by linarith)] at h10
      linarith
    have h10 := (abs_le.1 h5).1
    linarith

/-- Theorem 23(d) with one gap `κ` for all levels. -/
theorem exists_slope_gap (k : ℕ) {f : ℕ → ℕ} (hf : Monotone f)
    (hu : ¬ (fun R : ℕ => (f R : ℝ)) =o[atTop] (fun R : ℕ => (R : ℝ))) :
    ∃ J : JumpSet, JumpsSymmetric J ∧ JumpsBelow J f ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ g N : ℕ, ∃ x y : ℕ, 0 < min x y ∧ N ≤ min x y ∧ LevelPosition (fullBoard k) J g (x, y) ∧
        κ < |((max x y : ℕ) : ℝ) / ((min x y : ℕ) : ℝ) - fullSlope k| := by
  -- an `ε ≤ 1` with `f(R) ≥ ε R` for infinitely many `R`
  obtain ⟨ε, hε, hε1, hS⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ᶠ R : ℕ in atTop, ε * R ≤ f R := by
    rw [isLittleO_iff] at hu
    push Not at hu
    obtain ⟨c, hc, h⟩ := hu
    refine ⟨min c 1, lt_min hc one_pos, min_le_right _ _, h.mono fun R hR => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) R),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (f R))] at hR
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg R)).trans hR.le
  have hunb : ∀ K, ∃ R, K < f R := by
    intro K
    obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ) / ε)
    obtain ⟨R, hR, hR'⟩ := frequently_atTop.1 hS N
    refine ⟨R, ?_⟩
    have h1 : (N : ℝ) ≤ R := by exact_mod_cast hR
    rw [div_lt_iff₀ hε] at hN
    have h2 : (K : ℝ) < f R := by nlinarith
    exact_mod_cast h2
  obtain ⟨J, h1, h2, h3⟩ := exists_limit_set (k := k) hf hunb hS
  refine ⟨J, h1, h2, ε / (128 * 2 ^ k), by positivity, fun g N => ?_⟩
  have hl := (fullSlope_root k).2
  set l := fullSlope k with hld
  have hh : (0 : ℝ) < 2 ^ k := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (32 * (2 ^ k * (1 + l)) / ε)
  obtain ⟨R, i, j, hR, hSR, hi1, hi2, hij, hb, hw⟩ := h3 g (N + M + 1)
  obtain ⟨x, y, hp, hxy, hx1, hx2, hd⟩ := exists_position_of_block hij hb hw
  have hix : i ≤ x := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)).trans hx1
  refine ⟨x, y, by omega, by omega, hp, not_le.1 fun h4 => ?_⟩
  rw [min_eq_left hxy.le, max_eq_right hxy.le] at h4
  have hx0 : (0 : ℝ) < x := by
    have : 0 < x := by omega
    exact_mod_cast this
  have e : (y : ℝ) / x - l = ((y : ℝ) - l * x) / x := by field_simp
  rw [e, abs_div, abs_of_pos hx0, div_le_iff₀ hx0] at h4
  -- the width is at least `ε R / (16 h) - 1`
  have h5 : ε * R ≤ 16 * 2 ^ k * ((stageWidth k f R : ℝ) + 1) := by
    have h6 : min (f R) R < 16 * 2 ^ k * (stageWidth k f R + 1) := by
      unfold stageWidth
      exact Nat.lt_mul_div_succ _ (by positivity)
    have h7 : ((min (f R) R : ℕ) : ℝ) < 16 * 2 ^ k * ((stageWidth k f R : ℝ) + 1) := by
      exact_mod_cast h6
    have h8 : ε * R ≤ ((min (f R) R : ℕ) : ℝ) := by
      rw [Nat.cast_min]
      refine le_min hSR ?_
      have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      nlinarith
    linarith
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have h6 : (x : ℝ) < 2 ^ k * (4 * R) := by
    have h7 : 2 ^ k * (i + 1) ≤ 2 ^ k * (4 * R) := Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast hx2.trans_le h7
  have h7 : ε / (128 * 2 ^ k) * x ≤ ε * R / 32 := by
    have h8 := mul_le_mul_of_nonneg_left h6.le (by positivity : 0 ≤ ε / (128 * 2 ^ k))
    have h9 : ε / (128 * 2 ^ k) * (2 ^ k * (4 * R)) = ε * R / 32 := by
      field_simp
      norm_num
    linarith
  have h8 : 32 * (2 ^ k * (1 + l)) < ε * R := by
    have h9 : (M : ℝ) ≤ R := by exact_mod_cast (by omega : M ≤ R)
    have h10 := hM.trans_le h9
    rw [div_lt_iff₀ hε] at h10
    linarith
  linarith

/-- Part 6, failure of convergence on all levels at once. If the nondecreasing function `f` does
not satisfy `f(R) = o(R)`, then for one symmetric `J` with `M ≤ f` and every `g`, the slopes of
the positions of Grundy value `g` do not converge to `λ`. -/
theorem full_board_slopes_violation (k : ℕ) (f : ℕ → ℕ) (hf : Monotone f)
    (hu : ¬ (fun R : ℕ => (f R : ℝ)) =o[atTop] (fun R : ℕ => (R : ℝ))) :
    ∃ J : JumpSet, JumpsSymmetric J ∧ JumpsBelow J f ∧
      ∀ g, ¬ SlopesConverge k J g (fullSlope k) := by
  obtain ⟨J, h1, h2, κ, hκ, h3⟩ := exists_slope_gap k hf hu
  refine ⟨J, h1, h2, fun g hconv => ?_⟩
  obtain ⟨N, hN⟩ := hconv κ hκ
  obtain ⟨x, y, h4, h5, h6, h7⟩ := h3 g N
  exact absurd (hN x y h4 h5 h6) (not_le.2 h7)

/-- Part 6, bounded distance. Let `f` be a nondecreasing function from the natural numbers to
themselves. On the full board, all `J` with `M ≤ f` have cold positions at bounded distance from
the two lines of slope `λ` if and only if `f` is bounded. -/
theorem full_board_bounded_iff (k : ℕ) (f : ℕ → ℕ) (hf : Monotone f) :
    (∀ J : JumpSet, JumpsBelow J f → NearLines k J 0 (fullSlope k)) ↔ ∃ K : ℕ, ∀ R, f R ≤ K := by
  constructor
  · intro h
    by_contra hu
    obtain ⟨J, -, h2, h3⟩ := full_board_bounded_violation k f hf hu
    exact h3 0 (h J h2)
  · rintro ⟨K, hK⟩ J hJ
    exact nearLines_of_bounded hK hJ 0

/-- Part 6, convergence of slopes. Let `f` be a nondecreasing function from the natural numbers to
themselves. On the full board, all `J` with `M ≤ f` have cold positions whose slopes converge to
`λ` if and only if `f(R) = o(R)`. -/
theorem full_board_slopes_iff (k : ℕ) (f : ℕ → ℕ) (hf : Monotone f) :
    (∀ J : JumpSet, JumpsBelow J f → SlopesConverge k J 0 (fullSlope k)) ↔
      (fun R : ℕ => (f R : ℝ)) =o[atTop] (fun R : ℕ => (R : ℝ)) := by
  constructor
  · intro h
    by_contra hu
    obtain ⟨J, -, h2, h3⟩ := full_board_slopes_violation k f hf hu
    exact h3 0 (h J h2)
  · intro h J hJ
    exact slopesConverge_of_sublinear h hJ 0

end BoundedStripsWythoffGamesDeletedDiagonals
