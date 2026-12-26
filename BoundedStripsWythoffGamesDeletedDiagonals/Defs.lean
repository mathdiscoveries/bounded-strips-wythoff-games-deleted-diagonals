/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.Partrec
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.List
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Wythoff-type games with deleted diagonals and extra jumps: definitions

The definitions used by the compared theorems: boards of block side `h = 2 ^ k`, moves, Grundy
values, level blocks, label counts, slopes, and Boolean combinations of linear inequalities. They
are the same as in `Challenge.lean`.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals

open Filter Asymptotics
open scoped ENNReal

/-! ## 1. Boards, moves and Grundy values -/

/-- A board of block side `h = 2 ^ k`: for every integer `e` (the difference of the two block
quotients) a set `L e` of labels in `{0, …, h - 1}`. Every such family is allowed. -/
abbrev Board (k : ℕ) : Type := ℤ → Finset (Fin (2 ^ k))

/-- The full board: every label is allowed at every difference. -/
def fullBoard (k : ℕ) : Board k := fun _ => Finset.univ

/-- A set `J` of extra jumps: any set, finite or infinite, of ordered pairs of positive integers. -/
abbrev JumpSet : Type := Set (ℕ+ × ℕ+)

/-- The position `p = (x, y)` is present on the board `L`. With `h = 2 ^ k`, `x = h * i + r`,
`y = h * j + t` and `r, t < h`, this says that `r XOR t` belongs to `L (j - i)`; here `i, j` are the
quotients and `r, t` the remainders on division by `h`. -/
def Present {k : ℕ} (L : Board k) (p : ℕ × ℕ) : Prop :=
  ∃ c ∈ L (((p.2 / 2 ^ k : ℕ) : ℤ) - ((p.1 / 2 ^ k : ℕ) : ℤ)),
    (c : ℕ) = (p.1 % 2 ^ k) ^^^ (p.2 % 2 ^ k)

/-- `Move L J p q`: one move leads from `p` to `q`. The destination `q` is present on the board, and
the move lowers the first coordinate only, or the second coordinate only, or subtracts
`(h * u, h * u)` for some `u ≥ 1`, or subtracts `(h * u, h * v)` for some `(u, v) ∈ J`, where
`h = 2 ^ k`. Coordinates are natural numbers, so the destination is nonnegative. -/
def Move {k : ℕ} (L : Board k) (J : JumpSet) (p q : ℕ × ℕ) : Prop :=
  Present L q ∧
    ((q.1 < p.1 ∧ q.2 = p.2) ∨
     (q.1 = p.1 ∧ q.2 < p.2) ∨
     (∃ u : ℕ, 0 < u ∧ p.1 = q.1 + 2 ^ k * u ∧ p.2 = q.2 + 2 ^ k * u) ∨
     (∃ w ∈ J, p.1 = q.1 + 2 ^ k * (w.1 : ℕ) ∧ p.2 = q.2 + 2 ^ k * (w.2 : ℕ)))

/-- The least natural number that is not in `S`. (It is used only for sets that miss some number;
for `S = Set.univ` the value is `0` by convention.) -/
noncomputable def mex (S : Set ℕ) : ℕ := sInf Sᶜ

/-- The Grundy value of a position under normal play: the `mex` of the Grundy values of all
positions reachable in one move. The recursion ends because every move lowers `x + y`. -/
noncomputable def grundy {k : ℕ} (L : Board k) (J : JumpSet) (p : ℕ × ℕ) : ℕ :=
  mex {n | ∃ q, ∃ _hm : Move L J p q, grundy L J q = n}
termination_by p.1 + p.2
decreasing_by
  rcases _hm with ⟨_, h | h | ⟨u, hu, h1, h2⟩ | ⟨w, _, h1, h2⟩⟩
  · exact Nat.add_lt_add_of_lt_of_le h.1 (Nat.le_of_eq h.2)
  · exact Nat.add_lt_add_of_le_of_lt (Nat.le_of_eq h.1) h.2
  · exact Nat.add_lt_add_of_lt_of_le
      (lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos k) hu)) h1.symm)
      (le_of_le_of_eq (Nat.le_add_right _ _) h2.symm)
  · exact Nat.add_lt_add_of_lt_of_le
      (lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos k) w.1.pos)) h1.symm)
      (le_of_le_of_eq (Nat.le_add_right _ _) h2.symm)

/-- `p` is a position of the board with Grundy value `g`. For `g = 0` it is a cold position. -/
def LevelPosition {k : ℕ} (L : Board k) (J : JumpSet) (g : ℕ) (p : ℕ × ℕ) : Prop :=
  Present L p ∧ grundy L J p = g

/-! ## 2. Blocks, sides and diagonal labels -/

/-- Block `(i, j)` is a level-`g` block: it contains a position `(h * i + r, h * j + t)`,
`r, t < h = 2 ^ k`, of Grundy value `g`. -/
def LevelBlock {k : ℕ} (L : Board k) (J : JumpSet) (g i j : ℕ) : Prop :=
  ∃ r t : ℕ, r < 2 ^ k ∧ t < 2 ^ k ∧ LevelPosition L J g (2 ^ k * i + r, 2 ^ k * j + t)

/-- The two signs. -/
inductive Side : Type
  | plus
  | minus

/-- The opposite sign. -/
def Side.opp : Side → Side
  | .plus => .minus
  | .minus => .plus

/-- `s.signed e` is the integer `s e`, that is `e` for the plus sign and `-e` for the minus sign. -/
def Side.signed : Side → ℕ → ℤ
  | .plus, e => (e : ℤ)
  | .minus, e => -(e : ℤ)

/-- `SideBlock L J g s a b`: some level-`g` block of side `s` has smaller coordinate `a` and larger
coordinate `b`. On the plus side the block is `(a, b)`, on the minus side it is `(b, a)`. A diagonal
block `a = b` is counted on both sides. -/
def SideBlock {k : ℕ} (L : Board k) (J : JumpSet) (g : ℕ) : Side → ℕ → ℕ → Prop
  | .plus, a, b => a ≤ b ∧ LevelBlock L J g a b
  | .minus, a, b => a ≤ b ∧ LevelBlock L J g b a

/-- Level `g` occupies the diagonal label `(e, c)` in the block `(i, j)`: `j = i + e`, and the block
contains a position `(h * i + r, h * j + t)`, `r, t < h = 2 ^ k`, of Grundy value `g` with
`r XOR t = c`. -/
def Occupies {k : ℕ} (L : Board k) (J : JumpSet) (g : ℕ) (e : ℤ) (c : Fin (2 ^ k)) (i j : ℕ) :
    Prop :=
  (j : ℤ) = (i : ℤ) + e ∧
    ∃ r t : ℕ, r < 2 ^ k ∧ t < 2 ^ k ∧ r ^^^ t = (c : ℕ) ∧
      LevelPosition L J g (2 ^ k * i + r, 2 ^ k * j + t)

/-! ## 3. Counting functions and slopes -/

/-- `Q_s(x)`: the sum of `|L (s e)|` over the integers `e` with `0 ≤ e < x`. (For natural `e` and
real `x`, `e < ⌈x⌉₊` holds exactly when `e < x`.) -/
noncomputable def labelCount {k : ℕ} (L : Board k) (s : Side) (x : ℝ) : ℕ :=
  ∑ e ∈ Finset.range ⌈x⌉₊, (L (s.signed e)).card

/-- The standing assumption on the board: `Q_+(x)` and `Q_-(x)` both tend to infinity. -/
def LabelsUnbounded {k : ℕ} (L : Board k) : Prop :=
  ∀ s : Side, Tendsto (labelCount L s) atTop atTop

/-- `M(R)`: the number of `(u, v) ∈ J` with `max u v ≤ R`. This set is always finite. -/
noncomputable def jumpCount (J : JumpSet) (R : ℝ) : ℕ :=
  {w : ℕ+ × ℕ+ | w ∈ J ∧ max ((w.1 : ℕ) : ℝ) ((w.2 : ℕ) : ℝ) ≤ R}.ncard

/-- `α_s = (1 - 1 / λ_{-s}) / (1 - 1 / (λ_s λ_{-s}))`. All uses have `λ_+, λ_- > 1`. -/
noncomputable def alpha (lam : Side → ℝ) (s : Side) : ℝ :=
  (1 - 1 / lam s.opp) / (1 - 1 / (lam s * lam s.opp))

/-- `μ_s = α_s / (λ_s - 1)`. All uses have `λ_+, λ_- > 1`. -/
noncomputable def mu (lam : Side → ℝ) (s : Side) : ℝ :=
  alpha lam s / (lam s - 1)

/-- `Λ = λ_+ λ_-`. -/
def slopeProduct (lam : Side → ℝ) : ℝ := lam .plus * lam .minus

/-- `Q_s(D) - μ_s D` for a natural number `D`. -/
noncomputable def countError {k : ℕ} (L : Board k) (lam : Side → ℝ) (s : Side) (D : ℕ) : ℝ :=
  (labelCount L s (D : ℝ) : ℝ) - mu lam s * (D : ℝ)

/-- `Δ(T)`: the maximum of `|Q_s(D) - μ_s D|` over both signs `s` and all integers `0 ≤ D ≤ T`. The
supremum is over a finite nonempty set, so it is a maximum. -/
noncomputable def discrepancy {k : ℕ} (L : Board k) (lam : Side → ℝ) (T : ℕ) : ℝ :=
  ⨆ q : Side × Fin (T + 1), |countError L lam q.1 (q.2 : ℕ)|

/-- `Γ`: the supremum, in `[0, ∞]`, of
`|Q_s((λ_s - 1) t) + Q_{-s}((1 - 1 / λ_{-s}) t) - t|` over both signs `s` and all real `t ≥ 0`. -/
noncomputable def gamma {k : ℕ} (L : Board k) (lam : Side → ℝ) : ℝ≥0∞ :=
  ⨆ (s : Side) (t : ℝ) (_ : 0 ≤ t),
    ENNReal.ofReal |(labelCount L s ((lam s - 1) * t) : ℝ)
      + (labelCount L s.opp ((1 - 1 / lam s.opp) * t) : ℝ) - t|

/-- The explicit constant of the forward estimate. It depends only on `h = 2 ^ k`, `λ_+` and `λ_-`.
With `λ_min = min λ_+ λ_-` and `μ_min = min μ_+ μ_-` it is
`(c_h + h + 1) (2 λ_min - 1) / ((λ_min - 1) μ_min)`, where `c_h = 1 + h (2 h + 1) (2 h + 3)`. -/
noncomputable def forwardConst (k : ℕ) (lam : Side → ℝ) : ℝ :=
  ((1 + 2 ^ k * (2 * 2 ^ k + 1) * (2 * 2 ^ k + 3)) + 2 ^ k + 1)
      * (2 * min (lam .plus) (lam .minus) - 1)
    / ((min (lam .plus) (lam .minus) - 1) * min (mu lam .plus) (mu lam .minus))

/-! ## 4. Asymptotic conventions for blocks -/

/-- `b = λ_s a + O(1)` on both sides: one constant bounds `|b - λ_s a|` for all level-`g` blocks of
both sides. In other words, the level-`g` blocks lie in bounded strips around the two lines. -/
def BlocksBounded {k : ℕ} (L : Board k) (J : JumpSet) (g : ℕ) (lam : Side → ℝ) : Prop :=
  ∃ C : ℝ, ∀ s a b, SideBlock L J g s a b → |(b : ℝ) - lam s * (a : ℝ)| ≤ C

/-- `b = λ_s a + o(a)` on both sides, as the smaller coordinate `a` tends to infinity. -/
def BlocksSublinear {k : ℕ} (L : Board k) (J : JumpSet) (g : ℕ) (lam : Side → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s a b, N ≤ a → SideBlock L J g s a b →
    |(b : ℝ) - lam s * (a : ℝ)| ≤ ε * (a : ℝ)

/-- `b = λ_s a + O(F(a))` on both sides: one constant `C` gives `|b - λ_s a| ≤ C F(a)` for all
level-`g` blocks of both sides. -/
def BlocksWithin {k : ℕ} (L : Board k) (J : JumpSet) (g : ℕ) (lam : Side → ℝ) (F : ℕ → ℝ) :
    Prop :=
  ∃ C : ℝ, ∀ s a b, SideBlock L J g s a b → |(b : ℝ) - lam s * (a : ℝ)| ≤ C * F a

/-- Every row (first quotient `i`) and every column (second quotient `j`) contains a level-`g`
block. -/
def MeetsAllLines {k : ℕ} (L : Board k) (J : JumpSet) (g : ℕ) : Prop :=
  (∀ i, ∃ j, LevelBlock L J g i j) ∧ (∀ j, ∃ i, LevelBlock L J g i j)

/-- The conditions on an error function `F` on the natural numbers: `F` is nondecreasing, `F ≥ 1`,
`F(T) = o(T)` and `F(2T) = O(F(T))`. -/
def IsErrorFunction (F : ℕ → ℝ) : Prop :=
  Monotone F ∧ (∀ T, 1 ≤ F T) ∧ F =o[atTop] (fun T : ℕ => (T : ℝ)) ∧
    (fun T : ℕ => F (2 * T)) =O[atTop] F

/-- The summability condition on `F`: the sum of `F(⌈T / Λ ^ m⌉)` over the integers `m ≥ 0` with
`Λ ^ m ≤ T` is `O(F(T))`. For `Λ > 1`, the only case used, the sum is finite. -/
def SumCondition (F : ℕ → ℝ) (Lam : ℝ) : Prop :=
  (fun T : ℕ => ∑ᶠ (m : ℕ) (_ : Lam ^ m ≤ (T : ℝ)), F ⌈(T : ℝ) / Lam ^ m⌉₊) =O[atTop] F

/-! ## 5. Two particular boards -/

/-- The board with `h = 1` that keeps the diagonal `e` exactly when `e = 0` or the exponent of `2`
in `|e|` is even. -/
def evenBoard : Board 0 := fun e =>
  if e = 0 ∨ Even (padicValNat 2 e.natAbs) then Finset.univ else ∅

/-- The board with `h = 1` that keeps the diagonal `e` exactly when `e ≤ 0` or `e` is even. -/
def halfBoard : Board 0 := fun e => if e ≤ 0 ∨ Even e then Finset.univ else ∅

/-- The slopes `λ_+ = 1 + 2 / √3` and `λ_- = √3`. -/
noncomputable def halfSlopes : Side → ℝ
  | .plus => 1 + 2 / Real.sqrt 3
  | .minus => Real.sqrt 3

/-! ## 6. The full board -/

/-- `λ = (1 + √(1 + 4 h²)) / (2 h)` for `h = 2 ^ k`. -/
noncomputable def fullSlope (k : ℕ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * (2 ^ k) ^ 2)) / (2 * 2 ^ k)

/-- The Euclidean distance from the point `(x, y)` to the union of the two lines `y = l x` and
`x = l y`. -/
noncomputable def lineDist (l x y : ℝ) : ℝ :=
  min |y - l * x| |x - l * y| / Real.sqrt (1 + l ^ 2)

/-- On the full board with jump set `J`, the positions of Grundy value `g` stay within a bounded
distance of the two lines of slope `l`, that is, of the lines `y = l x` and `x = l y`. -/
def NearLines (k : ℕ) (J : JumpSet) (g : ℕ) (l : ℝ) : Prop :=
  ∃ C : ℝ, ∀ x y : ℕ, LevelPosition (fullBoard k) J g (x, y) →
    lineDist l (x : ℝ) (y : ℝ) ≤ C

/-- On the full board with jump set `J`, the slopes (larger coordinate divided by smaller
coordinate) of the positions of Grundy value `g` converge to `l` as the smaller coordinate tends to
infinity. The slope is defined only when the smaller coordinate is positive. -/
def SlopesConverge (k : ℕ) (J : JumpSet) (g : ℕ) (l : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x y : ℕ, 0 < min x y → N ≤ min x y →
    LevelPosition (fullBoard k) J g (x, y) →
      |((max x y : ℕ) : ℝ) / ((min x y : ℕ) : ℝ) - l| ≤ ε

/-- `M ≤ f`: for every natural number `R`, at most `f R` pairs `(u, v) ∈ J` have `max u v ≤ R`. -/
def JumpsBelow (J : JumpSet) (f : ℕ → ℕ) : Prop := ∀ R : ℕ, jumpCount J (R : ℝ) ≤ f R

/-- `J` is symmetric: with `(u, v)` it contains `(v, u)`. -/
def JumpsSymmetric (J : JumpSet) : Prop := ∀ u v : ℕ+, (u, v) ∈ J → (v, u) ∈ J

/-! ## 7. Boolean combinations of linear inequalities, and their encoding as input words -/

/-- Finite Boolean combinations of linear inequalities `a x + b y ≤ c` and `a x + b y < c` in two
variables with rational coefficients. -/
inductive LinFormula : Type
  | le (a b c : ℚ)
  | lt (a b c : ℚ)
  | not (φ : LinFormula)
  | and (φ ψ : LinFormula)
  | or (φ ψ : LinFormula)

/-- The truth of a Boolean combination of linear inequalities at the point `(x, y)`. -/
def LinFormula.Holds : LinFormula → ℕ → ℕ → Prop
  | .le a b c, x, y => a * (x : ℚ) + b * (y : ℚ) ≤ c
  | .lt a b c, x, y => a * (x : ℚ) + b * (y : ℚ) < c
  | .not φ, x, y => ¬ φ.Holds x y
  | .and φ ψ, x, y => φ.Holds x y ∧ ψ.Holds x y
  | .or φ ψ, x, y => φ.Holds x y ∨ ψ.Holds x y

/-- A letter of an input word. `Sum.inl (strict, a, b, c)` is an inequality, strict or not, whose
three coefficients are given as numerator and denominator. `Sum.inr 0`, `Sum.inr 1` and `Sum.inr 2`
stand for "not", "and" and "or". -/
abbrev Token : Type := (Bool × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ)) ⊕ Fin 3

/-- A rational number as its numerator and denominator in lowest terms. -/
def ratCode (q : ℚ) : ℤ × ℕ := (q.num, q.den)

/-- The formula written as a word in postfix order: each connective follows its arguments. -/
def LinFormula.word : LinFormula → List Token
  | .le a b c => [Sum.inl (false, ratCode a, ratCode b, ratCode c)]
  | .lt a b c => [Sum.inl (true, ratCode a, ratCode b, ratCode c)]
  | .not φ => φ.word ++ [Sum.inr 0]
  | .and φ ψ => φ.word ++ ψ.word ++ [Sum.inr 1]
  | .or φ ψ => φ.word ++ ψ.word ++ [Sum.inr 2]

end BoundedStripsWythoffGamesDeletedDiagonals
