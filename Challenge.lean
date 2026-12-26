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
# Wythoff-type games with deleted diagonals and extra jumps: the statements

Let `h = 2 ^ k`. Positions are pairs of natural numbers, written `(h i + r, h j + t)` with
`0 ≤ r, t < h`. A board keeps the positions for which `r XOR t` lies in a prescribed set
`L (j - i)`, where `L e` is any subset of `{0, …, h - 1}` for each integer `e`. A move lowers one
coordinate, or subtracts `(h u, h u)` with `u ≥ 1`, or subtracts `(h u, h v)` with `(u, v)` in a set
`J` of pairs of positive integers. This file states when the blocks that contain a given Grundy
value stay near two lines, together with the other parts of the theorem in `sources/target.md`. The
proofs are placeholders here.

Two conventions hold throughout. The two sides of the board are the signs `Side.plus` and
`Side.minus`, and `lam s` is the slope `λ_s`. A statement "for both signs" is a statement for every
`s : Side`.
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

/-! ## 8. The eight parts of the theorem -/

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
  sorry

/-- Part 2, occupancy. If `J` is finite, then for every `g` every allowed diagonal label `(e, c)`,
`c ∈ L e`, is occupied by level `g` in exactly one block. -/
theorem occupancy {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (g : ℕ) (e : ℤ) (c : Fin (2 ^ k)) (hc : c ∈ L e) :
    ∃! B : ℕ × ℕ, Occupies L J g e c B.1 B.2 := by
  sorry

/-- Part 3(a). If `J` is finite and `Q_s(D) = μ_s D + O(1)` for both signs, then `b = λ_s a +
O(1)` on both sides, for every `g`. -/
theorem bounded_error_forward {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ)
    (hQ : ∀ s, countError L lam s =O[atTop] (fun _ : ℕ => (1 : ℝ))) :
    BlocksBounded L J g lam := by
  sorry

/-- Part 3(b). The converse of part 3(a) is false in general. On `evenBoard` (`h = 1`, the
diagonal `e` is kept exactly when `e = 0` or the exponent of `2` in `|e|` is even), with `J`
empty, `g = 0` and `λ_+ = λ_- = 2`, one has `μ_+ = μ_- = 2/3`, both label counts are unbounded,
every level-`0` block has `b = 2 a` exactly, and `Q_s(D) - (2/3) D` is unbounded for both signs.
-/
theorem bounded_error_converse_fails :
    (∀ s, mu (fun _ => 2) s = 2 / 3) ∧
    LabelsUnbounded evenBoard ∧
    (∀ s a b, SideBlock evenBoard ∅ 0 s a b → b = 2 * a) ∧
    (∀ s, ∀ C : ℝ, ∃ D : ℕ, C < |(labelCount evenBoard s (D : ℝ) : ℝ) - 2 / 3 * (D : ℝ)|) := by
  sorry

/-- Part 3(c), exact criterion. If `J` is finite, then for every `g` one has `b = λ_s a + O(1)` on
both sides if and only if `Γ` is finite. -/
theorem exact_criterion {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) :
    BlocksBounded L J g lam ↔ gamma L lam < ⊤ := by
  sorry

/-- Part 3(c), quantitative sufficiency. For given `h = 2 ^ k` and `λ_+, λ_- > 1` there is one
constant `C'` such that, for every board with both label counts unbounded and `Γ` finite, every
finite `J` and every `g`, all level-`g` blocks satisfy `|b - λ_s a| ≤ C' (1 + g + |J| + Γ)`. -/
theorem exact_criterion_upper (k : ℕ) (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) :
    ∃ C' : ℝ, ∀ (L : Board k), LabelsUnbounded L → gamma L lam < ⊤ →
      ∀ J : JumpSet, J.Finite → ∀ (g : ℕ) (s : Side) (a b : ℕ), SideBlock L J g s a b →
        |(b : ℝ) - lam s * (a : ℝ)| ≤
          C' * (1 + (g : ℝ) + (J.ncard : ℝ) + (gamma L lam).toReal) := by
  sorry

/-- Part 3(c), quantitative necessity. If `J` is finite and `|b - λ_s a| ≤ K₀` for all level-`g`
blocks of both sides, then `Γ ≤ 4 K₀ / (min λ_+ λ_- - 1) + h + 3` with `h = 2 ^ k`. -/
theorem exact_criterion_lower {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) (K₀ : ℝ)
    (hK : ∀ s a b, SideBlock L J g s a b → |(b : ℝ) - lam s * (a : ℝ)| ≤ K₀) :
    gamma L lam ≤
      ENNReal.ofReal (4 * K₀ / (min (lam .plus) (lam .minus) - 1) + 2 ^ k + 3) := by
  sorry

/-- Part 3(c), independence. On a fixed board and for fixed slopes, whether the level-`g` blocks
lie in bounded strips around the two lines depends neither on `g` nor on the finite set `J`. -/
theorem exact_criterion_independent {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (J J' : JumpSet) (hJ : J.Finite) (hJ' : J'.Finite)
    (g g' : ℕ) :
    BlocksBounded L J g lam ↔ BlocksBounded L J' g' lam := by
  sorry

/-- Part 4, sublinear error. If `J` is finite, then for every `g` one has `Q_s(D) = μ_s D + o(D)`
for both signs if and only if `b = λ_s a + o(a)` on both sides. -/
theorem sublinear_error_iff {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) :
    (∀ s, countError L lam s =o[atTop] (fun D : ℕ => (D : ℝ))) ↔ BlocksSublinear L J g lam := by
  sorry

/-- Part 5, forward implication. Let `F` be nondecreasing with `F ≥ 1`, `F(T) = o(T)` and `F(2T) =
O(F(T))`, and let `M(T) = O(F(T))`; `J` may be infinite. If `Q_s(D) = μ_s D + O(F(D))` for both
signs, then for every `g` every row and every column contains a level-`g` block, and `b = λ_s a +
O(F(a))` on both sides. -/
theorem general_error_forward {k : ℕ} (L : Board k) (hL : LabelsUnbounded L) (J : JumpSet)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) (F : ℕ → ℝ) (hF : IsErrorFunction F)
    (hM : (fun T : ℕ => (jumpCount J (T : ℝ) : ℝ)) =O[atTop] F)
    (hQ : ∀ s, countError L lam s =O[atTop] F) :
    MeetsAllLines L J g ∧ BlocksWithin L J g lam F := by
  sorry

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
  sorry

/-- Part 5, example. For `0 < c < 1` the function `F(T) = max(1, T) ^ c` satisfies all conditions
on `F`, and it satisfies the summability condition for every `Λ > 1`. -/
theorem power_error_admissible (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) (Lam : ℝ) (hLam : 1 < Lam) :
    IsErrorFunction (fun T : ℕ => max 1 (T : ℝ) ^ c) ∧
      SumCondition (fun T : ℕ => max 1 (T : ℝ) ^ c) Lam := by
  sorry

/-- Part 5, failure for `F = 1`. The constant function `F = 1` satisfies the conditions of the
forward implication, but the reverse implication fails for it in general: on `evenBoard` with `J`
empty, `g = 0` and `λ_+ = λ_- = 2`, every row and every column contains a level-`0` block and `b =
λ_s a + O(1)` on both sides, while `Q_s(D) = μ_s D + O(1)` fails for both signs. -/
theorem general_error_converse_fails :
    IsErrorFunction (fun _ => 1) ∧
    LabelsUnbounded evenBoard ∧
    (fun T : ℕ => (jumpCount ∅ (T : ℝ) : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) ∧
    MeetsAllLines evenBoard ∅ 0 ∧
    BlocksWithin evenBoard ∅ 0 (fun _ => 2) (fun _ => 1) ∧
    (∀ s, ¬ countError evenBoard (fun _ => 2) s =O[atTop] (fun _ : ℕ => (1 : ℝ))) := by
  sorry

/-- Part 6, slopes. For slopes greater than `1`, `μ_+ = μ_- = h` holds exactly when `λ_+ = λ_- =
(1 + √(1 + 4 h²)) / (2 h)`, where `h = 2 ^ k`. This number is greater than `1`, and on the full
board `Δ(T) = 0` for these slopes and all `T`. -/
theorem full_board_slopes (k : ℕ) :
    (∀ lam : Side → ℝ, (∀ s, 1 < lam s) →
      ((∀ s, mu lam s = 2 ^ k) ↔ ∀ s, lam s = fullSlope k)) ∧
    1 < fullSlope k ∧
    ∀ T : ℕ, discrepancy (fullBoard k) (fun _ => fullSlope k) T = 0 := by
  sorry

/-- Part 6, bounded distance. Let `f` be a nondecreasing function from the natural numbers to
themselves. On the full board, all `J` with `M ≤ f` have cold positions at bounded distance from
the two lines of slope `λ` if and only if `f` is bounded. -/
theorem full_board_bounded_iff (k : ℕ) (f : ℕ → ℕ) (hf : Monotone f) :
    (∀ J : JumpSet, JumpsBelow J f → NearLines k J 0 (fullSlope k)) ↔ ∃ K : ℕ, ∀ R, f R ≤ K := by
  sorry

/-- Part 6, convergence of slopes. Let `f` be a nondecreasing function from the natural numbers to
themselves. On the full board, all `J` with `M ≤ f` have cold positions whose slopes converge to
`λ` if and only if `f(R) = o(R)`. -/
theorem full_board_slopes_iff (k : ℕ) (f : ℕ → ℕ) (hf : Monotone f) :
    (∀ J : JumpSet, JumpsBelow J f → SlopesConverge k J 0 (fullSlope k)) ↔
      (fun R : ℕ => (f R : ℝ)) =o[atTop] (fun R : ℕ => (R : ℝ)) := by
  sorry

/-- Part 6, failure of bounded distance on all levels at once. If the nondecreasing function `f`
is unbounded, then one symmetric `J` with `M ≤ f` has, for every `g`, positions of Grundy value
`g` at unbounded distance from the two lines. -/
theorem full_board_bounded_violation (k : ℕ) (f : ℕ → ℕ) (hf : Monotone f)
    (hu : ¬ ∃ K : ℕ, ∀ R, f R ≤ K) :
    ∃ J : JumpSet, JumpsSymmetric J ∧ JumpsBelow J f ∧
      ∀ g, ¬ NearLines k J g (fullSlope k) := by
  sorry

/-- Part 6, failure of convergence on all levels at once. If the nondecreasing function `f` does
not satisfy `f(R) = o(R)`, then for one symmetric `J` with `M ≤ f` and every `g`, the slopes of
the positions of Grundy value `g` do not converge to `λ`. -/
theorem full_board_slopes_violation (k : ℕ) (f : ℕ → ℕ) (hf : Monotone f)
    (hu : ¬ (fun R : ℕ => (f R : ℝ)) =o[atTop] (fun R : ℕ => (R : ℝ))) :
    ∃ J : JumpSet, JumpsSymmetric J ∧ JumpsBelow J f ∧
      ∀ g, ¬ SlopesConverge k J g (fullSlope k) := by
  sorry

/-- Part 7, decidability. One computable function `decide` takes as input `k`, a finite list `J`
of pairs of positive integers, `g`, and a finite Boolean combination `φ` of linear inequalities
with rational coefficients, written as a word. It answers `true` exactly when the full board with
`h = 2 ^ k` and the jump set listed in `J` has a position `(x, y)` of Grundy value `g` at which
`φ` holds. -/
theorem level_formula_decidable :
    ∃ decide : ℕ × List (ℕ+ × ℕ+) × ℕ × List Token → Bool, Computable decide ∧
      ∀ (k : ℕ) (J : List (ℕ+ × ℕ+)) (g : ℕ) (φ : LinFormula),
        decide (k, J, g, φ.word) = true ↔
          ∃ x y : ℕ, LevelPosition (fullBoard k) {w | w ∈ J} g (x, y) ∧ φ.Holds x y := by
  sorry

/-- Part 8, example. On `halfBoard` (`h = 1`, the diagonal `e` is kept exactly when `e ≤ 0` or `e`
is even), the slopes `λ_+ = 1 + 2 / √3` and `λ_- = √3` are greater than `1` and give `μ_+ = 1/2`,
`μ_- = 1` and `Δ(T) ≤ 1/2` for all `T`. Both label counts of this board are unbounded. -/
theorem half_board_example :
    (∀ s, 1 < halfSlopes s) ∧ LabelsUnbounded halfBoard ∧
    mu halfSlopes .plus = 1 / 2 ∧ mu halfSlopes .minus = 1 ∧
    ∀ T : ℕ, discrepancy halfBoard halfSlopes T ≤ 1 / 2 := by
  sorry

/-! ## 9. The theorem in one statement -/

/-- The whole theorem: the conjunction of its eight parts. Each conjunct is the statement of the
theorem above that proves the part named in the comment, with the same hypotheses. -/
theorem wythoff_strip_theorem :
    -- Part 1
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L) (J : JumpSet)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) (s : Side) (a b : ℕ)
    (hb : SideBlock L J g s a b),
      |(b : ℝ) - lam s * (a : ℝ)| ≤
      forwardConst k lam * (1 + (g : ℝ) + (jumpCount J (b : ℝ) : ℝ) + discrepancy L lam b)) ∧
    -- Part 2
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (g : ℕ) (e : ℤ) (c : Fin (2 ^ k)) (hc : c ∈ L e),
      ∃! B : ℕ × ℕ, Occupies L J g e c B.1 B.2) ∧
    -- Part 3(a)
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ)
    (hQ : ∀ s, countError L lam s =O[atTop] (fun _ : ℕ => (1 : ℝ))),
      BlocksBounded L J g lam) ∧
    -- Part 3(b)
    ((∀ s, mu (fun _ => 2) s = 2 / 3) ∧
    LabelsUnbounded evenBoard ∧
    (∀ s a b, SideBlock evenBoard ∅ 0 s a b → b = 2 * a) ∧
    (∀ s, ∀ C : ℝ, ∃ D : ℕ, C < |(labelCount evenBoard s (D : ℝ) : ℝ) - 2 / 3 * (D : ℝ)|)) ∧
    -- Part 3(c), criterion
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ),
      BlocksBounded L J g lam ↔ gamma L lam < ⊤) ∧
    -- Part 3(c), sufficiency with constants
    (∀ (k : ℕ) (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s),
      ∃ C' : ℝ, ∀ (L : Board k), LabelsUnbounded L → gamma L lam < ⊤ →
      ∀ J : JumpSet, J.Finite → ∀ (g : ℕ) (s : Side) (a b : ℕ), SideBlock L J g s a b →
        |(b : ℝ) - lam s * (a : ℝ)| ≤
          C' * (1 + (g : ℝ) + (J.ncard : ℝ) + (gamma L lam).toReal)) ∧
    -- Part 3(c), necessity with constants
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) (K₀ : ℝ)
    (hK : ∀ s a b, SideBlock L J g s a b → |(b : ℝ) - lam s * (a : ℝ)| ≤ K₀),
      gamma L lam ≤
      ENNReal.ofReal (4 * K₀ / (min (lam .plus) (lam .minus) - 1) + 2 ^ k + 3)) ∧
    -- Part 3(c), independence of `g` and `J`
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (J J' : JumpSet) (hJ : J.Finite) (hJ' : J'.Finite)
    (g g' : ℕ),
      BlocksBounded L J g lam ↔ BlocksBounded L J' g' lam) ∧
    -- Part 4
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L)
    (J : JumpSet) (hJ : J.Finite)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ),
      (∀ s, countError L lam s =o[atTop] (fun D : ℕ => (D : ℝ))) ↔ BlocksSublinear L J g lam) ∧
    -- Part 5, forward implication
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L) (J : JumpSet)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) (F : ℕ → ℝ) (hF : IsErrorFunction F)
    (hM : (fun T : ℕ => (jumpCount J (T : ℝ) : ℝ)) =O[atTop] F)
    (hQ : ∀ s, countError L lam s =O[atTop] F),
      MeetsAllLines L J g ∧ BlocksWithin L J g lam F) ∧
    -- Part 5, reverse implication
    (∀ {k : ℕ} (L : Board k) (hL : LabelsUnbounded L) (J : JumpSet)
    (lam : Side → ℝ) (hlam : ∀ s, 1 < lam s) (g : ℕ) (F : ℕ → ℝ) (hF : IsErrorFunction F)
    (hS : SumCondition F (slopeProduct lam))
    (hM : (fun T : ℕ => (jumpCount J (T : ℝ) : ℝ)) =O[atTop] F)
    (hR : MeetsAllLines L J g) (hb : BlocksWithin L J g lam F) (s : Side),
      countError L lam s =O[atTop] F) ∧
    -- Part 5, the example `max(1, T) ^ c`
    (∀ (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) (Lam : ℝ) (hLam : 1 < Lam),
      IsErrorFunction (fun T : ℕ => max 1 (T : ℝ) ^ c) ∧
      SumCondition (fun T : ℕ => max 1 (T : ℝ) ^ c) Lam) ∧
    -- Part 5, failure for `F = 1`
    (IsErrorFunction (fun _ => 1) ∧
    LabelsUnbounded evenBoard ∧
    (fun T : ℕ => (jumpCount ∅ (T : ℝ) : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) ∧
    MeetsAllLines evenBoard ∅ 0 ∧
    BlocksWithin evenBoard ∅ 0 (fun _ => 2) (fun _ => 1) ∧
    (∀ s, ¬ countError evenBoard (fun _ => 2) s =O[atTop] (fun _ : ℕ => (1 : ℝ)))) ∧
    -- Part 6, slopes
    (∀ (k : ℕ),
      (∀ lam : Side → ℝ, (∀ s, 1 < lam s) →
      ((∀ s, mu lam s = 2 ^ k) ↔ ∀ s, lam s = fullSlope k)) ∧
    1 < fullSlope k ∧
    ∀ T : ℕ, discrepancy (fullBoard k) (fun _ => fullSlope k) T = 0) ∧
    -- Part 6, bounded distance
    (∀ (k : ℕ) (f : ℕ → ℕ) (hf : Monotone f),
      (∀ J : JumpSet, JumpsBelow J f → NearLines k J 0 (fullSlope k)) ↔ ∃ K : ℕ, ∀ R, f R ≤ K) ∧
    -- Part 6, convergence of slopes
    (∀ (k : ℕ) (f : ℕ → ℕ) (hf : Monotone f),
      (∀ J : JumpSet, JumpsBelow J f → SlopesConverge k J 0 (fullSlope k)) ↔
      (fun R : ℕ => (f R : ℝ)) =o[atTop] (fun R : ℕ => (R : ℝ))) ∧
    -- Part 6, failure of bounded distance on all levels
    (∀ (k : ℕ) (f : ℕ → ℕ) (hf : Monotone f)
    (hu : ¬ ∃ K : ℕ, ∀ R, f R ≤ K),
      ∃ J : JumpSet, JumpsSymmetric J ∧ JumpsBelow J f ∧
      ∀ g, ¬ NearLines k J g (fullSlope k)) ∧
    -- Part 6, failure of convergence on all levels
    (∀ (k : ℕ) (f : ℕ → ℕ) (hf : Monotone f)
    (hu : ¬ (fun R : ℕ => (f R : ℝ)) =o[atTop] (fun R : ℕ => (R : ℝ))),
      ∃ J : JumpSet, JumpsSymmetric J ∧ JumpsBelow J f ∧
      ∀ g, ¬ SlopesConverge k J g (fullSlope k)) ∧
    -- Part 7
    (∃ decide : ℕ × List (ℕ+ × ℕ+) × ℕ × List Token → Bool, Computable decide ∧
      ∀ (k : ℕ) (J : List (ℕ+ × ℕ+)) (g : ℕ) (φ : LinFormula),
        decide (k, J, g, φ.word) = true ↔
          ∃ x y : ℕ, LevelPosition (fullBoard k) {w | w ∈ J} g (x, y) ∧ φ.Holds x y) ∧
    -- Part 8
    ((∀ s, 1 < halfSlopes s) ∧ LabelsUnbounded halfBoard ∧
    mu halfSlopes .plus = 1 / 2 ∧ mu halfSlopes .minus = 1 ∧
    ∀ T : ℕ, discrepancy halfBoard halfSlopes T ≤ 1 / 2) := by
  sorry

end BoundedStripsWythoffGamesDeletedDiagonals
