/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Defs
public import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluating a formula from its word

A word of tokens is evaluated with a stack of truth values. The coefficients are cleared of
denominators, and the inequality is compared in natural numbers, so that the evaluation is
primitive recursive. The file also defines the numbers that enter the bound for the search in part 7.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals

/-- An inequality as it occurs in a token: strict or not, and three fractions. -/
abbrev Atom : Type := Bool × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ)

/-- The coefficient of `x` after multiplication with the three denominators. -/
def Atom.A (t : Atom) : ℤ := t.2.1.1 * (t.2.2.1.2 * t.2.2.2.2 : ℕ)

/-- The coefficient of `y` after multiplication with the three denominators. -/
def Atom.B (t : Atom) : ℤ := t.2.2.1.1 * (t.2.1.2 * t.2.2.2.2 : ℕ)

/-- The right-hand side after multiplication with the three denominators. -/
def Atom.C (t : Atom) : ℤ := t.2.2.2.1 * (t.2.1.2 * t.2.2.1.2 : ℕ)

/-- The truth of the inequality with integer coefficients at `(x, y)`. -/
def Atom.True (t : Atom) (x y : ℕ) : Prop :=
  (t.1 = true ∧ t.A * x + t.B * y < t.C) ∨ (t.1 = false ∧ t.A * x + t.B * y ≤ t.C)

/-- `num / den` is the rational number that `ratCode` encodes. -/
theorem ratCode_eq (q : ℚ) : q = ((ratCode q).1 : ℚ) / ((ratCode q).2 : ℚ) :=
  (Rat.num_div_den q).symm

/-- Clearing denominators in one inequality. -/
theorem clear_denominators (a b c : ℚ) (x y : ℕ) (s : Bool) :
    ∃ m : ℚ, 0 < m ∧
      ((Atom.A (s, ratCode a, ratCode b, ratCode c) * x +
        Atom.B (s, ratCode a, ratCode b, ratCode c) * y : ℤ) : ℚ) = m * (a * x + b * y) ∧
      ((Atom.C (s, ratCode a, ratCode b, ratCode c) : ℤ) : ℚ) = m * c := by
  have ha : (0 : ℚ) < a.den := by exact_mod_cast a.den_pos
  have hb : (0 : ℚ) < b.den := by exact_mod_cast b.den_pos
  have hc : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
  have ea : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
  have eb : (b.num : ℚ) = b * b.den := (Rat.mul_den_eq_num b).symm
  have ec : (c.num : ℚ) = c * c.den := (Rat.mul_den_eq_num c).symm
  refine ⟨a.den * b.den * c.den, by positivity, ?_, ?_⟩
  · simp only [Atom.A, Atom.B, ratCode]
    push_cast
    rw [ea, eb]
    ring
  · simp only [Atom.C, ratCode]
    push_cast
    rw [ec]
    ring

theorem holds_le_iff (a b c : ℚ) (x y : ℕ) :
    (LinFormula.le a b c).Holds x y ↔ Atom.True (false, ratCode a, ratCode b, ratCode c) x y := by
  obtain ⟨m, hm, h1, h2⟩ := clear_denominators a b c x y false
  have h3 : Atom.True (false, ratCode a, ratCode b, ratCode c) x y ↔
      Atom.A (false, ratCode a, ratCode b, ratCode c) * x +
        Atom.B (false, ratCode a, ratCode b, ratCode c) * y ≤
      Atom.C (false, ratCode a, ratCode b, ratCode c) := by simp [Atom.True]
  rw [h3, ← Int.cast_le (R := ℚ), h1, h2, mul_le_mul_iff_right₀ hm]
  rfl

theorem holds_lt_iff (a b c : ℚ) (x y : ℕ) :
    (LinFormula.lt a b c).Holds x y ↔ Atom.True (true, ratCode a, ratCode b, ratCode c) x y := by
  obtain ⟨m, hm, h1, h2⟩ := clear_denominators a b c x y true
  have h3 : Atom.True (true, ratCode a, ratCode b, ratCode c) x y ↔
      Atom.A (true, ratCode a, ratCode b, ratCode c) * x +
        Atom.B (true, ratCode a, ratCode b, ratCode c) * y <
      Atom.C (true, ratCode a, ratCode b, ratCode c) := by simp [Atom.True]
  rw [h3, ← Int.cast_lt (R := ℚ), h1, h2, mul_lt_mul_iff_right₀ hm]
  rfl

open Classical in
/-- One step of the evaluation: an inequality pushes its truth value, a connective replaces its
arguments on the stack by its value. -/
noncomputable def evalStep (x y : ℕ) (st : List Bool) (tok : Token) : List Bool :=
  Sum.casesOn tok (fun t => decide (Atom.True t x y) :: st) fun i =>
    if i = 0 then (!st.headI) :: st.tail
    else if i = 1 then (st.tail.headI && st.headI) :: st.tail.tail
    else (st.tail.headI || st.headI) :: st.tail.tail

/-- The truth value computed from a word. -/
noncomputable def evalWord (w : List Token) (x y : ℕ) : Bool := (w.foldl (evalStep x y) []).headI

open Classical in
/-- Evaluating the word of a formula pushes the truth value of the formula. -/
theorem foldl_word (φ : LinFormula) (x y : ℕ) (st : List Bool) :
    φ.word.foldl (evalStep x y) st = decide (φ.Holds x y) :: st := by
  induction φ generalizing st with
  | le a b c =>
    simp only [LinFormula.word, List.foldl_cons, List.foldl_nil, evalStep]
    congr 1
    exact decide_eq_decide.2 (holds_le_iff a b c x y).symm
  | lt a b c =>
    simp only [LinFormula.word, List.foldl_cons, List.foldl_nil, evalStep]
    congr 1
    exact decide_eq_decide.2 (holds_lt_iff a b c x y).symm
  | not φ ih =>
    simp only [LinFormula.word, List.foldl_append, ih, evalStep,
      List.foldl_cons, List.foldl_nil]
    by_cases h : φ.Holds x y <;> simp [LinFormula.Holds, h]
  | and φ ψ ih₁ ih₂ =>
    simp only [LinFormula.word, List.foldl_append, ih₁, ih₂, evalStep,
      List.foldl_cons, List.foldl_nil]
    by_cases h : φ.Holds x y <;> by_cases h' : ψ.Holds x y <;> simp [LinFormula.Holds, h, h']
  | or φ ψ ih₁ ih₂ =>
    simp only [LinFormula.word, List.foldl_append, ih₁, ih₂, evalStep,
      List.foldl_cons, List.foldl_nil]
    by_cases h : φ.Holds x y <;> by_cases h' : ψ.Holds x y <;> simp [LinFormula.Holds, h, h']

theorem evalWord_word (φ : LinFormula) (x y : ℕ) :
    evalWord φ.word x y = true ↔ φ.Holds x y := by
  classical
  unfold evalWord
  rw [foldl_word]
  simp

/-! ### Primitive recursion -/

/-- Integers are coded by `n ↦ 2 n` and `-(n + 1) ↦ 2 n + 1`. -/
theorem primrec_toNat : Primrec fun z : ℤ => z.toNat := by
  refine (Primrec.ite (PrimrecRel.comp Primrec.eq
    (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0))
    (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0)).of_eq fun z => ?_
  cases z with
  | ofNat n =>
    have h : Encodable.encode (Int.ofNat n) = 2 * n := rfl
    rw [h, ite_eq_left (by omega)]
    simp
  | negSucc n =>
    have h : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl
    rw [h, ite_eq_right (by omega)]
    rfl

theorem primrec_neg_toNat : Primrec fun z : ℤ => (-z).toNat := by
  refine (Primrec.ite (PrimrecRel.comp Primrec.eq
    (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0))
    (Primrec.const 0)
    (Primrec.succ.comp (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)))).of_eq fun z => ?_
  cases z with
  | ofNat n =>
    have h : Encodable.encode (Int.ofNat n) = 2 * n := rfl
    rw [h, ite_eq_left (by omega)]
    simp
  | negSucc n =>
    have h : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl
    rw [h, ite_eq_right (by omega), Int.neg_negSucc]
    simp only [Nat.succ_eq_add_one, Int.toNat_natCast]
    omega

theorem primrec_natAbs : Primrec fun z : ℤ => z.natAbs :=
  (Primrec.nat_add.comp primrec_toNat primrec_neg_toNat).of_eq fun z => by omega

/-- The side of the inequality `a x + b y ≤ c` that collects the positive parts of `a` and `b` and
the negative part of `c`, or, with `f` and `f'` exchanged, the other side. Here `f` and `f'` are the
positive and the negative part of an integer. -/
def Atom.half (f f' : ℤ → ℕ) (t : Atom) (x y : ℕ) : ℕ :=
  f t.2.1.1 * (t.2.2.1.2 * t.2.2.2.2) * x + f t.2.2.1.1 * (t.2.1.2 * t.2.2.2.2) * y +
    f' t.2.2.2.1 * (t.2.1.2 * t.2.2.1.2)

/-- The inequality with integer coefficients as an inequality of natural numbers. -/
theorem Atom.half_sub (t : Atom) (x y : ℕ) :
    ((t.half (fun z => z.toNat) (fun z => (-z).toNat) x y : ℕ) : ℤ) -
      (t.half (fun z => (-z).toNat) (fun z => z.toNat) x y : ℕ) = t.A * x + t.B * y - t.C := by
  obtain ⟨s, ⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩⟩ := t
  simp only [Atom.half, Atom.A, Atom.B, Atom.C]
  have ha : (a.toNat : ℤ) - ((-a).toNat : ℤ) = a := by omega
  have hb : (b.toNat : ℤ) - ((-b).toNat : ℤ) = b := by omega
  have hc : (c.toNat : ℤ) - ((-c).toNat : ℤ) = c := by omega
  push_cast
  linear_combination (b' * c' * x : ℤ) * ha + (a' * c' * y : ℤ) * hb - (a' * b' : ℤ) * hc

theorem primrec_half {f f' : ℤ → ℕ} (hf : Primrec f) (hf' : Primrec f') :
    Primrec fun q : Atom × ℕ × ℕ => q.1.half f f' q.2.1 q.2.2 := by
  have ha : Primrec fun q : Atom × ℕ × ℕ => q.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hbc : Primrec fun q : Atom × ℕ × ℕ => q.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec fun q : Atom × ℕ × ℕ => q.1.2.2.1 := Primrec.fst.comp hbc
  have hc : Primrec fun q : Atom × ℕ × ℕ => q.1.2.2.2 := Primrec.snd.comp hbc
  have hx : Primrec fun q : Atom × ℕ × ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
  have hy : Primrec fun q : Atom × ℕ × ℕ => q.2.2 := Primrec.snd.comp Primrec.snd
  have hmul {u v : Atom × ℕ × ℕ → ℕ} (hu : Primrec u) (hv : Primrec v) :
      Primrec fun q => u q * v q := Primrec.nat_mul.comp hu hv
  have hadd {u v : Atom × ℕ × ℕ → ℕ} (hu : Primrec u) (hv : Primrec v) :
      Primrec fun q => u q + v q := Primrec.nat_add.comp hu hv
  have hd {u : Atom × ℕ × ℕ → ℤ × ℕ} (hu : Primrec u) : Primrec fun q => (u q).2 :=
    Primrec.snd.comp hu
  have hn {e : ℤ → ℕ} (he : Primrec e) {u : Atom × ℕ × ℕ → ℤ × ℕ} (hu : Primrec u) :
      Primrec fun q => e (u q).1 := he.comp (Primrec.fst.comp hu)
  exact hadd (hadd (hmul (hmul (hn hf ha) (hmul (hd hb) (hd hc))) hx)
    (hmul (hmul (hn hf hb) (hmul (hd ha) (hd hc))) hy))
    (hmul (hn hf' hc) (hmul (hd ha) (hd hb)))

theorem primrecPred_atomTrue : PrimrecPred fun q : Atom × ℕ × ℕ => q.1.True q.2.1 q.2.2 := by
  have h1 := primrec_half primrec_toNat primrec_neg_toNat
  have h2 := primrec_half primrec_neg_toNat primrec_toNat
  have hs : Primrec fun q : Atom × ℕ × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  refine PrimrecPred.of_eq (((PrimrecRel.comp Primrec.eq hs (Primrec.const true)).and
    (PrimrecRel.comp Primrec.nat_lt h1 h2)).or
    ((PrimrecRel.comp Primrec.eq hs (Primrec.const false)).and
    (PrimrecRel.comp Primrec.nat_le h1 h2))) fun q => ?_
  have h := q.1.half_sub q.2.1 q.2.2
  unfold Atom.True
  refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_)
  · constructor <;> intro h' <;> omega
  · constructor <;> intro h' <;> omega

theorem primrec_evalStep : Primrec₂ fun (p : ℕ × ℕ) (q : List Bool × Token) =>
    evalStep p.1 p.2 q.1 q.2 := by
  classical
  have hst : Primrec fun z : (ℕ × ℕ) × List Bool × Token => z.2.1 :=
    Primrec.fst.comp Primrec.snd
  have htok : Primrec fun z : (ℕ × ℕ) × List Bool × Token => z.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hatom : Primrec₂ fun (z : (ℕ × ℕ) × List Bool × Token) (t : Atom) =>
      decide (t.True z.1.1 z.1.2) :: z.2.1 := by
    have h1 : PrimrecPred fun u : ((ℕ × ℕ) × List Bool × Token) × Atom =>
        u.2.True u.1.1.1 u.1.1.2 :=
      primrecPred_atomTrue.comp (Primrec.snd.pair (Primrec.fst.comp Primrec.fst))
    exact Primrec.list_cons.comp h1.decide (hst.comp Primrec.fst)
  have hconn : Primrec₂ fun (z : (ℕ × ℕ) × List Bool × Token) (i : Fin 3) =>
      if i = 0 then (!z.2.1.headI) :: z.2.1.tail
      else if i = 1 then (z.2.1.tail.headI && z.2.1.headI) :: z.2.1.tail.tail
      else (z.2.1.tail.headI || z.2.1.headI) :: z.2.1.tail.tail := by
    have hs : Primrec fun u : ((ℕ × ℕ) × List Bool × Token) × Fin 3 => u.1.2.1 :=
      hst.comp Primrec.fst
    have hh1 := Primrec.list_headI.comp hs
    have ht1 := Primrec.list_tail.comp hs
    have hh2 := Primrec.list_headI.comp ht1
    have ht2 := Primrec.list_tail.comp ht1
    exact Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 0))
      (Primrec.list_cons.comp (Primrec.not.comp hh1) ht1)
      (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 1))
        (Primrec.list_cons.comp (Primrec.and.comp hh2 hh1) ht2)
        (Primrec.list_cons.comp (Primrec.or.comp hh2 hh1) ht2))
  exact Primrec.sumCasesOn htok hatom hconn

theorem primrec_evalWord : Primrec₂ fun (w : List Token) (p : ℕ × ℕ) => evalWord w p.1 p.2 := by
  have h : Primrec₂ fun (a : List Token × ℕ × ℕ) (q : List Bool × Token) =>
      evalStep a.2.1 a.2.2 q.1 q.2 :=
    primrec_evalStep.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact Primrec.list_headI.comp (Primrec.list_foldl Primrec.fst (Primrec.const []) h)

/-! ### The numbers in the search bound -/

/-- `|A| + |B|` for the integer coefficients of an inequality. -/
def Atom.size (t : Atom) : ℕ :=
  t.2.1.1.natAbs * (t.2.2.1.2 * t.2.2.2.2) + t.2.2.1.1.natAbs * (t.2.1.2 * t.2.2.2.2)

/-- `|C|` for the integer right-hand side of an inequality. -/
def Atom.off (t : Atom) : ℕ := t.2.2.2.1.natAbs * (t.2.1.2 * t.2.2.1.2)

theorem Atom.size_eq (t : Atom) : t.size = t.A.natAbs + t.B.natAbs := by
  simp only [Atom.size, Atom.A, Atom.B, Int.natAbs_mul, Int.natAbs_natCast]

theorem Atom.off_eq (t : Atom) : t.off = t.C.natAbs := by
  simp only [Atom.off, Atom.C, Int.natAbs_mul, Int.natAbs_natCast]

/-- The threshold of one letter: beyond it an inequality has its eventual truth value. The number
`c` bounds the deviation of the positions from the line. -/
def tokenBound (h c : ℕ) (tok : Token) : ℕ :=
  Sum.casesOn tok (fun t => h * Atom.size t * (Atom.size t * c + Atom.off t)) fun _ => 0

/-- The threshold of a word, the sum over its letters. -/
def wordBound (h c : ℕ) (w : List Token) : ℕ := (w.map (tokenBound h c)).sum

theorem primrec_tokenBound : Primrec₂ fun (a : ℕ × ℕ) (tok : Token) => tokenBound a.1 a.2 tok := by
  have hsize : Primrec Atom.size := by
    have ha : Primrec fun t : Atom => t.2.1 := Primrec.fst.comp Primrec.snd
    have hb : Primrec fun t : Atom => t.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hc : Primrec fun t : Atom => t.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp (primrec_natAbs.comp (Primrec.fst.comp ha))
        (Primrec.nat_mul.comp (Primrec.snd.comp hb) (Primrec.snd.comp hc)))
      (Primrec.nat_mul.comp (primrec_natAbs.comp (Primrec.fst.comp hb))
        (Primrec.nat_mul.comp (Primrec.snd.comp ha) (Primrec.snd.comp hc)))
  have hoff : Primrec Atom.off := by
    have ha : Primrec fun t : Atom => t.2.1 := Primrec.fst.comp Primrec.snd
    have hb : Primrec fun t : Atom => t.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hc : Primrec fun t : Atom => t.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    exact Primrec.nat_mul.comp (primrec_natAbs.comp (Primrec.fst.comp hc))
      (Primrec.nat_mul.comp (Primrec.snd.comp ha) (Primrec.snd.comp hb))
  have hatom : Primrec₂ fun (z : (ℕ × ℕ) × Token) (t : Atom) =>
      z.1.1 * t.size * (t.size * z.1.2 + t.off) := by
    have hs : Primrec fun u : ((ℕ × ℕ) × Token) × Atom => u.2.size := hsize.comp Primrec.snd
    have ho : Primrec fun u : ((ℕ × ℕ) × Token) × Atom => u.2.off := hoff.comp Primrec.snd
    have h1 : Primrec fun u : ((ℕ × ℕ) × Token) × Atom => u.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have h2 : Primrec fun u : ((ℕ × ℕ) × Token) × Atom => u.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    exact Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 hs)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hs h2) ho)
  exact Primrec.sumCasesOn Primrec.snd hatom (Primrec.const 0).to₂

theorem primrec_wordBound : Primrec₂ fun (a : ℕ × ℕ) (w : List Token) => wordBound a.1 a.2 w := by
  have h : Primrec₂ fun (z : (ℕ × ℕ) × List Token) (q : Token × ℕ) =>
      tokenBound z.1.1 z.1.2 q.1 + q.2 :=
    Primrec.nat_add.comp
      (primrec_tokenBound.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr Primrec.snd (Primrec.const 0) h).of_eq fun z => ?_
  unfold wordBound
  induction z.2 with
  | nil => rfl
  | cons t l ih => simp [ih]

end BoundedStripsWythoffGamesDeletedDiagonals
