/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import BoundedStripsWythoffGamesDeletedDiagonals.Level
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# The two sides of one level

`SidePoints L J g p lab` describes level `g` of a game when every row and every column of blocks
contains a level-`g` block: `p s` sends the smaller coordinate of a point of side `s` to its larger
coordinate, and more generally a line (row for the plus sign, column for the minus sign) to the line
of the other kind in which its level-`g` block lies. The file proves Lemma 6(b) and a counting
criterion that takes the place of Lemma 6(c), and it translates blocks, sides and label counts into
this language.
-/

@[expose] public section

namespace BoundedStripsWythoffGamesDeletedDiagonals

variable {k : ℕ} {L : Board k} {J : JumpSet} {g : ℕ}

/-- The board as seen from side `s`: the board itself, or its transpose. -/
def sideBoard (L : Board k) : Side → Board k
  | .plus => L
  | .minus => L.transpose

/-- The jump set as seen from side `s`. -/
def sideJumps (J : JumpSet) : Side → JumpSet
  | .plus => J
  | .minus => transposeJumps J

/-- Block values as seen from side `s`. -/
noncomputable def sideValue (L : Board k) (J : JumpSet) : Side → ℕ → ℕ → Fin (2 ^ k) → ℕ
  | .plus => fun i j c => blockValue L J (i, j, c)
  | .minus => fun i j c => blockValue L J (j, i, c)

/-- Lemmas 4 and 5 on either side. -/
theorem sideSystem (L : Board k) (J : JumpSet) (s : Side) :
    BlockSystem (sideBoard L s) (sideJumps J s) (sideValue L J s) := by
  cases s
  · exact blockSystem_blockValue L J
  · exact (blockSystem_blockValue L J).transpose

theorem sideBoard_natCast (L : Board k) (s : Side) (e : ℕ) :
    sideBoard L s (e : ℤ) = L (s.signed e) := by
  cases s <;> rfl

/-- `Q_s` at natural numbers, from side `s`. -/
theorem plusLabels_sideBoard (L : Board k) (s : Side) (D : ℕ) :
    plusLabels (sideBoard L s) D = labelCount L s (D : ℝ) := by
  rw [labelCount_natCast, plusLabels]
  exact Finset.sum_congr rfl fun e _ => by rw [sideBoard_natCast]

theorem side_opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

/-- The pairs of `J` with both entries at most `R` form a finite set. -/
theorem jumps_le_finite (J : JumpSet) (R : ℝ) :
    {w : ℕ+ × ℕ+ | w ∈ J ∧ max ((w.1 : ℕ) : ℝ) ((w.2 : ℕ) : ℝ) ≤ R}.Finite := by
  have h1 : (Set.Iic (Nat.succPNat ⌊R⌋₊)).Finite := by
    refine Set.Finite.of_finite_image (f := fun u : ℕ+ => (u : ℕ))
      ((Set.finite_Iic (⌊R⌋₊ + 1)).subset ?_) (fun _ _ _ _ h => PNat.coe_injective h)
    rintro _ ⟨u, hu, rfl⟩
    exact PNat.coe_le_coe _ _ |>.2 hu
  have h : (Set.Iic (Nat.succPNat ⌊R⌋₊) ×ˢ Set.Iic (Nat.succPNat ⌊R⌋₊)).Finite := h1.prod h1
  refine h.subset ?_
  rintro ⟨u, v⟩ ⟨-, hw⟩
  have h1 := Nat.le_floor ((le_max_left _ _).trans hw)
  have h2 := Nat.le_floor ((le_max_right _ _).trans hw)
  simp only at h1 h2
  constructor <;>
  · simp only [Set.mem_Iic, ← PNat.coe_le_coe, Nat.succPNat_coe, Nat.succ_eq_add_one]
    omega

/-- Transposition keeps the function `M`. -/
theorem jumpCount_transpose (J : JumpSet) (R : ℝ) :
    jumpCount (transposeJumps J) R = jumpCount J R := by
  unfold jumpCount
  rw [← Set.ncard_image_of_injective _ Prod.swap_injective]
  congr 1
  ext ⟨u, v⟩
  simp [transposeJumps]
  tauto

/-- Transposition keeps finiteness and the size of `J`. -/
theorem exists_finset_sideJumps (hJ : J.Finite) (s : Side) :
    ∃ F : Finset (ℕ+ × ℕ+), (F : JumpSet) = sideJumps J s ∧ F.card = J.ncard := by
  cases s
  · exact ⟨hJ.toFinset, hJ.coe_toFinset, (Set.ncard_eq_toFinset_card J hJ).symm⟩
  · have h : transposeJumps J = Prod.swap '' J := by
      ext ⟨u, v⟩
      simp [transposeJumps]
    have hf : (transposeJumps J).Finite := h ▸ hJ.image _
    refine ⟨hf.toFinset, hf.coe_toFinset, ?_⟩
    rw [← Set.ncard_eq_toFinset_card _ hf, h, Set.ncard_image_of_injective _ Prod.swap_injective]

/-- For finite `J`, `M ≤ |J|`. -/
theorem jumpCount_le_ncard (hJ : J.Finite) (R : ℝ) : jumpCount J R ≤ J.ncard :=
  Set.ncard_le_ncard (fun _ h => h.1) hJ

/-- Level `g` as a pair of mutually inverse maps between rows and columns, with labels. -/
structure SidePoints (L : Board k) (J : JumpSet) (g : ℕ) (p : Side → ℕ → ℕ)
    (lab : Side → ℕ → Fin (2 ^ k)) : Prop where
  /-- On each side, line `i` has its level-`g` triple at `p s i` with label `lab s i`. -/
  row : ∀ s, RowMap (sideBoard L s) (sideValue L J s) g (p s) (lab s)
  /-- The two maps are inverse to each other. -/
  inv : ∀ s i, p s.opp (p s i) = i

/-- When every row and every column has a level-`g` block, the level is described by
`SidePoints`. -/
theorem exists_sidePoints (h : MeetsAllLines L J g) : ∃ p lab, SidePoints L J g p lab := by
  have hr : ∀ i, ∃ j c, LevelTriple L J g i j c := fun i => by
    obtain ⟨j, hj⟩ := h.1 i
    exact ⟨j, (levelBlock_iff g i j).1 hj⟩
  have hc : ∀ j, ∃ i c, LevelTriple L J g i j c := fun j => by
    obtain ⟨i, hi⟩ := h.2 j
    exact ⟨i, (levelBlock_iff g i j).1 hi⟩
  choose π γ hπ using hr
  choose ρ δ hρ using hc
  have hsys := blockSystem_blockValue L J
  have hneg : ∀ a b : ℕ, -((a : ℤ) - (b : ℤ)) = (b : ℤ) - (a : ℤ) := fun a b => by ring
  refine ⟨fun | .plus => π | .minus => ρ, fun | .plus => γ | .minus => δ, ⟨?_, ?_⟩⟩
  · rintro (_ | _)
    · exact ⟨fun i => (hπ i).1, fun i => (hπ i).2⟩
    · refine ⟨fun j => ?_, fun j => (hρ j).2⟩
      simp only [sideBoard, Board.transpose, hneg]
      exact (hρ j).1
  · rintro (_ | _) i
    · exact (hsys.col (hρ (π i)).1 (hπ i).1 ((hρ (π i)).2.trans (hπ i).2.symm)).1
    · exact (hsys.row (hπ (ρ i)).1 (hρ i).1 ((hπ (ρ i)).2.trans (hρ i).2.symm)).1

/-- Lemma 6, parts (b) and (c) in one: it is enough that `Q_s` outgrows `M` on both sides. -/
theorem meetsAllLines_of (h : ∀ s : Side, ∀ i : ℕ, ∃ n : ℕ,
      g + (2 ^ k + 1) * i + jumpCount J ((i + n : ℕ) : ℝ) < labelCount L s (n : ℝ)) :
    MeetsAllLines L J g := by
  have key : ∀ (s : Side) (i : ℕ), ∃ (j : ℕ) (c : Fin (2 ^ k)),
      c ∈ sideBoard L s ((j : ℤ) - (i : ℤ)) ∧
      sideValue L J s i j c = g := by
    intro s i
    by_contra hno
    push Not at hno
    obtain ⟨n, hn⟩ := h s i
    have hf := jumps_le_finite (sideJumps J s) ((i + n : ℕ) : ℝ)
    have h1 := plusLabels_le_of_empty_row (sideSystem L J s) (g := g) (i := i) (n := n)
      (JT := hf.toFinset) (fun q hq h1 h2 => hf.mem_toFinset.2
        ⟨hq, max_le (by exact_mod_cast h1) (by exact_mod_cast h2)⟩) hno
    rw [← Set.ncard_eq_toFinset_card _ hf, plusLabels_sideBoard] at h1
    have h2 : {w : ℕ+ × ℕ+ | w ∈ sideJumps J s ∧
        max ((w.1 : ℕ) : ℝ) ((w.2 : ℕ) : ℝ) ≤ ((i + n : ℕ) : ℝ)}.ncard =
        jumpCount J ((i + n : ℕ) : ℝ) := by
      cases s
      · rfl
      · exact jumpCount_transpose J _
    omega
  constructor
  · intro i
    obtain ⟨j, c, h1, h2⟩ := key .plus i
    exact ⟨j, (levelBlock_iff g i j).2 ⟨c, h1, h2⟩⟩
  · intro j
    obtain ⟨i, c, h1, h2⟩ := key .minus j
    refine ⟨i, (levelBlock_iff g i j).2 ⟨c, ?_, h2⟩⟩
    simp only [sideBoard, Board.transpose] at h1
    rwa [show -((i : ℤ) - (j : ℤ)) = (j : ℤ) - (i : ℤ) by ring] at h1

/-- Lemma 6(b): finite jump sets. -/
theorem meetsAllLines_of_finite (hL : LabelsUnbounded L) (hJ : J.Finite) (g : ℕ) :
    MeetsAllLines L J g := by
  refine meetsAllLines_of fun s i => ?_
  obtain ⟨n, hn⟩ := (((hL s).comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_gt_atTop (g + (2 ^ k + 1) * i + J.ncard))).exists
  exact ⟨n, lt_of_le_of_lt (Nat.add_le_add_left (jumpCount_le_ncard hJ _) _) hn⟩

variable {p : Side → ℕ → ℕ} {lab : Side → ℕ → Fin (2 ^ k)}

/-- The level-`g` blocks of side `s` are the pairs `(a, p s a)` with `a ≤ p s a`. -/
theorem SidePoints.sideBlock_iff (hP : SidePoints L J g p lab) (s : Side) (a b : ℕ) :
    SideBlock L J g s a b ↔ a ≤ p s a ∧ b = p s a := by
  have key : (∃ c, c ∈ sideBoard L s ((b : ℤ) - (a : ℤ)) ∧ sideValue L J s a b c = g) ↔
      b = p s a := by
    constructor
    · rintro ⟨c, h1, h2⟩
      exact ((hP.row s).eq_of (sideSystem L J s) h1 h2).1
    · rintro rfl
      exact ⟨lab s a, (hP.row s).mem a, (hP.row s).val a⟩
  have h : SideBlock L J g s a b ↔ a ≤ b ∧ b = p s a := by
    rw [← key]
    cases s
    · simp only [SideBlock, levelBlock_iff, LevelTriple, sideBoard, sideValue]
    · simp only [SideBlock, levelBlock_iff, LevelTriple, sideBoard, sideValue, Board.transpose,
        neg_sub]
  rw [h]
  constructor
  · rintro ⟨h1, rfl⟩
    exact ⟨h1, rfl⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨h1, rfl⟩

theorem SidePoints.inj (hP : SidePoints L J g p lab) (s : Side) {i i' : ℕ}
    (h : p s i = p s i') : i = i' := by
  rw [← hP.inv s i, h, hP.inv]

/-- The number of points of side `s` with larger coordinate below `t`: the function `P_s` of
Section 4, at natural numbers. -/
def farCount (p : ℕ → ℕ) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun i => i ≤ p i ∧ p i < t)).card

/-- Lemma 12 (complementarity), at natural numbers. -/
theorem SidePoints.complement (hP : SidePoints L J g p lab) (s : Side) (t : ℕ) :
    t ≤ pointCount (p s) t + farCount (p s.opp) t ∧
      pointCount (p s) t + farCount (p s.opp) t ≤ t + 2 ^ k := by
  classical
  have hfar : farCount (p s.opp) t = ((Finset.range t).filter (fun i => p s i ≤ i)).card := by
    unfold farCount
    refine Finset.card_bij' (fun j _ => p s.opp j) (fun i _ => p s i) ?_ ?_ ?_ ?_
    · intro j hj
      have h := hP.inv s.opp j
      rw [side_opp_opp] at h
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      rw [h]
      exact ⟨hj.2.2, hj.2.1⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      rw [hP.inv]
      omega
    · intro j _
      have h := hP.inv s.opp j
      rwa [side_opp_opp] at h
    · intro i _
      exact hP.inv s i
  have hunion : (Finset.range t).filter (fun i => i ≤ p s i) ∪
      (Finset.range t).filter (fun i => p s i ≤ i) = Finset.range t := by
    rw [← Finset.filter_or]
    exact Finset.filter_true_of_mem fun i _ => le_total _ _
  have hinter : ((Finset.range t).filter (fun i => i ≤ p s i) ∩
      (Finset.range t).filter (fun i => p s i ≤ i)).card ≤ 2 ^ k := by
    refine (card_le_of_rel (t := (Finset.univ : Finset (Fin (2 ^ k)))) (fun i c => lab s i = c)
        (fun i _ => ⟨_, Finset.mem_univ _, rfl⟩) ?_).trans_eq (by simp)
    intro a ha b hb c h h'
    simp only [Finset.mem_inter, Finset.mem_filter] at ha hb
    exact (hP.row s).label_inj (sideSystem L J s) (by omega) (h.trans h'.symm)
  have h := Finset.card_union_add_card_inter ((Finset.range t).filter (fun i => i ≤ p s i))
    ((Finset.range t).filter (fun i => p s i ≤ i))
  rw [hunion, Finset.card_range] at h
  rw [hfar, pointCount]
  omega

end BoundedStripsWythoffGamesDeletedDiagonals
