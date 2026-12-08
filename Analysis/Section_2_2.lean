import Mathlib.Tactic
import Analysis.Section_2_1

/-!
# Analysis I, Section 2.2: Addition

This file is a translation of Section 2.2 of Analysis I to Lean 4.  All numbering refers to the
original text.

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Definition of addition and order for the "Chapter 2" natural numbers, {name}`Chapter2.Nat`.
- Establishment of basic properties of addition and order.

Note: at the end of this chapter, the {name}`Chapter2.Nat` class will be deprecated in favor of the
standard Mathlib class {name}`_root_.Nat`, or {lean}`ℕ`.  However, we will develop the properties of
{name}`Chapter2.Nat` "by hand" for pedagogical purposes.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their
tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter2

/-- Definition 2.2.1. (Addition of natural numbers).
    Compare with Mathlib's {name}`Nat.add` -/
abbrev Nat.add (n m : Nat) : Nat := Nat.recurse (fun _ sum ↦ sum++) m n

/-- This instance allows for the {kw (of := «term_+_»)}`+` notation to be used for natural number
    addition. -/
instance Nat.instAdd : Add Nat where add := add

/-- Compare with Mathlib's {name}`Nat.zero_add`. -/
@[simp]
theorem Nat.zero_add (m: Nat) : 0 + m = m := recurse_zero (fun _ sum ↦ sum++) _

/-- Compare with Mathlib's {name}`Nat.succ_add`. -/
theorem Nat.succ_add (n m: Nat) : n++ + m = (n+m)++ := by rfl

/-- Compare with Mathlib's {name}`Nat.one_add`. -/
theorem Nat.one_add (m:Nat) : 1 + m = m++ := by
  rw [show 1 = 0++ from rfl, succ_add, zero_add]

theorem Nat.two_add (m:Nat) : 2 + m = (m++)++ := by
  rw [show 2 = 1++ from rfl, succ_add, one_add]

example : (2:Nat) + 3 = 5 := by
  rw [Nat.two_add, show 3++=4 from rfl, show 4++=5 from rfl]

-- The sum of two natural numbers is again a natural number.
#check (fun (n m:Nat) ↦ n + m)

/-- Lemma 2.2.2 ({lean}`n + 0 = n`). Compare with Mathlib's {name}`Nat.add_zero`. -/
@[simp]
lemma Nat.add_zero (n:Nat) : n + 0 = n := by
  -- This proof is written to follow the structure of the original text.
  revert n; apply induction
  . exact zero_add 0
  intro n ih
  calc
    (n++) + 0 = (n + 0)++ := by rfl
    _ = n++ := by rw [ih]

/-- Lemma 2.2.3 ({lean}`n+(m++) = (n+m)++`). Compare with Mathlib's {name}`Nat.add_succ`. -/
lemma Nat.add_succ (n m:Nat) : n + (m++) = (n + m)++ := by
  -- this proof is written to follow the structure of the original text.
  revert n; apply induction
  . rw [zero_add, zero_add]
  intro n ih
  rw [succ_add, ih]
  rw [succ_add]


/-- {lean}`n++ = n + 1` (Why?). Compare with Mathlib's {name}`Nat.succ_eq_add_one` -/
theorem Nat.succ_eq_add_one (n:Nat) : n++ = n + 1 := by
  -- [Exercise solution]
  rw [show (1:Nat) = 0++ from rfl, add_succ, add_zero]

/-- Proposition 2.2.4 (Addition is commutative). Compare with Mathlib's {name}`Nat.add_comm` -/
theorem Nat.add_comm (n m:Nat) : n + m = m + n := by
  -- this proof is written to follow the structure of the original text.
  revert n; apply induction
  . rw [zero_add, add_zero]
  intro n ih
  rw [succ_add]
  rw [add_succ, ih]

/-- Proposition 2.2.5 (Addition is associative) / Exercise 2.2.1
    Compare with Mathlib's {name}`Nat.add_assoc`. -/
theorem Nat.add_assoc (a b c:Nat) : (a + b) + c = a + (b + c) := by
  -- [Exercise solution]
  revert a; apply induction
  . rw [zero_add, zero_add]
  intro a ih
  rw [succ_add, succ_add, succ_add, ih]

/-- Proposition 2.2.6 (Cancellation law).
    Compare with Mathlib's {name}`Nat.add_left_cancel`. -/
theorem Nat.add_left_cancel (a b c:Nat) (habc: a + b = a + c) : b = c := by
  -- This proof is written to follow the structure of the original text.
  revert a; apply induction
  . intro hbc
    rwa [zero_add, zero_add] at hbc
  intro a ih hbc
  rw [succ_add, succ_add] at hbc
  replace hbc := succ_cancel hbc
  exact ih hbc


/-- (Not from textbook) {name}`Nat` can be given the structure of a commutative additive monoid.
    This permits tactics such as {tactic}`abel` to apply to the Chapter 2 natural numbers. -/
instance Nat.addCommMonoid : AddCommMonoid Nat where
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  nsmul := nsmulRec

/-- This illustration of the {tactic}`abel` tactic is not from the
    textbook. -/
example (a b c d:Nat) : (a+b)+(c+0+d) = (b+c)+(d+a) := by abel

/-- Definition 2.2.7 (Positive natural numbers). -/
def Nat.IsPos (n:Nat) : Prop := n ≠ 0

theorem Nat.isPos_iff (n:Nat) : n.IsPos ↔ n ≠ 0 := by rfl

/-- Proposition 2.2.8 (positive plus natural number is positive).
    Compare with Mathlib's {name}`Nat.add_pos_left`. -/
theorem Nat.add_pos_left {a:Nat} (b:Nat) (ha: a.IsPos) : (a + b).IsPos := by
  -- This proof is written to follow the structure of the original text.
  revert b; apply induction
  . rwa [add_zero]
  intro b hab
  rw [add_succ]
  have : (a+b)++ ≠ 0 := succ_ne _
  exact this

/-- Compare with Mathlib's {name}`Nat.add_pos_right`.

This theorem is a consequence of the previous theorem and {name}`add_comm`, and {tactic}`grind` can
automatically discover such proofs. -/
theorem Nat.add_pos_right {a:Nat} (b:Nat) (ha: a.IsPos) : (b + a).IsPos := by
  grind [add_comm, add_pos_left]

/-- Corollary 2.2.9 (if sum vanishes, then summands vanish).
    Compare with Mathlib's {name}`Nat.add_eq_zero`. -/
theorem Nat.add_eq_zero (a b:Nat) (hab: a + b = 0) : a = 0 ∧ b = 0 := by
  -- This proof is written to follow the structure of the original text.
  by_contra h
  simp only [not_and_or, ←ne_eq] at h
  obtain ha | hb := h
  . rw [← isPos_iff] at ha
    observe : (a + b).IsPos
    contradiction
  rw [← isPos_iff] at hb
  observe : (a + b).IsPos
  contradiction

/-
The API in `Tools/ExistsUnique.Lean`, and the method `existsUnique_of_exists_of_unique` in
particular, may be useful for the next problem.  Also, the `obtain` tactic is
useful for extracting witnesses from existential statements; for instance, `obtain ⟨ x, hx ⟩ := h`
extracts a witness `x` and a proof `hx : P x` of the property from a hypothesis `h : ∃ x, P x`.
-/

#check existsUnique_of_exists_of_unique

/-- Lemma 2.2.10 (unique predecessor) / Exercise 2.2.2 -/
lemma Nat.uniq_succ_eq (a:Nat) (ha: a.IsPos) : ∃! b, b++ = a := by
  -- [Exercise solution]
  apply existsUnique_of_exists_of_unique
  . cases a with
    | zero => contradiction
    | succ b => exact ⟨b, rfl⟩
  intro b₁ b₂ h₁ h₂
  apply succ_cancel
  rw [h₁, h₂]

/-- Definition 2.2.11 (Ordering of the natural numbers).
    This defines the {kw! (of := «term_≤_»)}`≤` notation on the natural numbers. -/
instance Nat.instLE : LE Nat where
  le n m := ∃ a:Nat, m = n + a

/-- Definition 2.2.11 (Ordering of the natural numbers).
    This defines the {kw (of := «term_<_»)}`<` notation on the natural numbers. -/
instance Nat.instLT : LT Nat where
  lt n m := n ≤ m ∧ n ≠ m

/-- Compare with Mathlib's {name}`le_iff_exists_add`. -/
lemma Nat.le_iff (n m:Nat) : n ≤ m ↔ ∃ a:Nat, m = n + a := by rfl

lemma Nat.lt_iff (n m:Nat) : n < m ↔ (∃ a:Nat, m = n + a) ∧ n ≠ m := by rfl

/-- Compare with Mathlib's {name}`ge_iff_le`. -/
@[symm]
lemma Nat.ge_iff_le (n m:Nat) : n ≥ m ↔ m ≤ n := by rfl

/-- Compare with Mathlib's {name}`gt_iff_lt`. -/
@[symm]
lemma Nat.gt_iff_lt (n m:Nat) : n > m ↔ m < n := by rfl

/-- Compare with Mathlib's {name}`Nat.le_of_lt`. -/
lemma Nat.le_of_lt {n m:Nat} (hnm: n < m) : n ≤ m := hnm.1

/-- Compare with Mathlib's {name}`Nat.le_iff_lt_or_eq`. -/
lemma Nat.le_iff_lt_or_eq (n m:Nat) : n ≤ m ↔ n < m ∨ n = m := by
  rw [Nat.le_iff, Nat.lt_iff]
  by_cases h : n = m
  . simp [h]
    use 0
    rw [add_zero]
  simp [h]

example : (8:Nat) > 5 := by
  rw [Nat.gt_iff_lt, Nat.lt_iff]
  constructor
  . have : (8:Nat) = 5 + 3 := by rfl
    rw [this]
    use 3
  decide

/-- Compare with Mathlib's {name}`Nat.lt_succ_self`. -/
theorem Nat.succ_gt_self (n:Nat) : n++ > n := by
  -- [Exercise solution]
  rw [gt_iff_lt, lt_iff]
  constructor
  . use 1
    exact succ_eq_add_one n
  intro h
  have h1 : n + 0 = n + 1 := by
    rw [add_zero, ← succ_eq_add_one]
    exact h
  have h2 : (0:Nat) = 1 := add_left_cancel n 0 1 h1
  exact succ_ne 0 h2.symm

/-- Proposition 2.2.12 (Basic properties of order for natural numbers) / Exercise 2.2.3

(a) (Order is reflexive). Compare with Mathlib's {name}`Nat.le_refl`. -/
theorem Nat.ge_refl (a:Nat) : a ≥ a := by
  -- [Exercise solution]
  rw [ge_iff_le, le_iff]
  use 0
  rw [add_zero]

@[refl]
theorem Nat.le_refl (a:Nat) : a ≤ a := a.ge_refl

/-- The refl tag allows for the {tactic}`rfl` tactic to work for inequalities. -/
example (a b:Nat): a+b ≥ a+b := by rfl

/-- (b) (Order is transitive).  The {tactic}`obtain` tactic will be useful here.
    Compare with Mathlib's {name}`Nat.le_trans`. -/
theorem Nat.ge_trans {a b c:Nat} (hab: a ≥ b) (hbc: b ≥ c) : a ≥ c := by
  -- [Exercise solution]
  rw [ge_iff_le, le_iff] at *
  obtain ⟨d₁, hd₁⟩ := hab
  obtain ⟨d₂, hd₂⟩ := hbc
  use d₂ + d₁
  rw [hd₁, hd₂, add_assoc]

theorem Nat.le_trans {a b c:Nat} (hab: a ≤ b) (hbc: b ≤ c) : a ≤ c := Nat.ge_trans hbc hab

/-- (c) (Order is anti-symmetric). Compare with Mathlib's {name}`Nat.le_antisymm`. -/
theorem Nat.ge_antisymm {a b:Nat} (hab: a ≥ b) (hba: b ≥ a) : a = b := by
  -- [Exercise solution]
  rw [ge_iff_le, le_iff] at *
  obtain ⟨d₁, hd₁⟩ := hab
  obtain ⟨d₂, hd₂⟩ := hba
  have h : a + 0 = a + (d₂ + d₁) := by
    rw [add_zero, ← add_assoc, ← hd₂, ← hd₁]
  have hd : d₂ + d₁ = 0 := (add_left_cancel a 0 (d₂ + d₁) h).symm
  have ⟨hd₂_zero, _⟩ := add_eq_zero d₂ d₁ hd
  rw [hd₂, hd₂_zero, add_zero]

/-- (d) (Addition preserves order, ≥).  Compare with Mathlib's {name}`Nat.add_le_add_right`. -/
theorem Nat.add_ge_add_right (a b c:Nat) : a ≥ b ↔ a + c ≥ b + c := by
  -- [Exercise solution]
  rw [ge_iff_le, ge_iff_le, le_iff, le_iff]
  constructor
  . intro ⟨d, hd⟩
    use d
    rw [hd]
    abel
  intro ⟨d, hd⟩
  use d
  apply add_left_cancel c
  calc
    c + a = a + c := add_comm c a
    _ = b + c + d := hd
    _ = c + (b + d) := by abel

/-- (d) (Addition preserves order, ≥).  Compare with Mathlib's {name}`Nat.add_le_add_left`.  -/
theorem Nat.add_ge_add_left (a b c:Nat) : a ≥ b ↔ c + a ≥ c + b := by
  simp only [add_comm]
  exact add_ge_add_right _ _ _

/-- (d) (Addition preserves order, ≤).  Compare with Mathlib's {name}`Nat.add_le_add_right`.  -/
theorem Nat.add_le_add_right (a b c:Nat) : a ≤ b ↔ a + c ≤ b + c := add_ge_add_right _ _ _

/-- (d) (Addition preserves order, ≤).  Compare with Mathlib's {name}`Nat.add_le_add_left`.  -/
theorem Nat.add_le_add_left (a b c:Nat) : a ≤ b ↔ c + a ≤ c + b := add_ge_add_left _ _ _

/-- (e) a < b iff a++ ≤ b.  Compare with Mathlib's {name}`Nat.succ_le_iff`. -/
theorem Nat.lt_iff_succ_le (a b:Nat) : a < b ↔ a++ ≤ b := by
  -- [Exercise solution]
  rw [lt_iff, le_iff]
  constructor
  . intro ⟨⟨d, hd⟩, hne⟩
    have hd_pos : d.IsPos := by
      intro h
      rw [h, add_zero] at hd
      exact hne hd.symm
    obtain ⟨e, he, _⟩ := uniq_succ_eq d hd_pos
    use e
    rw [hd, ← he, add_succ, succ_add]
  intro ⟨d, hd⟩
  constructor
  . use (d++)
    rw [hd, add_succ, succ_add]
  intro h
  rw [h] at hd
  have h1 : b + 0 = b + d++ := by
    rw [add_zero, add_succ, ← succ_add]
    exact hd
  have h2 : (0:Nat) = d++ := add_left_cancel b 0 (d++) h1
  exact succ_ne d h2.symm

/-- (f) a < b if and only if b = a + d for positive d. -/
theorem Nat.lt_iff_add_pos (a b:Nat) : a < b ↔ ∃ d:Nat, d.IsPos ∧ b = a + d := by
  -- [Exercise solution]
  rw [lt_iff]
  constructor
  . intro ⟨⟨d, hd⟩, hne⟩
    refine ⟨d, ?_, hd⟩
    intro h
    rw [h, add_zero] at hd
    exact hne hd.symm
  intro ⟨d, hd_pos, hd⟩
  constructor
  . exact ⟨d, hd⟩
  intro h
  rw [h] at hd
  have h1 : b + 0 = b + d := by
    rw [add_zero]
    exact hd
  have h2 : (0:Nat) = d := add_left_cancel b 0 d h1
  exact hd_pos h2.symm

/-- If a < b then a ̸= b, -/
theorem Nat.ne_of_lt (a b:Nat) : a < b → a ≠ b := by
  intro h; exact h.2

/-- if a > b then a ̸= b. -/
theorem Nat.ne_of_gt (a b:Nat) : a > b → a ≠ b := by
  intro h; exact h.2.symm

/-- If a > b and a < b then contradiction -/
theorem Nat.not_lt_of_gt (a b:Nat) : a < b ∧ a > b → False := by
  intro h
  have := (ge_antisymm (le_of_lt h.1) (le_of_lt h.2)).symm
  have := ne_of_lt _ _ h.1
  contradiction

theorem Nat.not_lt_self {a: Nat} (h : a < a) : False := by
  apply not_lt_of_gt a a
  simp [h]

theorem Nat.lt_of_le_of_lt {a b c : Nat} (hab: a ≤ b) (hbc: b < c) : a < c := by
  rw [lt_iff_add_pos] at *
  rw [le_iff] at hab
  obtain ⟨d, hd⟩ := hab
  obtain ⟨e, he1, he2⟩ := hbc
  use d + e; constructor
  . exact add_pos_right d he1
  . rw [he2, hd, add_assoc]

/-- This lemma was a {lit}`why?` statement from Proposition 2.2.13,
but is more broadly useful, so is extracted here. -/
theorem Nat.zero_le (a:Nat) : 0 ≤ a := by
  -- [Exercise solution]
  rw [le_iff]
  use a
  rw [zero_add]

/-- Proposition 2.2.13 (Trichotomy of order for natural numbers) / Exercise 2.2.4
    Compare with Mathlib's {name}`trichotomous`.  Parts of this theorem have been placed
    in the preceding Lean theorems. -/
theorem Nat.trichotomous (a b:Nat) : a < b ∨ a = b ∨ a > b := by
  -- This proof is written to follow the structure of the original text.
  revert a; apply induction
  . observe why : 0 ≤ b
    rw [le_iff_lt_or_eq] at why
    tauto
  intro a ih
  obtain case1 | case2 | case3 := ih
  . rw [lt_iff_succ_le] at case1
    rw [le_iff_lt_or_eq] at case1
    tauto
  . have why : a++ > b := by
      -- [Exercise solution]
      rw [← case2]
      exact succ_gt_self a
    tauto
  have why : a++ > b := by
    -- [Exercise solution]
    rw [gt_iff_lt] at case3 ⊢
    exact lt_of_le_of_lt (le_of_lt case3) (succ_gt_self a)
  tauto

/--
  (Not from textbook) Establish the decidability of this order computably.  The portion of the proof
  involving decidability has been provided; the remaining sorries involve claims about the natural
  numbers.  One could also have established this result by the {tactic}`classical` tactic followed
  by {syntax tactic}`exact Classical.decRel _`, but this would make this definition (as well as some
  instances below) noncomputable.

  Compare with Mathlib's {name}`Nat.decLe`.
-/
def Nat.decLe : (a b : Nat) → Decidable (a ≤ b)
  | 0, b => by
    apply isTrue
    -- [Exercise solution]
    exact zero_le b
  | k++, b => by
    cases decLe k b with
    | isTrue hle =>
      cases decEq k b with
      | isTrue h =>
        apply isFalse
        -- [Exercise solution]
        intro h'
        rw [← h, ← lt_iff_succ_le] at h'
        exact not_lt_self h'
      | isFalse h =>
        apply isTrue
        -- [Exercise solution]
        rw [← lt_iff_succ_le]
        exact ⟨hle, h⟩
    | isFalse h =>
      apply isFalse
      -- [Exercise solution]
      intro h'
      apply h
      rw [← lt_iff_succ_le] at h'
      exact le_of_lt h'

instance Nat.decidableRel : DecidableRel (· ≤ · : Nat → Nat → Prop) := Nat.decLe

/-- (Not from textbook) {name}`Nat` has the structure of a linear ordering. This allows for tactics
such as {tactic}`order` and {tactic}`calc` to be applicable to the Chapter 2 natural numbers. -/
instance Nat.instLinearOrder : LinearOrder Nat where
  le_refl := ge_refl
  le_trans a b c hab hbc := ge_trans hbc hab
  lt_iff_le_not_ge a b := by
    constructor
    . intro h; refine ⟨ le_of_lt h, ?_ ⟩
      by_contra h'
      exact not_lt_self (lt_of_le_of_lt h' h)
    rintro ⟨ h1, h2 ⟩
    rw [lt_iff, ←le_iff]; refine ⟨ h1, ?_ ⟩
    by_contra h
    subst h
    contradiction
  le_antisymm a b hab hba := ge_antisymm hba hab
  le_total a b := by
    obtain h | rfl | h := trichotomous a b
    . left; exact le_of_lt h
    . simp [ge_refl]
    . right; exact le_of_lt h
  toDecidableLE := decidableRel

/-- This illustration of the {tactic}`order` tactic is not from the
    textbook. -/
example (a b c d:Nat) (hab: a ≤ b) (hbc: b ≤ c) (hcd: c ≤ d)
        (hda: d ≤ a) : a = c := by order

/-- An illustration of the {tactic}`calc` tactic with {kw! (of := «term_≤_»)}`≤`/
    {kw (of :=«term_<_»)}`<`. -/
example (a b c d e:Nat) (hab: a ≤ b) (hbc: b < c) (hcd: c ≤ d)
        (hde: d ≤ e) : a + 0 < e := by
  calc
    a + 0 = a := by simp
        _ ≤ b := hab
        _ < c := hbc
        _ ≤ d := hcd
        _ ≤ e := hde

/-- (Not from textbook) {name}`Nat` has the structure of an ordered monoid. This allows for tactics
    such as {tactic}`gcongr` to be applicable to the Chapter 2 natural numbers. -/
instance Nat.isOrderedAddMonoid : IsOrderedAddMonoid Nat where
  add_le_add_left a b hab c := (Nat.add_le_add_right a b c).mp hab

/-- This illustration of the {tactic}`gcongr` tactic is not from the
    textbook. -/
example (a b c d e:Nat) (hab: a ≤ b) (hbc: b < c) (hde: d < e) :
  a + d ≤ c + e := by
  gcongr
  order

/-- Proposition 2.2.14 (Strong principle of induction) / Exercise 2.2.5
    Compare with Mathlib's {name}`Nat.strong_induction_on`.
-/
theorem Nat.strong_induction {m₀:Nat} {P: Nat → Prop}
  (hind: ∀ m, m ≥ m₀ → (∀ m', m₀ ≤ m' ∧ m' < m → P m') → P m) :
    ∀ m, m ≥ m₀ → P m := by
  -- [Exercise solution]
  suffices h : ∀ n, ∀ m', m₀ ≤ m' ∧ m' < n → P m' by
    intro m hm
    exact h (m++) m ⟨hm, succ_gt_self m⟩
  apply induction
  . intro m' ⟨_, hlt⟩
    have := zero_le m'
    order
  intro n ih m' ⟨hm₀, hlt⟩
  rw [lt_iff_succ_le, succ_eq_add_one, succ_eq_add_one, ← add_le_add_right] at hlt
  rw [le_iff_lt_or_eq] at hlt
  obtain hlt' | rfl := hlt
  . exact ih m' ⟨hm₀, hlt'⟩
  exact hind m' hm₀ ih

/-- Exercise 2.2.6 (backwards induction)
    Compare with Mathlib's {name}`Nat.decreasingInduction`. -/
theorem Nat.backwards_induction {n:Nat} {P: Nat → Prop}
  (hind: ∀ m, P (m++) → P m) (hn: P n) :
    ∀ m, m ≤ n → P m := by
  -- [Exercise solution]
  revert n; apply induction
  . intro h0 m hm
    have h0m : 0 ≤ m := zero_le m
    have hm0 : m = 0 := ge_antisymm h0m hm
    rwa [hm0]
  intro n ih hn' m hm
  rw [le_iff_lt_or_eq] at hm
  obtain hlt | rfl := hm
  . rw [lt_iff_succ_le] at hlt
    have hle : m ≤ n := by
      rw [le_iff] at hlt ⊢
      obtain ⟨d, hd⟩ := hlt
      use d
      rw [succ_add] at hd
      exact succ_cancel hd
    exact ih (hind n hn') m hle
  exact hn'

theorem Nat.backwards_induction1 {n:Nat} {P: Nat → Prop}
  (hind: ∀ m, P (m++) → P m) (hn: P n) :
    ∀ m, m ≤ n → P m := by
  intro m hm
  rw [le_iff] at hm
  obtain ⟨d, rfl⟩ := hm          -- replaces `n` with `m + d`, so `hn : P (m + d)`
  revert hn; revert d; apply induction
  . intro h0
    rwa [add_zero] at h0         -- base case d = 0 (i.e. m = n)
  intro d ih hsucc
  rw [add_succ] at hsucc         -- P (m + d++) becomes P ((m + d)++)
  exact ih (hind (m + d) hsucc)  -- step down to P (m + d), then apply ih

theorem Nat.strong_induction1 {m₀:Nat} {P: Nat → Prop}
  (hind: ∀ m, m ≥ m₀ → (∀ m', m₀ ≤ m' ∧ m' < m → P m') → P m) :
    ∀ m, m ≥ m₀ → P m := by
  intro m hm
  by_contra hnot
  -- Infinite descent: R(k) := "there is a counterexample in [m₀, k)"
  have hstep : ∀ k, (∃ m', m₀ ≤ m' ∧ m' < k++ ∧ ¬ P m') → (∃ m', m₀ ≤ m' ∧ m' < k ∧ ¬ P m') := by
    intro k ⟨m', hm₀, hlt, hnp⟩
    rw [lt_iff_succ_le, succ_eq_add_one, succ_eq_add_one, ← add_le_add_right] at hlt
    rw [le_iff_lt_or_eq] at hlt
    obtain hlt' | rfl := hlt
    . exact ⟨m', hm₀, hlt', hnp⟩
    by_contra hall
    push Not at hall
    exact hnp (hind m' hm₀ (fun m'' ⟨h1, h2⟩ ↦ hall m'' h1 h2))
  have hstart : ∃ m', m₀ ≤ m' ∧ m' < m++ ∧ ¬ P m' := ⟨m, hm, succ_gt_self m, hnot⟩
  obtain ⟨m', _, hlt, _⟩ := backwards_induction1
    (P := fun k ↦ ∃ m', m₀ ≤ m' ∧ m' < k ∧ ¬ P m') hstep hstart 0 (zero_le (m++))
  have := zero_le m'
  order

/-- Exercise 2.2.7 (induction from a starting point)
    Compare with Mathlib's {name}`Nat.le_induction`. -/
theorem Nat.induction_from {n:Nat} {P: Nat → Prop} (hind: ∀ m, P m → P (m++)) :
    P n → ∀ m, m ≥ n → P m := by
  -- [Exercise solution]
  intro hn m hm
  rw [ge_iff_le, le_iff] at hm
  obtain ⟨d, rfl⟩ := hm
  revert d; apply induction
  . rwa [add_zero]
  intro d ih
  rw [add_succ]
  exact hind (n + d) ih

end Chapter2
