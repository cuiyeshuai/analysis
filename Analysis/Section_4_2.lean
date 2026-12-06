import Mathlib.Tactic
import Mathlib.Algebra.Group.MinimalAxioms

set_option doc.verso.suggestions false

/-!
# Analysis I, Section 4.2

This file is a translation of Section 4.2 of Analysis I to Lean 4.
All numbering refers to the original text.

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Definition of the "Section 4.2" rationals, `Section_4_2.Rat`, as formal quotients `a // b` of
  integers `a b:ℤ`, up to equivalence.  (This is a quotient of a scaffolding type
  `Section_4_2.PreRat`, which consists of formal quotients without any equivalence imposed.)

- Field operations and order on these rationals, as well as an embedding of {lean}`ℕ` and {lean}`ℤ`.

- Equivalence with the Mathlib rationals {name}`_root_.Rat` (or {lean}`ℚ`), which we will use going forward.

Note: here (and in the sequel) we use Mathlib's natural numbers {lean}`ℕ` and integers {lean}`ℤ` rather than
the Chapter 2 natural numbers and Section 4.1 integers.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Section_4_2

structure PreRat where
  numerator : ℤ
  denominator : ℤ
  nonzero : denominator ≠ 0

/-- Exercise 4.2.1 -/
instance PreRat.instSetoid : Setoid PreRat where
  r a b := a.numerator * b.denominator = b.numerator * a.denominator
  iseqv := {
    refl := by
      -- [Exercise solution]
      intro a
      rfl
    symm := by
      -- [Exercise solution]
      intro a b h
      exact h.symm
    trans := by
      -- [Exercise solution]
      intro a b c hab hbc
      apply mul_right_cancel₀ b.nonzero
      calc
        a.numerator * c.denominator * b.denominator
          = a.numerator * b.denominator * c.denominator := by ring
        _ = b.numerator * a.denominator * c.denominator := by rw [hab]
        _ = b.numerator * c.denominator * a.denominator := by ring
        _ = c.numerator * b.denominator * a.denominator := by rw [hbc]
        _ = c.numerator * a.denominator * b.denominator := by ring
    }

@[simp]
theorem PreRat.eq (a b c d:ℤ) (hb: b ≠ 0) (hd: d ≠ 0) :
    (⟨ a,b,hb ⟩: PreRat) ≈ ⟨ c,d,hd ⟩ ↔ a * d = c * b := by rfl

abbrev Rat := Quotient PreRat.instSetoid

/-- We give division a "junk" value of 0//1 if the denominator is zero -/
abbrev Rat.formalDiv (a b:ℤ) : Rat :=
  Quotient.mk PreRat.instSetoid (if h:b ≠ 0 then ⟨ a,b,h ⟩ else ⟨ 0, 1, by decide ⟩)

infix:100 " // " => Rat.formalDiv

/-- Definition 4.2.1 (Rationals, equality) -/
theorem Rat.eq (a c:ℤ) {b d:ℤ} (hb: b ≠ 0) (hd: d ≠ 0): a // b = c // d ↔ a * d = c * b := by
  simp [formalDiv, hb, hd, Quotient.eq, PreRat.instSetoid]

/-- Definition 4.2.1 (Rationals, existence of a representation) -/
theorem Rat.eq_diff (n:Rat) : ∃ a b, b ≠ 0 ∧ n = a // b := by
  apply Quotient.ind _ n; intro ⟨ a, b, h ⟩
  refine ⟨ a, b, h, ?_ ⟩
  simp [formalDiv, h]

/--
  Decidability of equality. Hint: modify the proof of {lean}`DecidableEq Int` from the previous
  section. However, because formal division handles the case of zero denominator separately, it
  may be more convenient to avoid that operation and work directly with the {name}`Quotient` API.

-/
instance Rat.decidableEq : DecidableEq Rat := by
  -- [Exercise solution]
  intro a b
  have : ∀ (n : PreRat) (m : PreRat),
      Decidable (Quotient.mk PreRat.instSetoid n = Quotient.mk PreRat.instSetoid m) := by
    intro ⟨ a, b, hb ⟩ ⟨ c, d, hd ⟩
    rw [Quotient.eq]
    exact decEq (a * d) (c * b)
  exact Quotient.recOnSubsingleton₂ a b this

/-- Lemma 4.2.3 (Addition well-defined) -/
instance Rat.add_inst : Add Rat where
  add := Quotient.lift₂ (fun ⟨ a, b, h1 ⟩ ⟨ c, d, h2 ⟩ ↦ (a*d+b*c) // (b*d)) (by
    intro ⟨ a, b, h1 ⟩ ⟨ c, d, h2 ⟩ ⟨ a', b', h1' ⟩ ⟨ c', d', h2' ⟩ h3 h4
    simp_all [Quotient.eq]
    linear_combination d * d' * h3 + b * b' * h4
  )

/-- Definition 4.2.2 (Addition of rationals) -/
theorem Rat.add_eq (a c:ℤ) {b d:ℤ} (hb: b ≠ 0) (hd: d ≠ 0) :
    (a // b) + (c // d) = (a*d + b*c) // (b*d) := by
  simp only [formalDiv, hb, hd, ne_eq, not_false_eq_true, ↓reduceDIte]; rfl

/-- Lemma 4.2.3 (Multiplication well-defined) -/
instance Rat.mul_inst : Mul Rat where
  mul := Quotient.lift₂ (fun ⟨ a, b, h1 ⟩ ⟨ c, d, h2 ⟩ ↦ (a*c) // (b*d)) (by
    -- [Exercise solution]
    intro ⟨ a, b, h1 ⟩ ⟨ c, d, h2 ⟩ ⟨ a', b', h1' ⟩ ⟨ c', d', h2' ⟩ h3 h4
    have h12 : b * d ≠ 0 := Int.mul_ne_zero h1 h2
    have h12' : b' * d' ≠ 0 := Int.mul_ne_zero h1' h2'
    rw [PreRat.eq] at h3 h4
    dsimp only
    rw [Rat.eq _ _ h12 h12']
    calc
      a * c * (b' * d') = (a * b') * (c * d') := by ring
      _ = (a' * b) * (c' * d) := by rw [h3, h4]
      _ = a' * c' * (b * d) := by ring)

/-- Definition 4.2.2 (Multiplication of rationals) -/
theorem Rat.mul_eq (a c:ℤ) {b d:ℤ} (hb: b ≠ 0) (hd: d ≠ 0) :
    (a // b) * (c // d) = (a*c) // (b*d) := by
  simp only [formalDiv, hb, hd, ne_eq, not_false_eq_true, ↓reduceDIte]; rfl

/-- Lemma 4.2.3 (Negation well-defined) -/
instance Rat.neg_inst : Neg Rat where
  neg := Quotient.lift (fun ⟨ a, b, h1 ⟩ ↦ (-a) // b) (by
    -- [Exercise solution]
    intro ⟨ a, b, h1 ⟩ ⟨ a', b', h1' ⟩ h
    rw [PreRat.eq] at h
    dsimp only
    rw [Rat.eq _ _ h1 h1']
    linarith)

/-- Definition 4.2.2 (Negation of rationals) -/
theorem Rat.neg_eq (a:ℤ) {b:ℤ} (hb: b ≠ 0) : - (a // b) = (-a) // b := by
  convert Quotient.lift_mk _ _ _ <;> simp [hb]

/-- Embedding the integers in the rationals -/
instance Rat.instIntCast : IntCast Rat where
  intCast a := a // 1

instance Rat.instNatCast : NatCast Rat where
  natCast n := (n:ℤ) // 1

instance Rat.instOfNat {n:ℕ} : OfNat Rat n where
  ofNat := (n:ℤ) // 1

theorem Rat.coe_Int_eq (a:ℤ) : (a:Rat) = a // 1 := rfl

theorem Rat.coe_Nat_eq (n:ℕ) : (n:Rat) = n // 1 := rfl

theorem Rat.of_Nat_eq (n:ℕ) : (ofNat(n):Rat) = (ofNat(n):Nat) // 1 := rfl

/-- natCast distributes over successor -/
theorem Rat.natCast_succ (n: ℕ) : ((n + 1: ℕ): Rat) = (n: Rat) + 1 := by
  -- [Exercise solution]
  change ((n + 1 : ℕ) : ℤ) // 1 = ((n : ℤ) // 1) + ((1 : ℤ) // 1)
  rw [add_eq _ _ (by decide) (by decide), eq _ _ (by decide) (by decide)]
  push_cast
  ring

/-- intCast distributes over addition -/
lemma Rat.intCast_add (a b:ℤ) : (a:Rat) + (b:Rat) = (a+b:ℤ) := by
  -- [Exercise solution]
  rw [coe_Int_eq, coe_Int_eq, coe_Int_eq, add_eq _ _ (by decide) (by decide)]
  rw [eq _ _ (by decide) (by decide)]
  ring

/-- intCast distributes over multiplication -/
lemma Rat.intCast_mul (a b:ℤ) : (a:Rat) * (b:Rat) = (a*b:ℤ) := by
  -- [Exercise solution]
  rw [coe_Int_eq, coe_Int_eq, coe_Int_eq, mul_eq _ _ (by decide) (by decide)]
  rw [eq _ _ (by decide) (by decide)]
  ring

/-- intCast commutes with negation -/
lemma Rat.intCast_neg (a:ℤ) : - (a:Rat) = (-a:ℤ) := rfl

theorem Rat.coe_Int_inj : Function.Injective (fun n:ℤ ↦ (n:Rat)) := by
  -- [Exercise solution]
  intro a b h
  dsimp only at h
  rw [coe_Int_eq, coe_Int_eq, eq _ _ (by decide) (by decide)] at h
  linarith

/--
  Whereas the book leaves the inverse of 0 undefined, it is more convenient in Lean to assign a
  "junk" value to this inverse; we arbitrarily choose this junk value to be 0.
-/
instance Rat.instInv : Inv Rat where
  inv := Quotient.lift (fun ⟨ a, b, h1 ⟩ ↦ b // a) (by
    -- [Exercise solution]
    intro ⟨ a, b, h1 ⟩ ⟨ a', b', h1' ⟩ h
    rw [PreRat.eq] at h
    dsimp only
    by_cases ha : a = 0
    · have ha' : a' = 0 := by
        have hzero : 0 = a' * b := by rwa [ha, zero_mul] at h
        exact (Int.mul_eq_zero.mp hzero.symm).resolve_right h1
      simp [formalDiv, ha, ha']
    · have ha' : a' ≠ 0 := by
        intro hzero
        have hzero' : a * b' = 0 := by rwa [hzero, zero_mul] at h
        exact ha ((Int.mul_eq_zero.mp hzero').resolve_right h1')
      rw [Rat.eq _ _ ha ha']
      linarith
)

lemma Rat.inv_eq (a:ℤ) {b:ℤ} (hb: b ≠ 0) : (a // b)⁻¹ = b // a := by
  convert Quotient.lift_mk _ _ _ <;> simp [hb]

@[simp]
theorem Rat.inv_zero : (0:Rat)⁻¹ = 0 := rfl

/-- Proposition 4.2.4 (laws of algebra, additive group) / Exercise 4.2.3 -/
instance Rat.addGroup_inst : AddGroup Rat :=
AddGroup.ofLeftAxioms (by
  -- this proof is written to follow the structure of the original text.
  intro x y z
  obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
  obtain ⟨ c, d, hd, rfl ⟩ := eq_diff y
  obtain ⟨ e, f, hf, rfl ⟩ := eq_diff z
  have hbd : b*d ≠ 0 := Int.mul_ne_zero hb hd     -- can also use `observe hbd : b*d ≠ 0` here
  have hdf : d*f ≠ 0 := Int.mul_ne_zero hd hf     -- can also use `observe hdf : d*f ≠ 0` here
  have hbdf : b*d*f ≠ 0 := Int.mul_ne_zero hbd hf -- can also use `observe hbdf : b*d*f ≠ 0` here
  rw [add_eq _ _ hb hd, add_eq _ _ hbd hf, add_eq _ _ hd hf,
      add_eq _ _ hb hdf, ←mul_assoc b, eq _ _ hbdf hbdf]
  ring
)
 (by
  -- [Exercise solution]
  intro x
  obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
  change (0 : ℤ) // 1 + (a // b) = a // b
  rw [add_eq _ _ (by decide) hb, eq _ _ (Int.mul_ne_zero (by decide) hb) hb]
  ring)
 (by
  -- [Exercise solution]
  intro x
  obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
  change -(a // b) + (a // b) = (0 : ℤ) // 1
  rw [neg_eq _ hb, add_eq _ _ hb hb, eq _ _ (Int.mul_ne_zero hb hb) (by decide)]
  ring)

/-- Proposition 4.2.4 (laws of algebra, additive commutative group) / Exercise 4.2.3 -/
instance Rat.instAddCommGroup : AddCommGroup Rat where
  add_comm := by
    -- [Exercise solution]
    intro x y
    obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
    obtain ⟨ c, d, hd, rfl ⟩ := eq_diff y
    rw [add_eq _ _ hb hd, add_eq _ _ hd hb,
        eq _ _ (Int.mul_ne_zero hb hd) (Int.mul_ne_zero hd hb)]
    ring

/-- Proposition 4.2.4 (laws of algebra, commutative monoid) / Exercise 4.2.3 -/
instance Rat.instCommMonoid : CommMonoid Rat where
  mul_comm := by
    -- [Exercise solution]
    intro x y
    obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
    obtain ⟨ c, d, hd, rfl ⟩ := eq_diff y
    rw [mul_eq _ _ hb hd, mul_eq _ _ hd hb,
        eq _ _ (Int.mul_ne_zero hb hd) (Int.mul_ne_zero hd hb)]
    ring
  mul_assoc := by
    -- [Exercise solution]
    intro x y z
    obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
    obtain ⟨ c, d, hd, rfl ⟩ := eq_diff y
    obtain ⟨ e, f, hf, rfl ⟩ := eq_diff z
    have hbd : b * d ≠ 0 := Int.mul_ne_zero hb hd
    have hdf : d * f ≠ 0 := Int.mul_ne_zero hd hf
    rw [mul_eq _ _ hb hd, mul_eq _ _ hbd hf, mul_eq _ _ hd hf, mul_eq _ _ hb hdf,
        eq _ _ (Int.mul_ne_zero hbd hf) (Int.mul_ne_zero hb hdf)]
    ring
  one_mul := by
    -- [Exercise solution]
    intro x
    obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
    change (1 : ℤ) // 1 * (a // b) = a // b
    rw [mul_eq _ _ (by decide) hb, eq _ _ (Int.mul_ne_zero (by decide) hb) hb]
    ring
  mul_one := by
    -- [Exercise solution]
    intro x
    obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
    change (a // b) * ((1 : ℤ) // 1) = a // b
    rw [mul_eq _ _ hb (by decide), eq _ _ (Int.mul_ne_zero hb (by decide)) hb]
    ring

/-- Proposition 4.2.4 (laws of algebra, commutative ring) / Exercise 4.2.3 -/
instance Rat.instCommRing : CommRing Rat where
  left_distrib := by
    -- [Exercise solution]
    intro x y z
    obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
    obtain ⟨ c, d, hd, rfl ⟩ := eq_diff y
    obtain ⟨ e, f, hf, rfl ⟩ := eq_diff z
    have hdf : d * f ≠ 0 := Int.mul_ne_zero hd hf
    have hbd : b * d ≠ 0 := Int.mul_ne_zero hb hd
    have hbf : b * f ≠ 0 := Int.mul_ne_zero hb hf
    rw [add_eq _ _ hd hf, mul_eq _ _ hb hdf, mul_eq _ _ hb hd, mul_eq _ _ hb hf,
        add_eq _ _ hbd hbf, eq _ _ (Int.mul_ne_zero hb hdf) (Int.mul_ne_zero hbd hbf)]
    ring
  right_distrib := by
    -- [Exercise solution]
    intro x y z
    obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
    obtain ⟨ c, d, hd, rfl ⟩ := eq_diff y
    obtain ⟨ e, f, hf, rfl ⟩ := eq_diff z
    have hbd : b * d ≠ 0 := Int.mul_ne_zero hb hd
    have hbf : b * f ≠ 0 := Int.mul_ne_zero hb hf
    have hdf : d * f ≠ 0 := Int.mul_ne_zero hd hf
    rw [add_eq _ _ hb hd, mul_eq _ _ hbd hf, mul_eq _ _ hb hf, mul_eq _ _ hd hf,
        add_eq _ _ hbf hdf, eq _ _ (Int.mul_ne_zero hbd hf) (Int.mul_ne_zero hbf hdf)]
    ring
  zero_mul := by
    -- [Exercise solution]
    intro x
    obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
    change (0 : ℤ) // 1 * (a // b) = (0 : ℤ) // 1
    rw [mul_eq _ _ (by decide) hb, eq _ _ (Int.mul_ne_zero (by decide) hb) (by decide)]
    ring
  mul_zero := by
    -- [Exercise solution]
    intro x
    obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
    change (a // b) * ((0 : ℤ) // 1) = (0 : ℤ) // 1
    rw [mul_eq _ _ hb (by decide), eq _ _ (Int.mul_ne_zero hb (by decide)) (by decide)]
    ring
  mul_assoc := by
    -- [Exercise solution]
    exact Rat.instCommMonoid.mul_assoc
  -- Usually CommRing will generate a natCast instance and a proof for this.
  -- However, we are using a custom natCast for which `natCast_succ` cannot
  -- be proven automatically by `rfl`. Luckily we have proven it already.
  natCast_succ := natCast_succ

instance Rat.instRatCast : RatCast Rat where
  ratCast q := q.num // q.den

theorem Rat.ratCast_inj : Function.Injective (fun n:ℚ ↦ (n:Rat)) := by
  -- [Exercise solution]
  intro p q h
  dsimp only at h
  have hp : (p.den : ℤ) ≠ 0 := by simp [p.den_nz]
  have hq : (q.den : ℤ) ≠ 0 := by simp [q.den_nz]
  change p.num // (p.den : ℤ) = q.num // (q.den : ℤ) at h
  rw [eq _ _ hp hq] at h
  qify at h
  rw [← _root_.Rat.num_div_den p, ← _root_.Rat.num_div_den q, div_eq_div_iff] <;>
    simp [h]

theorem Rat.coe_Rat_eq (a:ℤ) {b:ℤ} (hb: b ≠ 0) : (a/b:ℚ) = a // b := by
  set q := (a/b:ℚ)
  set num :ℤ := q.num
  set den :ℤ := (q.den:ℤ)
  have hden : den ≠ 0 := by simp [den, q.den_nz]
  change num // den = a // b
  rw [eq _ _ hden hb]
  qify
  have hq : num / den = q := Rat.num_div_den q
  rwa [div_eq_div_iff] at hq <;> simp [hden, hb]

/-- Default definition of division -/
instance Rat.instDivInvMonoid : DivInvMonoid Rat where

theorem Rat.div_eq (q r:Rat) : q/r = q * r⁻¹ := by rfl

/-- Proposition 4.2.4 (laws of algebra, field) / Exercise 4.2.3 -/
instance Rat.instField : Field Rat where
  exists_pair_ne := by
    -- [Exercise solution]
    use 0, 1
    change ¬ ((0 : ℤ) // 1 = (1 : ℤ) // 1)
    rw [eq _ _ (by decide) (by decide)]
    decide
  mul_inv_cancel := by
    -- [Exercise solution]
    intro x hx
    obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
    have ha : a ≠ 0 := by
      intro hzero
      apply hx
      subst hzero
      change (0 : ℤ) // b = (0 : ℤ) // 1
      rw [eq _ _ hb (by decide)]
      ring
    change (a // b) * (a // b)⁻¹ = (1 : ℤ) // 1
    rw [inv_eq _ hb, mul_eq _ _ hb ha, eq _ _ (Int.mul_ne_zero hb ha) (by decide)]
    ring
  inv_zero := rfl
  ratCast_def := by
    intro q
    set num := q.num
    set den := q.den
    have hden : (den:ℤ) ≠ 0 := by simp [den, q.den_nz]
    rw [← Rat.num_div_den q]
    convert coe_Rat_eq _ hden
    rw [coe_Int_eq, coe_Nat_eq, div_eq, inv_eq, mul_eq, eq] <;> simp [num, den, q.den_nz]
  qsmul := _
  nnqsmul := _

example : (3//4) / (5//6) = 9 // 10 := by
  -- [Exercise solution]
  rw [Rat.div_eq, Rat.inv_eq _ (by decide), Rat.mul_eq _ _ (by decide) (by decide),
      Rat.eq _ _ (by decide) (by decide)]
  norm_num

/-- Definition of subtraction (rationals). -/
theorem Rat.sub_eq (a b:Rat) : a - b = a + (-b) := by rfl

def Rat.coe_int_hom : ℤ →+* Rat where
  toFun n := (n:Rat)
  map_zero' := rfl
  map_one' := rfl
  map_add' := by
    -- [Exercise solution]
    intro x y
    exact (intCast_add x y).symm
  map_mul' := by
    -- [Exercise solution]
    intro x y
    exact (intCast_mul x y).symm

/-- Definition 4.2.6 (positivity) -/
def Rat.isPos (q:Rat) : Prop := ∃ a b:ℤ, a > 0 ∧ b > 0 ∧ q = a/b

/-- Definition 4.2.6 (negativity) -/
def Rat.isNeg (q:Rat) : Prop := ∃ r:Rat, r.isPos ∧ q = -r

/-- Lemma 4.2.7 (trichotomy of rationals, trichotomy) / Exercise 4.2.4 -/
theorem Rat.trichotomous (x:Rat) : x = 0 ∨ x.isPos ∨ x.isNeg := by
  -- [Exercise solution]
  obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
  have div_helper : ∀ (m n : ℤ) (hn : n ≠ 0), (m : Rat) / (n : Rat) = m // n := by
    intro m n hn
    rw [coe_Int_eq, coe_Int_eq, div_eq, inv_eq _ (by decide),
        mul_eq _ _ (by decide) hn, eq _ _ (Int.mul_ne_zero (by decide) hn) hn]
    ring
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb' | hb' | hb'
    · right; left
      refine ⟨ -a, -b, by omega, by omega, ?_ ⟩
      rw [div_helper (-a) (-b) (by omega), eq _ _ hb (by omega)]
      ring
    · contradiction
    · right; right
      refine ⟨ (-a) // b, ⟨ -a, b, by omega, hb', ?_ ⟩, ?_ ⟩
      · exact (div_helper (-a) b hb).symm
      · rw [neg_eq _ hb, eq _ _ hb hb]
        ring
  · left
    change (0 : ℤ) // b = (0 : ℤ) // 1
    rw [eq _ _ hb (by decide)]
    ring
  · rcases lt_trichotomy b 0 with hb' | hb' | hb'
    · right; right
      refine ⟨ a // (-b), ⟨ a, -b, ha, by omega, ?_ ⟩, ?_ ⟩
      · exact (div_helper a (-b) (by omega)).symm
      · rw [neg_eq _ (by omega), eq _ _ hb (by omega)]
        ring
    · contradiction
    · right; left
      refine ⟨ a, b, ha, hb', ?_ ⟩
      exact (div_helper a b hb).symm

/-- Lemma 4.2.7 (trichotomy of rationals, zero vs positive) / Exercise 4.2.4 -/
theorem Rat.not_zero_and_pos (x:Rat) : ¬(x = 0 ∧ x.isPos) := by
  -- [Exercise solution]
  intro ⟨ h0, a, b, ha, hb, hq ⟩
  rw [h0] at hq
  have hb0 : b ≠ 0 := by omega
  have hab : (a : Rat) / (b : Rat) = a // b := by
    rw [coe_Int_eq, coe_Int_eq, div_eq, inv_eq _ (by decide),
        mul_eq _ _ (by decide) hb0, eq _ _ (Int.mul_ne_zero (by decide) hb0) hb0]
    ring
  rw [hab] at hq
  change (0 : ℤ) // 1 = a // b at hq
  rw [eq _ _ (by decide) hb0] at hq
  omega

/-- Lemma 4.2.7 (trichotomy of rationals, zero vs negative) / Exercise 4.2.4 -/
theorem Rat.not_zero_and_neg (x:Rat) : ¬(x = 0 ∧ x.isNeg) := by
  -- [Exercise solution]
  intro ⟨ h0, r, hrpos, hxr ⟩
  have hr0 : r = 0 := by
    rw [← neg_neg r, ← hxr, h0, neg_zero]
  exact not_zero_and_pos r ⟨ hr0, hrpos ⟩

/-- Lemma 4.2.7 (trichotomy of rationals, positive vs negative) / Exercise 4.2.4 -/
theorem Rat.not_pos_and_neg (x:Rat) : ¬(x.isPos ∧ x.isNeg) := by
  -- [Exercise solution]
  intro ⟨ ⟨ a, b, ha, hb, h1 ⟩, ⟨ r, ⟨ c, d, hc, hd, h2 ⟩, h3 ⟩ ⟩
  have div_helper : ∀ (m n : ℤ) (hn : n ≠ 0), (m : Rat) / (n : Rat) = m // n := by
    intro m n hn
    rw [coe_Int_eq, coe_Int_eq, div_eq, inv_eq _ (by decide),
        mul_eq _ _ (by decide) hn, eq _ _ (Int.mul_ne_zero (by decide) hn) hn]
    ring
  rw [div_helper a b (by omega)] at h1
  rw [div_helper c d (by omega)] at h2
  rw [h2, neg_eq _ (by omega)] at h3
  rw [h1, eq _ _ (by omega) (by omega)] at h3
  nlinarith

/-- Definition 4.2.8 (Ordering of the rationals, strict) -/
instance Rat.instLT : LT Rat where
  lt x y := (x-y).isNeg

/-- Definition 4.2.8 (Ordering of the rationals, non-strict) -/
instance Rat.instLE : LE Rat where
  le x y := (x < y) ∨ (x = y)

theorem Rat.lt_iff (x y:Rat) : x < y ↔ (x-y).isNeg := by rfl
theorem Rat.le_iff (x y:Rat) : x ≤ y ↔ (x < y) ∨ (x = y) := by rfl

theorem Rat.gt_iff (x y:Rat) : x > y ↔ (x-y).isPos := by
  -- [Exercise solution]
  change (y - x).isNeg ↔ (x - y).isPos
  constructor
  · intro ⟨ r, hrpos, hyx ⟩
    have : x - y = r := by
      rw [← neg_neg r, ← hyx]
      ring
    rwa [this]
  · intro hxyp
    exact ⟨ x - y, hxyp, by ring ⟩

theorem Rat.ge_iff (x y:Rat) : x ≥ y ↔ (x > y) ∨ (x = y) := by
  -- [Exercise solution]
  change y ≤ x ↔ (x > y) ∨ (x = y)
  rw [le_iff, eq_comm]

/-- Proposition 4.2.9(a) (order trichotomy, trichotomy) / Exercise 4.2.5 -/
theorem Rat.trichotomous' (x y:Rat) : x > y ∨ x < y ∨ x = y := by
  -- [Exercise solution]
  rcases trichotomous (x - y) with h | h | h
  · right; right; exact sub_eq_zero.mp h
  · left; exact (gt_iff x y).mpr h
  · right; left; exact (lt_iff x y).mpr h

/-- Proposition 4.2.9(a) (order trichotomy, greater vs less) / Exercise 4.2.5 -/
theorem Rat.not_gt_and_lt (x y:Rat) : ¬ (x > y ∧ x < y):= by
  -- [Exercise solution]
  intro ⟨ hgt, hlt ⟩
  rw [gt_iff] at hgt
  rw [lt_iff] at hlt
  exact not_pos_and_neg (x - y) ⟨ hgt, hlt ⟩

/-- Proposition 4.2.9(a) (order trichotomy, greater vs equal) / Exercise 4.2.5 -/
theorem Rat.not_gt_and_eq (x y:Rat) : ¬ (x > y ∧ x = y):= by
  -- [Exercise solution]
  intro ⟨ hgt, heq ⟩
  rw [gt_iff, heq, sub_self] at hgt
  exact not_zero_and_pos 0 ⟨ rfl, hgt ⟩

/-- Proposition 4.2.9(a) (order trichotomy, less vs equal) / Exercise 4.2.5 -/
theorem Rat.not_lt_and_eq (x y:Rat) : ¬ (x < y ∧ x = y):= by
  -- [Exercise solution]
  intro ⟨ hlt, heq ⟩
  rw [lt_iff, heq, sub_self] at hlt
  exact not_zero_and_neg 0 ⟨ rfl, hlt ⟩

/-- Proposition 4.2.9(b) (order is anti-symmetric) / Exercise 4.2.5 -/
theorem Rat.antisymm (x y:Rat) : x < y ↔ y > x := by
  -- [Exercise solution]
  rfl

/-- Proposition 4.2.9(c) (order is transitive) / Exercise 4.2.5 -/
theorem Rat.lt_trans {x y z:Rat} (hxy: x < y) (hyz: y < z) : x < z := by
  -- [Exercise solution]
  have hyx : (y - x).isPos := (gt_iff y x).mp hxy
  have hzy : (z - y).isPos := (gt_iff z y).mp hyz
  obtain ⟨ a, b, ha, hb, hyx_eq ⟩ := hyx
  obtain ⟨ c, d, hc, hd, hzy_eq ⟩ := hzy
  have div_helper : ∀ (m n : ℤ) (hn : n ≠ 0), (m : Rat) / (n : Rat) = m // n := by
    intro m n hn
    rw [coe_Int_eq, coe_Int_eq, div_eq, inv_eq _ (by decide),
        mul_eq _ _ (by decide) hn, eq _ _ (Int.mul_ne_zero (by decide) hn) hn]
    ring
  rw [div_helper a b (by omega)] at hyx_eq
  rw [div_helper c d (by omega)] at hzy_eq
  have hzx : (z - x).isPos := by
    refine ⟨ a * d + b * c, b * d, by nlinarith, by nlinarith, ?_ ⟩
    rw [div_helper (a * d + b * c) (b * d) (by nlinarith)]
    calc
      z - x = (y - x) + (z - y) := by ring
      _ = (a // b) + (c // d) := by rw [hyx_eq, hzy_eq]
      _ = (a * d + b * c) // (b * d) := add_eq a c (by omega) (by omega)
  exact (gt_iff z x).mpr hzx

/-- Proposition 4.2.9(d) (addition preserves order) / Exercise 4.2.5 -/
theorem Rat.add_lt_add_right {x y:Rat} (z:Rat) (hxy: x < y) : x + z < y + z := by
  -- [Exercise solution]
  rw [lt_iff] at hxy ⊢
  have h : (x + z) - (y + z) = x - y := by ring
  rwa [h]

/-- Proposition 4.2.9(e) (positive multiplication preserves order) / Exercise 4.2.5 -/
theorem Rat.mul_lt_mul_right {x y z:Rat} (hxy: x < y) (hz: z.isPos) : x * z < y * z := by
  -- [Exercise solution]
  have hyx : (y - x).isPos := (gt_iff y x).mp hxy
  obtain ⟨ a, b, ha, hb, hyx_eq ⟩ := hyx
  obtain ⟨ c, d, hc, hd, hz_eq ⟩ := hz
  have div_helper : ∀ (m n : ℤ) (hn : n ≠ 0), (m : Rat) / (n : Rat) = m // n := by
    intro m n hn
    rw [coe_Int_eq, coe_Int_eq, div_eq, inv_eq _ (by decide),
        mul_eq _ _ (by decide) hn, eq _ _ (Int.mul_ne_zero (by decide) hn) hn]
    ring
  rw [div_helper a b (by omega)] at hyx_eq
  rw [div_helper c d (by omega)] at hz_eq
  have hyzx : (y * z - x * z).isPos := by
    refine ⟨ a * c, b * d, by nlinarith, by nlinarith, ?_ ⟩
    rw [div_helper (a * c) (b * d) (by nlinarith)]
    calc
      y * z - x * z = (y - x) * z := by ring
      _ = (a // b) * (c // d) := by rw [hyx_eq, hz_eq]
      _ = (a * c) // (b * d) := mul_eq a c (by omega) (by omega)
  exact (gt_iff (y * z) (x * z)).mpr hyzx

/-- (Not from textbook) Establish the decidability of this order. -/
instance Rat.decidableRel : DecidableRel (· ≤ · : Rat → Rat → Prop) := by
  intro n m
  have : ∀ (n:PreRat) (m: PreRat),
      Decidable (Quotient.mk PreRat.instSetoid n ≤ Quotient.mk PreRat.instSetoid m) := by
    intro ⟨ a,b,hb ⟩ ⟨ c,d,hd ⟩
    -- at this point, the goal is morally `Decidable(a//b ≤ c//d)`, but there are technical
    -- issues due to the junk value of formal division when the denominator vanishes.
    -- It may be more convenient to avoid formal division and work directly with `Quotient.mk`.
    have hx : Quotient.mk PreRat.instSetoid ⟨ a, b, hb ⟩ = a // b := by simp [formalDiv, hb]
    have hy : Quotient.mk PreRat.instSetoid ⟨ c, d, hd ⟩ = c // d := by simp [formalDiv, hd]
    have div_helper : ∀ (m n : ℤ) (hn : n ≠ 0), (m : Rat) / (n : Rat) = m // n := by
      intro m n hn
      rw [coe_Int_eq, coe_Int_eq, div_eq, inv_eq _ (by decide),
          mul_eq _ _ (by decide) hn, eq _ _ (Int.mul_ne_zero (by decide) hn) hn]
      ring
    have hbd_nz : b * d ≠ 0 := Int.mul_ne_zero hb hd
    have hsub1 : (c // d) - (a // b) = (b * c - a * d) // (b * d) := by
      rw [sub_eq, neg_eq _ hb, add_eq _ _ hd hb, eq _ _ (Int.mul_ne_zero hd hb) hbd_nz]
      ring
    have hsub2 : (a // b) - (c // d) = (a * d - b * c) // (b * d) := by
      rw [sub_eq, neg_eq _ hd, add_eq _ _ hb hd, eq _ _ hbd_nz hbd_nz]
      ring
    cases (0:ℤ).decLe (b*d) with
      | isTrue hbd =>
        cases (a * d).decLe (b * c) with
          | isTrue h =>
            apply isTrue
            -- [Exercise solution]
            rw [hx, hy, le_iff]
            rcases lt_or_eq_of_le h with hlt | heq
            · left
              rw [antisymm, gt_iff, hsub1]
              refine ⟨ b * c - a * d, b * d, by omega, by omega, ?_ ⟩
              exact (div_helper (b * c - a * d) (b * d) hbd_nz).symm
            · right
              rw [eq _ _ hb hd]
              linarith
          | isFalse h =>
            apply isFalse
            -- [Exercise solution]
            rw [hx, hy]
            have hgt : (a // b) > (c // d) := by
              rw [gt_iff, hsub2]
              refine ⟨ a * d - b * c, b * d, by omega, by omega, ?_ ⟩
              exact (div_helper (a * d - b * c) (b * d) hbd_nz).symm
            rw [le_iff]
            rintro (hlt | heq)
            · exact not_gt_and_lt (a // b) (c // d) ⟨ hgt, hlt ⟩
            · exact not_gt_and_eq (a // b) (c // d) ⟨ hgt, heq ⟩
      | isFalse hbd =>
        cases (b * c).decLe (a * d) with
          | isTrue h =>
            apply isTrue
            -- [Exercise solution]
            rw [hx, hy, le_iff]
            rcases lt_or_eq_of_le h with hlt | heq
            · left
              rw [antisymm, gt_iff, hsub1]
              refine ⟨ a * d - b * c, -(b * d), by omega, by omega, ?_ ⟩
              rw [div_helper (a * d - b * c) (-(b * d)) (by omega), eq _ _ hbd_nz (by omega)]
              ring
            · right
              rw [eq _ _ hb hd]
              linarith
          | isFalse h =>
            apply isFalse
            -- [Exercise solution]
            rw [hx, hy]
            have hgt : (a // b) > (c // d) := by
              rw [gt_iff, hsub2]
              refine ⟨ b * c - a * d, -(b * d), by omega, by omega, ?_ ⟩
              rw [div_helper (b * c - a * d) (-(b * d)) (by omega), eq _ _ hbd_nz (by omega)]
              ring
            rw [le_iff]
            rintro (hlt | heq)
            · exact not_gt_and_lt (a // b) (c // d) ⟨ hgt, hlt ⟩
            · exact not_gt_and_eq (a // b) (c // d) ⟨ hgt, heq ⟩
  exact Quotient.recOnSubsingleton₂ n m this

/-- (Not from textbook) Rat has the structure of a linear ordering. -/
instance Rat.instLinearOrder : LinearOrder Rat where
  le_refl := by
    -- [Exercise solution]
    intro a
    rw [le_iff]
    right
    rfl
  le_trans := by
    -- [Exercise solution]
    intro a b c hab hbc
    rw [le_iff] at hab hbc ⊢
    rcases hab with hab | rfl
    · rcases hbc with hbc | rfl
      · left; exact lt_trans hab hbc
      · left; exact hab
    · exact hbc
  lt_iff_le_not_ge := by
    -- [Exercise solution]
    intro a b
    rw [le_iff, le_iff]
    constructor
    · intro hab
      refine ⟨ Or.inl hab, ?_ ⟩
      rintro (hba | hba)
      · exact not_gt_and_lt a b ⟨ hba, hab ⟩
      · exact not_lt_and_eq a b ⟨ hab, hba.symm ⟩
    · intro ⟨ hab, hnba ⟩
      rcases hab with hab | rfl
      · exact hab
      · exfalso
        apply hnba
        right
        rfl
  le_antisymm := by
    -- [Exercise solution]
    intro a b hab hba
    rw [le_iff] at hab hba
    rcases hab with hab | rfl
    · rcases hba with hba | hba
      · exfalso; exact not_gt_and_lt a b ⟨ hba, hab ⟩
      · exact hba.symm
    · rfl
  le_total := by
    -- [Exercise solution]
    intro a b
    rcases trichotomous' a b with h | h | h
    · right; rw [le_iff]; left; exact h
    · left; rw [le_iff]; left; exact h
    · left; rw [le_iff]; right; exact h
  toDecidableLE := decidableRel

/-- (Not from textbook) Rat has the structure of a strict ordered ring. -/
instance Rat.instIsStrictOrderedRing : IsStrictOrderedRing Rat where
  add_le_add_left := by
    -- [Exercise solution]
    intro a b hab c
    rw [le_iff] at hab ⊢
    rcases hab with hab | rfl
    · left
      exact add_lt_add_right c hab
    · right
      rfl
  add_le_add_right := by
    -- [Exercise solution]
    intro a b hab c
    rw [le_iff] at hab ⊢
    rcases hab with hab | rfl
    · left
      rw [add_comm c a, add_comm c b]
      exact add_lt_add_right c hab
    · right
      rfl
  mul_lt_mul_of_pos_left := by
    -- [Exercise solution]
    intro a ha b c hbc
    have ha_pos : a.isPos := by
      have : a > 0 := ha
      rw [gt_iff, sub_zero] at this
      exact this
    rw [mul_comm a b, mul_comm a c]
    exact mul_lt_mul_right hbc ha_pos
  mul_lt_mul_of_pos_right := by
    -- [Exercise solution]
    intro a ha b c hbc
    have ha_pos : a.isPos := by
      have : a > 0 := ha
      rw [gt_iff, sub_zero] at this
      exact this
    exact mul_lt_mul_right hbc ha_pos
  le_of_add_le_add_left := by
    -- [Exercise solution]
    intro a b c hab
    rw [le_iff] at hab ⊢
    rcases hab with hab | heq
    · left
      have h := add_lt_add_right (-a) hab
      have eq1 : a + b + (-a) = b := by ring
      have eq2 : a + c + (-a) = c := by ring
      rwa [eq1, eq2] at h
    · right
      exact add_left_cancel heq
  zero_le_one := by
    -- [Exercise solution]
    rw [le_iff]
    left
    rw [antisymm, gt_iff]
    refine ⟨ 1, 1, by decide, by decide, ?_ ⟩
    change (1 : Rat) - 0 = ((1 : ℤ) : Rat) / ((1 : ℤ) : Rat)
    simp

/-- Exercise 4.2.6 -/
theorem Rat.mul_lt_mul_right_of_neg (x y z:Rat) (hxy: x < y) (hz: z.isNeg) : x * z > y * z := by
  -- [Exercise solution]
  obtain ⟨ r, hrpos, rfl ⟩ := hz
  have h := mul_lt_mul_right hxy hrpos
  have h1 := add_lt_add_right (-(x * r) - y * r) h
  have eq1 : x * r + (-(x * r) - y * r) = y * (-r) := by ring
  have eq2 : y * r + (-(x * r) - y * r) = x * (-r) := by ring
  rw [eq1, eq2] at h1
  exact h1


/--
  Not in textbook: create an equivalence between Rat and ℚ. This requires some familiarity with
  the API for Mathlib's version of the rationals.
-/
abbrev Rat.equivRat : Rat ≃ ℚ where
  toFun := Quotient.lift (fun ⟨ a, b, h ⟩ ↦ a / b) (by
    -- [Exercise solution]
    intro ⟨ a, b, hb ⟩ ⟨ c, d, hd ⟩ h
    rw [PreRat.eq] at h
    dsimp only
    rw [div_eq_div_iff (by exact_mod_cast hb) (by exact_mod_cast hd)]
    exact_mod_cast h)
  invFun := fun n: ℚ ↦ (n:Rat)
  left_inv n := by
    -- [Exercise solution]
    obtain ⟨ a, b, hb, rfl ⟩ := eq_diff n
    dsimp only
    simp only [formalDiv, hb, ne_eq, not_false_eq_true, ↓reduceDIte, Quotient.lift_mk]
    simpa [formalDiv, hb] using coe_Rat_eq a hb
  right_inv n := by
    -- [Exercise solution]
    dsimp only
    change Quotient.lift _ _ (n.num // (n.den : ℤ)) = n
    have hn : (n.den : ℤ) ≠ 0 := by simp [n.den_nz]
    simp only [formalDiv, hn, ne_eq, not_false_eq_true, ↓reduceDIte, Quotient.lift_mk]
    exact _root_.Rat.num_div_den n

/-- Not in textbook: equivalence preserves order -/
abbrev Rat.equivRat_order : Rat ≃o ℚ where
  toEquiv := equivRat
  map_rel_iff' := by
    -- [Exercise solution]
    intro x y
    have hsub : equivRat (y - x) = equivRat y - equivRat x := by
      obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
      obtain ⟨ c, d, hd, rfl ⟩ := eq_diff y
      have hdb : d * b ≠ 0 := Int.mul_ne_zero hd hb
      rw [sub_eq, neg_eq _ hb, add_eq _ _ hd hb]
      simp only [equivRat, Equiv.coe_fn_mk, formalDiv, hb, hd, hdb,
                 ne_eq, not_false_eq_true, ↓reduceDIte, Quotient.lift_mk]
      field_simp [show (b : ℚ) ≠ 0 by exact_mod_cast hb, show (d : ℚ) ≠ 0 by exact_mod_cast hd]
      push_cast
      ring
    have hpos : ∀ z : Rat, z.isPos ↔ 0 < equivRat z := by
      intro z
      constructor
      · intro ⟨ a, b, ha, hb, hz ⟩
        have hb0 : b ≠ 0 := by omega
        have hab : (a : Rat) / (b : Rat) = a // b := by
          rw [coe_Int_eq, coe_Int_eq, div_eq, inv_eq _ (by decide),
              mul_eq _ _ (by decide) hb0, eq _ _ (Int.mul_ne_zero (by decide) hb0) hb0]
          ring
        rw [hz, hab]
        simp only [equivRat, Equiv.coe_fn_mk, formalDiv, hb0,
                   ne_eq, not_false_eq_true, ↓reduceDIte, Quotient.lift_mk]
        exact div_pos (by exact_mod_cast ha) (by exact_mod_cast hb)
      · intro hz
        obtain ⟨ a, b, hb, rfl ⟩ := eq_diff z
        simp only [equivRat, Equiv.coe_fn_mk, formalDiv, hb,
                   ne_eq, not_false_eq_true, ↓reduceDIte, Quotient.lift_mk] at hz
        have div_helper : ∀ (m n : ℤ) (hn : n ≠ 0), (m : Rat) / (n : Rat) = m // n := by
          intro m n hn
          rw [coe_Int_eq, coe_Int_eq, div_eq, inv_eq _ (by decide),
              mul_eq _ _ (by decide) hn, eq _ _ (Int.mul_ne_zero (by decide) hn) hn]
          ring
        rcases div_pos_iff.mp hz with ⟨ ha, hb' ⟩ | ⟨ ha, hb' ⟩
        · have ha' : a > 0 := by exact_mod_cast ha
          have hb'' : b > 0 := by exact_mod_cast hb'
          exact ⟨ a, b, ha', hb'', (div_helper a b hb).symm ⟩
        · have ha' : a < 0 := by exact_mod_cast ha
          have hb'' : b < 0 := by exact_mod_cast hb'
          refine ⟨ -a, -b, by omega, by omega, ?_ ⟩
          rw [div_helper (-a) (-b) (by omega), eq _ _ hb (by omega)]
          ring
    have hlt : equivRat x < equivRat y ↔ x < y := by
      rw [← sub_pos, ← hsub, ← hpos, ← gt_iff, antisymm]
    rw [le_iff, le_iff_lt_or_eq, hlt, equivRat.injective.eq_iff]

/-- Not in textbook: equivalence preserves ring operations -/
abbrev Rat.equivRat_ring : Rat ≃+* ℚ where
  toEquiv := equivRat
  map_add' := by
    -- [Exercise solution]
    intro x y
    obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
    obtain ⟨ c, d, hd, rfl ⟩ := eq_diff y
    have hbd : b * d ≠ 0 := Int.mul_ne_zero hb hd
    rw [add_eq _ _ hb hd]
    simp only [formalDiv, hb, hd, hbd,
               ne_eq, not_false_eq_true, ↓reduceDIte, Quotient.lift_mk]
    field_simp [show (b : ℚ) ≠ 0 by exact_mod_cast hb, show (d : ℚ) ≠ 0 by exact_mod_cast hd]
    push_cast
    ring
  map_mul' := by
    -- [Exercise solution]
    intro x y
    obtain ⟨ a, b, hb, rfl ⟩ := eq_diff x
    obtain ⟨ c, d, hd, rfl ⟩ := eq_diff y
    have hbd : b * d ≠ 0 := Int.mul_ne_zero hb hd
    rw [mul_eq _ _ hb hd]
    simp only [formalDiv, hb, hd, hbd,
               ne_eq, not_false_eq_true, ↓reduceDIte, Quotient.lift_mk]
    push_cast
    ring

/--
  (Not from textbook) The textbook rationals are isomorphic (as a field) to the Mathlib rationals.
-/
def Rat.equivRat_ring_symm : ℚ ≃+* Rat := Rat.equivRat_ring.symm

end Section_4_2
