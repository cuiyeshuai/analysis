import Mathlib.Tactic
import Mathlib.Algebra.Group.MinimalAxioms

set_option doc.verso.suggestions false

/-!
# Analysis I, Section 4.1: The integers

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Definition of the "Section 4.1" integers, `Section_4_1.Int`, as formal differences `a —— b` of
  natural numbers `a b:ℕ`, up to equivalence.  (This is a quotient of a scaffolding type
  `Section_4_1.PreInt`, which consists of formal differences without any equivalence imposed.)

- ring operations and order these integers, as well as an embedding of {lean}`ℕ`.

- Equivalence with the Mathlib integers {name}`_root_.Int` (or {lean}`ℤ`), which we will use going forward.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Section_4_1

structure PreInt where
  minuend : ℕ
  subtrahend : ℕ

/-- Definition 4.1.1 -/
instance PreInt.instSetoid : Setoid PreInt where
  r a b := a.minuend + b.subtrahend = b.minuend + a.subtrahend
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
      -- This proof is written to follow the structure of the original text.
      intro ⟨ a,b ⟩ ⟨ c,d ⟩ ⟨ e,f ⟩ h1 h2; simp_all
      have h3 := congrArg₂ (· + ·) h1 h2
      have : (a + f) + (c + d) = (e + b) + (c + d) := calc
        (a + f) + (c + d) = a + d + (c + f) := by abel
        _ = c + b + (e + d) := h3
        _ = (e + b) + (c + d) := by abel
      exact Nat.add_right_cancel this
    }

@[simp]
theorem PreInt.eq (a b c d:ℕ) : (⟨ a,b ⟩: PreInt) ≈ ⟨ c,d ⟩ ↔ a + d = c + b := by rfl

abbrev Int := Quotient PreInt.instSetoid

abbrev Int.formalDiff (a b:ℕ)  : Int := Quotient.mk PreInt.instSetoid ⟨ a,b ⟩

infix:100 " —— " => Int.formalDiff

/-- Definition 4.1.1 (Integers, equality) -/
theorem Int.eq (a b c d:ℕ): a —— b = c —— d ↔ a + d = c + b :=
  ⟨ Quotient.exact, by intro h; exact Quotient.sound h ⟩

/-- Decidability of equality -/
instance Int.decidableEq : DecidableEq Int := by
  intro a b
  have : ∀ (n:PreInt) (m: PreInt),
      Decidable (Quotient.mk PreInt.instSetoid n = Quotient.mk PreInt.instSetoid m) := by
    intro ⟨ a,b ⟩ ⟨ c,d ⟩
    rw [eq]
    exact decEq _ _
  exact Quotient.recOnSubsingleton₂ a b this

/-- Definition 4.1.1 (Integers, existence of a representation) -/
theorem Int.eq_diff (n:Int) : ∃ a b, n = a —— b := by apply n.ind _; intro ⟨ a, b ⟩; use a, b

/-- Lemma 4.1.3 (Addition well-defined) -/
instance Int.instAdd : Add Int where
  add := Quotient.lift₂ (fun ⟨ a, b ⟩ ⟨ c, d ⟩ ↦ (a+c) —— (b+d) ) (by
    intro ⟨ a, b ⟩ ⟨ c, d ⟩ ⟨ a', b' ⟩ ⟨ c', d' ⟩ h1 h2
    simp [eq] at *
    omega)

/-- Definition 4.1.2 (Definition of addition) -/
theorem Int.add_eq (a b c d:ℕ) : a —— b + c —— d = (a+c)——(b+d) := Quotient.lift₂_mk _ _ _ _

/-- Lemma 4.1.3 (Multiplication well-defined, left argument) -/
theorem Int.mul_congr_left (a b a' b' c d : ℕ) (h: a —— b = a' —— b') :
    (a*c+b*d) —— (a*d+b*c) = (a'*c+b'*d) —— (a'*d+b'*c) := by
  simp only [eq] at *
  calc
    _ = c*(a+b') + d*(a'+b) := by ring
    _ = c*(a'+b) + d*(a+b') := by rw [h]
    _ = _ := by ring

/-- Lemma 4.1.3 (Multiplication well-defined, right argument) -/
theorem Int.mul_congr_right (a b c d c' d' : ℕ) (h: c —— d = c' —— d') :
    (a*c+b*d) —— (a*d+b*c) = (a*c'+b*d') —— (a*d'+b*c') := by
  simp only [eq] at *
  calc
    _ = a*(c+d') + b*(c'+d) := by ring
    _ = a*(c'+d) + b*(c+d') := by rw [h]
    _ = _ := by ring

/-- Lemma 4.1.3 (Multiplication well-defined, both arguments) -/
theorem Int.mul_congr {a b c d a' b' c' d' : ℕ} (h1: a —— b = a' —— b') (h2: c —— d = c' —— d') :
  (a*c+b*d) —— (a*d+b*c) = (a'*c'+b'*d') —— (a'*d'+b'*c') := by
  rw [mul_congr_left a b a' b' c d h1, mul_congr_right a' b' c d c' d' h2]

instance Int.instMul : Mul Int where
  mul := Quotient.lift₂ (fun ⟨ a, b ⟩ ⟨ c, d ⟩ ↦ (a * c + b * d) —— (a * d + b * c)) (by
    intro ⟨ a, b ⟩ ⟨ c, d ⟩ ⟨ a', b' ⟩ ⟨ c', d' ⟩ h1 h2
    exact mul_congr (Quotient.eq.mpr h1) (Quotient.eq.mpr h2)
    )

/-- Definition 4.1.2 (Multiplication of integers) -/
theorem Int.mul_eq (a b c d:ℕ) : a —— b * c —— d = (a*c+b*d) —— (a*d+b*c) := Quotient.lift₂_mk _ _ _ _

instance Int.instOfNat {n:ℕ} : OfNat Int n where
  ofNat := n —— 0

instance Int.instNatCast : NatCast Int where
  natCast n := n —— 0

theorem Int.ofNat_eq (n:ℕ) : ofNat(n) = n —— 0 := rfl

theorem Int.natCast_eq (n:ℕ) : (n:Int) = n —— 0 := rfl

@[simp]
theorem Int.natCast_ofNat (n:ℕ) : ((ofNat(n):ℕ): Int) = ofNat(n) := by rfl

@[simp]
theorem Int.ofNat_inj (n m:ℕ) : (ofNat(n) : Int) = (ofNat(m) : Int) ↔ ofNat(n) = ofNat(m) := by
  simp only [ofNat_eq, eq, add_zero]; rfl

@[simp]
theorem Int.natCast_inj (n m:ℕ) : (n : Int) = (m : Int) ↔ n = m := by
  simp only [natCast_eq, eq, add_zero]

example : 3 = 3 —— 0 := rfl

example : 3 = 4 —— 1 := by rw [Int.ofNat_eq, Int.eq]

/-- (Not from textbook) 0 is the only natural whose cast is 0 -/
lemma Int.cast_eq_0_iff_eq_0 (n : ℕ) : (n : Int) = 0 ↔ n = 0 := by
  -- [Exercise solution]
  rw [← natCast_ofNat 0, natCast_inj]

/-- Definition 4.1.4 (Negation of integers) / Exercise 4.1.2 -/
instance Int.instNeg : Neg Int where
  neg := Quotient.lift (fun ⟨ a, b ⟩ ↦ b —— a) (by
    -- [Exercise solution]
    intro ⟨ a, b ⟩ ⟨ c, d ⟩ h
    simp only [PreInt.eq, eq] at *
    omega)

theorem Int.neg_eq (a b:ℕ) : -(a —— b) = b —— a := rfl

example : -(3 —— 5) = 5 —— 3 := rfl

abbrev Int.IsPos (x:Int) : Prop := ∃ (n:ℕ), n > 0 ∧ x = n
abbrev Int.IsNeg (x:Int) : Prop := ∃ (n:ℕ), n > 0 ∧ x = -n

/-- Lemma 4.1.5 (trichotomy of integers). -/
theorem Int.trichotomous (x:Int) : x = 0 ∨ x.IsPos ∨ x.IsNeg := by
  -- This proof is slightly modified from that in the original text.
  obtain ⟨ a, b, rfl ⟩ := eq_diff x
  obtain h_lt | rfl | h_gt := _root_.trichotomous (r := LT.lt) a b
  . obtain ⟨ c, rfl ⟩ := Nat.exists_eq_add_of_lt h_lt
    right; right; refine ⟨ c+1, by linarith, ?_ ⟩
    simp_rw [natCast_eq, neg_eq, eq]; abel
  . left; simp_rw [ofNat_eq, eq, add_zero, zero_add]
  obtain ⟨ c, rfl ⟩ := Nat.exists_eq_add_of_lt h_gt
  right; left; refine ⟨ c+1, by linarith, ?_ ⟩
  simp_rw [natCast_eq, eq]; abel

/-- Lemma 4.1.5 (zero is not positive). -/
theorem Int.not_pos_zero (x:Int) : x = 0 ∧ x.IsPos → False := by
  rintro ⟨ rfl, ⟨ n, _, _ ⟩ ⟩; simp_all [←natCast_ofNat]

/-- Lemma 4.1.5 (zero is not negative). -/
theorem Int.not_neg_zero (x:Int) : x = 0 ∧ x.IsNeg → False := by
  rintro ⟨ rfl, ⟨ n, _, hn ⟩ ⟩; simp_rw [←natCast_ofNat, natCast_eq, neg_eq, eq] at hn
  linarith

/-- Lemma 4.1.5 (positive and negative are disjoint). -/
theorem Int.not_pos_neg (x:Int) : x.IsPos ∧ x.IsNeg → False := by
  rintro ⟨ ⟨ n, _, rfl ⟩, ⟨ m, _, hm ⟩ ⟩; simp_rw [natCast_eq, neg_eq, eq] at hm
  linarith

/-- Proposition 4.1.6 (laws of algebra, additive group) / Exercise 4.1.4 -/
instance Int.instAddGroup : AddGroup Int :=
  AddGroup.ofLeftAxioms
    (by
      -- [Exercise solution]
      intro x y z
      obtain ⟨ a, b, rfl ⟩ := eq_diff x
      obtain ⟨ c, d, rfl ⟩ := eq_diff y
      obtain ⟨ e, f, rfl ⟩ := eq_diff z
      simp_rw [add_eq, eq]
      ring)
    (by
      -- [Exercise solution]
      intro x
      obtain ⟨ a, b, rfl ⟩ := eq_diff x
      rw [ofNat_eq, add_eq, eq]
      ring)
    (by
      -- [Exercise solution]
      intro x
      obtain ⟨ a, b, rfl ⟩ := eq_diff x
      rw [neg_eq, add_eq, ofNat_eq, eq]
      ring)

/-- Proposition 4.1.6 (laws of algebra, additive commutative group) / Exercise 4.1.4 -/
instance Int.instAddCommGroup : AddCommGroup Int where
  add_comm := by
    -- [Exercise solution]
    intro x y
    obtain ⟨ a, b, rfl ⟩ := eq_diff x
    obtain ⟨ c, d, rfl ⟩ := eq_diff y
    simp_rw [add_eq, eq]
    ring

/-- Proposition 4.1.6 (laws of algebra, commutative monoid) / Exercise 4.1.4 -/
instance Int.instCommMonoid : CommMonoid Int where
  mul_comm := by
    -- [Exercise solution]
    intro x y
    obtain ⟨ a, b, rfl ⟩ := eq_diff x
    obtain ⟨ c, d, rfl ⟩ := eq_diff y
    simp_rw [mul_eq, eq]
    ring
  mul_assoc := by
    -- This proof is written to follow the structure of the original text.
    intro x y z
    obtain ⟨ a, b, rfl ⟩ := eq_diff x
    obtain ⟨ c, d, rfl ⟩ := eq_diff y
    obtain ⟨ e, f, rfl ⟩ := eq_diff z
    simp_rw [mul_eq]; congr 1 <;> ring
  one_mul := by
    -- [Exercise solution]
    intro x
    obtain ⟨ a, b, rfl ⟩ := eq_diff x
    rw [ofNat_eq, mul_eq, eq]
    ring
  mul_one := by
    -- [Exercise solution]
    intro x
    obtain ⟨ a, b, rfl ⟩ := eq_diff x
    rw [ofNat_eq, mul_eq, eq]
    ring

/-- Proposition 4.1.6 (laws of algebra, commutative ring) / Exercise 4.1.4 -/
instance Int.instCommRing : CommRing Int where
  left_distrib := by
    -- [Exercise solution]
    intro x y z
    obtain ⟨ a, b, rfl ⟩ := eq_diff x
    obtain ⟨ c, d, rfl ⟩ := eq_diff y
    obtain ⟨ e, f, rfl ⟩ := eq_diff z
    simp only [add_eq, mul_eq, eq]
    ring
  right_distrib := by
    -- [Exercise solution]
    intro x y z
    obtain ⟨ a, b, rfl ⟩ := eq_diff x
    obtain ⟨ c, d, rfl ⟩ := eq_diff y
    obtain ⟨ e, f, rfl ⟩ := eq_diff z
    simp only [add_eq, mul_eq, eq]
    ring
  zero_mul := by
    -- [Exercise solution]
    intro x
    obtain ⟨ a, b, rfl ⟩ := eq_diff x
    rw [ofNat_eq, mul_eq, eq]
    ring
  mul_zero := by
    -- [Exercise solution]
    intro x
    obtain ⟨ a, b, rfl ⟩ := eq_diff x
    rw [ofNat_eq, mul_eq, eq]
    ring

/-- Definition of subtraction (integers). -/
theorem Int.sub_eq (a b:Int) : a - b = a + (-b) := by rfl

theorem Int.sub_eq_formal_sub (a b:ℕ) : (a:Int) - (b:Int) = a —— b := by
  -- [Exercise solution]
  rw [sub_eq, natCast_eq, natCast_eq, neg_eq, add_eq, eq]
  ring

/-- Proposition 4.1.8 (No zero divisors) / Exercise 4.1.5 -/
theorem Int.mul_eq_zero {a b:Int} (h: a * b = 0) : a = 0 ∨ b = 0 := by
  -- [Exercise solution]
  by_contra! hne
  rcases hne with ⟨ ha, hb ⟩
  obtain ha_zero | ⟨ n, hn, rfl ⟩ | ⟨ n, hn, rfl ⟩ := trichotomous a
  · exact ha ha_zero
  · obtain hb_zero | ⟨ m, hm, rfl ⟩ | ⟨ m, hm, rfl ⟩ := trichotomous b
    · exact hb hb_zero
    · rw [natCast_eq, natCast_eq, mul_eq, ofNat_eq, eq] at h
      nlinarith
    · rw [natCast_eq, natCast_eq, neg_eq, mul_eq, ofNat_eq, eq] at h
      nlinarith
  · obtain hb_zero | ⟨ m, hm, rfl ⟩ | ⟨ m, hm, rfl ⟩ := trichotomous b
    · exact hb hb_zero
    · rw [natCast_eq, natCast_eq, neg_eq, mul_eq, ofNat_eq, eq] at h
      nlinarith
    · rw [natCast_eq, natCast_eq, neg_eq, neg_eq, mul_eq, ofNat_eq, eq] at h
      nlinarith

/-- Corollary 4.1.9 (Cancellation law) / Exercise 4.1.6 -/
theorem Int.mul_right_cancel₀ (a b c:Int) (h: a*c = b*c) (hc: c ≠ 0) : a = b := by
  -- [Exercise solution]
  have hdiff : (a - b) * c = 0 := by
    calc
      (a - b) * c = a * c - b * c := by ring
      _ = 0 := by rw [h, sub_self]
  obtain hab | hc0 := mul_eq_zero hdiff
  · exact sub_eq_zero.mp hab
  · exact absurd hc0 hc

/-- Definition 4.1.10 (Ordering of the integers, non-strict) -/
instance Int.instLE : LE Int where
  le n m := ∃ a:ℕ, m = n + a

/-- Definition 4.1.10 (Ordering of the integers, strict) -/
instance Int.instLT : LT Int where
  lt n m := n ≤ m ∧ n ≠ m

theorem Int.le_iff (a b:Int) : a ≤ b ↔ ∃ t:ℕ, b = a + t := by rfl

theorem Int.lt_iff (a b:Int): a < b ↔ (∃ t:ℕ, b = a + t) ∧ a ≠ b := by rfl

/-- Lemma 4.1.11(a) (Properties of order) / Exercise 4.1.7 -/
theorem Int.lt_iff_exists_positive_difference (a b:Int) : a < b ↔ ∃ n:ℕ, n ≠ 0 ∧ b = a + n := by
  -- [Exercise solution]
  constructor
  · rintro ⟨ ⟨ t, ht ⟩, hne ⟩
    by_cases ht0 : t = 0
    · have h0 : ((0 : ℕ) : Int) = 0 := rfl
      rw [ht0, h0, add_zero] at ht
      exact absurd ht.symm hne
    · exact ⟨ t, ht0, ht ⟩
  · rintro ⟨ n, hn, rfl ⟩
    refine ⟨ ⟨ n, rfl ⟩, ?_ ⟩
    intro heq
    have h0 : (n : Int) = 0 := by
      calc
        (n : Int) = (a + (n : Int)) - a := by ring
        _ = a - a := by rw [← heq]
        _ = 0 := by ring
    exact hn ((cast_eq_0_iff_eq_0 n).mp h0)

/-- Lemma 4.1.11(b) (Addition preserves order) / Exercise 4.1.7 -/
theorem Int.add_lt_add_right {a b:Int} (c:Int) (h: a < b) : a+c < b+c := by
  -- [Exercise solution]
  rw [lt_iff_exists_positive_difference] at h ⊢
  obtain ⟨ n, hn, rfl ⟩ := h
  refine ⟨ n, hn, ?_ ⟩
  abel

/-- Lemma 4.1.11(c) (Positive multiplication preserves order) / Exercise 4.1.7 -/
theorem Int.mul_lt_mul_of_pos_right {a b c:Int} (hab : a < b) (hc: 0 < c) : a*c < b*c := by
  -- [Exercise solution]
  rw [lt_iff_exists_positive_difference] at hab hc ⊢
  obtain ⟨ n, hn, rfl ⟩ := hab
  obtain ⟨ m, hm, rfl ⟩ := hc
  refine ⟨ n * m, mul_ne_zero hn hm, ?_ ⟩
  rw [zero_add, Nat.cast_mul]
  ring

/-- Lemma 4.1.11(d) (Negation reverses order, strict) / Exercise 4.1.7 -/
theorem Int.neg_gt_neg {a b:Int} (h: b < a) : -a < -b := by
  -- [Exercise solution]
  rw [lt_iff_exists_positive_difference] at h ⊢
  obtain ⟨ n, hn, rfl ⟩ := h
  refine ⟨ n, hn, ?_ ⟩
  abel

/-- Lemma 4.1.11(d) (Negation reverses order, non-strict) / Exercise 4.1.7 -/
theorem Int.neg_ge_neg {a b:Int} (h: b ≤ a) : -a ≤ -b := by
  -- [Exercise solution]
  rw [le_iff] at h ⊢
  obtain ⟨ t, rfl ⟩ := h
  exact ⟨ t, by abel ⟩

/-- Lemma 4.1.11(e) (Order is transitive) / Exercise 4.1.7 -/
theorem Int.lt_trans {a b c:Int} (hab: a < b) (hbc: b < c) : a < c := by
  -- [Exercise solution]
  rw [lt_iff_exists_positive_difference] at hab hbc ⊢
  obtain ⟨ n, hn, rfl ⟩ := hab
  obtain ⟨ m, hm, rfl ⟩ := hbc
  refine ⟨ n + m, by omega, ?_ ⟩
  rw [Nat.cast_add]
  abel

/-- Lemma 4.1.11(f) (Order trichotomy, trichotomy) / Exercise 4.1.7 -/
theorem Int.trichotomous' (a b:Int) : a > b ∨ a < b ∨ a = b := by
  -- [Exercise solution]
  obtain h0 | ⟨ n, hn, hpos ⟩ | ⟨ n, hn, hneg ⟩ := trichotomous (b - a)
  · right; right
    exact (sub_eq_zero.mp h0).symm
  · right; left
    rw [lt_iff_exists_positive_difference]
    refine ⟨ n, by omega, ?_ ⟩
    calc
      b = a + (b - a) := by abel
      _ = a + n := by rw [hpos]
  · left
    rw [gt_iff_lt, lt_iff_exists_positive_difference]
    refine ⟨ n, by omega, ?_ ⟩
    calc
      a = b - (b - a) := by abel
      _ = b - (-n) := by rw [hneg]
      _ = b + n := by abel

/-- Lemma 4.1.11(f) (Order trichotomy, greater vs less) / Exercise 4.1.7 -/
theorem Int.not_gt_and_lt (a b:Int) : ¬ (a > b ∧ a < b):= by
  -- [Exercise solution]
  rintro ⟨ hab, hba ⟩
  have h := lt_trans hba hab
  exact h.2 rfl

/-- Lemma 4.1.11(f) (Order trichotomy, greater vs equal) / Exercise 4.1.7 -/
theorem Int.not_gt_and_eq (a b:Int) : ¬ (a > b ∧ a = b):= by
  -- [Exercise solution]
  rintro ⟨ hab, rfl ⟩
  exact hab.2 rfl

/-- Lemma 4.1.11(f) (Order trichotomy, less vs equal) / Exercise 4.1.7 -/
theorem Int.not_lt_and_eq (a b:Int) : ¬ (a < b ∧ a = b):= by
  -- [Exercise solution]
  rintro ⟨ hab, rfl ⟩
  exact hab.2 rfl

/-- (Not from textbook) Establish the decidability of this order. -/
instance Int.decidableRel : DecidableRel (· ≤ · : Int → Int → Prop) := by
  intro n m
  have : ∀ (n:PreInt) (m: PreInt),
      Decidable (Quotient.mk PreInt.instSetoid n ≤ Quotient.mk PreInt.instSetoid m) := by
    intro ⟨ a,b ⟩ ⟨ c,d ⟩
    change Decidable (a —— b ≤ c —— d)
    cases (a + d).decLe (b + c) with
      | isTrue h =>
        apply isTrue
        -- [Exercise solution]
        obtain ⟨ t, ht ⟩ := Nat.exists_eq_add_of_le h
        refine ⟨ t, ?_ ⟩
        rw [natCast_eq, add_eq, eq]
        omega
      | isFalse h =>
        apply isFalse
        -- [Exercise solution]
        intro hle
        obtain ⟨ t, ht ⟩ := hle
        rw [natCast_eq, add_eq, eq] at ht
        omega
  exact Quotient.recOnSubsingleton₂ n m this

/-- (Not from textbook) 0 is the only additive identity -/
lemma Int.is_additive_identity_iff_eq_0 (b : Int) : (∀ a, a = a + b) ↔ b = 0 := by
  -- [Exercise solution]
  constructor
  · intro h
    have h0 := h 0
    rw [zero_add] at h0
    exact h0.symm
  · rintro rfl a
    rw [add_zero]

/-- (Not from textbook) Int has the structure of a linear ordering. -/
instance Int.instLinearOrder : LinearOrder Int where
  le_refl := by
    -- [Exercise solution]
    intro a
    have h0 : ((0 : ℕ) : Int) = 0 := rfl
    exact ⟨ 0, by rw [h0, add_zero] ⟩
  le_trans := by
    -- [Exercise solution]
    intro a b c ⟨ t, ht ⟩ ⟨ s, hs ⟩
    refine ⟨ t + s, ?_ ⟩
    rw [hs, ht, Nat.cast_add, add_assoc]
  lt_iff_le_not_ge := by
    -- [Exercise solution]
    intro a b
    constructor
    · rintro ⟨ hab, hne ⟩
      refine ⟨ hab, fun hba => hne ?_ ⟩
      obtain ⟨ t, ht ⟩ := hab
      obtain ⟨ s, hs ⟩ := hba
      have hsum : a + ↑(t + s) = a := by
        rw [Nat.cast_add, ← add_assoc, ← ht, ← hs]
      have hzero : ((t + s : ℕ) : Int) = 0 := by
        calc
          ((t + s : ℕ) : Int) = (a + ↑(t + s)) - a := by ring
          _ = a - a := by rw [hsum]
          _ = 0 := by ring
      rw [cast_eq_0_iff_eq_0] at hzero
      have ht0 : t = 0 := by omega
      have h0 : ((0 : ℕ) : Int) = 0 := rfl
      rw [ht, ht0, h0, add_zero]
    · rintro ⟨ hab, hnba ⟩
      refine ⟨ hab, fun heq => hnba ?_ ⟩
      subst heq
      have h0 : ((0 : ℕ) : Int) = 0 := rfl
      exact ⟨ 0, by rw [h0, add_zero] ⟩
  le_antisymm := by
    -- [Exercise solution]
    intro a b ⟨ t, ht ⟩ ⟨ s, hs ⟩
    have hsum : a + ↑(t + s) = a := by
      rw [Nat.cast_add, ← add_assoc, ← ht, ← hs]
    have hzero : ((t + s : ℕ) : Int) = 0 := by
      calc
        ((t + s : ℕ) : Int) = (a + ↑(t + s)) - a := by ring
        _ = a - a := by rw [hsum]
        _ = 0 := by ring
    rw [cast_eq_0_iff_eq_0] at hzero
    have ht0 : t = 0 := by omega
    have h0 : ((0 : ℕ) : Int) = 0 := rfl
    rw [ht, ht0, h0, add_zero]
  le_total := by
    -- [Exercise solution]
    intro a b
    obtain hgt | hlt | heq := trichotomous' a b
    · right; exact hgt.1
    · left; exact hlt.1
    · left
      subst heq
      have h0 : ((0 : ℕ) : Int) = 0 := rfl
      exact ⟨ 0, by rw [h0, add_zero] ⟩
  toDecidableLE := decidableRel

/-- Exercise 4.1.3 -/
theorem Int.neg_one_mul (a:Int) : -1 * a = -a := by
  -- [Exercise solution]
  have h : -1 * a + a = 0 := calc
    -1 * a + a = (-1 + 1) * a := by ring
    _ = 0 * a := by ring
    _ = 0 := by ring
  exact eq_neg_of_add_eq_zero_left h

/-- Exercise 4.1.8 -/
theorem Int.no_induction : ∃ P: Int → Prop, (P 0 ∧ ∀ n, P n → P (n+1)) ∧ ¬ ∀ n, P n := by
  -- [Exercise solution]
  refine ⟨ fun n => 0 ≤ n, ⟨ le_refl 0, ?_ ⟩, ?_ ⟩
  · intro n ⟨ t, ht ⟩
    refine ⟨ t + 1, ?_ ⟩
    rw [ht, Nat.cast_add, Nat.cast_one, add_assoc]
  · intro h
    obtain ⟨ t, ht ⟩ := h (-1)
    have hsum : ((t + 1 : ℕ) : Int) = 0 := by
      calc
        ((t + 1 : ℕ) : Int) = (t : Int) + 1 := by push_cast; rfl
        _ = (0 + (t : Int)) + 1 := by rw [zero_add]
        _ = (-1) + 1 := by rw [← ht]
        _ = 0 := by ring
    rw [cast_eq_0_iff_eq_0] at hsum
    omega

/-- A nonnegative number squared is nonnegative. This is a special case of 4.1.9 that's useful for proving the general case. -/
lemma Int.sq_nonneg_of_pos (n:Int) (h: 0 ≤ n) : 0 ≤ n*n := by
  -- [Exercise solution]
  obtain ⟨ t, ht ⟩ := h
  rw [zero_add] at ht
  refine ⟨ t * t, ?_ ⟩
  rw [ht, Nat.cast_mul, zero_add]

/-- Exercise 4.1.9. The square of any integer is nonnegative. -/
theorem Int.sq_nonneg (n:Int) : 0 ≤ n*n := by
  -- [Exercise solution]
  obtain h | h := le_total 0 n
  · exact sq_nonneg_of_pos n h
  · have hneg : 0 ≤ -n := by
      rw [← neg_zero]
      exact neg_ge_neg h
    have hsq := sq_nonneg_of_pos (-n) hneg
    have heq : (-n) * (-n) = n * n := by ring
    rwa [heq] at hsq

/-- Exercise 4.1.9 -/
theorem Int.sq_nonneg' (n:Int) : ∃ (m:Nat), n*n = m := by
  -- [Exercise solution]
  obtain ⟨ m, hm ⟩ := sq_nonneg n
  rw [zero_add] at hm
  exact ⟨ m, hm ⟩

/--
  Not in textbook: create an equivalence between {name}`Int` and {lean}`ℤ`.
  This requires some familiarity with the API for Mathlib's version of the integers.
-/
abbrev Int.equivInt : Int ≃ ℤ where
  toFun := Quotient.lift (fun ⟨ a, b ⟩ ↦ a - b) (by
    -- [Exercise solution]
    intro ⟨ a, b ⟩ ⟨ c, d ⟩ h
    simp only [PreInt.eq] at h
    dsimp
    omega)
  invFun := fun n ↦
    -- [Exercise solution]
    if 0 ≤ n then n.toNat —— 0 else 0 —— (-n).toNat
  left_inv n := by
    -- [Exercise solution]
    obtain ⟨ a, b, rfl ⟩ := eq_diff n
    dsimp
    split_ifs with h <;> rw [eq] <;> omega
  right_inv n := by
    -- [Exercise solution]
    dsimp
    split_ifs with h <;> rw [Quotient.lift_mk] <;> dsimp <;> omega

/-- Not in textbook: equivalence preserves order and ring operations -/
abbrev Int.equivInt_ordered_ring : Int ≃+*o ℤ where
  toEquiv := equivInt
  map_add' := by
    -- [Exercise solution]
    intro x y
    obtain ⟨ a, b, rfl ⟩ := eq_diff x
    obtain ⟨ c, d, rfl ⟩ := eq_diff y
    change equivInt ((a + c) —— (b + d)) = equivInt (a —— b) + equivInt (c —— d)
    dsimp [equivInt]
    omega
  map_mul' := by
    -- [Exercise solution]
    intro x y
    obtain ⟨ a, b, rfl ⟩ := eq_diff x
    obtain ⟨ c, d, rfl ⟩ := eq_diff y
    change equivInt ((a * c + b * d) —— (a * d + b * c)) = equivInt (a —— b) * equivInt (c —— d)
    dsimp [equivInt]
    ring
  map_le_map_iff' := by
    -- [Exercise solution]
    intro x y
    obtain ⟨ a, b, rfl ⟩ := eq_diff x
    obtain ⟨ c, d, rfl ⟩ := eq_diff y
    change equivInt (a —— b) ≤ equivInt (c —— d) ↔ a —— b ≤ c —— d
    dsimp [equivInt]
    constructor
    · intro h
      have hle : a + d ≤ b + c := by omega
      obtain ⟨ t, ht ⟩ := Nat.exists_eq_add_of_le hle
      refine ⟨ t, ?_ ⟩
      rw [natCast_eq, add_eq, eq]
      omega
    · rintro ⟨ t, ht ⟩
      rw [natCast_eq, add_eq, eq] at ht
      omega

end Section_4_1
