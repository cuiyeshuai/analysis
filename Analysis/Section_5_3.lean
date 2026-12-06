import Mathlib.Tactic
import Analysis.Section_5_2
import Mathlib.Algebra.Group.MinimalAxioms


/-!
# Analysis I, Section 5.3: The construction of the real numbers

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Notion of a formal limit of a Cauchy sequence.
- Construction of a real number type `Chapter5.Real`.
- Basic arithmetic operations and properties.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter5

/-- A class of Cauchy sequences that start at zero. -/
@[ext]
class CauchySequence extends Sequence where
  zero : n₀ = 0
  cauchy : toSequence.IsCauchy

theorem CauchySequence.ext' {a b: CauchySequence} (h: a.seq = b.seq) : a = b := by
  apply CauchySequence.ext _ h
  rw [a.zero, b.zero]

/-- A sequence starting at zero that is Cauchy, can be viewed as a {name}`CauchySequence`. -/
abbrev CauchySequence.mk' {a:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) : CauchySequence where
  n₀ := 0
  seq := (a:Sequence).seq
  vanish := by aesop
  zero := rfl
  cauchy := ha

@[simp]
theorem CauchySequence.coe_eq {a:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) :
    (mk' ha).toSequence = (a:Sequence) := rfl

instance CauchySequence.instCoeFun : CoeFun CauchySequence (fun _ ↦ ℕ → ℚ) where
  coe a n := a.toSequence (n:ℤ)

@[simp]
theorem CauchySequence.coe_to_sequence (a: CauchySequence) :
    ((a:ℕ → ℚ):Sequence) = a.toSequence := by
  apply Sequence.ext (by simp [Sequence.n0_coe, a.zero])
  ext n; by_cases h:n ≥ 0 <;> simp_all
  rw [a.vanish]; rwa [a.zero]

@[simp]
theorem CauchySequence.coe_coe {a:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) : mk' ha = a := by rfl

/-- Proposition 5.3.3 / Exercise 5.3.1 -/
theorem Sequence.equiv_trans {a b c:ℕ → ℚ} (hab: Equiv a b) (hbc: Equiv b c) :
  Equiv a c := by
  -- [Exercise solution]
  rw [equiv_iff] at *
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hab (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hbc (ε / 2) (half_pos hε)
  use max N₁ N₂
  intro n hn
  have h1 := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
  have h2 := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  calc
    |a n - c n| = |(a n - b n) + (b n - c n)| := by ring_nf
    _ ≤ |a n - b n| + |b n - c n| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- Proposition 5.3.3 / Exercise 5.3.1 -/
instance CauchySequence.instSetoid : Setoid CauchySequence where
  r := fun a b ↦ Sequence.Equiv a b
  iseqv := {
     refl := by
       -- [Exercise solution]
       intro a
       rw [Sequence.equiv_iff]
       intro ε hε
       use 0
       intro n _
       simp [hε.le]
     symm := by
       -- [Exercise solution]
       intro a b hab
       rw [Sequence.equiv_iff] at *
       intro ε hε
       obtain ⟨N, hN⟩ := hab ε hε
       use N
       intro n hn
       rw [abs_sub_comm]
       exact hN n hn
     trans := by
       -- [Exercise solution]
       intro a b c hab hbc
       exact Sequence.equiv_trans hab hbc
  }

theorem CauchySequence.equiv_iff (a b: CauchySequence) : a ≈ b ↔ Sequence.Equiv a b := by rfl

/-- Every constant sequence is Cauchy. -/
theorem Sequence.IsCauchy.const (a:ℚ) : ((fun _:ℕ ↦ a):Sequence).IsCauchy := by
  -- [Exercise solution]
  rw [Sequence.IsCauchy.coe]
  intro ε hε
  use 0
  intro j _ k _
  simp [Section_4_3.dist_eq, hε.le]

instance CauchySequence.instZero : Zero CauchySequence where
  zero := CauchySequence.mk' (a := fun _: ℕ ↦ 0) (Sequence.IsCauchy.const (0:ℚ))

abbrev Real := Quotient CauchySequence.instSetoid

open Classical in
/--
  It is convenient in Lean to assign the "dummy" value of {lean}`0` to {lean}`LIM a` when {lean}`a` is not Cauchy.
  This requires classical logic, because the property of being Cauchy is not computable or
  decidable.
-/
noncomputable abbrev LIM (a:ℕ → ℚ) : Real :=
  Quotient.mk _ (if h : (a:Sequence).IsCauchy then CauchySequence.mk' h else (0:CauchySequence))

theorem LIM_def {a:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) :
    LIM a = Quotient.mk _ (CauchySequence.mk' ha) := by
  rw [LIM, dite_eq_left ha]

/-- Definition 5.3.1 (Real numbers) -/
theorem Real.eq_lim (x:Real) : ∃ (a:ℕ → ℚ), (a:Sequence).IsCauchy ∧ x = LIM a := by
  apply Quotient.ind _ x; intro a; use (a:ℕ → ℚ)
  observe : ((a:ℕ → ℚ):Sequence) = a.toSequence
  rw [this, LIM_def (by convert a.cauchy)]
  refine ⟨ a.cauchy, ?_ ⟩
  congr; ext n; simp; replace := congr($this n); simp_all

/-- Definition 5.3.1 (Real numbers) -/
theorem Real.LIM_eq_LIM {a b:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) (hb: (b:Sequence).IsCauchy) :
  LIM a = LIM b ↔ Sequence.Equiv a b := by
  constructor
  . intro h; replace h := Quotient.exact h
    rwa [dite_eq_left ha, dite_eq_left hb, CauchySequence.equiv_iff] at h
  intro h; apply Quotient.sound
  rwa [dite_eq_left ha, dite_eq_left hb, CauchySequence.equiv_iff]

/-- Lemma 5.3.6 (Sum of Cauchy sequences is Cauchy). -/
theorem Sequence.IsCauchy.add {a b:ℕ → ℚ}  (ha: (a:Sequence).IsCauchy) (hb: (b:Sequence).IsCauchy) :
    (a + b:Sequence).IsCauchy := by
  -- This proof is written to follow the structure of the original text.
  rw [coe] at *
  intro ε hε
  obtain ⟨N1, ha⟩ := ha _ (half_pos hε)
  obtain ⟨N2, hb⟩ := hb _ (half_pos hε)
  use max N1 N2
  intro j hj k hk
  have h1 := ha j ?_ k ?_ <;> try omega
  have h2 := hb j ?_ k ?_ <;> try omega
  simp [Section_4_3.dist] at *; rw [←Rat.Close] at *
  convert Section_4_3.add_close h1 h2
  linarith

/-- Lemma 5.3.7 (Sum of equivalent sequences is equivalent, left). -/
theorem Sequence.add_equiv_left {a a':ℕ → ℚ} (b:ℕ → ℚ) (haa': Equiv a a') :
    Equiv (a + b) (a' + b) := by
  -- This proof is written to follow the structure of the original text.
  rw [equiv_def] at *
  peel 2 haa' with ε hε haa'
  rw [Rat.eventuallyClose_def] at *
  obtain ⟨N, haa'⟩ := haa'; use N
  simp [Rat.closeSeq_def] at *
  peel 5 haa' with n hn hN _ _ haa'
  simp [hn, hN] at *
  convert Section_4_3.add_close haa' (Section_4_3.close_refl (b n.toNat))
  simp

/-- Lemma 5.3.7 (Sum of equivalent sequences is equivalent, right). -/
theorem Sequence.add_equiv_right {b b':ℕ → ℚ} (a:ℕ → ℚ) (hbb': Equiv b b') :
    Equiv (a + b) (a + b') := by simp_rw [add_comm]; exact add_equiv_left _ hbb'

/-- Lemma 5.3.7 (Sum of equivalent sequences is equivalent). -/
theorem Sequence.add_equiv {a b a' b':ℕ → ℚ} (haa': Equiv a a')
  (hbb': Equiv b b') :
    Equiv (a + b) (a' + b') :=
  equiv_trans (add_equiv_left _ haa') (add_equiv_right _ hbb')

/-- Definition 5.3.4 (Addition of reals) -/
noncomputable instance Real.add_inst : Add Real where
  add := fun x y ↦
    Quotient.liftOn₂ x y (fun a b ↦ LIM (a + b)) (by
      intro a b a' b' _ _
      change LIM ((a:ℕ → ℚ) + (b:ℕ → ℚ)) = LIM ((a':ℕ → ℚ) + (b':ℕ → ℚ))
      rw [LIM_eq_LIM]
      . solve_by_elim [Sequence.add_equiv]
      all_goals apply Sequence.IsCauchy.add <;> rw [CauchySequence.coe_to_sequence] <;> convert @CauchySequence.cauchy ?_
      )

/-- Definition 5.3.4 (Addition of reals) -/
theorem Real.LIM_add {a b:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) (hb: (b:Sequence).IsCauchy) :
  LIM a + LIM b = LIM (a + b) := by
  rw [LIM_def ha, LIM_def hb]
  change LIM ((CauchySequence.mk' ha : ℕ → ℚ) + (CauchySequence.mk' hb : ℕ → ℚ)) = _
  simp only [CauchySequence.coe_coe]


/-- Proposition 5.3.10 (Product of Cauchy sequences is Cauchy) -/
theorem Sequence.IsCauchy.mul {a b:ℕ → ℚ}  (ha: (a:Sequence).IsCauchy) (hb: (b:Sequence).IsCauchy) :
    (a * b:Sequence).IsCauchy := by
  -- [Exercise solution]
  obtain ⟨Ma, hMa, hba⟩ := Sequence.isBounded_of_isCauchy ha
  obtain ⟨Mb, hMb, hbb⟩ := Sequence.isBounded_of_isCauchy hb
  set M : ℚ := max Ma Mb + 1
  have hM : M > 0 := by positivity
  have ha_bound : ∀ n : ℕ, |a n| ≤ M := fun n ↦ by
    have h := hba n
    rw [Sequence.eval_coe] at h
    linarith [le_max_left Ma Mb]
  have hb_bound : ∀ n : ℕ, |b n| ≤ M := fun n ↦ by
    have h := hbb n
    rw [Sequence.eval_coe] at h
    linarith [le_max_right Ma Mb]
  rw [Sequence.IsCauchy.coe] at *
  intro ε hε
  set δ : ℚ := ε / (2 * M)
  have hδ : δ > 0 := by positivity
  obtain ⟨N₁, hN₁⟩ := ha δ hδ
  obtain ⟨N₂, hN₂⟩ := hb δ hδ
  use max N₁ N₂
  intro j hj k hk
  have h1 := hN₁ j (le_trans (le_max_left N₁ N₂) hj) k (le_trans (le_max_left N₁ N₂) hk)
  have h2 := hN₂ j (le_trans (le_max_right N₁ N₂) hj) k (le_trans (le_max_right N₁ N₂) hk)
  simp only [Section_4_3.dist_eq, Pi.mul_apply] at h1 h2 ⊢
  calc
    |a j * b j - a k * b k|
      = |(a j - a k) * b j + a k * (b j - b k)| := by ring_nf
    _ ≤ |(a j - a k) * b j| + |a k * (b j - b k)| := abs_add_le _ _
    _ = |a j - a k| * |b j| + |a k| * |b j - b k| := by rw [abs_mul, abs_mul]
    _ ≤ δ * M + M * δ := by
      apply add_le_add
      · exact mul_le_mul h1 (hb_bound j) (abs_nonneg _) (by positivity)
      · exact mul_le_mul (ha_bound k) h2 (abs_nonneg _) (by positivity)
    _ = ε := by dsimp [δ]; field_simp [hM.ne']; ring

/-- Proposition 5.3.10 (Product of equivalent sequences is equivalent, left) / Exercise 5.3.2. -/
theorem Sequence.mul_equiv_left {a a':ℕ → ℚ} (b:ℕ → ℚ) (hb : (b:Sequence).IsCauchy) (haa': Equiv a a') :
  Equiv (a * b) (a' * b) := by
  -- [Exercise solution]
  obtain ⟨Mb, hMb, hbb⟩ := Sequence.isBounded_of_isCauchy hb
  set M : ℚ := Mb + 1
  have hM : M > 0 := by positivity
  have hb_bound : ∀ n : ℕ, |b n| ≤ M := fun n ↦ by
    have h := hbb n
    rw [Sequence.eval_coe] at h
    linarith
  rw [equiv_iff] at *
  intro ε hε
  obtain ⟨N, hN⟩ := haa' (ε / M) (by positivity)
  use N
  intro n hn
  have hn_a := hN n hn
  calc
    |(a * b) n - (a' * b) n|
      = |(a n - a' n) * b n| := by simp only [Pi.mul_apply]; ring_nf
    _ = |a n - a' n| * |b n| := abs_mul _ _
    _ ≤ (ε / M) * M := mul_le_mul hn_a (hb_bound n) (abs_nonneg _) (by positivity)
    _ = ε := by field_simp [hM.ne']

/-- Proposition 5.3.10 (Product of equivalent sequences is equivalent, right) / Exercise 5.3.2. -/
theorem Sequence.mul_equiv_right {b b':ℕ → ℚ} (a:ℕ → ℚ)  (ha : (a:Sequence).IsCauchy)  (hbb': Equiv b b') :
  Equiv (a * b) (a * b') := by simp_rw [mul_comm]; exact mul_equiv_left a ha hbb'

/-- Proposition 5.3.10 (Product of equivalent sequences is equivalent) / Exercise 5.3.2. -/
theorem Sequence.mul_equiv
  {a b a' b':ℕ → ℚ}
  (ha : (a:Sequence).IsCauchy)
  (hb' : (b':Sequence).IsCauchy)
  (haa': Equiv a a')
  (hbb': Equiv b b') : Equiv (a * b) (a' * b') :=
    equiv_trans (mul_equiv_right _ ha hbb') (mul_equiv_left _ hb' haa')

/-- Definition 5.3.9 (Product of reals) -/
noncomputable instance Real.mul_inst : Mul Real where
  mul := fun x y ↦
    Quotient.liftOn₂ x y (fun a b ↦ LIM (a * b)) (by
      intro a b a' b' haa' hbb'
      change LIM ((a:ℕ → ℚ) * (b:ℕ → ℚ)) = LIM ((a':ℕ → ℚ) * (b':ℕ → ℚ))
      rw [LIM_eq_LIM]
      . exact Sequence.mul_equiv (by rw [CauchySequence.coe_to_sequence]; exact a.cauchy) (by rw [CauchySequence.coe_to_sequence]; exact b'.cauchy) haa' hbb'
      all_goals apply Sequence.IsCauchy.mul <;> rw [CauchySequence.coe_to_sequence] <;> convert @CauchySequence.cauchy ?_
      )

theorem Real.LIM_mul {a b:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) (hb: (b:Sequence).IsCauchy) :
  LIM a * LIM b = LIM (a * b) := by
  rw [LIM_def ha, LIM_def hb]
  change LIM ((CauchySequence.mk' ha : ℕ → ℚ) * (CauchySequence.mk' hb : ℕ → ℚ)) = _
  simp only [CauchySequence.coe_coe]

instance Real.instRatCast : RatCast Real where
  ratCast := fun q ↦
    Quotient.mk _ (CauchySequence.mk' (a := fun _ ↦ q) (Sequence.IsCauchy.const q))

theorem Real.ratCast_def (q:ℚ) : (q:Real) = LIM (fun _ ↦ q) := by rw [LIM_def]; rfl

/-- Exercise 5.3.3 -/
@[simp]
theorem Real.ratCast_inj (q r:ℚ) : (q:Real) = (r:Real) ↔ q = r := by
  -- [Exercise solution]
  constructor
  · intro h
    rw [ratCast_def, ratCast_def,
        LIM_eq_LIM (Sequence.IsCauchy.const q) (Sequence.IsCauchy.const r),
        Sequence.equiv_iff] at h
    apply (Section_4_3.eq_if_close q r).mpr
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact hN N (le_refl N)
  · intro h
    rw [h]

instance Real.instOfNat {n:ℕ} : OfNat Real n where
  ofNat := ((n:ℚ):Real)

instance Real.instNatCast : NatCast Real where
  natCast n := ((n:ℚ):Real)

@[simp]
theorem Real.LIM.zero : LIM (fun _ ↦ (0:ℚ)) = 0 := by rw [←ratCast_def 0]; rfl

instance Real.instIntCast : IntCast Real where
  intCast n := ((n:ℚ):Real)

/-- {name (full := RatCast.ratCast)}`ratCast` distributes over addition -/
theorem Real.ratCast_add (a b:ℚ) : (a:Real) + (b:Real) = (a+b:ℚ) := by
  -- [Exercise solution]
  rw [ratCast_def, ratCast_def, ratCast_def,
      LIM_add (Sequence.IsCauchy.const a) (Sequence.IsCauchy.const b)]
  rfl

/-- {name (full := RatCast.ratCast)}`ratCast` distributes over multiplication -/
theorem Real.ratCast_mul (a b:ℚ) : (a:Real) * (b:Real) = (a*b:ℚ) := by
  -- [Exercise solution]
  rw [ratCast_def, ratCast_def, ratCast_def,
      LIM_mul (Sequence.IsCauchy.const a) (Sequence.IsCauchy.const b)]
  rfl

noncomputable instance Real.instNeg : Neg Real where
  neg x := ((-1:ℚ):Real) * x

/-- {name (full := RatCast.ratCast)}`ratCast` commutes with negation -/
theorem Real.neg_ratCast (a:ℚ) : -(a:Real) = (-a:ℚ) := by
  -- [Exercise solution]
  change ((-1:ℚ):Real) * (a:Real) = (-a:ℚ)
  rw [ratCast_mul]
  ring_nf

/-- It may be possible to omit the {name (full := Sequence.IsCauchy)}`IsCauchy` hypothesis here. -/
theorem Real.neg_LIM (a:ℕ → ℚ) (ha: (a:Sequence).IsCauchy) : -LIM a = LIM (-a) := by
  -- [Exercise solution]
  change ((-1:ℚ):Real) * LIM a = LIM (-a)
  rw [ratCast_def (-1), LIM_mul (Sequence.IsCauchy.const (-1)) ha]
  congr 1
  ext n
  simp

theorem Sequence.IsCauchy.neg (a:ℕ → ℚ) (ha: (a:Sequence).IsCauchy) :
    ((-a:ℕ → ℚ):Sequence).IsCauchy := by
  -- [Exercise solution]
  rw [Sequence.IsCauchy.coe] at *
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  use N
  intro j hj k hk
  have h := hN j hj k hk
  simp only [Section_4_3.dist_eq, Pi.neg_apply] at h ⊢
  rw [show |-a j - -a k| = |a j - a k| by rw [← abs_neg]; congr 1; ring]
  exact h

/-- Proposition 5.3.11 (laws of algebra) -/
noncomputable instance Real.addGroup_inst : AddGroup Real :=
  AddGroup.ofLeftAxioms
    (by
      -- [Exercise solution]
      intro x y z
      obtain ⟨a, ha, rfl⟩ := Real.eq_lim x
      obtain ⟨b, hb, rfl⟩ := Real.eq_lim y
      obtain ⟨c, hc, rfl⟩ := Real.eq_lim z
      rw [LIM_add ha hb, LIM_add (ha.add hb) hc, LIM_add hb hc, LIM_add ha (hb.add hc), add_assoc])
    (by
      -- [Exercise solution]
      intro x
      obtain ⟨a, ha, rfl⟩ := Real.eq_lim x
      rw [← LIM.zero, LIM_add (Sequence.IsCauchy.const 0) ha]
      congr 1
      ext n
      simp)
    (by
      -- [Exercise solution]
      intro x
      obtain ⟨a, ha, rfl⟩ := Real.eq_lim x
      rw [neg_LIM a ha, LIM_add (Sequence.IsCauchy.neg a ha) ha, ← LIM.zero]
      congr 1
      ext n
      simp)

theorem Real.sub_eq_add_neg (x y:Real) : x - y = x + (-y) := rfl

theorem Sequence.IsCauchy.sub {a b:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) (hb: (b:Sequence).IsCauchy) :
    ((a-b:ℕ → ℚ):Sequence).IsCauchy := by
  -- [Exercise solution]
  rw [sub_eq_add_neg]
  exact ha.add (Sequence.IsCauchy.neg b hb)

/-- {name}`LIM` distributes over subtraction -/
theorem Real.LIM_sub {a b:ℕ → ℚ} (ha: (a:Sequence).IsCauchy) (hb: (b:Sequence).IsCauchy) :
  LIM a - LIM b = LIM (a - b) := by
  -- [Exercise solution]
  rw [Real.sub_eq_add_neg, neg_LIM b hb, LIM_add ha (Sequence.IsCauchy.neg b hb),
      ← _root_.sub_eq_add_neg]

/-- {name (full := RatCast.ratCast)}`ratCast` distributes over subtraction -/
theorem Real.ratCast_sub (a b:ℚ) : (a:Real) - (b:Real) = (a-b:ℚ) := by
  -- [Exercise solution]
  rw [Real.sub_eq_add_neg, neg_ratCast, ratCast_add, ← _root_.sub_eq_add_neg]

/-- Proposition 5.3.11 (laws of algebra) -/
noncomputable instance Real.instAddCommGroup : AddCommGroup Real where
  add_comm := by
    -- [Exercise solution]
    intro x y
    obtain ⟨a, ha, rfl⟩ := Real.eq_lim x
    obtain ⟨b, hb, rfl⟩ := Real.eq_lim y
    rw [LIM_add ha hb, LIM_add hb ha, add_comm]

/-- Proposition 5.3.11 (laws of algebra) -/
noncomputable instance Real.instCommMonoid : CommMonoid Real where
  mul_comm := by
    -- [Exercise solution]
    intro x y
    obtain ⟨a, ha, rfl⟩ := Real.eq_lim x
    obtain ⟨b, hb, rfl⟩ := Real.eq_lim y
    rw [LIM_mul ha hb, LIM_mul hb ha, mul_comm]
  mul_assoc := by
    -- [Exercise solution]
    intro x y z
    obtain ⟨a, ha, rfl⟩ := Real.eq_lim x
    obtain ⟨b, hb, rfl⟩ := Real.eq_lim y
    obtain ⟨c, hc, rfl⟩ := Real.eq_lim z
    rw [LIM_mul ha hb, LIM_mul (ha.mul hb) hc, LIM_mul hb hc, LIM_mul ha (hb.mul hc), mul_assoc]
  one_mul := by
    -- [Exercise solution]
    intro x
    obtain ⟨a, ha, rfl⟩ := Real.eq_lim x
    rw [show (1:Real) = ((1:ℚ):Real) by rfl, ratCast_def 1,
        LIM_mul (Sequence.IsCauchy.const 1) ha]
    congr 1
    ext n
    simp
  mul_one := by
    -- [Exercise solution]
    intro x
    obtain ⟨a, ha, rfl⟩ := Real.eq_lim x
    rw [show (1:Real) = ((1:ℚ):Real) by rfl, ratCast_def 1,
        LIM_mul ha (Sequence.IsCauchy.const 1)]
    congr 1
    ext n
    simp

/-- Proposition 5.3.11 (laws of algebra) -/
noncomputable instance Real.instCommRing : CommRing Real where
  left_distrib := by
    -- [Exercise solution]
    intro x y z
    obtain ⟨a, ha, rfl⟩ := Real.eq_lim x
    obtain ⟨b, hb, rfl⟩ := Real.eq_lim y
    obtain ⟨c, hc, rfl⟩ := Real.eq_lim z
    rw [LIM_add hb hc, LIM_mul ha (hb.add hc),
        LIM_mul ha hb, LIM_mul ha hc, LIM_add (ha.mul hb) (ha.mul hc), mul_add]
  right_distrib := by
    -- [Exercise solution]
    intro x y z
    obtain ⟨a, ha, rfl⟩ := Real.eq_lim x
    obtain ⟨b, hb, rfl⟩ := Real.eq_lim y
    obtain ⟨c, hc, rfl⟩ := Real.eq_lim z
    rw [LIM_add ha hb, LIM_mul (ha.add hb) hc,
        LIM_mul ha hc, LIM_mul hb hc, LIM_add (ha.mul hc) (hb.mul hc), add_mul]
  zero_mul := by
    -- [Exercise solution]
    intro x
    obtain ⟨a, ha, rfl⟩ := Real.eq_lim x
    rw [← LIM.zero, LIM_mul (Sequence.IsCauchy.const 0) ha]
    congr 1
    ext n
    simp
  mul_zero := by
    -- [Exercise solution]
    intro x
    obtain ⟨a, ha, rfl⟩ := Real.eq_lim x
    rw [← LIM.zero, LIM_mul ha (Sequence.IsCauchy.const 0)]
    congr 1
    ext n
    simp
  mul_assoc := by
    -- [Exercise solution]
    exact Real.instCommMonoid.mul_assoc
  natCast_succ := by
    -- [Exercise solution]
    intro n
    change (((n + 1 : ℕ) : ℚ) : Real) = ((n : ℚ) : Real) + ((1 : ℚ) : Real)
    rw [ratCast_add]
    congr 1
    push_cast
    rfl
  intCast_negSucc := by
    -- [Exercise solution]
    intro n
    change ((Int.negSucc n : ℚ) : Real) = -(((n + 1 : ℕ) : ℚ) : Real)
    rw [neg_ratCast]
    congr 1

abbrev Real.ratCast_hom : ℚ →+* Real where
  toFun := RatCast.ratCast
  map_zero' := by
    -- [Exercise solution]
    rfl
  map_one' := by
    -- [Exercise solution]
    rfl
  map_add' := by
    -- [Exercise solution]
    intro a b
    exact (ratCast_add a b).symm
  map_mul' := by
    -- [Exercise solution]
    intro a b
    exact (ratCast_mul a b).symm

/--
  Definition 5.3.12 (sequences bounded away from zero). Sequences are indexed to start from zero
  as this is more convenient for Mathlib purposes.
-/
abbrev BoundedAwayZero (a:ℕ → ℚ) : Prop :=
  ∃ (c:ℚ), c > 0 ∧ ∀ n, |a n| ≥ c

theorem bounded_away_zero_def (a:ℕ → ℚ) : BoundedAwayZero a ↔
  ∃ (c:ℚ), c > 0 ∧ ∀ n, |a n| ≥ c := by rfl

/-- Examples 5.3.13 -/
example : BoundedAwayZero (fun n ↦ (-1)^n) := by use 1; simp

/-- Examples 5.3.13 -/
example : ¬ BoundedAwayZero (fun n ↦ 10^(-(n:ℤ)-1)) := by
  -- [Exercise solution]
  rw [bounded_away_zero_def]
  rintro ⟨c, hc, h⟩
  have hpow : ∀ n : ℕ, (n : ℚ) ≤ (10 : ℚ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h1 : (1 : ℚ) ≤ (10 : ℚ) ^ n := one_le_pow₀ (by norm_num)
      rw [Nat.cast_succ, pow_succ]
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  specialize h N
  rw [abs_of_pos (by positivity)] at h
  have hN_pos : (0 : ℚ) < N := lt_trans (by positivity) hN
  have hle : (10 : ℚ) ^ (-(N : ℤ) - 1) ≤ 1 / (N : ℚ) := by
    have h1 : (10 : ℚ) ^ (-(N : ℤ) - 1) = 1 / (10 : ℚ) ^ (N + 1) := by
      rw [show -(N : ℤ) - 1 = -((N + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, one_div]
    rw [h1]
    have h2 : (N : ℚ) ≤ (10 : ℚ) ^ (N + 1) := by
      have := hpow (N + 1)
      push_cast at this
      linarith
    exact one_div_le_one_div_of_le hN_pos h2
  have hlt : 1 / (N : ℚ) < c := by
    rw [div_lt_iff₀ hN_pos]
    rw [div_lt_iff₀ hc] at hN
    linarith
  linarith

/-- Examples 5.3.13 -/
example : ¬ BoundedAwayZero (fun n ↦ 1 - 10^(-(n:ℤ))) := by
  -- [Exercise solution]
  rw [bounded_away_zero_def]
  rintro ⟨c, hc, h⟩
  specialize h 0
  norm_num at h
  linarith

/-- Examples 5.3.13 -/
example : BoundedAwayZero (fun n ↦ 10^(n+1)) := by
  use 1, by norm_num
  intro n; dsimp
  rw [abs_of_nonneg (by positivity), show (1:ℚ) = 10^0 by norm_num]
  gcongr <;> grind

/-- Examples 5.3.13 -/
example : ¬ ((fun (n:ℕ) ↦ (10:ℚ)^(n+1)):Sequence).IsBounded := by
  -- [Exercise solution]
  rw [Sequence.isBounded_def]
  rintro ⟨M, _, h⟩
  have hpow : ∀ n : ℕ, (n : ℚ) ≤ (10 : ℚ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h1 : (1 : ℚ) ≤ (10 : ℚ) ^ n := one_le_pow₀ (by norm_num)
      rw [Nat.cast_succ, pow_succ]
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt M
  specialize h N
  rw [Sequence.eval_coe, abs_of_nonneg (by positivity)] at h
  have hN1 : (N : ℚ) ≤ (10 : ℚ) ^ (N + 1) := by
    have := hpow (N + 1)
    push_cast at this
    linarith
  linarith

/-- Lemma 5.3.14 -/
theorem Real.boundedAwayZero_of_nonzero {x:Real} (hx: x ≠ 0) :
    ∃ a:ℕ → ℚ, (a:Sequence).IsCauchy ∧ BoundedAwayZero a ∧ x = LIM a := by
  -- This proof is written to follow the structure of the original text.
  obtain ⟨ b, hb, rfl ⟩ := eq_lim x
  simp only [←LIM.zero, ne_eq] at hx
  rw [LIM_eq_LIM hb (by convert Sequence.IsCauchy.const 0), Sequence.equiv_iff] at hx
  simp at hx
  obtain ⟨ε, hε, hx⟩ := hx
  obtain ⟨N, hb'⟩ := (Sequence.IsCauchy.coe _).mp hb _ (half_pos hε)
  obtain ⟨n₀, hn₀, hx⟩ := hx N
  have how : ∀ j ≥ N, |b j| ≥ ε/2 := by
    -- [Exercise solution]
    intro j hj
    have hdist : |b n₀ - b j| ≤ ε / 2 := hb' n₀ hn₀ j hj
    have htri : |b n₀| ≤ |b n₀ - b j| + |b j| := by
      calc
        |b n₀| = |(b n₀ - b j) + b j| := by ring_nf
        _ ≤ |b n₀ - b j| + |b j| := abs_add_le _ _
    linarith
  set a : ℕ → ℚ := fun n ↦ if n < n₀ then ε/2 else b n
  have not_hard : Sequence.Equiv a b := by
    -- [Exercise solution]
    rw [Sequence.equiv_iff]
    intro δ hδ
    use n₀
    intro n hn
    have hna : a n = b n := by simp [a, not_lt_of_ge hn]
    rw [hna, sub_self, abs_zero]
    exact hδ.le
  have ha := (Sequence.isCauchy_of_equiv not_hard).mpr hb
  refine ⟨ a, ha, ?_, by rw [(LIM_eq_LIM ha hb).mpr not_hard] ⟩
  rw [bounded_away_zero_def]
  use ε/2, half_pos hε
  intro n; by_cases hn: n < n₀ <;> simp [a, hn, le_abs_self _]
  grind

/--
  This result was not explicitly stated in the text, but is needed in the theory. It's a good
  exercise, so I'm setting it as such.
-/
theorem Real.lim_of_boundedAwayZero {a:ℕ → ℚ} (ha: BoundedAwayZero a)
  (ha_cauchy: (a:Sequence).IsCauchy) :
    LIM a ≠ 0 := by
  -- [Exercise solution]
  intro h
  rw [← LIM.zero, LIM_eq_LIM ha_cauchy (Sequence.IsCauchy.const 0), Sequence.equiv_iff] at h
  obtain ⟨c, hc, ha_bound⟩ := ha
  obtain ⟨N, hN⟩ := h (c / 2) (half_pos hc)
  have h1 := hN N (le_refl N)
  have h2 := ha_bound N
  simp only [sub_zero] at h1
  linarith

theorem Real.nonzero_of_boundedAwayZero {a:ℕ → ℚ} (ha: BoundedAwayZero a) (n: ℕ) : a n ≠ 0 := by
   obtain ⟨c, hc, ha⟩ := ha; specialize ha n; contrapose! ha; simp [ha, hc]

/-- Lemma 5.3.15 -/
theorem Real.inv_isCauchy_of_boundedAwayZero {a:ℕ → ℚ} (ha: BoundedAwayZero a)
  (ha_cauchy: (a:Sequence).IsCauchy) :
    ((a⁻¹:ℕ → ℚ):Sequence).IsCauchy := by
  -- This proof is written to follow the structure of the original text.
  have ha' (n:ℕ) : a n ≠ 0 := nonzero_of_boundedAwayZero ha n
  rw [bounded_away_zero_def] at ha; obtain ⟨c, hc, ha⟩ := ha
  simp_rw [Sequence.IsCauchy.coe, Section_4_3.dist_eq] at ha_cauchy ⊢
  intro ε hε; specialize ha_cauchy (c^2 * ε) (by positivity)
  obtain ⟨N, ha_cauchy⟩ := ha_cauchy; use N;
  peel 4 ha_cauchy with n hn m hm ha_cauchy
  calc
    _ = |(a m - a n) / (a m * a n)| := by
        congr; simp only [Pi.inv_apply]; field_simp [ha' m, ha' n]
    _ ≤ |a m - a n| / c^2 := by rw [abs_div, abs_mul, sq]; gcongr <;> solve_by_elim
    _ = |a n - a m| / c^2 := by rw [abs_sub_comm]
    _ ≤ (c^2 * ε) / c^2 := by gcongr
    _ = ε := by field_simp [hc]

/-- Lemma 5.3.17 (Reciprocation is well-defined) -/
theorem Real.inv_of_equiv {a b:ℕ → ℚ} (ha: BoundedAwayZero a)
  (ha_cauchy: (a:Sequence).IsCauchy) (hb: BoundedAwayZero b)
  (hb_cauchy: (b:Sequence).IsCauchy) (hlim: LIM a = LIM b) :
    LIM a⁻¹ = LIM b⁻¹ := by
  -- This proof is written to follow the structure of the original text.
  set P := LIM a⁻¹ * LIM a * LIM b⁻¹
  have hainv_cauchy := Real.inv_isCauchy_of_boundedAwayZero ha ha_cauchy
  have hbinv_cauchy := Real.inv_isCauchy_of_boundedAwayZero hb hb_cauchy
  have haainv_cauchy := hainv_cauchy.mul ha_cauchy
  have habinv_cauchy := hainv_cauchy.mul hb_cauchy
  have claim1 : P = LIM b⁻¹ := by
    simp only [P, LIM_mul hainv_cauchy ha_cauchy, LIM_mul haainv_cauchy hbinv_cauchy]
    rcongr n; simp [nonzero_of_boundedAwayZero ha n]
  have claim2 : P = LIM a⁻¹ := by
    simp only [P, hlim, LIM_mul hainv_cauchy hb_cauchy, LIM_mul habinv_cauchy hbinv_cauchy]
    rcongr n; simp [nonzero_of_boundedAwayZero hb n]
  grind

open Classical in
/--
  Definition 5.3.16 (Reciprocation of real numbers).  Requires classical logic because we need to
  assign a "junk" value to the inverse of 0.
-/
noncomputable instance Real.instInv : Inv Real where
  inv x := if h: x ≠ 0 then LIM (boundedAwayZero_of_nonzero h).choose⁻¹ else 0

theorem Real.inv_def {a:ℕ → ℚ} (h: BoundedAwayZero a) (hc: (a:Sequence).IsCauchy) :
    (LIM a)⁻¹ = LIM a⁻¹ := by
  observe hx : LIM a ≠ 0
  set x := LIM a
  have ⟨ h1, h2, h3 ⟩ := (boundedAwayZero_of_nonzero hx).choose_spec
  simp [Inv.inv, hx]
  exact inv_of_equiv h2 h1 h hc h3.symm

@[simp]
theorem Real.inv_zero : (0:Real)⁻¹ = 0 := by simp [Inv.inv]

theorem Real.self_mul_inv {x:Real} (hx: x ≠ 0) : x * x⁻¹ = 1 := by
  -- [Exercise solution]
  obtain ⟨a, ha_cauchy, ha_baz, rfl⟩ := boundedAwayZero_of_nonzero hx
  have hainv_cauchy := inv_isCauchy_of_boundedAwayZero ha_baz ha_cauchy
  rw [inv_def ha_baz ha_cauchy, LIM_mul ha_cauchy hainv_cauchy,
      show (1:Real) = ((1:ℚ):Real) by rfl, ratCast_def 1]
  congr 1
  ext n
  simp [nonzero_of_boundedAwayZero ha_baz n]

theorem Real.inv_mul_self {x:Real} (hx: x ≠ 0) : x⁻¹ * x = 1 := by
  -- [Exercise solution]
  rw [mul_comm, self_mul_inv hx]

lemma BoundedAwayZero.const {q : ℚ} (hq : q ≠ 0) : BoundedAwayZero fun _ ↦ q := by
  use |q|; simp [hq]

theorem Real.inv_ratCast (q:ℚ) : (q:Real)⁻¹ = (q⁻¹:ℚ) := by
  by_cases h : q = 0
  . rw [h, ← show (0:Real) = (0:ℚ) by norm_cast]; norm_num; norm_cast
  simp_rw [ratCast_def, inv_def (BoundedAwayZero.const h) (by apply Sequence.IsCauchy.const)]; congr

/-- Default definition of division. -/
noncomputable instance Real.instDivInvMonoid : DivInvMonoid Real where

theorem Real.div_eq (x y:Real) : x/y = x * y⁻¹ := rfl

noncomputable instance Real.instField : Field Real where
  exists_pair_ne := by
    -- [Exercise solution]
    use 0, 1
    change ((0:ℚ):Real) ≠ ((1:ℚ):Real)
    rw [ne_eq, ratCast_inj]
    norm_num
  mul_inv_cancel := by
    -- [Exercise solution]
    intro x hx
    exact self_mul_inv hx
  inv_zero := by
    -- [Exercise solution]
    exact inv_zero
  ratCast_def := by
    -- [Exercise solution]
    intro q
    rw [Real.div_eq,
        show (q.num : Real) = ((q.num : ℚ) : Real) by rfl,
        show (q.den : Real) = ((q.den : ℚ) : Real) by rfl,
        Real.inv_ratCast, Real.ratCast_mul, ← _root_.div_eq_mul_inv, Rat.num_div_den]
  qsmul := _
  nnqsmul := _

theorem Real.mul_right_cancel₀ {x y z:Real} (hz: z ≠ 0) (h: x * z = y * z) : x = y := by
  -- [Exercise solution]
  calc
    x = x * 1 := (mul_one x).symm
    _ = x * (z * z⁻¹) := by rw [self_mul_inv hz]
    _ = (x * z) * z⁻¹ := (mul_assoc x z z⁻¹).symm
    _ = (y * z) * z⁻¹ := by rw [h]
    _ = y * (z * z⁻¹) := mul_assoc y z z⁻¹
    _ = y * 1 := by rw [self_mul_inv hz]
    _ = y := mul_one y

theorem Real.mul_right_nocancel : ¬ ∀ (x y z:Real), (hz: z = 0) → (x * z = y * z) → x = y := by
  -- [Exercise solution]
  push Not
  use 0, 1, 0
  refine ⟨rfl, by ring, ?_⟩
  change ((0:ℚ):Real) ≠ ((1:ℚ):Real)
  rw [ne_eq, ratCast_inj]
  norm_num

/-- Exercise 5.3.4 -/
theorem Real.IsBounded.equiv {a b:ℕ → ℚ} (ha: (a:Sequence).IsBounded) (hab: Sequence.Equiv a b) :
    (b:Sequence).IsBounded := by
  -- [Exercise solution]
  rw [Sequence.isBounded_def] at ha ⊢
  obtain ⟨M, hM, ha_bound⟩ := ha
  rw [Sequence.equiv_iff] at hab
  obtain ⟨N, hN⟩ := hab 1 zero_lt_one
  obtain ⟨M', hM', hb_fin⟩ := IsBounded.finite (fun i : Fin N ↦ b i)
  refine ⟨max (M + 1) M', by positivity, ?_⟩
  intro n
  by_cases hn0 : n < 0
  · rw [(b : Sequence).vanish n (by simpa [Sequence.n0_coe] using hn0), abs_zero]
    positivity
  · lift n to ℕ using (not_lt.mp hn0)
    rw [Sequence.eval_coe]
    by_cases hnN : n < N
    · have hfin := hb_fin ⟨n, hnN⟩
      exact le_trans hfin (le_max_right _ _)
    · have hn_ge : N ≤ n := not_lt.mp hnN
      have ha_n : |a n| ≤ M := by
        have := ha_bound n
        rwa [Sequence.eval_coe] at this
      have hab_n : |a n - b n| ≤ 1 := hN n hn_ge
      have htri : |b n| ≤ |a n| + |a n - b n| := by
        have h1 : |a n + (b n - a n)| ≤ |a n| + |b n - a n| := abs_add_le (a n) (b n - a n)
        rw [show a n + (b n - a n) = b n by ring, abs_sub_comm] at h1
        exact h1
      have hb_le : |b n| ≤ M + 1 := by linarith
      exact le_trans hb_le (le_max_left _ _)

/--
  Same as {name}`Sequence.IsCauchy.harmonic` but reindexing the sequence as a₀ = 1, a₁ = 1/2, ...
  This form is more convenient for the upcoming proof of Theorem 5.5.9.
-/
theorem Sequence.IsCauchy.harmonic' : ((fun n ↦ 1/((n:ℚ)+1): ℕ → ℚ):Sequence).IsCauchy := by
  rw [coe]; intro ε hε; obtain ⟨N, h1, h2⟩ := (mk _).mp harmonic ε hε
  use N.toNat; intro j _ k _; specialize h2 (j+1) _ (k+1) _ <;> try omega
  simp_all

/-- Exercise 5.3.5 -/
theorem Real.LIM.harmonic : LIM (fun n ↦ 1/((n:ℚ)+1)) = 0 := by
  -- [Exercise solution]
  rw [← LIM.zero, Real.LIM_eq_LIM Sequence.IsCauchy.harmonic' (Sequence.IsCauchy.const 0),
      Sequence.equiv_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  use N
  intro n hn
  have hN_pos : (0 : ℚ) < N + 1 := by positivity
  have hn_ge : (N : ℚ) + 1 ≤ (n : ℚ) + 1 := by gcongr
  have h1 : 1 / ((n : ℚ) + 1) ≤ 1 / ((N : ℚ) + 1) :=
    one_div_le_one_div_of_le hN_pos hn_ge
  have h2 : 1 / ((N : ℚ) + 1) < ε := by
    rw [div_lt_iff₀ hN_pos]
    rw [div_lt_iff₀ hε] at hN
    linarith
  rw [sub_zero, abs_of_nonneg (by positivity)]
  linarith

end Chapter5
