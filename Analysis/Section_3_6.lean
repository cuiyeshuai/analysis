import Mathlib.Tactic
import Analysis.Section_3_3
import Analysis.Section_3_5

/-!
# Analysis I, Section 3.6: Cardinality of sets

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.


Main constructions and results of this section:

- Cardinality of a set
- Finite and infinite sets
- Connections with Mathlib equivalents

After this section, these notions will be deprecated in favor of their Mathlib equivalents.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter3

export SetTheory (Set Object nat)

variable [SetTheory]

/-- Definition 3.6.1 (Equal cardinality) -/
abbrev SetTheory.Set.EqualCard (X Y:Set) : Prop := ∃ f : X → Y, Function.Bijective f

/-- Example 3.6.2 -/
theorem SetTheory.Set.Example_3_6_2 : EqualCard {0,1,2} {3,4,5} := by
  use open Classical in fun x ↦
    ⟨if x.val = 0 then 3 else if x.val = 1 then 4 else 5, by aesop⟩
  constructor
  · intro; aesop
  intro y
  have : y = (3: Object) ∨ y = (4: Object) ∨ y = (5: Object) := by
    have := y.property
    aesop
  rcases this with (_ | _ | _)
  · use ⟨0, by simp⟩; aesop
  · use ⟨1, by simp⟩; aesop
  · use ⟨2, by simp⟩; aesop

/-- Example 3.6.3 -/
theorem SetTheory.Set.Example_3_6_3 : EqualCard nat (nat.specify (fun x ↦ Even (x:ℕ))) := by
  -- [Exercise solution]
  use fun x ↦ ⟨((2 * (x:ℕ) : ℕ) : nat), by
    rw [specification_axiom'']
    refine ⟨((2 * (x:ℕ) : ℕ) : nat).property, ?_⟩
    simp only [Object.ofnat_eq, Object.ofnat_eq''']
    exact even_two_mul (x:ℕ)⟩
  constructor
  · intro x₁ x₂ h
    have hval := congrArg Subtype.val h
    dsimp only at hval
    simp only [Object.ofnat_eq, Object.natCast_inj] at hval
    have hnat : (x₁:ℕ) = (x₂:ℕ) := by omega
    exact (nat_equiv_symm_inj x₁ x₂).mp hnat
  · intro y
    have hy := (specification_axiom'' _ _).mp y.property
    obtain ⟨hmem, heven⟩ := hy
    obtain ⟨k, hk⟩ := heven
    use (k : nat)
    apply Subtype.ext
    change (((2 * ((k : nat) : ℕ) : ℕ) : nat) : Object) = y.val
    rw [nat_equiv_coe_of_coe, Object.ofnat_eq]
    have hy_nat : ((⟨y.val, hmem⟩ : nat) : ℕ) = 2 * k := by omega
    calc ((2 * k : ℕ) : Object)
      _ = (((⟨y.val, hmem⟩ : nat) : ℕ) : Object) := by rw [hy_nat]
      _ = y.val := by rw [Object.ofnat_eq'']

@[refl]
theorem SetTheory.Set.EqualCard.refl (X:Set) : EqualCard X X := by
  -- [Exercise solution]
  use id
  exact Function.bijective_id

@[symm]
theorem SetTheory.Set.EqualCard.symm {X Y:Set} (h: EqualCard X Y) : EqualCard Y X := by
  -- [Exercise solution]
  obtain ⟨f, hf⟩ := h
  let e := Equiv.ofBijective f hf
  use e.symm
  exact e.symm.bijective

@[trans]
theorem SetTheory.Set.EqualCard.trans {X Y Z:Set} (h1: EqualCard X Y) (h2: EqualCard Y Z) : EqualCard X Z := by
  -- [Exercise solution]
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  use g ∘ f
  exact hg.comp hf

/-- Proposition 3.6.4 / Exercise 3.6.1 -/
instance SetTheory.Set.EqualCard.inst_setoid : Setoid SetTheory.Set := ⟨ EqualCard, {refl, symm, trans} ⟩

/-- Definition 3.6.5 -/
abbrev SetTheory.Set.has_card (X:Set) (n:ℕ) : Prop := X ≈ Fin n

theorem SetTheory.Set.has_card_iff (X:Set) (n:ℕ) :
    X.has_card n ↔ ∃ f: X → Fin n, Function.Bijective f := by
  simp [has_card, HasEquiv.Equiv, instHasEquivOfSetoid, Setoid.r, EqualCard]

/-- Remark 3.6.6 -/
theorem SetTheory.Set.Remark_3_6_6 (n:ℕ) :
    (nat.specify (fun x ↦ 1 ≤ (x:ℕ) ∧ (x:ℕ) ≤ n)).has_card n := by
  -- [Exercise solution]
  rw [has_card_iff]
  use fun x ↦
    have hx := (specification_axiom'' _ _).mp x.property
    Fin_mk n ((⟨x.val, hx.1⟩ : nat) - 1) (by have := hx.2; omega)
  constructor
  · intro x₁ x₂ h
    have hx₁ := (specification_axiom'' _ _).mp x₁.property
    have hx₂ := (specification_axiom'' _ _).mp x₂.property
    have hnat : (Fin_mk n ((⟨x₁.val, hx₁.1⟩ : nat) - 1) (by have := hx₁.2; omega) : ℕ) =
        (Fin_mk n ((⟨x₂.val, hx₂.1⟩ : nat) - 1) (by have := hx₂.2; omega) : ℕ) :=
      congrArg Fin.toNat h
    simp only [Fin.toNat_mk] at hnat
    have heq : ((⟨x₁.val, hx₁.1⟩ : nat) : ℕ) = ((⟨x₂.val, hx₂.1⟩ : nat) : ℕ) := by
      have h1 := hx₁.2.1; have h2 := hx₂.2.1; omega
    apply Subtype.ext
    rw [← Object.ofnat_eq'' (n := ⟨x₁.val, hx₁.1⟩), ← Object.ofnat_eq'' (n := ⟨x₂.val, hx₂.1⟩), heq]
  · intro y
    have hy := Fin.toNat_lt y
    let z : nat := (((y:ℕ) + 1 : ℕ) : nat)
    have hz_mem : z.val ∈ nat.specify (fun x ↦ 1 ≤ (x:ℕ) ∧ (x:ℕ) ≤ n) := by
      rw [specification_axiom'']
      refine ⟨z.property, ?_⟩
      simp only [z, Object.ofnat_eq, Object.ofnat_eq''']
      omega
    use ⟨z.val, hz_mem⟩
    rw [Fin.coe_inj, Fin.toNat_mk]
    simp only [z, Object.ofnat_eq, Object.ofnat_eq''']
    omega

/-- Example 3.6.7 -/
theorem SetTheory.Set.Example_3_6_7a (a:Object) : ({a}:Set).has_card 1 := by
  rw [has_card_iff]
  use fun _ ↦ Fin_mk _ 0 (by simp)
  constructor
  · intro x1 x2 hf; aesop
  intro y
  use ⟨a, by simp⟩
  have := Fin.toNat_lt y
  simp_all

theorem SetTheory.Set.Example_3_6_7b {a b c d:Object} (hab: a ≠ b) (hac: a ≠ c) (had: a ≠ d)
    (hbc: b ≠ c) (hbd: b ≠ d) (hcd: c ≠ d) : ({a,b,c,d}:Set).has_card 4 := by
  rw [has_card_iff]
  use open Classical in fun x ↦ Fin_mk _ (
    if x.val = a then 0 else if x.val = b then 1 else if x.val = c then 2 else 3
  ) (by aesop)
  constructor
  · intro x1 x2 hf; aesop
  intro y
  have : y = (0:ℕ) ∨ y = (1:ℕ) ∨ y = (2:ℕ) ∨ y = (3:ℕ) := by
    have := Fin.toNat_lt y
    omega
  rcases this with (_ | _ | _ | _)
  · use ⟨a, by aesop⟩; aesop
  · use ⟨b, by aesop⟩; aesop
  · use ⟨c, by aesop⟩; aesop
  · use ⟨d, by aesop⟩; aesop

/-- Lemma 3.6.9 -/
theorem SetTheory.Set.pos_card_nonempty {n:ℕ} (h: n ≥ 1) {X:Set} (hX: X.has_card n) : X ≠ ∅ := by
  -- This proof is written to follow the structure of the original text.
  by_contra! this
  have hnon : Fin n ≠ ∅ := by
    apply nonempty_of_inhabited (x := 0); rw [mem_Fin]; use 0, (by omega); rfl
  rw [has_card_iff] at hX
  obtain ⟨f, hf⟩ := hX
  -- [Exercise solution]
  obtain ⟨y, hy⟩ := nonempty_def hnon
  obtain ⟨⟨x, hx⟩, _⟩ := hf.2 ⟨y, hy⟩
  rw [this] at hx
  exact not_mem_empty x hx
  -- obtain a contradiction from the fact that `f` is a bijection from the empty set to a
  -- non-empty set.

/-- Exercise 3.6.2a -/
theorem SetTheory.Set.has_card_zero {X:Set} : X.has_card 0 ↔ X = ∅ := by
  -- [Exercise solution]
  constructor
  · intro h
    by_contra hne
    obtain ⟨x, hx⟩ := nonempty_def hne
    rw [has_card_iff] at h
    obtain ⟨f, _⟩ := h
    have := Fin.toNat_lt (f ⟨x, hx⟩)
    omega
  · rintro rfl
    rw [has_card_iff]
    use fun x ↦ absurd x.property (not_mem_empty _)
    constructor
    · intro x; exact absurd x.property (not_mem_empty _)
    · intro y; have := Fin.toNat_lt y; omega

/-- Lemma 3.6.9 -/
theorem SetTheory.Set.card_erase {n:ℕ} (h: n ≥ 1) {X:Set} (hX: X.has_card n) (x:X) :
    (X \ {x.val}).has_card (n-1) := by
  -- This proof has been rewritten from the original text to try to make it friendlier to
  -- formalize in Lean.
  rw [has_card_iff] at hX; obtain ⟨f, hf⟩ := hX
  set X' : Set := X \ {x.val}
  set ι : X' → X := fun ⟨y, hy⟩ ↦ ⟨ y, by aesop ⟩
  observe hι : ∀ x:X', (ι x:Object) = x
  obtain ⟨m₀, hm₀, hm₀f⟩ := (mem_Fin _ _).mp (f x).property
  set g : X' → Fin (n-1) := fun x' ↦
    let := Fin.toNat_lt (f (ι x'))
    let : (f (ι x'):ℕ) ≠ m₀ := by
      by_contra!; simp [←this, Subtype.val_inj, hf.1.eq_iff, ι] at hm₀f
      have := x'.property; aesop
    if h' : f (ι x') < m₀ then Fin_mk _ (f (ι x')) (by omega)
    else Fin_mk _ (f (ι x') - 1) (by omega)
  have hg_def (x':X') : if (f (ι x'):ℕ) < m₀ then (g x':ℕ) = f (ι x') else (g x':ℕ) = f (ι x') - 1 := by
    split_ifs with h' <;> simp [g,h']
  have hg : Function.Bijective g := by
    -- [Exercise solution]
    have hfx_nat : (f x : ℕ) = m₀ := (Fin.coe_eq_iff (f x)).mp hm₀f
    have hf_ne (x' : X') : (f (ι x') : ℕ) ≠ m₀ := by
      intro h_eq
      have h_feq : f (ι x') = f x := Fin.coe_inj.mpr (by rw [h_eq, hfx_nat])
      have h_xeq : ι x' = x := hf.1 h_feq
      have h_val : (x' : Object) = x.val := by rw [← hι x', h_xeq]
      have hx' := x'.property
      rw [mem_sdiff, mem_singleton] at hx'
      exact hx'.2 h_val
    constructor
    · intro x₁ x₂ hx_eq
      have h_nat : (g x₁ : ℕ) = (g x₂ : ℕ) := congrArg Fin.toNat hx_eq
      have h1 := hg_def x₁
      have h2 := hg_def x₂
      have hne1 := hf_ne x₁
      have hne2 := hf_ne x₂
      have h_fnat : (f (ι x₁) : ℕ) = (f (ι x₂) : ℕ) := by
        split_ifs at h1 h2 <;> omega
      have h_feq : f (ι x₁) = f (ι x₂) := Fin.coe_inj.mpr h_fnat
      have h_ieq : ι x₁ = ι x₂ := hf.1 h_feq
      apply Subtype.ext
      rw [← hι x₁, ← hι x₂, h_ieq]
    · intro y
      have hy := Fin.toNat_lt y
      by_cases hlt : (y : ℕ) < m₀
      · obtain ⟨a, ha⟩ := hf.2 (Fin_mk n (y : ℕ) (by omega))
        have hax : a ≠ x := by
          intro h_eq
          rw [h_eq] at ha
          have := congrArg Fin.toNat ha
          rw [hfx_nat, Fin.toNat_mk] at this
          omega
        have ha' : a.val ∈ X' := by
          rw [mem_sdiff, mem_singleton]
          refine ⟨a.property, ?_⟩
          intro h_val
          exact hax (Subtype.ext h_val)
        use ⟨a.val, ha'⟩
        have h_ia : ι ⟨a.val, ha'⟩ = a := rfl
        have h_g := hg_def ⟨a.val, ha'⟩
        rw [h_ia, ha, Fin.toNat_mk] at h_g
        split_ifs at h_g
        exact Fin.coe_inj.mpr h_g
      · obtain ⟨a, ha⟩ := hf.2 (Fin_mk n ((y : ℕ) + 1) (by omega))
        have hax : a ≠ x := by
          intro h_eq
          rw [h_eq] at ha
          have := congrArg Fin.toNat ha
          rw [hfx_nat, Fin.toNat_mk] at this
          omega
        have ha' : a.val ∈ X' := by
          rw [mem_sdiff, mem_singleton]
          refine ⟨a.property, ?_⟩
          intro h_val
          exact hax (Subtype.ext h_val)
        use ⟨a.val, ha'⟩
        have h_ia : ι ⟨a.val, ha'⟩ = a := rfl
        have h_g := hg_def ⟨a.val, ha'⟩
        rw [h_ia, ha, Fin.toNat_mk] at h_g
        split_ifs at h_g
        · omega
        · exact Fin.coe_inj.mpr (by omega)
  use g

/-- Proposition 3.6.8 (Uniqueness of cardinality) -/
theorem SetTheory.Set.card_uniq {X:Set} {n m:ℕ} (h1: X.has_card n) (h2: X.has_card m) : n = m := by
  -- This proof is written to follow the structure of the original text.
  revert X m
  induction n with
  | zero =>
    intro _ _ h1 h2; rw [has_card_zero] at h1; contrapose! h1
    apply pos_card_nonempty _ h2; omega
  | succ n hn =>
    intro X m h1 h2
    have : X ≠ ∅ := pos_card_nonempty (by omega) h1
    obtain ⟨x, hx⟩ := nonempty_def this
    have : m ≠ 0 := by contrapose! this; simpa [has_card_zero, this] using h2
    specialize hn (card_erase ?_ h1 ⟨ _, hx ⟩) (card_erase ?_ h2 ⟨ _, hx ⟩) <;> omega

lemma SetTheory.Set.Example_3_6_8_a: ({0,1,2}:Set).has_card 3 := by
  rw [has_card_iff]
  have : ({0, 1, 2}: Set) = SetTheory.Set.Fin 3 := by
    ext x
    simp only [mem_insert, mem_singleton, mem_Fin]
    constructor
    · aesop
    rintro ⟨x, ⟨_, rfl⟩⟩
    simp only [nat_coe_eq_iff]
    omega
  rw [this]
  use id
  exact Function.bijective_id

lemma SetTheory.Set.Example_3_6_8_b: ({3,4}:Set).has_card 2 := by
  rw [has_card_iff]
  use open Classical in fun x ↦ Fin_mk _ (if x = (3:Object) then 0 else 1) (by aesop)
  constructor
  · intro x1 x2
    aesop
  intro y
  have := Fin.toNat_lt y
  have : y = (0:ℕ) ∨ y = (1:ℕ) := by omega
  aesop

lemma SetTheory.Set.Example_3_6_8_c : ¬({0,1,2}:Set) ≈ ({3,4}:Set) := by
  by_contra h
  have h1 : Fin 3 ≈ Fin 2 := (Example_3_6_8_a.symm.trans h).trans Example_3_6_8_b
  have h2 : Fin 3 ≈ Fin 3 := by rfl
  have := card_uniq h1 h2
  contradiction

abbrev SetTheory.Set.finite (X:Set) : Prop := ∃ n:ℕ, X.has_card n

abbrev SetTheory.Set.infinite (X:Set) : Prop := ¬ finite X

/-- Exercise 3.6.3, phrased using Mathlib natural numbers -/
theorem SetTheory.Set.bounded_on_finite {n:ℕ} (f: Fin n → nat) : ∃ M, ∀ i, (f i:ℕ) ≤ M := by
  -- [Exercise solution]
  induction n with
  | zero =>
    use 0
    intro i
    have := Fin.toNat_lt i
    omega
  | succ n ih =>
    let f' : Fin n → nat := fun i ↦ f (Fin_embed n (n + 1) (by omega) i)
    obtain ⟨M', hM'⟩ := ih f'
    let last : Fin (n + 1) := Fin_mk (n + 1) n (by omega)
    use max M' (f last : ℕ)
    intro i
    have hi := Fin.toNat_lt i
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
    · let i' : Fin n := Fin_mk n (i : ℕ) hlt
      have hieq : Fin_embed n (n + 1) (by omega) i' = i := by
        rw [Fin.coe_inj]
        simp only [Fin_embed, Fin.coe_eq_iff', Fin.toNat_mk]
      rw [← hieq]
      exact le_trans (hM' i') (le_max_left _ _)
    · have hieq : i = last := Fin.coe_inj.mpr (by simp [last, heq])
      rw [hieq]
      exact le_max_right _ _

/-- Theorem 3.6.12 -/
theorem SetTheory.Set.nat_infinite : infinite nat := by
  -- This proof is written to follow the structure of the original text.
  by_contra this; obtain ⟨n, hn⟩ := this
  simp [has_card] at hn; symm at hn; simp [HasEquiv.Equiv] at hn
  obtain ⟨f, hf⟩ := hn; obtain ⟨M, hM⟩ := bounded_on_finite f
  replace hf := hf.surjective ↑(M+1); contrapose! hf
  peel hM with hi; contrapose! hi
  apply_fun nat_equiv.symm at hi; simp_all

open Classical in
/-- It is convenient for Lean purposes to give infinite sets the "junk" cardinality of zero. -/
noncomputable def SetTheory.Set.card (X:Set) : ℕ := if h:X.finite then h.choose else 0

theorem SetTheory.Set.has_card_card {X:Set} (hX: X.finite) : X.has_card (SetTheory.Set.card X) := by
  simp [card, hX, hX.choose_spec]

theorem SetTheory.Set.has_card_to_card {X:Set} {n: ℕ}: X.has_card n → X.card = n := by
  intro h; simp [card, card_uniq (⟨ n, h ⟩:X.finite).choose_spec h]; aesop

theorem SetTheory.Set.card_to_has_card {X:Set} {n: ℕ} (hn: n ≠ 0): X.card = n → X.has_card n
  := by
  intro h
  have hX : X.finite := by
    by_contra hX; simp [card, hX] at h; omega
  rw [←h]; exact has_card_card hX

theorem SetTheory.Set.card_fin_eq (n:ℕ): (Fin n).has_card n := (has_card_iff _ _).mp ⟨ id, Function.bijective_id ⟩

theorem SetTheory.Set.Fin_card (n:ℕ): (Fin n).card = n := has_card_to_card (card_fin_eq n)

theorem SetTheory.Set.Fin_finite (n:ℕ): (Fin n).finite := ⟨n, card_fin_eq n⟩

theorem SetTheory.Set.EquivCard_to_has_card_eq {X Y:Set} {n: ℕ} (h: X ≈ Y): X.has_card n ↔ Y.has_card n := by
  obtain ⟨f, hf⟩ := h; let e := Equiv.ofBijective f hf
  constructor <;> (intro h'; rw [has_card_iff] at *; obtain ⟨g, hg⟩ := h')
  . use e.symm.trans (.ofBijective _ hg); apply Equiv.bijective
  . use e.trans (.ofBijective _ hg); apply Equiv.bijective

theorem SetTheory.Set.EquivCard_to_card_eq {X Y:Set} (h: X ≈ Y): X.card = Y.card := by
  by_cases hX: X.finite <;> by_cases hY: Y.finite <;> try rw [finite] at hX hY
  . obtain ⟨nX, hXn⟩ := hX; obtain ⟨nY, hYn⟩ := hY
    simp [has_card_to_card hXn, has_card_to_card hYn, EquivCard_to_has_card_eq h] at *
    solve_by_elim [card_uniq]
  . obtain ⟨nX, hXn⟩ := hX; rw [EquivCard_to_has_card_eq h] at hXn; tauto
  . obtain ⟨nY, hYn⟩ := hY; rw [←EquivCard_to_has_card_eq h] at hYn; tauto
  simp [card, hX, hY]

/-- Exercise 3.6.2 -/
theorem SetTheory.Set.empty_iff_card_eq_zero {X:Set} : X = ∅ ↔ X.finite ∧ X.card = 0 := by
  -- [Exercise solution]
  constructor
  · rintro rfl
    have h0 : (∅ : Set).has_card 0 := has_card_zero.mpr rfl
    exact ⟨⟨0, h0⟩, has_card_to_card h0⟩
  · rintro ⟨hfin, hcard⟩
    have h := has_card_card hfin
    rw [hcard, has_card_zero] at h
    exact h

lemma SetTheory.Set.empty_of_card_eq_zero {X:Set} (hX : X.finite) : X.card = 0 → X = ∅ := by
  intro h
  rw [empty_iff_card_eq_zero]
  exact ⟨hX, h⟩

lemma SetTheory.Set.finite_of_empty {X:Set} : X = ∅ → X.finite := by
  intro h
  rw [empty_iff_card_eq_zero] at h
  exact h.1

lemma SetTheory.Set.card_eq_zero_of_empty {X:Set} : X = ∅ → X.card = 0 := by
  intro h
  rw [empty_iff_card_eq_zero] at h
  exact h.2

@[simp]
lemma SetTheory.Set.empty_finite : (∅: Set).finite := finite_of_empty rfl

@[simp]
lemma SetTheory.Set.empty_card_eq_zero : (∅: Set).card = 0 := card_eq_zero_of_empty rfl

/-- Proposition 3.6.14 (a) / Exercise 3.6.4 -/
theorem SetTheory.Set.card_insert {X:Set} (hX: X.finite) {x:Object} (hx: x ∉ X) :
    (X ∪ {x}).finite ∧ (X ∪ {x}).card = X.card + 1 := by
  -- [Exercise solution]
  set n := X.card
  have hXn : X.has_card n := has_card_card hX
  rw [has_card_iff] at hXn
  obtain ⟨f, hf⟩ := hXn
  have hcard : (X ∪ {x}).has_card (n + 1) := by
    rw [has_card_iff]
    let g : ↑(X ∪ {x}) → Fin (n + 1) := open Classical in fun y ↦
      if hy : y.val ∈ X then Fin_embed n (n + 1) (by omega) (f ⟨y.val, hy⟩)
      else Fin_mk (n + 1) n (by omega)
    use g
    constructor
    · intro y₁ y₂ h_eq
      dsimp only [g] at h_eq
      by_cases hy₁ : y₁.val ∈ X <;> by_cases hy₂ : y₂.val ∈ X
      · simp only [hy₁, hy₂, ↓reduceDIte] at h_eq
        have h_obj := congrArg Subtype.val h_eq
        dsimp only [Fin_embed] at h_obj
        have h_feq : f ⟨y₁.val, hy₁⟩ = f ⟨y₂.val, hy₂⟩ := Subtype.ext h_obj
        have h_xeq := hf.1 h_feq
        have h_yval := congrArg Subtype.val h_xeq
        exact Subtype.ext h_yval
      · simp only [hy₁, hy₂, ↓reduceDIte] at h_eq
        have h_nat : (Fin_embed n (n + 1) (by omega) (f ⟨y₁.val, hy₁⟩) : ℕ) = n := by
          rw [h_eq, Fin.toNat_mk]
        rw [Fin.coe_eq_iff'] at h_nat
        have hlt := Fin.toNat_lt (f ⟨y₁.val, hy₁⟩)
        omega
      · simp only [hy₁, hy₂, ↓reduceDIte] at h_eq
        have h_nat : n = (Fin_embed n (n + 1) (by omega) (f ⟨y₂.val, hy₂⟩) : ℕ) := by
          rw [← h_eq, Fin.toNat_mk]
        rw [Fin.coe_eq_iff'] at h_nat
        have hlt := Fin.toNat_lt (f ⟨y₂.val, hy₂⟩)
        omega
      · have h1 := y₁.property
        have h2 := y₂.property
        rw [mem_union, mem_singleton] at h1 h2
        have h1' : y₁.val = x := h1.resolve_left hy₁
        have h2' : y₂.val = x := h2.resolve_left hy₂
        exact Subtype.ext (h1'.trans h2'.symm)
    · intro k
      have hk := Fin.toNat_lt k
      by_cases hlt : (k : ℕ) < n
      · obtain ⟨a, ha⟩ := hf.2 (Fin_mk n (k : ℕ) hlt)
        have ha_mem : a.val ∈ X ∪ {x} := (mem_union _ _ _).mpr (Or.inl a.property)
        use ⟨a.val, ha_mem⟩
        dsimp only [g]
        simp only [a.property, ↓reduceDIte]
        apply Subtype.ext
        change (f a : Object) = (k : Object)
        rw [ha]
        simp only [Fin.coe_toNat]
      · have hkn : (k : ℕ) = n := by omega
        have hx_mem : x ∈ X ∪ {x} := (mem_union _ _ _).mpr (Or.inr ((mem_singleton _ _).mpr rfl))
        use ⟨x, hx_mem⟩
        dsimp only [g]
        simp only [hx, ↓reduceDIte]
        rw [Fin.coe_inj, Fin.toNat_mk, hkn]
  exact ⟨⟨n + 1, hcard⟩, has_card_to_card hcard⟩

/-- Proposition 3.6.14 (b) / Exercise 3.6.4 -/
theorem SetTheory.Set.card_union {X Y:Set} (hX: X.finite) (hY: Y.finite) :
    (X ∪ Y).finite ∧ (X ∪ Y).card ≤ X.card + Y.card := by
  -- [Exercise solution]
  obtain ⟨m, hm⟩ := hY
  induction m generalizing Y with
  | zero =>
    have hYe : Y = ∅ := has_card_zero.mp hm
    rw [hYe, union_empty, empty_card_eq_zero]
    exact ⟨hX, by omega⟩
  | succ m ih =>
    have hYne : Y ≠ ∅ := pos_card_nonempty (by omega) hm
    obtain ⟨y, hy⟩ := nonempty_def hYne
    set Y' := Y \ {y}
    have hY'card : Y'.has_card m := by
      have := card_erase (by omega) hm ⟨y, hy⟩
      simpa using this
    have hYcard : Y.card = m + 1 := has_card_to_card hm
    have hY'card_eq : Y'.card = m := has_card_to_card hY'card
    obtain ⟨hXY'fin, hXY'le⟩ := ih (Y := Y') hY'card
    have h_eq : X ∪ Y = (X ∪ Y') ∪ {y} := by
      ext z
      simp only [mem_union, mem_sdiff, mem_singleton, Y']
      by_cases hzy : z = y <;> simp [hzy, hy]
    rw [h_eq]
    by_cases hyX : y ∈ X
    · have h_abs : (X ∪ Y') ∪ {y} = X ∪ Y' := by
        ext z
        simp only [mem_union, mem_singleton]
        constructor
        · rintro (hz | rfl); exact hz; exact Or.inl hyX
        · intro hz; exact Or.inl hz
      rw [h_abs]
      exact ⟨hXY'fin, by omega⟩
    · have hy_not : y ∉ X ∪ Y' := by
        simp only [mem_union, mem_sdiff, mem_singleton, Y']
        tauto
      obtain ⟨hfin, hcard⟩ := card_insert hXY'fin hy_not
      exact ⟨hfin, by omega⟩

/-- Proposition 3.6.14 (b') / Exercise 3.6.4 -/
theorem SetTheory.Set.card_union_disjoint {X Y:Set} (hX: X.finite) (hY: Y.finite)
  (hdisj: Disjoint X Y) : (X ∪ Y).card = X.card + Y.card := by
  -- [Exercise solution]
  obtain ⟨m, hm⟩ := hY
  induction m generalizing Y with
  | zero =>
    have hYe : Y = ∅ := has_card_zero.mp hm
    rw [hYe, union_empty, empty_card_eq_zero]
    omega
  | succ m ih =>
    have hYne : Y ≠ ∅ := pos_card_nonempty (by omega) hm
    obtain ⟨y, hy⟩ := nonempty_def hYne
    set Y' := Y \ {y}
    have hY'card : Y'.has_card m := by
      have := card_erase (by omega) hm ⟨y, hy⟩
      simpa using this
    have hYcard : Y.card = m + 1 := has_card_to_card hm
    have hY'card_eq : Y'.card = m := has_card_to_card hY'card
    have hdisj' : Disjoint X Y' := by
      rw [disjoint_iff] at hdisj ⊢
      ext z
      simp only [mem_inter, not_mem_empty, iff_false]
      rintro ⟨hzX, hzY'⟩
      have hzY : z ∈ Y := (mem_sdiff _ _ _).mp hzY' |>.1
      have : z ∈ X ∩ Y := (mem_inter _ _ _).mpr ⟨hzX, hzY⟩
      rw [hdisj] at this
      exact not_mem_empty z this
    have ih_eq := ih (Y := Y') hdisj' hY'card
    have hyX : y ∉ X := by
      intro hyX
      rw [disjoint_iff] at hdisj
      have : y ∈ X ∩ Y := (mem_inter _ _ _).mpr ⟨hyX, hy⟩
      rw [hdisj] at this
      exact not_mem_empty y this
    have hy_not : y ∉ X ∪ Y' := by
      simp only [mem_union, mem_sdiff, mem_singleton, Y']
      tauto
    have h_eq : X ∪ Y = (X ∪ Y') ∪ {y} := by
      ext z
      simp only [mem_union, mem_sdiff, mem_singleton, Y']
      by_cases hzy : z = y <;> simp [hzy, hy]
    obtain ⟨hXY'fin, _⟩ := card_union hX ⟨m, hY'card⟩
    rw [h_eq, (card_insert hXY'fin hy_not).2, ih_eq]
    omega

/-- Proposition 3.6.14 (c) / Exercise 3.6.4 -/
theorem SetTheory.Set.card_subset {X Y:Set} (hX: X.finite) (hY: Y ⊆ X) :
    Y.finite ∧ Y.card ≤ X.card := by
  -- [Exercise solution]
  obtain ⟨n, hn⟩ := hX
  induction n generalizing X Y with
  | zero =>
    have hXe : X = ∅ := has_card_zero.mp hn
    have hYe : Y = ∅ := by
      ext z
      simp only [not_mem_empty, iff_false]
      intro hz
      have := hY z hz
      rw [hXe] at this
      exact not_mem_empty z this
    rw [hXe, hYe, empty_card_eq_zero]
    exact ⟨empty_finite, le_refl 0⟩
  | succ n ih =>
    by_cases hYe : Y = ∅
    · rw [hYe, empty_card_eq_zero]
      exact ⟨empty_finite, Nat.zero_le _⟩
    · obtain ⟨y, hy⟩ := nonempty_def hYe
      have hyX : y ∈ X := hY y hy
      set X' := X \ {y}
      set Y' := Y \ {y}
      have hX'card : X'.has_card n := by
        have := card_erase (by omega) hn ⟨y, hyX⟩
        simpa using this
      have hY'X' : Y' ⊆ X' := by
        intro z hz
        rw [mem_sdiff] at hz ⊢
        exact ⟨hY z hz.1, hz.2⟩
      obtain ⟨hY'fin, hY'le⟩ := ih (X := X') (Y := Y') hY'X' hX'card
      have h_eq : Y = Y' ∪ {y} := by
        ext z
        simp only [mem_union, mem_sdiff, mem_singleton, Y']
        by_cases hzy : z = y <;> simp [hzy, hy]
      have hy_not : y ∉ Y' := by simp [Y']
      obtain ⟨hYfin, hYcard⟩ := card_insert hY'fin hy_not
      rw [← h_eq] at hYfin hYcard
      have hXcard : X.card = n + 1 := has_card_to_card hn
      have hX'card_eq : X'.card = n := has_card_to_card hX'card
      exact ⟨hYfin, by omega⟩

/-- Proposition 3.6.14 (c') / Exercise 3.6.4 -/
theorem SetTheory.Set.card_ssubset {X Y:Set} (hX: X.finite) (hY: Y ⊂ X) :
    Y.card < X.card := by
  -- [Exercise solution]
  rw [ssubset_def] at hY
  have hx_exists : ∃ x, x ∈ X ∧ x ∉ Y := by
    by_contra! hsub
    exact hY.2 (subset_antisymm Y X hY.1 hsub)
  obtain ⟨x, hxX, hxY⟩ := hx_exists
  have hYfin := (card_subset hX hY.1).1
  have hsub : Y ∪ {x} ⊆ X := by
    rw [union_subset_iff]
    refine ⟨hY.1, ?_⟩
    intro z hz
    rw [mem_singleton] at hz
    rwa [hz]
  have hle := (card_subset hX hsub).2
  have hins := (card_insert hYfin hxY).2
  omega

/-- Proposition 3.6.14 (d) / Exercise 3.6.4 -/
theorem SetTheory.Set.card_image {X Y:Set} (hX: X.finite) (f: X → Y) :
    (image f X).finite ∧ (image f X).card ≤ X.card := by
  -- [Exercise solution]
  obtain ⟨n, hn⟩ := hX
  induction n generalizing X with
  | zero =>
    have hXe : X = ∅ := has_card_zero.mp hn
    have himg : image f X = ∅ := by
      ext z
      rw [mem_image]
      simp only [not_mem_empty, iff_false, not_exists, not_and]
      intro a ha _
      have : a.val ∈ (∅ : Set) := by rwa [← hXe]
      exact not_mem_empty a.val this
    have hXcard : X.card = 0 := by rw [hXe, empty_card_eq_zero]
    rw [himg, empty_card_eq_zero, hXcard]
    exact ⟨empty_finite, le_refl 0⟩
  | succ n ih =>
    have hXne : X ≠ ∅ := pos_card_nonempty (by omega) hn
    obtain ⟨x, hx⟩ := nonempty_def hXne
    set X' := X \ {x}
    have hX'card : X'.has_card n := by
      have := card_erase (by omega) hn ⟨x, hx⟩
      simpa using this
    let f' : X' → Y := fun a ↦ f ⟨a.val, (mem_sdiff _ _ _).mp a.property |>.1⟩
    obtain ⟨himg'fin, himg'le⟩ := ih (X := X') f' hX'card
    have hXcard : X.card = n + 1 := has_card_to_card hn
    have hX'card_eq : X'.card = n := has_card_to_card hX'card
    have h_eq : image f X = image f' X' ∪ {(f ⟨x, hx⟩).val} := by
      ext z
      rw [mem_union, mem_singleton, mem_image, mem_image]
      constructor
      · rintro ⟨a, haX, hfa⟩
        by_cases hax : a.val = x
        · right
          have ha_eq : a = ⟨x, hx⟩ := Subtype.ext hax
          rw [← hfa, ha_eq]
        · left
          have ha' : a.val ∈ X' := (mem_sdiff _ _ _).mpr ⟨a.property, (mem_singleton _ _).not.mpr hax⟩
          refine ⟨⟨a.val, ha'⟩, ha', hfa⟩
      · rintro (⟨a', _, hfa'⟩ | rfl)
        · exact ⟨⟨a'.val, (mem_sdiff _ _ _).mp a'.property |>.1⟩,
            (mem_sdiff _ _ _).mp a'.property |>.1, hfa'⟩
        · exact ⟨⟨x, hx⟩, hx, rfl⟩
    rw [h_eq]
    by_cases hmem : (f ⟨x, hx⟩).val ∈ image f' X'
    · have h_abs : image f' X' ∪ {(f ⟨x, hx⟩).val} = image f' X' := by
        ext z
        simp only [mem_union, mem_singleton]
        constructor
        · rintro (hz | rfl); exact hz; exact hmem
        · intro hz; exact Or.inl hz
      rw [h_abs]
      exact ⟨himg'fin, by omega⟩
    · obtain ⟨hfin, hcard⟩ := card_insert himg'fin hmem
      exact ⟨hfin, by omega⟩

/-- Proposition 3.6.14 (d') / Exercise 3.6.4 -/
theorem SetTheory.Set.card_image_inj {X Y:Set} (hX: X.finite) {f: X → Y}
  (hf: Function.Injective f) : (image f X).card = X.card := by
  -- [Exercise solution]
  have _ := hX
  have heq : X ≈ image f X := by
    let g : X → image f X := fun x ↦ ⟨(f x).val, mem_image_of_eval f X x x.property⟩
    use g
    constructor
    · intro x₁ x₂ h_eq
      have h_val := congrArg Subtype.val h_eq
      exact hf (Subtype.ext h_val)
    · intro y
      obtain ⟨x, _, hx⟩ := (mem_image f X y.val).mp y.property
      use x
      exact Subtype.ext hx
  exact (EquivCard_to_card_eq heq).symm

/-- Proposition 3.6.14 (e) / Exercise 3.6.4 -/
theorem SetTheory.Set.card_prod {X Y:Set} (hX: X.finite) (hY: Y.finite) :
    (X ×ˢ Y).finite ∧ (X ×ˢ Y).card = X.card * Y.card := by
  -- [Exercise solution]
  obtain ⟨m, hm⟩ := hY
  induction m generalizing Y with
  | zero =>
    have hYe : Y = ∅ := has_card_zero.mp hm
    have hpe : X ×ˢ Y = ∅ := by
      ext z
      simp [mem_cartesian, hYe]
    have hYcard : Y.card = 0 := by rw [hYe, empty_card_eq_zero]
    rw [hpe, empty_card_eq_zero, hYcard, Nat.mul_zero]
    exact ⟨empty_finite, rfl⟩
  | succ m ih =>
    have hYne : Y ≠ ∅ := pos_card_nonempty (by omega) hm
    obtain ⟨y, hy⟩ := nonempty_def hYne
    set Y' := Y \ {y}
    have hY'card : Y'.has_card m := by
      have := card_erase (by omega) hm ⟨y, hy⟩
      simpa using this
    have hYcard : Y.card = m + 1 := has_card_to_card hm
    obtain ⟨hXY'fin, hXY'card⟩ := ih (Y := Y') hY'card
    have hY'card_eq : Y'.card = m := has_card_to_card hY'card
    have h_eq : X ×ˢ Y = (X ×ˢ Y') ∪ (X ×ˢ ({y} : Set)) := by
      ext z
      simp only [mem_union, mem_cartesian, Y']
      constructor
      · rintro ⟨⟨x, hx⟩, ⟨b, hbY⟩, rfl⟩
        by_cases hby : b = y
        · right; exact ⟨⟨x, hx⟩, ⟨b, (mem_singleton _ _).mpr hby⟩, rfl⟩
        · left; exact ⟨⟨x, hx⟩, ⟨b, (mem_sdiff _ _ _).mpr ⟨hbY, (mem_singleton _ _).not.mpr hby⟩⟩, rfl⟩
      · rintro (⟨⟨x, hx⟩, ⟨b, hb⟩, rfl⟩ | ⟨⟨x, hx⟩, ⟨b, hb⟩, rfl⟩)
        · exact ⟨⟨x, hx⟩, ⟨b, (mem_sdiff _ _ _).mp hb |>.1⟩, rfl⟩
        · rw [mem_singleton] at hb
          exact ⟨⟨x, hx⟩, ⟨b, by rwa [hb]⟩, rfl⟩
    have hdisj : Disjoint (X ×ˢ Y') (X ×ˢ ({y} : Set)) := by
      rw [disjoint_iff]
      ext z
      simp only [mem_inter, not_mem_empty, iff_false]
      rintro ⟨h₁, h₂⟩
      rw [mem_cartesian] at h₁ h₂
      obtain ⟨x₁, b₁, hz₁⟩ := h₁
      obtain ⟨x₂, b₂, hz₂⟩ := h₂
      have hb₁ := (mem_sdiff _ _ _).mp b₁.property
      rw [mem_singleton] at hb₁
      have hb₂ : (b₂ : Object) = y := (mem_singleton _ _).mp b₂.property
      have heq : (⟨x₁, b₁⟩ : OrderedPair) = ⟨x₂, b₂⟩ :=
        OrderedPair.toObject.injective (hz₁.symm.trans hz₂)
      rw [OrderedPair.eq] at heq
      exact hb₁.2 (heq.2.trans hb₂)
    have heq_slice : X ×ˢ ({y} : Set) ≈ X := by
      use fun z ↦ fst z
      constructor
      · intro z₁ z₂ h_fst
        dsimp only at h_fst
        have hsnd₁ : (snd z₁).val = y := (mem_singleton _ _).mp (snd z₁).property
        have hsnd₂ : (snd z₂).val = y := (mem_singleton _ _).mp (snd z₂).property
        have hsnd : snd z₁ = snd z₂ := Subtype.ext (hsnd₁.trans hsnd₂.symm)
        rw [← mk_cartesian_fst_snd_eq z₁, ← mk_cartesian_fst_snd_eq z₂, h_fst, hsnd]
      · intro x
        use mk_cartesian x ⟨y, (mem_singleton _ _).mpr rfl⟩
        exact fst_of_mk_cartesian _ _
    have hslice_fin : (X ×ˢ ({y} : Set)).finite := by
      obtain ⟨n, hn⟩ := hX
      exact ⟨n, (EquivCard_to_has_card_eq heq_slice).mpr hn⟩
    have hslice_card : (X ×ˢ ({y} : Set)).card = X.card := EquivCard_to_card_eq heq_slice
    rw [h_eq]
    refine ⟨(card_union hXY'fin hslice_fin).1, ?_⟩
    rw [card_union_disjoint hXY'fin hslice_fin hdisj, hXY'card, hY'card_eq, hslice_card, hYcard]
    ring

noncomputable def SetTheory.Set.pow_fun_equiv {A B : Set} : ↑(A ^ B) ≃ (B → A) where
  -- [Exercise solution]
  toFun F := ((powerset_axiom F.val).mp F.property).choose
  invFun f := ⟨(f : Object), (powerset_axiom (f : Object)).mpr ⟨f, rfl⟩⟩
  left_inv F := by
    apply Subtype.ext
    exact ((powerset_axiom F.val).mp F.property).choose_spec
  right_inv f := by
    have h := ((powerset_axiom (f : Object)).mp ((powerset_axiom (f : Object)).mpr ⟨f, rfl⟩)).choose_spec
    exact (coe_of_fun_inj _ f).mp h

lemma SetTheory.Set.pow_fun_eq_iff {A B : Set} (x y : ↑(A ^ B)) : x = y ↔ pow_fun_equiv x = pow_fun_equiv y := by
  rw [←pow_fun_equiv.apply_eq_iff_eq]

/-- Proposition 3.6.14 (f) / Exercise 3.6.4 -/
theorem SetTheory.Set.card_pow {X Y:Set} (hY: Y.finite) (hX: X.finite) :
    (Y ^ X).finite ∧ (Y ^ X).card = Y.card ^ X.card := by
  -- [Exercise solution]
  obtain ⟨n, hn⟩ := hX
  induction n generalizing X with
  | zero =>
    have hXe : X = ∅ := has_card_zero.mp hn
    have h_card1 : (Y ^ X).has_card 1 := by
      rw [has_card_iff]
      use fun _ ↦ Fin_mk 1 0 (by omega)
      constructor
      · intro F₁ F₂ _
        rw [pow_fun_eq_iff]
        ext x
        exfalso
        have hx : x.val ∈ (∅ : Set) := by rw [← hXe]; exact x.property
        exact not_mem_empty x.val hx
      · intro k
        have hk := Fin.toNat_lt k
        have hk0 : k = Fin_mk 1 0 (by omega) := Fin.coe_inj.mpr (by simp; omega)
        let f0 : X → Y := fun x ↦ absurd (by
          let v : Object := x.val
          have hv : v ∈ X := x.property
          rw [hXe] at hv
          exact hv) (not_mem_empty x.val)
        use pow_fun_equiv.symm f0
        exact hk0.symm
    have hXcard : X.card = 0 := by rw [hXe, empty_card_eq_zero]
    rw [hXcard, pow_zero]
    exact ⟨⟨1, h_card1⟩, has_card_to_card h_card1⟩
  | succ n ih =>
    have hXne : X ≠ ∅ := pos_card_nonempty (by omega) hn
    obtain ⟨x, hx⟩ := nonempty_def hXne
    set X' := X \ {x}
    have hX'card : X'.has_card n := by
      have := card_erase (by omega) hn ⟨x, hx⟩
      simpa using this
    have hXcard : X.card = n + 1 := has_card_to_card hn
    have hX'card_eq : X'.card = n := has_card_to_card hX'card
    obtain ⟨hYX'fin, hYX'card⟩ := ih (X := X') hX'card
    have heq : Y ^ X ≈ (Y ^ X') ×ˢ Y := by
      let e : ↑(Y ^ X) ≃ ↑((Y ^ X') ×ˢ Y) := {
        toFun := fun F ↦
          let f := pow_fun_equiv F
          let f' : X' → Y := fun a ↦ f ⟨a.val, (mem_sdiff _ _ _).mp a.property |>.1⟩
          mk_cartesian (pow_fun_equiv.symm f') (f ⟨x, hx⟩)
        invFun := fun p ↦
          let f' := pow_fun_equiv (fst p)
          let y₀ := snd p
          let f : X → Y := open Classical in fun a ↦
            if ha : a.val = x then y₀
            else f' ⟨a.val, (mem_sdiff _ _ _).mpr ⟨a.property, (mem_singleton _ _).not.mpr ha⟩⟩
          pow_fun_equiv.symm f
        left_inv := fun F ↦ by
          dsimp only
          rw [pow_fun_eq_iff, Equiv.apply_symm_apply]
          funext a
          by_cases ha : a.val = x
          · simp only [ha, ↓reduceDIte, snd_of_mk_cartesian]
            have ha_eq : a = ⟨x, hx⟩ := Subtype.ext ha
            rw [ha_eq]
          · simp only [ha, ↓reduceDIte, fst_of_mk_cartesian, Equiv.apply_symm_apply]
        right_inv := fun p ↦ by
          dsimp only
          rw [← mk_cartesian_fst_snd_eq p]
          congr 1
          · rw [fst_of_mk_cartesian, pow_fun_eq_iff]
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            funext a
            dsimp only
            have ha_ne : a.val ≠ x := (mem_singleton _ _).not.mp ((mem_sdiff _ _ _).mp a.property).2
            simp only [ha_ne, ↓reduceDIte]
          · rw [snd_of_mk_cartesian, Equiv.apply_symm_apply]
            dsimp only
            simp only [↓reduceDIte]
      }
      use e, e.injective, e.surjective
    obtain ⟨hprodfin, hprodcard⟩ := card_prod hYX'fin hY
    have hfin : (Y ^ X).finite := by
      obtain ⟨k, hk⟩ := hprodfin
      exact ⟨k, (EquivCard_to_has_card_eq heq).mpr hk⟩
    have hcard : (Y ^ X).card = Y.card ^ X.card := by
      rw [EquivCard_to_card_eq heq, hprodcard, hYX'card, hX'card_eq, hXcard, pow_succ]
    exact ⟨hfin, hcard⟩

/-- Exercise 3.6.5. You might find {name}`SetTheory.Set.prod_commutator` useful. -/
theorem SetTheory.Set.prod_EqualCard_prod (A B:Set) :
    EqualCard (A ×ˢ B) (B ×ˢ A) := by
  -- [Exercise solution]
  let e : ↑(A ×ˢ B) ≃ ↑(B ×ˢ A) := {
    toFun := fun p ↦ mk_cartesian (snd p) (fst p)
    invFun := fun p ↦ mk_cartesian (snd p) (fst p)
    left_inv := fun p ↦ by simp
    right_inv := fun p ↦ by simp
  }
  use e, e.injective, e.surjective

noncomputable abbrev SetTheory.Set.pow_fun_equiv' (A B : Set) : ↑(A ^ B) ≃ (B → A) :=
  pow_fun_equiv (A:=A) (B:=B)

/-- Exercise 3.6.6. You may find {name}`SetTheory.Set.curry_equiv` useful. -/
theorem SetTheory.Set.pow_pow_EqualCard_pow_prod (A B C:Set) :
    EqualCard ((A ^ B) ^ C) (A ^ (B ×ˢ C)) := by
  -- [Exercise solution]
  let e : ↑((A ^ B) ^ C) ≃ ↑(A ^ (B ×ˢ C)) := {
    toFun := fun F ↦
      pow_fun_equiv.symm (curry_equiv (fun b c ↦ pow_fun_equiv (pow_fun_equiv F c) b))
    invFun := fun G ↦
      pow_fun_equiv.symm (fun c ↦ pow_fun_equiv.symm (fun b ↦ curry_equiv.symm (pow_fun_equiv G) b c))
    left_inv := fun F ↦ by
      dsimp only
      rw [pow_fun_eq_iff, Equiv.apply_symm_apply]
      funext c
      rw [pow_fun_eq_iff, Equiv.apply_symm_apply]
      funext b
      rw [Equiv.apply_symm_apply]
      simp [curry_equiv]
    right_inv := fun G ↦ by
      dsimp only
      rw [pow_fun_eq_iff, Equiv.apply_symm_apply]
      funext z
      simp [curry_equiv]
  }
  use e, e.injective, e.surjective

theorem SetTheory.Set.pow_pow_eq_pow_mul (a b c:ℕ): (a^b)^c = a^(b*c) := by
  -- [Exercise solution]
  have h := EquivCard_to_card_eq (pow_pow_EqualCard_pow_prod (Fin a) (Fin b) (Fin c))
  simp only [card_pow, card_prod, Fin_card, Fin_finite] at h
  exact h

theorem SetTheory.Set.pow_prod_pow_EqualCard_pow_union (A B C:Set) (hd: Disjoint B C) :
    EqualCard ((A ^ B) ×ˢ (A ^ C)) (A ^ (B ∪ C)) := by
  -- [Exercise solution]
  let e : ↑((A ^ B) ×ˢ (A ^ C)) ≃ ↑(A ^ (B ∪ C)) := {
    toFun := fun p ↦
      let f := pow_fun_equiv (fst p)
      let g := pow_fun_equiv (snd p)
      let h : ↑(B ∪ C) → A := open Classical in fun x ↦
        if hx : x.val ∈ B then f ⟨x.val, hx⟩
        else g ⟨x.val, ((mem_union _ _ _).mp x.property).resolve_left hx⟩
      pow_fun_equiv.symm h
    invFun := fun H ↦
      let h := pow_fun_equiv H
      let f : B → A := fun b ↦ h ⟨b.val, (mem_union _ _ _).mpr (Or.inl b.property)⟩
      let g : C → A := fun c ↦ h ⟨c.val, (mem_union _ _ _).mpr (Or.inr c.property)⟩
      mk_cartesian (pow_fun_equiv.symm f) (pow_fun_equiv.symm g)
    left_inv := fun p ↦ by
      dsimp only
      conv_rhs => rw [← mk_cartesian_fst_snd_eq p]
      congr 1
      · rw [pow_fun_eq_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        funext b
        dsimp only
        simp only [b.property, ↓reduceDIte]
      · rw [pow_fun_eq_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        funext c
        dsimp only
        have hc_not_B : c.val ∉ B := by
          intro hcB
          rw [disjoint_iff] at hd
          have : c.val ∈ B ∩ C := (mem_inter _ _ _).mpr ⟨hcB, c.property⟩
          rw [hd] at this
          exact not_mem_empty c.val this
        simp only [hc_not_B, ↓reduceDIte]
    right_inv := fun H ↦ by
      rw [pow_fun_eq_iff, Equiv.apply_symm_apply]
      funext x
      dsimp only
      by_cases hx : x.val ∈ B
      · simp only [hx, ↓reduceDIte, fst_of_mk_cartesian, Equiv.apply_symm_apply]
      · simp only [hx, ↓reduceDIte, snd_of_mk_cartesian, Equiv.apply_symm_apply]
  }
  use e, e.injective, e.surjective

theorem SetTheory.Set.pow_mul_pow_eq_pow_add (a b c:ℕ): (a^b) * a^c = a^(b+c) := by
  -- [Exercise solution]
  let B : Set := Fin b ×ˢ ({0} : Set)
  let C : Set := Fin c ×ˢ ({1} : Set)
  have h0fin : ({(0:Object)} : Set).finite := ⟨1, Example_3_6_7a 0⟩
  have h1fin : ({(1:Object)} : Set).finite := ⟨1, Example_3_6_7a 1⟩
  have h0card : ({(0:Object)} : Set).card = 1 := has_card_to_card (Example_3_6_7a 0)
  have h1card : ({(1:Object)} : Set).card = 1 := has_card_to_card (Example_3_6_7a 1)
  have hBfin : B.finite := (card_prod (Fin_finite b) h0fin).1
  have hCfin : C.finite := (card_prod (Fin_finite c) h1fin).1
  have hBcard : B.card = b := by
    rw [(card_prod (Fin_finite b) h0fin).2, Fin_card, h0card, mul_one]
  have hCcard : C.card = c := by
    rw [(card_prod (Fin_finite c) h1fin).2, Fin_card, h1card, mul_one]
  have hdisj : Disjoint B C := by
    rw [disjoint_iff]
    ext z
    rw [mem_inter]
    constructor
    · rintro ⟨h1, h2⟩
      rw [mem_cartesian] at h1 h2
      obtain ⟨x₁, y₁, hz₁⟩ := h1
      obtain ⟨x₂, y₂, hz₂⟩ := h2
      have hy₁ : (y₁ : Object) = 0 := (mem_singleton _ _).mp y₁.property
      have hy₂ : (y₂ : Object) = 1 := (mem_singleton _ _).mp y₂.property
      have heq : (⟨x₁, y₁⟩ : OrderedPair) = ⟨x₂, y₂⟩ :=
        OrderedPair.toObject.injective (hz₁.symm.trans hz₂)
      rw [OrderedPair.eq] at heq
      have h01 : (0 : Object) = 1 := hy₁.symm.trans (heq.2.trans hy₂)
      simp at h01
    · intro h
      exact absurd h (not_mem_empty z)
  have h := EquivCard_to_card_eq (pow_prod_pow_EqualCard_pow_union (Fin a) B C hdisj)
  have hpowB := card_pow (Fin_finite a) hBfin
  have hpowC := card_pow (Fin_finite a) hCfin
  rw [(card_prod hpowB.1 hpowC.1).2, hpowB.2, hpowC.2, hBcard, hCcard] at h
  rw [(card_pow (Fin_finite a) (card_union hBfin hCfin).1).2] at h
  rw [card_union_disjoint hBfin hCfin hdisj, hBcard, hCcard, Fin_card] at h
  exact h

/-- Exercise 3.6.7 -/
theorem SetTheory.Set.injection_iff_card_le {A B:Set} (hA: A.finite) (hB: B.finite) :
    (∃ f:A → B, Function.Injective f) ↔ A.card ≤ B.card := by
  -- [Exercise solution]
  constructor
  · rintro ⟨f, hf⟩
    have himg := card_image_inj hA hf
    have hsub := (card_subset hB (image_in_codomain f A)).2
    omega
  · intro hle
    obtain ⟨fA, hfA⟩ := has_card_card hA
    obtain ⟨fB, hfB⟩ := has_card_card hB
    let eB := Equiv.ofBijective fB hfB
    use fun a ↦ eB.symm (Fin_embed A.card B.card hle (fA a))
    intro a₁ a₂ h_eq
    have h_emb : Fin_embed A.card B.card hle (fA a₁) = Fin_embed A.card B.card hle (fA a₂) :=
      eB.symm.injective h_eq
    have h_val := congrArg Subtype.val h_emb
    dsimp only [Fin_embed] at h_val
    exact hfA.1 (Subtype.ext h_val)

/-- Exercise 3.6.8 -/
theorem SetTheory.Set.surjection_from_injection {A B:Set} (hA: A ≠ ∅) (f: A → B)
  (hf: Function.Injective f) : ∃ g:B → A, Function.Surjective g := by
  -- [Exercise solution]
  obtain ⟨a₀, ha₀⟩ := nonempty_def hA
  let g : B → A := open Classical in fun b ↦
    if hb : ∃ a : A, f a = b then hb.choose else ⟨a₀, ha₀⟩
  use g
  intro a
  use f a
  dsimp only [g]
  have hex : ∃ a' : A, f a' = f a := ⟨a, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact hf hex.choose_spec

/-- Exercise 3.6.9 -/
theorem SetTheory.Set.card_union_add_card_inter {A B:Set} (hA: A.finite) (hB: B.finite) :
    A.card + B.card = (A ∪ B).card + (A ∩ B).card := by
  -- [Exercise solution]
  have hABdiff_sub : A \ B ⊆ A := by
    intro x hx
    exact (mem_sdiff _ _ _).mp hx |>.1
  have hABinter_sub : A ∩ B ⊆ A := inter_subset_left A B
  have hABdiff_fin : (A \ B).finite := (card_subset hA hABdiff_sub).1
  have hABinter_fin : (A ∩ B).finite := (card_subset hA hABinter_sub).1
  have hA_eq : A = (A \ B) ∪ (A ∩ B) := by
    ext x
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  have hdisj1 : Disjoint (A \ B) (A ∩ B) := by
    rw [disjoint_iff]
    ext x
    simp only [mem_inter, mem_sdiff, not_mem_empty, iff_false]
    tauto
  have hA_card : A.card = (A \ B).card + (A ∩ B).card := by
    conv_lhs => rw [hA_eq]
    exact card_union_disjoint hABdiff_fin hABinter_fin hdisj1
  have hAB_eq : A ∪ B = (A \ B) ∪ B := by
    ext x
    simp only [mem_union, mem_sdiff]
    tauto
  have hdisj2 : Disjoint (A \ B) B := by
    rw [disjoint_iff]
    ext x
    simp only [mem_inter, mem_sdiff, not_mem_empty, iff_false]
    tauto
  have hAB_card : (A ∪ B).card = (A \ B).card + B.card := by
    conv_lhs => rw [hAB_eq]
    exact card_union_disjoint hABdiff_fin hB hdisj2
  omega

/-- Exercise 3.6.10 -/
theorem SetTheory.Set.pigeonhole_principle {n:ℕ} {A: Fin n → Set}
  (hA: ∀ i, (A i).finite) (hAcard: (iUnion _ A).card > n) : ∃ i, (A i).card ≥ 2 := by
  -- [Exercise solution]
  by_contra! hlt
  have hbound : ∀ k (hk : k ≤ n),
      ((Fin k).iUnion (fun i ↦ A (Fin_embed k n hk i))).finite ∧
      ((Fin k).iUnion (fun i ↦ A (Fin_embed k n hk i))).card ≤ k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h_empty : (Fin 0).iUnion (fun i ↦ A (Fin_embed 0 n hk i)) = ∅ := by
        ext x
        rw [mem_iUnion]
        simp only [not_mem_empty, iff_false, not_exists]
        intro i
        have hi := Fin.toNat_lt i
        omega
      rw [h_empty, empty_card_eq_zero]
      exact ⟨empty_finite, le_refl 0⟩
    | succ k ih =>
      intro hk
      have hk' : k ≤ n := by omega
      obtain ⟨hUfin, hUcard⟩ := ih hk'
      let i_last : Fin n := Fin_mk n k (by omega)
      have h_eq : (Fin (k + 1)).iUnion (fun i ↦ A (Fin_embed (k + 1) n hk i)) =
          (Fin k).iUnion (fun i ↦ A (Fin_embed k n hk' i)) ∪ A i_last := by
        ext x
        rw [mem_union, mem_iUnion, mem_iUnion]
        constructor
        · rintro ⟨i, hx⟩
          have hi := Fin.toNat_lt i
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt_k | heq_k
          · left
            let i' : Fin k := Fin_mk k (i : ℕ) hlt_k
            have h_emb : Fin_embed k n hk' i' = Fin_embed (k + 1) n hk i := by
              rw [Fin.coe_inj]
              simp only [Fin_embed, Fin.coe_toNat, Fin.coe_eq_iff', i']
            use i'
            rwa [h_emb]
          · right
            have h_emb : i_last = Fin_embed (k + 1) n hk i := by
              rw [Fin.coe_inj]
              simp only [Fin_embed, Fin.coe_eq_iff', Fin.toNat_mk, i_last, heq_k]
            rwa [h_emb]
        · rintro (⟨i', hx⟩ | hx)
          · let i : Fin (k + 1) := Fin_embed k (k + 1) (by omega) i'
            have h_emb : Fin_embed (k + 1) n hk i = Fin_embed k n hk' i' := Subtype.ext rfl
            use i
          · let i : Fin (k + 1) := Fin_mk (k + 1) k (by omega)
            have h_emb : Fin_embed (k + 1) n hk i = i_last := Subtype.ext rfl
            use i
      rw [h_eq]
      obtain ⟨hfin, hle⟩ := card_union hUfin (hA i_last)
      have hi_le : (A i_last).card ≤ 1 := Nat.lt_succ_iff.mp (hlt i_last)
      exact ⟨hfin, by omega⟩
  have h_all : (Fin n).iUnion A = (Fin n).iUnion (fun i ↦ A (Fin_embed n n (le_refl n) i)) := by
    congr 1
  have h_le := (hbound n (le_refl n)).2
  rw [← h_all] at h_le
  omega

/-- Exercise 3.6.11 -/
theorem SetTheory.Set.two_to_two_iff {X Y:Set} (f: X → Y): Function.Injective f ↔
    ∀ S ⊆ X, S.card = 2 → (image f S).card = 2 := by
  -- [Exercise solution]
  constructor
  · intro hf S hSX hS
    have hSfin : S.finite := ⟨2, card_to_has_card (by omega) hS⟩
    let fS : S → Y := fun x ↦ f ⟨x.val, hSX x.val x.property⟩
    have hfS : Function.Injective fS := by
      intro x₁ x₂ h_eq
      have h_xeq := hf h_eq
      have h_xval := congrArg Subtype.val h_xeq
      exact Subtype.ext h_xval
    have himg : image fS S = image f S := by
      ext y
      simp only [mem_image]
      constructor
      · rintro ⟨x, _, hfx⟩
        exact ⟨⟨x.val, hSX x.val x.property⟩, x.property, hfx⟩
      · rintro ⟨x, hxS, hfx⟩
        exact ⟨⟨x.val, hxS⟩, hxS, hfx⟩
    rw [← himg, card_image_inj hSfin hfS, hS]
  · intro h2 x₁ x₂ hf_eq
    by_contra hne
    have hne_val : x₁.val ≠ x₂.val := fun h ↦ hne (Subtype.ext h)
    let S : Set := {x₁.val, x₂.val}
    have hSX : S ⊆ X := by
      intro z hz
      rw [mem_pair] at hz
      rcases hz with rfl | rfl
      · exact x₁.property
      · exact x₂.property
    have hS_card2 : S.has_card 2 := by
      rw [has_card_iff]
      use open Classical in fun z ↦ Fin_mk 2 (if z.val = x₁.val then 0 else 1) (by split_ifs <;> omega)
      constructor
      · intro z₁ z₂ hz_eq
        have hnat := congrArg Fin.toNat hz_eq
        simp only [Fin.toNat_mk] at hnat
        have hz₁ := (mem_pair _ _ _).mp z₁.property
        have hz₂ := (mem_pair _ _ _).mp z₂.property
        apply Subtype.ext
        by_cases h1 : z₁.val = x₁.val <;> by_cases h2 : z₂.val = x₁.val <;>
          simp only [h1, h2, ↓reduceIte] at hnat
        · exact h1.trans h2.symm
        · exact absurd hnat (by decide)
        · exact absurd hnat (by decide)
        · exact (hz₁.resolve_left h1).trans (hz₂.resolve_left h2).symm
      · intro k
        have hk := Fin.toNat_lt k
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h0 | h1
        · have hk0 : (k : ℕ) = 0 := by omega
          use ⟨x₁.val, (mem_pair _ _ _).mpr (Or.inl rfl)⟩
          rw [Fin.coe_inj, Fin.toNat_mk, hk0]
          simp
        · use ⟨x₂.val, (mem_pair _ _ _).mpr (Or.inr rfl)⟩
          rw [Fin.coe_inj, Fin.toNat_mk, h1]
          simp [hne_val.symm]
    have hScard : S.card = 2 := has_card_to_card hS_card2
    have himg_card := h2 S hSX hScard
    have himg_sing : image f S = {(f x₁).val} := by
      ext y
      rw [mem_image, mem_singleton]
      constructor
      · rintro ⟨x, hxS, hfx⟩
        rw [mem_pair] at hxS
        rcases hxS with hx1 | hx2
        · have : x = x₁ := Subtype.ext hx1
          rw [← hfx, this]
        · have : x = x₂ := Subtype.ext hx2
          rw [← hfx, this, hf_eq]
      · rintro rfl
        exact ⟨x₁, (mem_pair _ _ _).mpr (Or.inl rfl), rfl⟩
    rw [himg_sing, has_card_to_card (Example_3_6_7a (f x₁).val)] at himg_card
    omega

/-- Exercise 3.6.12 -/
def SetTheory.Set.Permutations (n: ℕ): Set := (Fin n ^ Fin n).specify (fun F ↦
    Function.Bijective (pow_fun_equiv F))

/-- Exercise 3.6.12 (i), first part -/
theorem SetTheory.Set.Permutations_finite (n: ℕ): (Permutations n).finite := by
  -- [Exercise solution]
  have hpow := (card_pow (Fin_finite n) (Fin_finite n)).1
  exact (card_subset hpow (specify_subset _)).1

/- To continue Exercise 3.6.12 (i), we'll first develop some theory about `Permutations` and `Fin`. -/

noncomputable def SetTheory.Set.Permutations_toFun {n: ℕ} (p: Permutations n) : (Fin n) → (Fin n) := by
  have := p.property
  simp only [Permutations, specification_axiom'', powerset_axiom] at this
  exact this.choose.choose

theorem SetTheory.Set.Permutations_bijective {n: ℕ} (p: Permutations n) :
    Function.Bijective (Permutations_toFun p) := by
  -- [Exercise solution]
  have hp := p.property
  simp only [Permutations, specification_axiom''] at hp
  have hfun : Permutations_toFun p = pow_fun_equiv ⟨p.val, hp.choose⟩ := by
    rw [← coe_of_fun_inj]
    have h1 : (Permutations_toFun p : Object) = p.val := by
      dsimp only [Permutations_toFun]
      generalize_proofs h
      exact h.choose_spec
    have h2 : (pow_fun_equiv ⟨p.val, hp.choose⟩ : Object) = p.val :=
      ((powerset_axiom p.val).mp hp.choose).choose_spec
    exact h1.trans h2.symm
  rw [hfun]
  exact hp.choose_spec

theorem SetTheory.Set.Permutations_inj {n: ℕ} (p1 p2: Permutations n) :
    Permutations_toFun p1 = Permutations_toFun p2 ↔ p1 = p2 := by
  -- [Exercise solution]
  have h_val (p : Permutations n) : (Permutations_toFun p : Object) = p.val := by
    dsimp only [Permutations_toFun]
    generalize_proofs h
    exact h.choose_spec
  rw [← coe_of_fun_inj, h_val p1, h_val p2, Subtype.coe_inj]

/-- This connects our concept of a permutation with Mathlib's {name}`Equiv` between {lean}`Fin n` and {lean}`Fin n`. -/
noncomputable def SetTheory.Set.perm_equiv_equiv {n : ℕ} : Permutations n ≃ (Fin n ≃ Fin n) := {
  toFun := fun p => Equiv.ofBijective (Permutations_toFun p) (Permutations_bijective p)
  -- [Exercise solution]
  invFun := fun e => ⟨((e : Fin n → Fin n) : Object), by
    rw [Permutations, specification_axiom'']
    refine ⟨(powerset_axiom _).mpr ⟨(e : Fin n → Fin n), rfl⟩, ?_⟩
    have he : pow_fun_equiv ⟨((e : Fin n → Fin n) : Object),
        (powerset_axiom _).mpr ⟨(e : Fin n → Fin n), rfl⟩⟩ = (e : Fin n → Fin n) := by
      rw [← coe_of_fun_inj]
      exact ((powerset_axiom _).mp ((powerset_axiom _).mpr ⟨(e : Fin n → Fin n), rfl⟩)).choose_spec
    rw [he]
    exact e.bijective⟩
  left_inv := fun p => by
    apply Subtype.ext
    dsimp only [Permutations_toFun]
    generalize_proofs h
    exact h.choose_spec
  right_inv := fun e => by
    apply Equiv.ext
    intro x
    have h_val : (Permutations_toFun (⟨((e : Fin n → Fin n) : Object), by
      rw [Permutations, specification_axiom'']
      refine ⟨(powerset_axiom _).mpr ⟨(e : Fin n → Fin n), rfl⟩, ?_⟩
      have he : pow_fun_equiv ⟨((e : Fin n → Fin n) : Object),
          (powerset_axiom _).mpr ⟨(e : Fin n → Fin n), rfl⟩⟩ = (e : Fin n → Fin n) := by
        rw [← coe_of_fun_inj]
        exact ((powerset_axiom _).mp ((powerset_axiom _).mpr ⟨(e : Fin n → Fin n), rfl⟩)).choose_spec
      rw [he]
      exact e.bijective⟩ : Permutations n) : Object) = ((e : Fin n → Fin n) : Object) := by
      dsimp only [Permutations_toFun]
      generalize_proofs h
      exact h.choose_spec
    rw [coe_of_fun_inj] at h_val
    dsimp only [Equiv.ofBijective_apply]
    exact congrFun h_val x
}

/- Exercise 3.6.12 involves a lot of moving between `Fin n` and `Fin (n + 1)` so let's add some conveniences. -/

/-- Any {lean}`Fin n` can be cast to {lean}`Fin (n + 1)`. Compare to Mathlib {name}`Fin.castSucc`. -/
def SetTheory.Set.Fin.castSucc {n} (x : Fin n) : Fin (n + 1) :=
  Fin_embed _ _ (by omega) x

@[simp]
lemma SetTheory.Set.Fin.castSucc_inj {n} {x y : Fin n} : castSucc x = castSucc y ↔ x = y := by
  -- [Exercise solution]
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    exact Subtype.ext hv
  · rintro rfl
    rfl

@[simp]
theorem SetTheory.Set.Fin.castSucc_ne {n} (x : Fin n) : castSucc x ≠ n := by
  -- [Exercise solution]
  dsimp only [castSucc]
  rw [Fin.coe_eq_iff']
  have := Fin.toNat_lt x
  omega

/-- Any {lean}`Fin (n + 1)` except {lean}`n` can be cast to {lean}`Fin n`. Compare to Mathlib {name}`Fin.castPred`. -/
noncomputable def SetTheory.Set.Fin.castPred {n} (x : Fin (n + 1)) (h : (x : ℕ) ≠ n) : Fin n :=
  Fin_mk _ (x : ℕ) (by have := Fin.toNat_lt x; omega)

@[simp]
theorem SetTheory.Set.Fin.castSucc_castPred {n} (x : Fin (n + 1)) (h : (x : ℕ) ≠ n) :
    castSucc (castPred x h) = x := by
  -- [Exercise solution]
  rw [Fin.coe_inj]
  dsimp only [castSucc, castPred]
  rw [Fin.coe_eq_iff', Fin.toNat_mk]

@[simp]
theorem SetTheory.Set.Fin.castPred_castSucc {n} (x : Fin n) (h : ((castSucc x : Fin (n + 1)) : ℕ) ≠ n) :
    castPred (castSucc x) h = x := by
  -- [Exercise solution]
  rw [Fin.coe_inj]
  dsimp only [castPred, castSucc]
  rw [Fin.toNat_mk, Fin.coe_eq_iff']

/-- Any natural {lean}`n` can be cast to {lean}`Fin (n + 1)`. Compare to Mathlib {name}`Fin.last`. -/
def SetTheory.Set.Fin.last (n : ℕ) : Fin (n + 1) := Fin_mk _ n (by omega)

/-- Now is a good time to prove this result, which will be useful for completing Exercise 3.6.12 (i). -/
theorem SetTheory.Set.card_iUnion_card_disjoint {n m: ℕ} {S : Fin n → Set}
    (hSc : ∀ i, (S i).has_card m)
    (hSd : Pairwise fun i j => Disjoint (S i) (S j)) :
    ((Fin n).iUnion S).finite ∧ ((Fin n).iUnion S).card = n * m := by
  -- [Exercise solution]
  induction n with
  | zero =>
    have h_empty : (Fin 0).iUnion S = ∅ := by
      ext x
      rw [mem_iUnion]
      simp only [not_mem_empty, iff_false, not_exists]
      intro i
      have hi := Fin.toNat_lt i
      omega
    rw [h_empty, empty_card_eq_zero, Nat.zero_mul]
    exact ⟨empty_finite, rfl⟩
  | succ n ih =>
    let S' : Fin n → Set := fun i ↦ S (Fin.castSucc i)
    have hSc' : ∀ i, (S' i).has_card m := fun i ↦ hSc (Fin.castSucc i)
    have hSd' : Pairwise fun i j => Disjoint (S' i) (S' j) := by
      intro i j hij
      apply hSd
      intro h_eq
      exact hij (Fin.castSucc_inj.mp h_eq)
    obtain ⟨hU'fin, hU'card⟩ := ih hSc' hSd'
    have h_eq : (Fin (n + 1)).iUnion S = (Fin n).iUnion S' ∪ S (Fin.last n) := by
      ext x
      rw [mem_union, mem_iUnion, mem_iUnion]
      constructor
      · rintro ⟨i, hx⟩
        have hi := Fin.toNat_lt i
        by_cases hne : (i : ℕ) = n
        · right
          have hil : i = Fin.last n := Fin.coe_inj.mpr (by simp [Fin.last, hne])
          rwa [← hil]
        · left
          use Fin.castPred i hne
          dsimp only [S']
          rwa [Fin.castSucc_castPred]
      · rintro (⟨i', hx⟩ | hx)
        · exact ⟨Fin.castSucc i', hx⟩
        · exact ⟨Fin.last n, hx⟩
    have hdisj : Disjoint ((Fin n).iUnion S') (S (Fin.last n)) := by
      rw [disjoint_iff]
      ext x
      simp only [mem_inter, mem_iUnion, not_mem_empty, iff_false]
      rintro ⟨⟨i, hxS'⟩, hxLast⟩
      have hne : Fin.castSucc i ≠ Fin.last n := by
        intro h_eq_last
        have hnat := congrArg Fin.toNat h_eq_last
        dsimp only [Fin.castSucc, Fin_embed, Fin.last] at hnat
        rw [Fin.coe_eq_iff', Fin.toNat_mk] at hnat
        have hi := Fin.toNat_lt i
        omega
      have hd := hSd hne
      dsimp only at hd
      rw [disjoint_iff] at hd
      have hx_inter : x ∈ S (Fin.castSucc i) ∩ S (Fin.last n) :=
        (mem_inter _ _ _).mpr ⟨hxS', hxLast⟩
      rw [hd] at hx_inter
      exact not_mem_empty x hx_inter
    have hlast_fin : (S (Fin.last n)).finite := ⟨m, hSc (Fin.last n)⟩
    have hlast_card : (S (Fin.last n)).card = m := has_card_to_card (hSc (Fin.last n))
    rw [h_eq]
    refine ⟨(card_union hU'fin hlast_fin).1, ?_⟩
    rw [card_union_disjoint hU'fin hlast_fin hdisj, hU'card, hlast_card]
    ring

/- Finally, we'll set up a way to shrink `Fin (n + 1)` into `Fin n` (or expand the latter) by making a hole. -/

/--
  If some {lean}`x : Fin (n+1)` is never equal to {name}`i`, we can shrink it into {lean}`Fin n` by shifting all {lean}`(x : ℕ) > i` down by one.
  Compare to Mathlib {name}`Fin.predAbove`.
-/
noncomputable def SetTheory.Set.Fin.predAbove {n} (i : Fin (n + 1)) (x : Fin (n + 1)) (h : x ≠ i) : Fin n :=
  if hx : (x:ℕ) < i then
    Fin_mk _ (x:ℕ) (by
      -- [Exercise solution]
      have hx_lt := Fin.toNat_lt x
      have hi_lt := Fin.toNat_lt i
      omega)
  else
    Fin_mk _ ((x:ℕ) - 1) (by
      -- [Exercise solution]
      have hx_lt := Fin.toNat_lt x
      have hne : (x : ℕ) ≠ (i : ℕ) := fun heq ↦ h (Fin.coe_inj.mpr heq)
      omega)

/--
  We can expand {lean}`x : Fin n` into {lean}`Fin (n + 1)` by shifting all {lean}`(x : ℕ) ≥ i` up by one.
  The output is never {name}`i`, so it forms an inverse to the shrinking done by {name}`predAbove`.
  Compare to Mathlib {name}`Fin.succAbove`.
-/
noncomputable def SetTheory.Set.Fin.succAbove {n} (i : Fin (n + 1)) (x : Fin n) : Fin (n + 1) :=
  if (x:ℕ) < i then
    Fin_embed _ _ (by
      -- [Exercise solution]
      omega) x
  else
    Fin_mk _ ((x:ℕ) + 1) (by
      -- [Exercise solution]
      have hx_lt := Fin.toNat_lt x
      omega)

@[simp]
theorem SetTheory.Set.Fin.succAbove_ne {n} (i : Fin (n + 1)) (x : Fin n) : succAbove i x ≠ i := by
  -- [Exercise solution]
  dsimp only [succAbove]
  split_ifs with hlt
  · intro heq
    have hnat := congrArg Fin.toNat heq
    dsimp only [Fin_embed] at hnat
    rw [Fin.coe_eq_iff'] at hnat
    omega
  · intro heq
    have hnat := congrArg Fin.toNat heq
    rw [Fin.toNat_mk] at hnat
    omega

@[simp]
theorem SetTheory.Set.Fin.succAbove_predAbove {n} (i : Fin (n + 1)) (x : Fin (n + 1)) (h : x ≠ i) :
    (succAbove i) (predAbove i x h) = x := by
  -- [Exercise solution]
  rw [Fin.coe_inj]
  dsimp only [predAbove, succAbove]
  by_cases hx : (x : ℕ) < (i : ℕ)
  · simp only [hx, ↓reduceDIte, Fin.toNat_mk, ↓reduceIte, Fin_embed, Fin.coe_toNat, Fin.coe_eq_iff']
  · have hne : (x : ℕ) ≠ (i : ℕ) := fun heq ↦ h (Fin.coe_inj.mpr heq)
    have hnot : ¬ ((x : ℕ) - 1 < (i : ℕ)) := by omega
    simp only [hx, ↓reduceDIte, Fin.toNat_mk, hnot, ↓reduceIte]
    omega

@[simp]
theorem SetTheory.Set.Fin.predAbove_succAbove {n} (i : Fin (n + 1)) (x : Fin n) :
    (predAbove i) (succAbove i x) (succAbove_ne i x) = x := by
  -- [Exercise solution]
  rw [Fin.coe_inj]
  by_cases hx : (x : ℕ) < (i : ℕ)
  · have hs_nat : (succAbove i x : ℕ) = (x : ℕ) := by
      dsimp only [succAbove]
      simp only [hx, ↓reduceIte, Fin_embed, Fin.coe_eq_iff']
    dsimp only [predAbove]
    simp only [hs_nat, hx, ↓reduceDIte, Fin.toNat_mk]
  · have hs_nat : (succAbove i x : ℕ) = (x : ℕ) + 1 := by
      dsimp only [succAbove]
      simp only [hx, ↓reduceIte, Fin.toNat_mk]
    have hnot : ¬ ((x : ℕ) + 1 < (i : ℕ)) := by omega
    dsimp only [predAbove]
    simp only [hs_nat, hnot, ↓reduceDIte, Fin.toNat_mk]
    omega

/-- Exercise 3.6.12 (i), second part -/
theorem SetTheory.Set.Permutations_ih (n: ℕ):
    (Permutations (n + 1)).card = (n + 1) * (Permutations n).card := by
  let S i := (Permutations (n + 1)).specify (fun p ↦ perm_equiv_equiv p (Fin.last n) = i)

  have hSe : ∀ i, S i ≈ Permutations n := by
    intro i
    -- Hint: you might find `perm_equiv_equiv`, `Fin.succAbove`, and `Fin.predAbove` useful.
    have equiv : S i ≃ Permutations n := by
      -- [Exercise solution]
      let e1 : S i ≃ {σ : Fin (n + 1) ≃ Fin (n + 1) // σ (Fin.last n) = i} := {
        toFun := fun p ↦
          let hp := (specification_axiom'' _ _).mp p.property
          ⟨perm_equiv_equiv ⟨p.val, hp.1⟩, hp.2⟩
        invFun := fun σ ↦
          let p' := perm_equiv_equiv.symm σ.val
          ⟨p'.val, (specification_axiom'' _ _).mpr ⟨p'.property, by
            dsimp only [p']
            rw [perm_equiv_equiv.apply_symm_apply]
            exact σ.property⟩⟩
        left_inv := fun p ↦ by
          apply Subtype.ext
          dsimp only
          have hp := ((specification_axiom'' _ _).mp p.property).1
          exact congrArg Subtype.val (perm_equiv_equiv.symm_apply_apply ⟨p.val, hp⟩)
        right_inv := fun σ ↦ by
          apply Subtype.ext
          dsimp only
          exact perm_equiv_equiv.apply_symm_apply σ.val
      }
      let hlast : (Fin.last n : ℕ) = n := by
        dsimp only [Fin.last]
        exact Fin.toNat_mk n (by omega)
      let e2_toFun : {σ : Fin (n + 1) ≃ Fin (n + 1) // σ (Fin.last n) = i} → (Fin n ≃ Fin n) := fun σ ↦
        let hσ_last := σ.property
        let hσ_ne (x : Fin n) : σ.val (Fin.castSucc x) ≠ i := by
          intro heq
          have h_cs := σ.val.injective (heq.trans hσ_last.symm)
          have hne : (Fin.castSucc x : ℕ) ≠ n := by
            dsimp only [Fin.castSucc, Fin_embed]
            rw [Fin.coe_eq_iff']
            exact (Fin.toNat_lt x).ne
          have hnat := congrArg Fin.toNat h_cs
          rw [hlast] at hnat
          exact hne hnat
        let hσ_symm_ne (y : Fin n) : (σ.val.symm (Fin.succAbove i y) : ℕ) ≠ n := by
          intro hnat
          have h_eq : σ.val.symm (Fin.succAbove i y) = Fin.last n :=
            Fin.coe_inj.mpr (hnat.trans hlast.symm)
          have heq := congrArg σ.val h_eq
          rw [σ.val.apply_symm_apply, hσ_last] at heq
          exact Fin.succAbove_ne i y heq
        let τ : Fin n → Fin n := fun x ↦ Fin.predAbove i (σ.val (Fin.castSucc x)) (hσ_ne x)
        let τ_inv : Fin n → Fin n := fun y ↦ Fin.castPred (σ.val.symm (Fin.succAbove i y)) (hσ_symm_ne y)
        {
          toFun := τ
          invFun := τ_inv
          left_inv := fun x ↦ by
            dsimp only [τ, τ_inv]
            have h1 : Fin.succAbove i (Fin.predAbove i (σ.val (Fin.castSucc x)) (hσ_ne x)) =
                σ.val (Fin.castSucc x) := Fin.succAbove_predAbove _ _ _
            rw [Fin.coe_inj]
            dsimp only [Fin.castPred]
            rw [Fin.toNat_mk, h1, σ.val.symm_apply_apply]
            dsimp only [Fin.castSucc, Fin_embed]
            rw [Fin.coe_eq_iff']
          right_inv := fun y ↦ by
            dsimp only [τ, τ_inv]
            have h1 : Fin.castSucc (Fin.castPred (σ.val.symm (Fin.succAbove i y)) (hσ_symm_ne y)) =
                σ.val.symm (Fin.succAbove i y) := Fin.castSucc_castPred _ _
            have h2 : σ.val (Fin.castSucc (Fin.castPred (σ.val.symm (Fin.succAbove i y)) (hσ_symm_ne y))) =
                Fin.succAbove i y := by
              rw [h1, σ.val.apply_symm_apply]
            have h3 : Fin.predAbove i (Fin.succAbove i y) (Fin.succAbove_ne i y) = y :=
              Fin.predAbove_succAbove i y
            have h_pred_congr : ∀ {a b : Fin (n + 1)} (ha : a ≠ i) (hb : b ≠ i), a = b →
                Fin.predAbove i a ha = Fin.predAbove i b hb := by
              intro a b ha hb hab
              subst hab
              rfl
            exact (h_pred_congr _ _ h2).trans h3
        }
      let e2_invFun : (Fin n ≃ Fin n) → {σ : Fin (n + 1) ≃ Fin (n + 1) // σ (Fin.last n) = i} := fun τ ↦
        let σ : Fin (n + 1) → Fin (n + 1) := open Classical in fun x ↦
          if hx : (x : ℕ) = n then i else Fin.succAbove i (τ (Fin.castPred x hx))
        let σ_inv : Fin (n + 1) → Fin (n + 1) := open Classical in fun y ↦
          if hy : y = i then Fin.last n else Fin.castSucc (τ.symm (Fin.predAbove i y hy))
        ⟨{
          toFun := σ
          invFun := σ_inv
          left_inv := fun x ↦ by
            dsimp only [σ, σ_inv]
            by_cases hx : (x : ℕ) = n
            · simp only [hx, ↓reduceDIte]
              exact Fin.coe_inj.mpr (hlast.trans hx.symm)
            · simp only [hx, ↓reduceDIte, Fin.succAbove_ne, Fin.predAbove_succAbove,
                τ.symm_apply_apply, Fin.castSucc_castPred]
          right_inv := fun y ↦ by
            dsimp only [σ, σ_inv]
            by_cases hy : y = i
            · simp only [hy, ↓reduceDIte]
              simp [hlast]
            · have hne : (Fin.castSucc (τ.symm (Fin.predAbove i y hy)) : ℕ) ≠ n := by
                dsimp only [Fin.castSucc, Fin_embed]
                rw [Fin.coe_eq_iff']
                exact (Fin.toNat_lt _).ne
              simp only [hy, ↓reduceDIte, hne, Fin.castPred_castSucc, τ.apply_symm_apply,
                Fin.succAbove_predAbove]
        }, by
          change σ (Fin.last n) = i
          dsimp only [σ]
          simp [hlast]⟩
      let e2 : {σ : Fin (n + 1) ≃ Fin (n + 1) // σ (Fin.last n) = i} ≃ (Fin n ≃ Fin n) := {
        toFun := e2_toFun
        invFun := e2_invFun
        left_inv := fun σ ↦ by
          apply Subtype.ext
          apply Equiv.ext
          intro x
          dsimp only [e2_toFun, e2_invFun]
          simp only [Equiv.coe_fn_mk]
          by_cases hx : (x : ℕ) = n
          · simp only [hx, ↓reduceDIte]
            have hx_last : x = Fin.last n := Fin.coe_inj.mpr (hx.trans hlast.symm)
            rw [hx_last, σ.property]
          · simp only [hx, ↓reduceDIte]
            have hne_i : σ.val (Fin.castSucc (Fin.castPred x hx)) ≠ i := by
              intro heq
              have h_cs := σ.val.injective (heq.trans σ.property.symm)
              rw [Fin.castSucc_castPred] at h_cs
              have hnat := congrArg Fin.toNat h_cs
              rw [hlast] at hnat
              exact hx hnat
            have h1 : Fin.succAbove i (Fin.predAbove i (σ.val (Fin.castSucc (Fin.castPred x hx))) hne_i) =
                σ.val (Fin.castSucc (Fin.castPred x hx)) := Fin.succAbove_predAbove _ _ _
            rw [h1, Fin.castSucc_castPred]
        right_inv := fun τ ↦ by
          apply Equiv.ext
          intro x
          dsimp only [e2_toFun, e2_invFun]
          simp only [Equiv.coe_fn_mk]
          have hne : (Fin.castSucc x : ℕ) ≠ n := by
            dsimp only [Fin.castSucc, Fin_embed]
            rw [Fin.coe_eq_iff']
            exact (Fin.toNat_lt x).ne
          simp only [hne, ↓reduceDIte]
          have h1 : Fin.castPred (Fin.castSucc x) hne = x := Fin.castPred_castSucc x hne
          have h2 : Fin.predAbove i (Fin.succAbove i (τ x)) (Fin.succAbove_ne i (τ x)) = τ x :=
            Fin.predAbove_succAbove i (τ x)
          have h_pred_congr : ∀ {a b : Fin (n + 1)} (ha : a ≠ i) (hb : b ≠ i), a = b →
              Fin.predAbove i a ha = Fin.predAbove i b hb := by
            intro a b ha hb hab
            subst hab
            rfl
          have h_eq : Fin.succAbove i (τ (Fin.castPred (Fin.castSucc x) hne)) = Fin.succAbove i (τ x) := by
            rw [h1]
          exact (h_pred_congr _ _ h_eq).trans h2
      }
      exact e1.trans (e2.trans perm_equiv_equiv.symm)
    use equiv, equiv.injective, equiv.surjective

  -- Hint: you might find `card_iUnion_card_disjoint` and `Permutations_finite` useful.
  -- [Exercise solution]
  have h_union : Permutations (n + 1) = (Fin (n + 1)).iUnion S := by
    ext p
    rw [mem_iUnion]
    constructor
    · intro hp
      use perm_equiv_equiv ⟨p, hp⟩ (Fin.last n)
      rw [specification_axiom'']
      exact ⟨hp, rfl⟩
    · rintro ⟨i, hi⟩
      exact ((specification_axiom'' _ _).mp hi).1
  have hSc : ∀ i, (S i).has_card (Permutations n).card := by
    intro i
    exact (EquivCard_to_has_card_eq (hSe i)).mpr (has_card_card (Permutations_finite n))
  have hSd : Pairwise fun i j ↦ Disjoint (S i) (S j) := by
    intro i j hij
    rw [disjoint_iff]
    ext p
    simp only [mem_inter, not_mem_empty, iff_false]
    rintro ⟨hpi, hpj⟩
    have h1 := ((specification_axiom'' _ _).mp hpi).2
    have h2 := ((specification_axiom'' _ _).mp hpj).2
    have heq : i = j := h1.symm.trans h2
    exact hij heq
  rw [h_union]
  exact (card_iUnion_card_disjoint hSc hSd).2

/-- Exercise 3.6.12 (ii) -/
theorem SetTheory.Set.Permutations_card (n: ℕ):
    (Permutations n).card = n.factorial := by
  -- [Exercise solution]
  induction n with
  | zero =>
    have h_card1 : (Permutations 0).has_card 1 := by
      rw [has_card_iff]
      use fun _ ↦ Fin_mk 1 0 (by omega)
      constructor
      · intro p₁ p₂ _
        rw [← Permutations_inj]
        funext x
        have hx := Fin.toNat_lt x
        omega
      · intro k
        have hk := Fin.toNat_lt k
        let id0 : Fin 0 ≃ Fin 0 := Equiv.refl _
        use perm_equiv_equiv.symm id0
        rw [Fin.coe_inj, Fin.toNat_mk]
        omega
    rw [has_card_to_card h_card1, Nat.factorial_zero]
  | succ n ih =>
    rw [Permutations_ih n, ih, Nat.factorial_succ]

/-- Connections with Mathlib's {name}`Finite` -/
theorem SetTheory.Set.finite_iff_finite {X:Set} : X.finite ↔ Finite X := by
  rw [finite_iff_exists_equiv_fin, finite]
  constructor
  · rintro ⟨n, hn⟩
    use n
    obtain ⟨f, hf⟩ := hn
    have eq := (Equiv.ofBijective f hf).trans (Fin.Fin_equiv_Fin n)
    exact ⟨eq⟩
  rintro ⟨n, hn⟩
  use n
  have eq := hn.some.trans (Fin.Fin_equiv_Fin n).symm
  exact ⟨eq, eq.bijective⟩

/-- Connections with Mathlib's {name}`Set.Finite` -/
theorem SetTheory.Set.finite_iff_set_finite {X:Set} :
    X.finite ↔ (X :_root_.Set Object).Finite := by
  rw [finite_iff_finite]
  rfl

/-- Connections with Mathlib's {name}`Nat.card` -/
theorem SetTheory.Set.card_eq_nat_card {X:Set} : X.card = Nat.card X := by
  by_cases hf : X.finite
  · by_cases hz : X.card = 0
    · rw [hz]; symm
      have : X = ∅ := empty_of_card_eq_zero hf hz
      rw [this, Nat.card_eq_zero, isEmpty_iff]
      aesop
    symm
    have hc := has_card_card hf
    obtain ⟨f, hf⟩ := hc
    apply Nat.card_eq_of_equiv_fin
    exact (Equiv.ofBijective f hf).trans (Fin.Fin_equiv_Fin X.card)
  simp only [card, hf, ↓reduceDIte]; symm
  rw [Nat.card_eq_zero, ←not_finite_iff_infinite]
  right
  rwa [finite_iff_set_finite] at hf

/-- Connections with Mathlib's {name}`Set.ncard` -/
theorem SetTheory.Set.card_eq_ncard {X:Set} : X.card = (X: _root_.Set Object).ncard := by
  rw [card_eq_nat_card]
  rfl

end Chapter3
