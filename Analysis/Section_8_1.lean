import Mathlib.Tactic

/-!
# Analysis I, Section 8.1: Countability

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Custom notions for "equal cardinality", "countable", and "at most countable".  Note that Mathlib's
{name}`Countable` typeclass corresponds to what we call "at most countable" in this text.
- Countability of the integers and rationals.

Note that as the Chapter 3 set theory has been deprecated, we will not re-use relevant constructions from that theory here, replacing them with Mathlib counterparts instead.

-/

namespace Chapter8

/-- The definition of equal cardinality. For simplicity we restrict attention to the Type 0 universe.
This is analogous to `Chapter3.SetTheory.Set.EqualCard`, but we are not using the latter since
the Chapter 3 set theory is deprecated. -/
abbrev EqualCard (X Y : Type) : Prop := ∃ f : X → Y, Function.Bijective f

/-- Relation with Mathlib's {name}`Equiv` concept -/
theorem EqualCard.iff {X Y : Type} : EqualCard X Y ↔ Nonempty (X ≃ Y) := by
  simp [EqualCard]; constructor
  . intro ⟨ f, hf ⟩; exact ⟨ .ofBijective f hf ⟩
  intro ⟨ e ⟩; exact ⟨ e.toFun, e.bijective ⟩

/-- Equivalence with Mathlib's {name}`Cardinal.mk` concept -/
theorem EqualCard.iff' {X Y : Type} : EqualCard X Y ↔ Cardinal.mk X = Cardinal.mk Y := by
  simp [Cardinal.eq, iff]

theorem EqualCard.refl (X : Type) : EqualCard X X := by
  -- [Exercise solution]
  exact ⟨ id, Function.bijective_id ⟩

theorem EqualCard.symm {X Y : Type} (hXY : EqualCard X Y) : EqualCard Y X := by
  -- [Exercise solution]
  obtain ⟨ f, hf ⟩ := hXY
  obtain ⟨ g, hleft, hright ⟩ := Function.bijective_iff_has_inverse.mp hf
  refine ⟨ g, ?_, ?_ ⟩
  . intro y₁ y₂ hy
    calc y₁ = f (g y₁) := (hright y₁).symm
      _ = f (g y₂) := congrArg f hy
      _ = y₂ := hright y₂
  . intro x
    exact ⟨ f x, hleft x ⟩

theorem EqualCard.trans {X Y Z : Type} (hXY : EqualCard X Y) (hYZ : EqualCard Y Z) :
  EqualCard X Z := by
  -- [Exercise solution]
  obtain ⟨ f, hf ⟩ := hXY
  obtain ⟨ g, hg ⟩ := hYZ
  exact ⟨ g ∘ f, hg.comp hf ⟩

instance EqualCard.instSetoid : Setoid Type := ⟨ EqualCard, ⟨ refl, symm, trans ⟩ ⟩

theorem EqualCard.univ (X : Type) : EqualCard (.univ : Set X) X :=
  ⟨ Subtype.val, Subtype.val_injective, by intro _; aesop ⟩

abbrev CountablyInfinite (X : Type) : Prop := EqualCard X ℕ

abbrev AtMostCountable (X : Type) : Prop := CountablyInfinite X ∨ Finite X

theorem CountablyInfinite.equiv {X Y: Type} (hXY : EqualCard X Y) :
  CountablyInfinite X ↔ CountablyInfinite Y := ⟨ hXY.symm.trans, hXY.trans ⟩

theorem Finite.equiv {X Y: Type} (hXY : EqualCard X Y) :
  Finite X ↔ Finite Y := by obtain ⟨ f, hf ⟩ := hXY; exact (Equiv.ofBijective f hf).finite_iff

theorem AtMostCountable.equiv {X Y: Type} (hXY : EqualCard X Y) :
  AtMostCountable X ↔ AtMostCountable Y := by
  simp [AtMostCountable, CountablyInfinite.equiv hXY, Finite.equiv hXY]

/-- Equivalence with Mathlib's {name}`Denumerable` concept (cf. Remark 8.1.2) -/
theorem CountablyInfinite.iff (X : Type) : CountablyInfinite X ↔ Nonempty (Denumerable X) := by
  simp [CountablyInfinite, EqualCard.iff]; constructor
  . intro ⟨ e ⟩; exact ⟨ Denumerable.mk' e ⟩
  intro ⟨ h ⟩; exact ⟨ h.eqv X ⟩

/-- Equivalence with Mathlib's {name}`Countable` typeclass -/
theorem CountablyInfinite.iff' (X : Type) : CountablyInfinite X ↔ Countable X ∧ Infinite X := by
  rw [iff, nonempty_denumerable_iff]

theorem CountablyInfinite.toCountable {X : Type} (hX: CountablyInfinite X) : Countable X := by
  simp_all [iff']

theorem CountablyInfinite.toInfinite {X : Type} (hX: CountablyInfinite X) : Infinite X := by
  simp_all [iff']

theorem AtMostCountable.iff (X : Type) : AtMostCountable X ↔ Countable X := by
  observe h1 : CountablyInfinite X ↔ Countable X ∧ Infinite X
  observe h2 : Finite X ∨ Infinite X
  observe h3 : Finite X → Countable X
  tauto

theorem CountablyInfinite.iff_image_inj {A:Type} (X: Set A) : CountablyInfinite X ↔ ∃ f : ℕ ↪ A, X = f '' .univ := by
  constructor
  . intro ⟨ g, hg ⟩
    obtain ⟨f, hleft, hright⟩ := Function.bijective_iff_has_inverse.mp hg
    refine ⟨ ⟨ Subtype.val ∘ f, ?_ ⟩, ?_ ⟩
    . intro x y hxy; apply hright.injective; simp_all [Subtype.val_inj]
    ext; simp; constructor
    . intro hx; use g ⟨ _, hx ⟩; exact congrArg Subtype.val (hleft _)
    rintro ⟨ _, rfl ⟩; exact (f _).property
  intro ⟨ f, hf ⟩
  have := Function.leftInverse_invFun (Function.Embedding.injective f)
  use (Function.invFun f) ∘ Subtype.val; constructor
  . rintro ⟨ x, hx ⟩ ⟨ y, hy ⟩ h; grind
  intro n; use ⟨ f n, by aesop ⟩; grind

/-- Examples 8.1.3 -/
example : CountablyInfinite ℕ := by
  -- [Exercise solution]
  exact EqualCard.refl ℕ

example : CountablyInfinite (.univ \ {0}: Set ℕ) := by
  -- [Exercise solution]
  refine ⟨ fun n ↦ n.val - 1, ?_, ?_ ⟩
  . intro ⟨ a, ha ⟩ ⟨ b, hb ⟩ hab
    simp at ha hb hab ⊢
    omega
  . intro m
    refine ⟨ ⟨ m + 1, by simp ⟩, by simp ⟩

example : CountablyInfinite ((fun n:ℕ ↦ 2*n) '' .univ) := by
  -- [Exercise solution]
  rw [CountablyInfinite.iff_image_inj]
  refine ⟨ ⟨ fun n ↦ 2 * n, ?_ ⟩, rfl ⟩
  intro x y hxy
  dsimp at hxy
  omega


/-- Proposition 8.1.4 (Well ordering principle) / Exercise 8.1.2 -/
theorem Nat.exists_unique_min {X : Set ℕ} (hX : X.Nonempty) :
  ∃! m ∈ X, ∀ n ∈ X, m ≤ n := by
  -- [Exercise solution]
  classical
  refine ⟨ Nat.find hX, ⟨ Nat.find_spec hX, fun n hn ↦ Nat.find_min' hX hn ⟩, ?_ ⟩
  intro m' ⟨ hm'_mem, hm'_min ⟩
  exact le_antisymm (hm'_min _ (Nat.find_spec hX)) (Nat.find_min' hX hm'_mem)

def Int.exists_unique_min : Decidable (∀ (X : Set ℤ) (hX : X.Nonempty), ∃! m ∈ X, ∀ n ∈ X, m ≤ n) := by
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`.
  -- [Exercise solution]
  apply isFalse
  intro h
  obtain ⟨ m, ⟨ _, hm ⟩, _ ⟩ := h .univ ⟨ 0, Set.mem_univ 0 ⟩
  have hle : m ≤ m - 1 := hm (m - 1) (Set.mem_univ _)
  omega

def NNRat.exists_unique_min : Decidable (∀ (X : Set NNRat) (hX : X.Nonempty), ∃! m ∈ X, ∀ n ∈ X, m ≤ n) := by
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`.
  -- [Exercise solution]
  apply isFalse
  intro h
  obtain ⟨ m, ⟨ hm_pos, hm_min ⟩, _ ⟩ := h { q : NNRat | 0 < q } ⟨ 1, by norm_num ⟩
  have hlt : m / 2 < m := half_lt_self (show 0 < m from hm_pos)
  have hle : m ≤ m / 2 := hm_min (m / 2) (half_pos (show 0 < m from hm_pos))
  exact hlt.not_ge hle


open Classical in
noncomputable abbrev Nat.min (X : Set ℕ) : ℕ := if hX : X.Nonempty then (exists_unique_min hX).exists.choose else 0

theorem Nat.min_spec {X : Set ℕ} (hX : X.Nonempty) : min X ∈ X ∧ ∀ n ∈ X, min X ≤ n := by
  simp [hX, min]; exact (exists_unique_min hX).exists.choose_spec

theorem Nat.min_eq {X : Set ℕ} (hX : X.Nonempty) {a:ℕ} (ha : a ∈ X ∧ ∀ n ∈ X, a ≤ n) : min X = a :=
  (exists_unique_min hX).unique (min_spec hX) ha

@[simp]
theorem Nat.min_empty : min ∅ = 0 := by simp [Nat.min]

example : Nat.min ((fun n ↦ 2*n) '' (.Ici 1)) = 2 := by
  -- [Exercise solution]
  have hne : ((fun n ↦ 2*n) '' (.Ici 1)).Nonempty := ⟨ 2, 1, by simp, by norm_num ⟩
  apply Nat.min_eq hne
  constructor
  . exact ⟨ 1, by simp, by norm_num ⟩
  . rintro _ ⟨ n, hn, rfl ⟩
    simp only [Set.mem_Ici] at hn
    dsimp
    omega

theorem Nat.min_eq_sInf {X : Set ℕ} (hX : X.Nonempty) : min X = sInf X := by
  -- [Exercise solution]
  have hspec := min_spec hX
  exact le_antisymm (le_csInf hX hspec.2) (Nat.sInf_le hspec.1)

open Classical in
/-- Equivalence with Mathlib's {name}`Nat.find` method -/
theorem Nat.min_eq_find {X : Set ℕ} (hX : X.Nonempty) : min X = Nat.find hX := by
  symm; rw [Nat.find_eq_iff hX]; have := min_spec hX; grind

/-- Proposition 8.1.5 -/
theorem Nat.monotone_enum_of_infinite (X : Set ℕ) [Infinite X] : ∃! f : ℕ → X, Function.Bijective f ∧ StrictMono f := by
  -- This proof is written to follow the structure of the original text.
  let a : ℕ → ℕ := Nat.strongRec (fun n a ↦ min { x ∈ X | ∀ (m:ℕ) (h:m < n), x ≠ a m h })
  have ha : ∀ n, a n = min { x ∈ X | ∀ (m:ℕ) (h:m < n), x ≠ a m } := Nat.strongRec.eq_def _
  have ha_infinite (n:ℕ) : Infinite { x ∈ X | ∀ (m:ℕ) (h:m < n), x ≠ a m } := by
    -- [Exercise solution]
    have hXinf : X.Infinite := Set.infinite_coe_iff.mp inferInstance
    have hfin : (a '' { m : ℕ | m < n }).Finite := (Set.finite_lt_nat n).image a
    have hdiff : (X \ (a '' { m : ℕ | m < n })).Infinite := hXinf.sdiff hfin
    convert Set.infinite_coe_iff.mpr hdiff using 2
    ext x
    simp [eq_comm]
  have ha_nonempty (n:ℕ) : { x ∈ X | ∀ (m:ℕ) (h:m < n), x ≠ a m }.Nonempty := Set.Nonempty.of_subtype
  have ha_mono : StrictMono a := by
    -- [Exercise solution]
    intro m n hmn
    have han_spec := (min_spec (ha_nonempty n)).1
    rw [← ha n] at han_spec
    have hmem : a n ∈ { x ∈ X | ∀ (k:ℕ) (h:k < m), x ≠ a k } :=
      ⟨ han_spec.1, fun k hk ↦ han_spec.2 k (hk.trans hmn) ⟩
    have hle : a m ≤ a n := by
      rw [ha m]
      exact (min_spec (ha_nonempty m)).2 (a n) hmem
    have hne : a m ≠ a n := (han_spec.2 m hmn).symm
    exact lt_of_le_of_ne hle hne
  have ha_injective : Function.Injective a := by
    -- [Exercise solution]
    exact ha_mono.injective
  have haX (n:ℕ) : a n ∈ X := by
    -- [Exercise solution]
    have h := (min_spec (ha_nonempty n)).1
    rw [← ha n] at h
    exact h.1
  set f : ℕ → X := fun n ↦ ⟨ a n, haX n ⟩
  have hf_injective : Function.Injective f := by
    intro x y hxy; simp [f] at hxy; solve_by_elim
  have hf_surjective : Function.Surjective f := by
    intro ⟨ x, hx ⟩; simp [f]; by_contra
    have h1 (n:ℕ) : x ∈ { x ∈ X | ∀ (m:ℕ) (h:m < n), x ≠ a m } := by
      -- [Exercise solution]
      refine ⟨ hx, fun m _ hxm ↦ ?_ ⟩
      apply this
      exact ⟨ m, hxm.symm ⟩
    have h2 (n:ℕ) : x ≥ a n := by
      rw [ha n]; exact ge_iff_le.mpr ((min_spec (ha_nonempty n)).2 _ (h1 n))
    have h3 (n:ℕ) : a n ≥ n := by
      -- [Exercise solution]
      exact ha_mono.id_le n
    have h4 (n:ℕ) : x ≥ n := (h3 n).trans (h2 n)
    linarith [h4 (x+1)]
  apply ExistsUnique.intro _ ⟨ ⟨ hf_injective, hf_surjective ⟩, ha_mono ⟩
  intro g ⟨ hg_bijective, hg_mono ⟩; by_contra!
  replace : { n | g n ≠ f n }.Nonempty := by
    contrapose! this
    apply funext; simpa [Set.eq_empty_iff_forall_notMem] using this
  set m := min { n | g n ≠ f n }
  have hm : g m ≠ f m := (min_spec this).1
  have hm' {n:ℕ} (hn: n < m) : g n = f n := by by_contra hgfn; linarith [(min_spec this).2 n (by simp [hgfn])]
  have hgm : g m = min { x ∈ X | ∀ (n:ℕ) (h:n < m), x ≠ a n } := by
    -- [Exercise solution]
    symm
    apply Nat.min_eq (ha_nonempty m)
    constructor
    . refine ⟨ (g m).property, fun n hn ↦ ?_ ⟩
      have hgn : (g n : ℕ) = a n := congrArg Subtype.val (hm' hn)
      have hlt : (g n : ℕ) < (g m : ℕ) := hg_mono hn
      omega
    . rintro x ⟨ hx, hxn ⟩
      obtain ⟨ k, hk ⟩ := hg_bijective.2 ⟨ x, hx ⟩
      have hmk : m ≤ k := by
        by_contra hlt
        have hlt : k < m := Nat.lt_of_not_le hlt
        have hgk : (g k : ℕ) = a k := congrArg Subtype.val (hm' hlt)
        have hxk : x = a k := (congrArg Subtype.val hk).symm.trans hgk
        exact hxn k hlt hxk
      have hle : (g m : ℕ) ≤ (g k : ℕ) := hg_mono.monotone hmk
      rw [hk] at hle
      exact hle
  rw [←ha m] at hgm; contrapose! hm; exact Subtype.val_injective hgm

theorem Nat.countable_of_infinite (X : Set ℕ) [Infinite X] : CountablyInfinite X := by
  have := (monotone_enum_of_infinite X).exists
  exact EqualCard.symm ⟨ this.choose, this.choose_spec.1 ⟩

/-- Corollary 8.1.6 -/
theorem Nat.atMostCountable_subset (X: Set ℕ) : AtMostCountable X := by
  obtain _ | _ := finite_or_infinite X
  . tauto
  simp [AtMostCountable, countable_of_infinite]

/-- Corollary 8.1.7 -/
theorem AtMostCountable.subset {X: Type} (hX : AtMostCountable X) (Y: Set X) : AtMostCountable Y := by
  -- This proof is written to follow the structure of the original text.
  obtain ⟨ f, hf ⟩ | hX := hX
  . let f' : Y → f '' Y := fun y ↦ ⟨ f y, by aesop ⟩
    have hf' : Function.Bijective f' := by
      -- [Exercise solution]
      constructor
      . intro y₁ y₂ hy
        apply Subtype.ext
        apply hf.injective
        exact congrArg Subtype.val hy
      . rintro ⟨ n, y, hy, rfl ⟩
        exact ⟨ ⟨ y, hy ⟩, rfl ⟩
    rw [equiv ⟨ _, hf' ⟩ ]; apply Nat.atMostCountable_subset
  simp [AtMostCountable, show Finite Y by infer_instance]

theorem AtMostCountable.subset' {A: Type} {X Y: Set A} (hX: AtMostCountable X) (hY: Y ⊆ X) : AtMostCountable Y := by
  refine' (equiv ⟨ fun y ↦ ⟨ ↑↑y, y.property ⟩, _, _ ⟩).mp (subset hX { x : X | ↑x ∈ Y })
  . intro ⟨ ⟨ _, _ ⟩, _ ⟩ ⟨ ⟨ _, _ ⟩, _ ⟩ _; simp_all
  intro ⟨ y, hy ⟩; use ⟨ ⟨ y, hY hy ⟩, by aesop ⟩

/-- Proposition 8.1.8 / Exercise 8.1.4 -/
theorem AtMostCountable.image_nat (Y: Type) (f: ℕ → Y) : AtMostCountable (f '' .univ) := by
  -- [Exercise solution]
  classical
  let g : (f '' .univ) → ℕ := fun y ↦ y.property.choose
  have hg_spec (y : f '' .univ) : f (g y) = y.val := y.property.choose_spec.2
  have hg_inj : Function.Injective g := by
    intro y₁ y₂ hy
    apply Subtype.ext
    rw [← hg_spec y₁, ← hg_spec y₂, hy]
  let g' : (f '' .univ) → (g '' .univ : Set ℕ) := fun y ↦ ⟨ g y, by aesop ⟩
  have hg'_bij : Function.Bijective g' := by
    constructor
    . intro y₁ y₂ hy
      exact hg_inj (congrArg Subtype.val hy)
    . rintro ⟨ n, y, _, rfl ⟩
      exact ⟨ y, rfl ⟩
  rw [AtMostCountable.equiv ⟨ g', hg'_bij ⟩]
  exact Nat.atMostCountable_subset _

/-- Corollary 8.1.9 / Exercise 8.1.5 -/
theorem AtMostCountable.image {X:Type} (hX: CountablyInfinite X) {Y: Type} (f: X → Y) : AtMostCountable (f '' .univ) := by
  -- [Exercise solution]
  obtain ⟨ e, he ⟩ := hX.symm
  have himg : f '' .univ = (f ∘ e) '' .univ := by
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, Function.comp_apply]
    constructor
    . rintro ⟨ x, rfl ⟩
      obtain ⟨ n, rfl ⟩ := he.surjective x
      exact ⟨ n, rfl ⟩
    . rintro ⟨ n, rfl ⟩
      exact ⟨ e n, rfl ⟩
  rw [himg]
  exact AtMostCountable.image_nat Y (f ∘ e)

/-- Proposition 8.1.10 / Exercise 8.1.7 -/
theorem CountablyInfinite.union {A:Type} {X Y: Set A} (hX: CountablyInfinite X) (hY: CountablyInfinite Y) :
  CountablyInfinite (X ∪ Y: Set A) := by
  -- [Exercise solution]
  obtain ⟨ f, hf ⟩ := hX.symm
  obtain ⟨ g, hg ⟩ := hY.symm
  let h : ℕ → A := fun n ↦ if n % 2 = 0 then (f (n / 2)).val else (g (n / 2)).val
  have himg : h '' .univ = X ∪ Y := by
    ext a
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_union]
    constructor
    . rintro ⟨ n, rfl ⟩
      dsimp [h]
      split_ifs
      . exact Or.inl (f (n / 2)).property
      . exact Or.inr (g (n / 2)).property
    . rintro (ha | ha)
      . obtain ⟨ n, hn ⟩ := hf.surjective ⟨ a, ha ⟩
        refine ⟨ 2 * n, ?_ ⟩
        simp [h, hn]
      . obtain ⟨ n, hn ⟩ := hg.surjective ⟨ a, ha ⟩
        refine ⟨ 2 * n + 1, ?_ ⟩
        have hdiv : (2 * n + 1) / 2 = n := by omega
        have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
        simp [h, hdiv, hn]
  have hAMC : AtMostCountable (X ∪ Y : Set A) := by
    rw [← himg]
    exact AtMostCountable.image_nat A h
  have hXinf : X.Infinite := Set.infinite_coe_iff.mp hX.toInfinite
  have hXYinf : Infinite (X ∪ Y : Set A) :=
    Set.infinite_coe_iff.mpr (hXinf.mono Set.subset_union_left)
  rcases hAMC with hCI | hfin
  . exact hCI
  . exact absurd hfin (not_finite_iff_infinite.mpr hXYinf)

/-- Corollary 8.1.11 -/
theorem Int.countablyInfinite : CountablyInfinite ℤ := by
  -- This proof is written to follow the structure of the original text.
  have h1 : CountablyInfinite {n:ℤ | n ≥ 0} := by
    rw [CountablyInfinite.iff_image_inj]
    use ⟨ (↑·:ℕ → ℤ), Nat.cast_injective ⟩
    ext n; simp; refine ⟨ ?_, by aesop ⟩
    . intro h; use n.toNat; simp [h]
  have h2 : CountablyInfinite {n:ℤ | n ≤ 0} := by
    rw [CountablyInfinite.iff_image_inj]
    use ⟨ Neg.neg ∘ (↑·:ℕ → ℤ), neg_injective.comp Nat.cast_injective ⟩
    ext n; simp; refine ⟨ ?_, by aesop ⟩
    intro h; use (-n).toNat; simp [h]
  have : CountablyInfinite (.univ : Set ℤ) := by
    convert h1.union h2; ext; simp; omega
  rwa [←CountablyInfinite.equiv (.univ _)]

/-- Lemma 8.1.12 -/
theorem CountablyInfinite.lower_diag : CountablyInfinite { n : ℕ × ℕ | n.2 ≤ n.1 } := by
  -- This proof is written to follow the structure of the original text.
  let A := { n : ℕ × ℕ | n.2 ≤ n.1 }
  let a : ℕ → ℕ := fun n ↦ ∑ m ∈ .range (n+1), m
  have ha : StrictMono a := by
    -- [Exercise solution]
    apply strictMono_nat_of_lt_succ
    intro n
    change ∑ m ∈ Finset.range (n + 1), m < ∑ m ∈ Finset.range (n + 1 + 1), m
    rw [Finset.sum_range_succ (fun m ↦ m) (n + 1)]
    omega
  let f : A → ℕ := fun ⟨ (n, m), _ ⟩ ↦ a n + m
  have hf : Function.Injective f := by
    rintro ⟨ ⟨ n, m ⟩, hnm ⟩ ⟨ ⟨ n',m'⟩, hnm' ⟩ h
    simp [A,f] at hnm hnm' ⊢ h
    obtain hnn' | rfl | hnn' := lt_trichotomy n n'
    . have : a n' + m' > a n + m := by calc
        _ ≥ a n' := by linarith
        _ ≥ a (n+1) := ha.monotone (by linarith)
        _ = a n + (n + 1) := Finset.sum_range_succ id _
        _ > a n + m := by linarith
      linarith
    . simpa using h
    have : a n + m > a n' + m' := by calc
        _ ≥ a n := by linarith
        _ ≥ a (n'+1) := ha.monotone (by linarith)
        _ = a n' + (n' + 1) := Finset.sum_range_succ id _
        _ > a n' + m' := by linarith
    linarith
  let f' : A → f '' .univ := fun p ↦ ⟨ f p, by aesop ⟩
  have hf' : Function.Bijective f' := by
    constructor
    . intro p q hpq; simp [f'] at hpq; solve_by_elim
    intro ⟨ l, hl ⟩; simp at hl
    obtain ⟨ n, m, q, rfl ⟩ := hl; use ⟨ (n, m), q ⟩
  have : AtMostCountable A := by rw [AtMostCountable.equiv ⟨ _, hf' ⟩]; apply Nat.atMostCountable_subset
  have hfin : ¬ Finite A := by
    -- [Exercise solution]
    have hinf : Infinite A := by
      refine Infinite.of_injective (fun n ↦ ⟨ (n, 0), by simp [A] ⟩) ?_
      intro x y hxy
      simpa using hxy
    exact not_finite_iff_infinite.mpr hinf
  simp [AtMostCountable] at this; tauto

/-- Corollary 8.1.13 -/
theorem CountablyInfinite.prod_nat : CountablyInfinite (ℕ × ℕ) := by
  have upper_diag : CountablyInfinite { n : ℕ × ℕ | n.1 ≤ n.2 } := by
    refine (equiv ⟨ fun ⟨ (n, m), _ ⟩ ↦ ⟨ (m, n), by aesop ⟩, ?_, ?_ ⟩).mp lower_diag
    . intro ⟨ (_, _), _ ⟩ ⟨ (_, _), _ ⟩ _; aesop
    intro ⟨ (n, m), _ ⟩; use ⟨ (m, n), by aesop ⟩
  have : CountablyInfinite (.univ : Set (ℕ × ℕ)) := by
    convert union lower_diag upper_diag; ext ⟨ n, m ⟩; simp; omega
  exact (equiv (.univ _)).mp this

/-- Corollary 8.1.14 / Exercise 8.1.8 -/
theorem CountablyInfinite.prod {X Y:Type} (hX: CountablyInfinite X) (hY: CountablyInfinite Y) :
  CountablyInfinite (X × Y) := by
  -- [Exercise solution]
  obtain ⟨ f, hf ⟩ := hX
  obtain ⟨ g, hg ⟩ := hY
  have hXY : EqualCard (X × Y) (ℕ × ℕ) := ⟨ Prod.map f g, hf.prodMap hg ⟩
  exact hXY.trans CountablyInfinite.prod_nat

/-- Corollary 8.1.15 -/
theorem Rat.countablyInfinite : CountablyInfinite ℚ := by
  -- This proof is written to follow the structure of the original text.
  have : CountablyInfinite { n:ℤ | n ≠ 0 } := by
    -- [Exercise solution]
    have hAMC : AtMostCountable { n:ℤ | n ≠ 0 } :=
      AtMostCountable.subset (Or.inl Int.countablyInfinite) _
    have hinf : Infinite { n:ℤ | n ≠ 0 } := by
      refine Infinite.of_injective (fun n : ℕ ↦ ⟨ (n + 1 : ℤ), show (n + 1 : ℤ) ≠ 0 by omega ⟩) ?_
      intro x y hxy
      have hxy' : (x : ℤ) + 1 = (y : ℤ) + 1 := congrArg Subtype.val hxy
      omega
    rcases hAMC with h | h
    . exact h
    . exact absurd h (not_finite_iff_infinite.mpr hinf)
  apply Int.countablyInfinite.prod at this
  let f : ℤ × { n:ℤ | n ≠ 0 } → ℚ := fun (a,b) ↦ (a/b:ℚ)
  replace := AtMostCountable.image this f
  have h : f '' .univ = .univ := by
    -- [Exercise solution]
    ext q
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    refine ⟨ (q.num, ⟨ (q.den : ℤ), show (q.den : ℤ) ≠ 0 by exact_mod_cast q.den_nz ⟩), ?_ ⟩
    dsimp [f]
    exact Rat.num_div_den q
  rcases this with h1 | h2
  · have h1' : CountablyInfinite (Set.univ : Set ℚ) := h ▸ h1
    rwa [CountablyInfinite.equiv (EqualCard.univ _)] at h1'
  · have h2' : Finite (Set.univ : Set ℚ) := h ▸ h2
    rw [Set.finite_coe_iff, Set.finite_univ_iff] at h2'
    exact absurd h2' (not_finite_iff_infinite.mpr inferInstance)

/-- Exercise 8.1.1 -/
example (X: Type) : Infinite X ↔ ∃ Y : Set X, Y ≠ .univ ∧ EqualCard Y X := by
  -- [Exercise solution]
  classical
  constructor
  . intro hX
    let e : ℕ ↪ X := Infinite.natEmbedding X
    let Y : Set X := Set.univ \ {e 0}
    refine ⟨ Y, ?_, ?_ ⟩
    . intro hY
      have hmem : e 0 ∈ Y := by rw [hY]; trivial
      simp [Y] at hmem
    . apply EqualCard.symm
      let g : X → Y := fun x ↦
        if h : ∃ n : ℕ, e n = x then ⟨ e (h.choose + 1), by
          simp only [Y, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
          intro heq
          have h0 := e.injective heq
          omega ⟩
        else ⟨ x, by
          simp only [Y, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
          intro heq
          exact h ⟨ 0, heq.symm ⟩ ⟩
      refine ⟨ g, ?_, ?_ ⟩
      . intro x₁ x₂ hx
        have hxval : (g x₁).val = (g x₂).val := congrArg Subtype.val hx
        dsimp [g] at hxval
        split_ifs at hxval with h₁ h₂ h₂
        . have hinj := e.injective hxval
          have hn : h₁.choose = h₂.choose := by omega
          rw [← h₁.choose_spec, ← h₂.choose_spec, hn]
        . exfalso
          exact h₂ ⟨ h₁.choose + 1, hxval ⟩
        . exfalso
          exact h₁ ⟨ h₂.choose + 1, hxval.symm ⟩
        . exact hxval
      . rintro ⟨ y, hy ⟩
        simp only [Y, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hy
        by_cases h : ∃ n : ℕ, e n = y
        . obtain ⟨ n, hn ⟩ := h
          rcases n with _ | m
          . exact absurd hn.symm hy
          . refine ⟨ e m, ?_ ⟩
            apply Subtype.ext
            dsimp [g]
            split_ifs with h'
            . have hch : h'.choose = m := e.injective h'.choose_spec
              have hval : e (h'.choose + 1) = e (m + 1) := congrArg (fun k ↦ e (k + 1)) hch
              exact hval.trans hn
            . exact absurd ⟨ m, rfl ⟩ h'
        . refine ⟨ y, ?_ ⟩
          apply Subtype.ext
          dsimp [g]
          split_ifs
          rfl
  . rintro ⟨ Y, hY, ⟨ f, hf ⟩ ⟩
    by_contra hnot
    have hfin : Finite X := not_infinite_iff_finite.mp hnot
    have hne : ∃ x₀ : X, x₀ ∉ Y := by
      by_contra hall
      apply hY
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hx
      exact hall ⟨ x, hx ⟩
    obtain ⟨ x₀, hx₀ ⟩ := hne
    let e := Equiv.ofBijective f hf
    let h : X → X := fun x ↦ (e.symm x).val
    have hinj : Function.Injective h := Subtype.val_injective.comp e.symm.injective
    have hsurj : Function.Surjective h := Finite.injective_iff_surjective.mp hinj
    obtain ⟨ x, hx ⟩ := hsurj x₀
    apply hx₀
    rw [← hx]
    exact (e.symm x).property

/-- Exercise 8.1.6 -/
example (A: Type) : AtMostCountable A ↔ ∃ f : A → ℕ, Function.Injective f := by
  -- [Exercise solution]
  constructor
  . intro hA
    rcases hA with ⟨ f, hf ⟩ | hfin
    . exact ⟨ f, hf.injective ⟩
    . have hfinA : Fintype A := Fintype.ofFinite A
      let e := Fintype.equivFin A
      refine ⟨ fun a ↦ (e a).val, ?_ ⟩
      intro a₁ a₂ ha
      exact e.injective (Fin.ext ha)
  . rintro ⟨ f, hf ⟩
    let f' : A → (f '' .univ : Set ℕ) := fun a ↦ ⟨ f a, by aesop ⟩
    have hf' : Function.Bijective f' := by
      constructor
      . intro a₁ a₂ ha
        exact hf (congrArg Subtype.val ha)
      . rintro ⟨ n, a, _, rfl ⟩
        exact ⟨ a, rfl ⟩
    rw [AtMostCountable.equiv ⟨ f', hf' ⟩]
    exact Nat.atMostCountable_subset _

/-- Exercise 8.1.9 -/
example {I X:Type} (hI: AtMostCountable I) (A: I → Set X) (hA: ∀ i, AtMostCountable (A i)) :
  AtMostCountable (⋃ i, A i) := by
  -- [Exercise solution]
  have hCountI : Countable I := (AtMostCountable.iff I).mp hI
  have hAi : ∀ i, (A i).Countable := fun i ↦ (AtMostCountable.iff _).mp (hA i)
  rw [AtMostCountable.iff]
  exact Set.countable_iUnion hAi

/-- Exercise 8.1.10.  Note the lack of the `noncomputable` keyword in the {lit}`abbrev`. -/
abbrev explicit_bijection : ℕ → ℚ :=
  -- [Exercise solution]
  let cwPos : ℕ → ℚ := Nat.strongRec (fun n f ↦
    match n with
    | 0 => 1
    | m + 1 =>
      let p := f (m / 2) (Nat.lt_succ_of_le (Nat.div_le_self m 2))
      if m % 2 = 0 then p / (p + 1) else p + 1)
  fun n ↦ match n with
  | 0 => 0
  | m + 1 =>
    let q := cwPos (m / 2)
    if m % 2 = 0 then q else -q

theorem explicit_bijection_spec : Function.Bijective explicit_bijection := by
  -- [Exercise solution]
  let cwPos : ℕ → ℚ := Nat.strongRec (fun n f ↦
    match n with
    | 0 => 1
    | m + 1 =>
      let p := f (m / 2) (Nat.lt_succ_of_le (Nat.div_le_self m 2))
      if m % 2 = 0 then p / (p + 1) else p + 1)
  have hcw_zero : cwPos 0 = 1 := by
    dsimp [cwPos]
    rw [Nat.strongRec.eq_def]
  have hcw_succ (m : ℕ) : cwPos (m + 1) =
      if m % 2 = 0 then cwPos (m / 2) / (cwPos (m / 2) + 1) else cwPos (m / 2) + 1 := by
    dsimp [cwPos]
    rw [Nat.strongRec.eq_def]
  have hcw_pos (n : ℕ) : 0 < cwPos n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      . rw [hcw_zero]; norm_num
      . have hp : 0 < cwPos (m / 2) := ih (m / 2) (Nat.lt_succ_of_le (Nat.div_le_self m 2))
        rw [hcw_succ]
        split_ifs
        . positivity
        . positivity
  have hcw_inj : Function.Injective cwPos := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro m hnm
      rcases n with _ | n' <;> rcases m with _ | m'
      . rfl
      . exfalso
        rw [hcw_zero, hcw_succ] at hnm
        have hp : 0 < cwPos (m' / 2) := hcw_pos _
        split_ifs at hnm
        . have hlt : cwPos (m' / 2) / (cwPos (m' / 2) + 1) < 1 := by
            rw [div_lt_one (by linarith)]
            linarith
          linarith
        . linarith
      . exfalso
        rw [hcw_zero, hcw_succ] at hnm
        have hp : 0 < cwPos (n' / 2) := hcw_pos _
        split_ifs at hnm
        . have hlt : cwPos (n' / 2) / (cwPos (n' / 2) + 1) < 1 := by
            rw [div_lt_one (by linarith)]
            linarith
          linarith
        . linarith
      . rw [hcw_succ, hcw_succ] at hnm
        have hp₁ : 0 < cwPos (n' / 2) := hcw_pos _
        have hp₂ : 0 < cwPos (m' / 2) := hcw_pos _
        split_ifs at hnm with hn hm hm
        . have heq : cwPos (n' / 2) = cwPos (m' / 2) := by
            have hd₁ : cwPos (n' / 2) + 1 ≠ 0 := by linarith
            have hd₂ : cwPos (m' / 2) + 1 ≠ 0 := by linarith
            field_simp at hnm
            linarith
          have hdiv := ih (n' / 2) (Nat.lt_succ_of_le (Nat.div_le_self n' 2)) heq
          omega
        . have hlt : cwPos (n' / 2) / (cwPos (n' / 2) + 1) < 1 := by
            rw [div_lt_one (by linarith)]
            linarith
          linarith
        . have hlt : cwPos (m' / 2) / (cwPos (m' / 2) + 1) < 1 := by
            rw [div_lt_one (by linarith)]
            linarith
          linarith
        . have heq : cwPos (n' / 2) = cwPos (m' / 2) := by linarith
          have hdiv := ih (n' / 2) (Nat.lt_succ_of_le (Nat.div_le_self n' 2)) heq
          omega
  have hbound : ∀ (q : ℚ) (u v : ℕ), 0 < u → 0 < v → q = (u : ℚ) / (v : ℚ) →
      q.num.natAbs ≤ u ∧ q.den ≤ v := by
    intro q u v hu hv hq
    have hqpos : 0 < q := by rw [hq]; positivity
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hqpos
    have hnum_eq : (q.num : ℤ) = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg hnum_pos.le).symm
    have hfrac : (q.num.natAbs : ℚ) / (q.den : ℚ) = (u : ℚ) / (v : ℚ) := by
      have h1 : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      have hnum_cast : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
        rw [← Int.cast_natCast, ← hnum_eq]
      rw [h1, ← hnum_cast] at hq
      exact hq
    have hmul : q.num.natAbs * v = u * q.den := by
      have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
      have hv_ne : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
      have hqmul : (q.num.natAbs : ℚ) * (v : ℚ) = (u : ℚ) * (q.den : ℚ) := by
        field_simp at hfrac
        linarith
      exact_mod_cast hqmul
    have hdvd1 : q.num.natAbs ∣ u := q.reduced.dvd_of_dvd_mul_right ⟨ v, hmul.symm ⟩
    have hdvd2 : q.den ∣ v := q.reduced.symm.dvd_of_dvd_mul_left ⟨ u, by rw [hmul]; ring ⟩
    exact ⟨ Nat.le_of_dvd hu hdvd1, Nat.le_of_dvd hv hdvd2 ⟩
  have hcw_surj : ∀ q : ℚ, 0 < q → ∃ n : ℕ, cwPos n = q := by
    intro q hq
    suffices h : ∀ k : ℕ, ∀ r : ℚ, 0 < r → r.num.natAbs + r.den = k → ∃ n : ℕ, cwPos n = r by
      exact h (q.num.natAbs + q.den) q hq rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro r hr hrk
      rcases lt_trichotomy r 1 with hlt | rfl | hgt
      . have hrnum_pos : 0 < r.num := Rat.num_pos.mpr hr
        let a := r.num.natAbs
        let b := r.den
        have ha_pos : 0 < a := Int.natAbs_pos.mpr hrnum_pos.ne'
        have hb_pos : 0 < b := r.den_pos
        have hr_eq : r = (a : ℚ) / (b : ℚ) := by
          have h1 := (Rat.num_div_den r).symm
          have h2 : (r.num : ℤ) = (a : ℤ) := (Int.natAbs_of_nonneg hrnum_pos.le).symm
          rw [h1, h2]
          push_cast
          rfl
        have hab : a < b := by
          rw [hr_eq, div_lt_one (by exact_mod_cast hb_pos)] at hlt
          exact_mod_cast hlt
        let r' := r / (1 - r)
        have hr'_pos : 0 < r' := div_pos hr (sub_pos.mpr hlt)
        have hr'_eq : r' = (a : ℚ) / ((b - a : ℕ) : ℚ) := by
          dsimp [r']
          rw [hr_eq]
          have hba : ((b - a : ℕ) : ℚ) = (b : ℚ) - (a : ℚ) := by
            rw [Nat.cast_sub hab.le]
          rw [hba]
          have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb_pos.ne'
          have hba_ne : (b : ℚ) - (a : ℚ) ≠ 0 := by
            have : (a : ℚ) < (b : ℚ) := by exact_mod_cast hab
            linarith
          field_simp
        have hba_pos : 0 < b - a := Nat.sub_pos_of_lt hab
        obtain ⟨ hle1, hle2 ⟩ := hbound r' a (b - a) ha_pos hba_pos hr'_eq
        have hk' : r'.num.natAbs + r'.den < k := by
          rw [← hrk]
          change r'.num.natAbs + r'.den < a + b
          omega
        obtain ⟨ m, hm ⟩ := ih (r'.num.natAbs + r'.den) hk' r' hr'_pos rfl
        refine ⟨ 2 * m + 1, ?_ ⟩
        rw [hcw_succ]
        have hmod : (2 * m) % 2 = 0 := by omega
        have hdiv : (2 * m) / 2 = m := by omega
        simp only [hmod, ↓reduceIte, hdiv, hm]
        dsimp [r']
        have h1r : 1 - r ≠ 0 := by linarith
        field_simp
        ring
      . exact ⟨ 0, hcw_zero ⟩
      . have hrnum_pos : 0 < r.num := Rat.num_pos.mpr hr
        let a := r.num.natAbs
        let b := r.den
        have ha_pos : 0 < a := Int.natAbs_pos.mpr hrnum_pos.ne'
        have hb_pos : 0 < b := r.den_pos
        have hr_eq : r = (a : ℚ) / (b : ℚ) := by
          have h1 := (Rat.num_div_den r).symm
          have h2 : (r.num : ℤ) = (a : ℤ) := (Int.natAbs_of_nonneg hrnum_pos.le).symm
          rw [h1, h2]
          push_cast
          rfl
        have hba : b < a := by
          rw [hr_eq, one_lt_div (by exact_mod_cast hb_pos)] at hgt
          exact_mod_cast hgt
        let r' := r - 1
        have hr'_pos : 0 < r' := sub_pos.mpr hgt
        have hr'_eq : r' = ((a - b : ℕ) : ℚ) / (b : ℚ) := by
          dsimp [r']
          rw [hr_eq, Nat.cast_sub hba.le]
          have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb_pos.ne'
          field_simp
        have hab_pos : 0 < a - b := Nat.sub_pos_of_lt hba
        obtain ⟨ hle1, hle2 ⟩ := hbound r' (a - b) b hab_pos hb_pos hr'_eq
        have hk' : r'.num.natAbs + r'.den < k := by
          rw [← hrk]
          change r'.num.natAbs + r'.den < a + b
          omega
        obtain ⟨ m, hm ⟩ := ih (r'.num.natAbs + r'.den) hk' r' hr'_pos rfl
        refine ⟨ 2 * m + 2, ?_ ⟩
        rw [hcw_succ]
        have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * m + 1) / 2 = m := by omega
        simp only [hmod, ↓reduceIte, hdiv, hm]
        dsimp [r']
        ring
  constructor
  . intro n₁ n₂ hn
    rcases n₁ with _ | m₁ <;> rcases n₂ with _ | m₂
    . rfl
    . exfalso
      change (0 : ℚ) = _ at hn
      dsimp [explicit_bijection] at hn
      have hp : 0 < cwPos (m₂ / 2) := hcw_pos _
      split_ifs at hn <;> linarith
    . exfalso
      change _ = (0 : ℚ) at hn
      dsimp [explicit_bijection] at hn
      have hp : 0 < cwPos (m₁ / 2) := hcw_pos _
      split_ifs at hn <;> linarith
    . dsimp [explicit_bijection] at hn
      have hp₁ : 0 < cwPos (m₁ / 2) := hcw_pos _
      have hp₂ : 0 < cwPos (m₂ / 2) := hcw_pos _
      split_ifs at hn with h₁ h₂ h₂
      . have hdiv := hcw_inj hn
        omega
      . linarith
      . linarith
      . have hdiv := hcw_inj (neg_inj.mp hn)
        omega
  . intro q
    rcases lt_trichotomy q 0 with hneg | rfl | hpos
    . obtain ⟨ m, hm ⟩ := hcw_surj (-q) (neg_pos.mpr hneg)
      refine ⟨ 2 * m + 2, ?_ ⟩
      change (if (2 * m + 1) % 2 = 0 then cwPos ((2 * m + 1) / 2) else -cwPos ((2 * m + 1) / 2)) = q
      have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp only [hmod, ↓reduceIte, hdiv, hm]
      ring
    . exact ⟨ 0, rfl ⟩
    . obtain ⟨ m, hm ⟩ := hcw_surj q hpos
      refine ⟨ 2 * m + 1, ?_ ⟩
      change (if (2 * m) % 2 = 0 then cwPos ((2 * m) / 2) else -cwPos ((2 * m) / 2)) = q
      have hmod : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      simp only [hmod, ↓reduceIte, hdiv, hm]

end Chapter8
