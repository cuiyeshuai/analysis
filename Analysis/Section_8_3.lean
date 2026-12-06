import Mathlib.Tactic
import Analysis.Section_8_1
import Analysis.Section_8_2

/-!
# Analysis I, Section 8.3: Uncountable sets

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Uncountable sets.

Some non-trivial API is provided beyond what is given in the textbook in order connect these
notions with existing summation notions.

-/

namespace Chapter8

/-- Theorem 8.3.1 -/
theorem EqualCard.power_set_false (X:Type) : ¬ EqualCard X (Set X) := by
  -- This proof is written to follow the structure of the original text.
  by_contra!; obtain ⟨f, hf⟩ := this
  set A := {x | x ∉ f x }; obtain ⟨x, hx⟩ := hf.2 A
  by_cases h : x ∈ A <;> have h' := h
  . simp [A] at h'; simp_all
  rw [←hx] at h'
  have : x ∈ A := by simp [A, h']
  contradiction

theorem Uncountable.iff (X:Type) : Uncountable X ↔ ¬ AtMostCountable X := by
  rw [AtMostCountable.iff, uncountable_iff_not_countable]


theorem Uncountable.equiv {X Y: Type} (hXY : EqualCard X Y) :
  Uncountable X ↔ Uncountable Y := by
    simp [Uncountable.iff, AtMostCountable.equiv hXY]

/-- Corollary 8.3.3 -/
theorem Uncountable.power_set_nat : Uncountable (Set ℕ) := by
  -- This proof is written to follow the structure of the original text.
  rw [Uncountable.iff]
  unfold AtMostCountable
  have : ¬ CountablyInfinite (Set ℕ) := by
    have := EqualCard.power_set_false ℕ
    contrapose! this; exact this.symm
  have : ¬ Finite (Set ℕ) := by
    by_contra!
    have : Finite ((fun x:ℕ ↦ ({x}:Set ℕ)) '' .univ) := Finite.Set.subset (s := .univ) (by aesop)
    replace : Finite ℕ := by
      apply Finite.of_finite_univ
      rw [←Set.finite_coe_iff]
      apply Finite.Set.finite_of_finite_image (f := fun x ↦ ({x}:Set ℕ))
      intro _ _ _ _ _; aesop
    have hinf : ¬ Finite ℕ := by rw [not_finite_iff_infinite]; infer_instance
    contradiction
  tauto

open Real in
/-- Corollary 8.3.4 -/
theorem Uncountable.real : Uncountable ℝ := by
  -- This proof is written to follow the structure of the original text.
  set a : ℕ → ℝ := fun n ↦ (10:ℝ)^(-(n:ℝ))
  set f : Set ℕ → ℝ := fun A ↦ ∑' n:A, a n
  have hsummable (A: Set ℕ) : Summable (fun n:A ↦ a n) := by
    apply Summable.subtype (f := a)
    convert summable_geometric_of_lt_one (?_:0 ≤ (1/10:ℝ)) ?_ using 2 with n <;> try norm_num
    unfold a
    rw [one_div_pow, rpow_neg, one_div]; simp; norm_num
  have h_decomp {A B C: Set ℕ} (hC : C = A ∪ B) (hAB: ∀ n, n ∉ A ∩ B) :  ∑' n:C, a n = ∑' n:A, a n + ∑' n:B, a n := by
    convert Summable.tsum_union_disjoint ?_ ?_ ?_ <;> first | infer_instance | try apply hsummable
    . rw [hC]
    rw [Set.disjoint_iff_inter_eq_empty]; grind
  have h_nonneg (A:Set ℕ) : ∑' n:A, a n ≥ 0 := by simp [a]; positivity
  have h_congr {A B: Set ℕ} (hAB: A = B) : ∑' n:A, a n = ∑' n:B, a n  := by rw [hAB]
  have : Function.Injective f := by
    intro A B hAB; by_contra!
    rw [←Set.symmDiff_nonempty] at this
    apply Nat.min_spec at this
    set n₀ := Nat.min (symmDiff A B)
    simp [symmDiff] at this; obtain ⟨h1, h2⟩ := this
    wlog h : n₀ ∈ A ∧ n₀ ∉ B generalizing A B
    . simp [h] at h1
      apply this hAB.symm <;> simp [symmDiff_comm] <;> grind
    replace h2 {n:ℕ} (hn: n < n₀) : n ∈ A ↔ n ∈ B := by grind
    have : (0:ℝ) > 0 := calc
      _ = f A - f B := by linarith
      _ = ∑' n:A, a n - ∑' n:B, a n := rfl
      _ = (∑' n:{n ∈ A|n ≤ n₀}, a n + ∑' n:{n ∈ A|n > n₀}, a n) -
          (∑' n:{n ∈ B|n ≤ n₀}, a n + ∑' n:{n ∈ B|n > n₀}, a n) := by
        congr; all_goals {
          apply h_decomp
          . ext n; simp; grind
          intro n hn; simp at hn; linarith
        }
      _ = ((∑' n:{n ∈ A|n < n₀}, a n + ∑' n:{n ∈ A|n = n₀}, a n) + ∑' n:{n ∈ A|n > n₀}, a n) -
          ((∑' n:{n ∈ B|n < n₀}, a n + ∑' n:{n ∈ B|n = n₀}, a n) + ∑' n:{n ∈ B|n > n₀}, a n) := by
        congr; all_goals {
          apply h_decomp
          . ext n; simp [le_iff_lt_or_eq]
          intro n hn; simp at hn; linarith
        }
      _ = ((∑' n:{n ∈ A|n < n₀}, a n + a n₀) + ∑' n:{n ∈ A|n > n₀}, a n) -
          ((∑' n:{n ∈ B|n < n₀}, a n + 0) + ∑' n:{n ∈ B|n > n₀}, a n) := by
        congr 3
        . calc
            _ = ∑' n:({n₀}:Set ℕ), a n := by apply h_congr; ext n; simp; grind
            _ = _ := by simp
        . calc
            _ = ∑' n:(∅:Set ℕ), a n := by apply h_congr; ext n; simp; grind
            _ = _ := by simp
      _ = (∑' n:{n ∈ A|n < n₀}, a n - ∑' n:{n ∈ B|n < n₀}, a n) + a n₀ +
          ∑' n:{n ∈ A|n > n₀}, a n - ∑' n:{n ∈ B|n > n₀}, a n := by abel
      _ = 0 + a n₀ + ∑' n:{n ∈ A|n > n₀}, a n - ∑' n:{n ∈ B|n > n₀}, a n := by
        congr; rw [sub_eq_zero]; apply tsum_congr_set_coe; grind
      _ ≥ 0 + a n₀ + 0 - ∑' n:{n|n > n₀}, a n := by
        gcongr; positivity
        calc
          _ = ∑' (n : {n ∈ B|n > n₀}), a n + ∑' (n : {n ∉ B|n > n₀}), a n := by
            apply h_decomp
            . ext n; simp; tauto
            intro n hn; simp at hn; tauto
          _ ≥ ∑' (n : {n ∈ B|n > n₀}), a n + 0 := by gcongr; solve_by_elim
          _ = _ := by simp
      _ = 0 + (10:ℝ)^(-(n₀:ℝ)) + 0 - (1 / (9:ℝ)) * (10:ℝ)^(-(n₀:ℝ)) := by
        congr
        set ι : ℕ → {n | n > n₀} := fun j ↦ ⟨ j+(n₀+1), by simp; linarith ⟩
        have hι : Function.Bijective ι := by
          constructor
          . intro j k hjk; simpa [ι] using hjk
          intro ⟨ n, hn ⟩; simp [ι] at hn ⊢; use n - n₀ - 1; omega
        rw [←(Equiv.ofBijective ι hι).tsum_eq]
        simp [ι, a]
        calc
          _ = ∑' j:ℕ, (10:ℝ)^(-1-n₀:ℝ) * (1/(10:ℝ))^j := by
            apply tsum_congr; intro j
            rw [pow_add, pow_add, rpow_sub, rpow_neg, rpow_one, rpow_natCast] <;> try positivity
            simp; congr
          _ = (10:ℝ)^(-1-n₀:ℝ) * ∑' j:ℕ, (1/(10:ℝ))^j := tsum_mul_left
          _ = _ := by
            rw [tsum_geometric_of_lt_one, (?_:-1 - (n₀:ℝ) = (-n₀:ℝ) + (-1:ℝ)),
                rpow_add, rpow_neg, rpow_natCast] <;> try positivity
            ring; abel; norm_num
      _ = (8 / (9:ℝ)) * (10:ℝ)^(-(n₀:ℝ)) := by ring
      _ > 0 := by positivity
    simp at this
  replace : EqualCard (Set ℕ) (Set.range f) := ⟨(Equiv.ofInjective _ this).toFun, (Equiv.ofInjective _ this).bijective⟩
  replace := (equiv this).mp power_set_nat
  contrapose this
  rw [not_uncountable_iff] at this ⊢
  apply SetCoe.countable

/-- Exercise 8.3.1 -/
example {X:Type} [Finite X] : Nat.card (Set X) = 2 ^ Nat.card X := by
  -- [Exercise solution]
  classical
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_set]

open Classical in
/-- Exercise 8.3.2.  Some subtle type changes due to how sets are implemented in Mathlib. Also we shift the sequence {lit}`D` by one so that we can work in {lean}`Set A` rather than {lean}`Set B`. -/
theorem Schroder_Bernstein_lemma {X: Type} {A B C: Set X} (hAB: A ⊆ B) (hBC: B ⊆ C) (f: C ↪ A) :
  let D : ℕ → Set A := Nat.rec ((f.image ∘ ((B.embeddingOfSubset _ hBC).image)) {x:B | ↑x ∉ A}) (fun _ ↦ (f.image ∘ ((B.embeddingOfSubset _ hBC).image) ∘ (A.embeddingOfSubset _ hAB).image))
  Set.univ.PairwiseDisjoint D ∧
  let g : A → B := fun x ↦ if h: x ∈ ⋃ n, D n ∧ ∃ y:B, f ⟨↑y, hBC y.property⟩ = x then h.2.choose else ⟨ ↑x, hAB x.property ⟩
  Function.Bijective g
  := by
  -- [Exercise solution]
  intro D
  let F : B → A := fun y ↦ f ⟨↑y, hBC y.property⟩
  let G : A → A := fun a ↦ f ⟨↑a, hBC (hAB a.property)⟩
  have hF_inj : Function.Injective F := by
    intro y₁ y₂ h
    have h' : (⟨↑y₁, hBC y₁.property⟩ : C) = ⟨↑y₂, hBC y₂.property⟩ := f.injective h
    rw [Subtype.ext_iff] at h' ⊢
    exact h'
  have hG_inj : Function.Injective G := by
    intro a₁ a₂ h
    have h' : (⟨↑a₁, hBC (hAB a₁.property)⟩ : C) = ⟨↑a₂, hBC (hAB a₂.property)⟩ := f.injective h
    rw [Subtype.ext_iff] at h' ⊢
    exact h'
  have hD0 (x : A) : x ∈ D 0 ↔ ∃ y : B, ↑y ∉ A ∧ F y = x := by
    simp only [D, Function.comp_apply, Function.Embedding.image_apply]
    constructor
    · rintro ⟨c, ⟨y, hyA, rfl⟩, rfl⟩
      exact ⟨y, hyA, rfl⟩
    · rintro ⟨y, hyA, rfl⟩
      exact ⟨⟨↑y, hBC y.property⟩, ⟨y, hyA, rfl⟩, rfl⟩
  have hDsucc (n : ℕ) (x : A) : x ∈ D (n + 1) ↔ ∃ a ∈ D n, G a = x := by
    change x ∈ (f.image ∘ (B.embeddingOfSubset _ hBC).image ∘
      (A.embeddingOfSubset _ hAB).image) (D n) ↔ ∃ a ∈ D n, G a = x
    simp only [Function.comp_apply, Function.Embedding.image_apply, Set.mem_image]
    constructor
    · rintro ⟨c, ⟨b, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨↑a, hBC (hAB a.property)⟩, ⟨⟨↑a, hAB a.property⟩, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
  have hdisj : ∀ n m, n < m → Disjoint (D n) (D m) := by
    intro n
    induction n with
    | zero =>
      intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [Set.disjoint_left]
      intro x hx0 hxk
      obtain ⟨y, hyA, hFy⟩ := (hD0 x).mp hx0
      obtain ⟨a, _, hGa⟩ := (hDsucc k x).mp hxk
      have h_eq : (⟨↑y, hBC y.property⟩ : C) = ⟨↑a, hBC (hAB a.property)⟩ :=
        f.injective (hFy.trans hGa.symm)
      have h_val : (y : X) = (a : X) := congrArg Subtype.val h_eq
      exact hyA (h_val ▸ a.property)
    | succ n ih =>
      intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have ih' := ih k (by omega)
      rw [Set.disjoint_left]
      intro x hxn hxk
      obtain ⟨a, ha, hGa⟩ := (hDsucc n x).mp hxn
      obtain ⟨b, hb, hGb⟩ := (hDsucc k x).mp hxk
      have hab : a = b := hG_inj (hGa.trans hGb.symm)
      subst hab
      exact (Set.disjoint_left.mp ih') ha hb
  constructor
  · intro i _ j _ hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hdisj i j hlt
    · exact absurd rfl hij
    · exact (hdisj j i hgt).symm
  · intro g
    have h_ex : ∀ x ∈ ⋃ n, D n, ∃ y : B, F y = x := by
      intro x hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨n, hn⟩ := hx
      cases n with
      | zero =>
        obtain ⟨y, _, hFy⟩ := (hD0 x).mp hn
        exact ⟨y, hFy⟩
      | succ k =>
        obtain ⟨a, _, hGa⟩ := (hDsucc k x).mp hn
        exact ⟨⟨↑a, hAB a.property⟩, hGa⟩
    have hg_mem {x : A} (hx : x ∈ ⋃ n, D n) : F (g x) = x := by
      dsimp only [g]
      split_ifs with h'
      · exact h'.2.choose_spec
      · exact absurd ⟨hx, h_ex x hx⟩ h'
    have hg_not_mem {x : A} (hx : x ∉ ⋃ n, D n) : g x = ⟨↑x, hAB x.property⟩ := by
      dsimp only [g]
      split_ifs with h'
      · exact absurd h'.1 hx
      · rfl
    have h_mixed {x₁ x₂ : A} (h₁ : x₁ ∈ ⋃ n, D n) (h₂ : x₂ ∉ ⋃ n, D n) (heq : g x₁ = g x₂) :
        False := by
      have hGx₂ : G x₂ = x₁ := by
        have h1 := hg_mem h₁
        rw [heq, hg_not_mem h₂] at h1
        exact h1
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h₁
      cases n with
      | zero =>
        obtain ⟨y, hyA, hFy⟩ := (hD0 x₁).mp hn
        have h_eq : (⟨↑y, hBC y.property⟩ : C) = ⟨↑x₂, hBC (hAB x₂.property)⟩ :=
          f.injective (hFy.trans hGx₂.symm)
        have h_val : (y : X) = (x₂ : X) := congrArg Subtype.val h_eq
        exact hyA (h_val ▸ x₂.property)
      | succ k =>
        obtain ⟨a, ha, hGa⟩ := (hDsucc k x₁).mp hn
        have h_eq : x₂ = a := hG_inj (hGx₂.trans hGa.symm)
        exact h₂ (Set.mem_iUnion.mpr ⟨k, h_eq ▸ ha⟩)
    constructor
    · intro x₁ x₂ heq
      by_cases h₁ : x₁ ∈ ⋃ n, D n <;> by_cases h₂ : x₂ ∈ ⋃ n, D n
      · rw [← hg_mem h₁, ← hg_mem h₂, heq]
      · exact False.elim (h_mixed h₁ h₂ heq)
      · exact False.elim (h_mixed h₂ h₁ heq.symm)
      · rw [hg_not_mem h₁, hg_not_mem h₂] at heq
        rw [Subtype.ext_iff] at heq ⊢
        exact heq
    · intro y
      by_cases hz : F y ∈ ⋃ n, D n
      · use F y
        exact hF_inj (hg_mem hz)
      · have hy0 : F y ∉ D 0 := fun h ↦ hz (Set.mem_iUnion.mpr ⟨0, h⟩)
        have hyA : (y : X) ∈ A := by
          by_contra hnot
          exact hy0 ((hD0 (F y)).mpr ⟨y, hnot, rfl⟩)
        let x : A := ⟨↑y, hyA⟩
        have hx_not : x ∉ ⋃ n, D n := by
          intro hx
          rw [Set.mem_iUnion] at hx
          obtain ⟨n, hn⟩ := hx
          apply hz
          rw [Set.mem_iUnion]
          exact ⟨n + 1, (hDsucc n (F y)).mpr ⟨x, hn, rfl⟩⟩
        use x
        rw [hg_not_mem hx_not]

abbrev LeCard (X Y: Type) : Prop := ∃ f: X → Y, Function.Injective f

/-- Exercise 8.3.3 -/
theorem Schroder_Bernstein {X Y:Type} (hXY : LeCard X Y) (hYX : LeCard Y X) : EqualCard X Y := by
  -- [Exercise solution]
  obtain ⟨fXY, hfXY⟩ := hXY
  obtain ⟨fYX, hfYX⟩ := hYX
  let C : Set X := Set.univ
  let B : Set X := Set.range fYX
  let A : Set X := Set.range (fYX ∘ fXY)
  have hAB : A ⊆ B := by
    rintro _ ⟨x, rfl⟩
    exact ⟨fXY x, rfl⟩
  have hBC : B ⊆ C := Set.subset_univ B
  let f : C ↪ A :=
    { toFun := fun x ↦ ⟨fYX (fXY x.1), ⟨x.1, rfl⟩⟩
      inj' := by
        intro x₁ x₂ h
        have h' : fYX (fXY x₁.1) = fYX (fXY x₂.1) := congrArg Subtype.val h
        exact Subtype.ext (hfXY (hfYX h')) }
  have hXA : EqualCard X A := by
    refine ⟨fun x ↦ ⟨fYX (fXY x), ⟨x, rfl⟩⟩, ?_, ?_⟩
    · intro x₁ x₂ h
      exact hfXY (hfYX (congrArg Subtype.val h))
    · rintro ⟨_, ⟨x, rfl⟩⟩
      exact ⟨x, rfl⟩
  have hAB_eq : EqualCard A B := ⟨_, (Schroder_Bernstein_lemma hAB hBC f).2⟩
  have hYB : EqualCard Y B := by
    refine ⟨fun y ↦ ⟨fYX y, ⟨y, rfl⟩⟩, ?_, ?_⟩
    · intro y₁ y₂ h
      exact hfYX (congrArg Subtype.val h)
    · rintro ⟨_, ⟨y, rfl⟩⟩
      exact ⟨y, rfl⟩
  exact hXA.trans (hAB_eq.trans hYB.symm)

abbrev LtCard (X Y: Type) : Prop := LeCard X Y ∧ ¬ EqualCard X Y

/-- Exercise 8.3.4 -/
example {X:Type} : LtCard X (Set X) := by
  -- [Exercise solution]
  constructor
  · use fun x ↦ {x}
    intro x y h
    simpa using h
  · exact EqualCard.power_set_false X

example {A B C: Type} (hAB: LtCard A B) (hBC: LtCard B C) :
  LtCard A C := by
  -- [Exercise solution]
  obtain ⟨⟨f, hf⟩, _⟩ := hAB
  obtain ⟨⟨g, hg⟩, hneBC⟩ := hBC
  constructor
  · exact ⟨g ∘ f, hg.comp hf⟩
  · intro hAC
    obtain ⟨h, hh⟩ := hAC.symm
    have hCB : LeCard C B := ⟨f ∘ h, hf.comp hh.injective⟩
    have hBC_eq : EqualCard B C := Schroder_Bernstein ⟨g, hg⟩ hCB
    exact hneBC hBC_eq

abbrev CardOrder : Preorder Type := {
  le := LeCard
  lt := LtCard
  le_refl := by
    -- [Exercise solution]
    intro X
    exact ⟨id, Function.injective_id⟩
  le_trans := by
    -- [Exercise solution]
    intro X Y Z ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨g ∘ f, hg.comp hf⟩
  lt_iff_le_not_ge := by
    -- [Exercise solution]
    intro X Y
    constructor
    · intro ⟨hXY, hne⟩
      exact ⟨hXY, fun hYX ↦ hne (Schroder_Bernstein hXY hYX)⟩
    · intro ⟨hXY, hnYX⟩
      refine ⟨hXY, fun heq ↦ hnYX ?_⟩
      obtain ⟨g, hg⟩ := heq.symm
      exact ⟨g, hg.injective⟩
}

/-- Exercise 8.3.5 -/
example (X:Type) : ¬ CountablyInfinite (Set X) := by
  -- [Exercise solution]
  intro hcount
  obtain hfin | hinf := finite_or_infinite X
  · have hfin_set : Finite (Set X) := inferInstance
    rw [← not_infinite_iff_finite] at hfin_set
    exact hfin_set hcount.toInfinite
  · have h_emb : ℕ ↪ X := Infinite.natEmbedding X
    have h_le1 : LeCard (Set ℕ) (Set X) :=
      ⟨Set.image h_emb, Set.image_injective.mpr h_emb.injective⟩
    obtain ⟨f, hf⟩ := hcount
    have h_le2 : LeCard (Set X) ℕ := ⟨f, hf.injective⟩
    obtain ⟨f1, hf1⟩ := h_le1
    obtain ⟨f2, hf2⟩ := h_le2
    have h_le_nat : LeCard (Set ℕ) ℕ := ⟨f2 ∘ f1, hf2.comp hf1⟩
    have h_nat_le : LeCard ℕ (Set ℕ) := ⟨fun n ↦ {n}, fun _ _ h ↦ by simpa using h⟩
    have heq : EqualCard ℕ (Set ℕ) := Schroder_Bernstein h_nat_le h_le_nat
    exact EqualCard.power_set_false ℕ heq

end Chapter8
