import Mathlib.Tactic
import Analysis.Section_3_1

/-!
# Analysis I, Section 3.2: Russell's paradox

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

This section is mostly optional, though it does make explicit the axiom of foundation which is
used in a minor role in an exercise in Section 3.5.

Main constructions and results of this section:

- Russell's paradox (ruling out the axiom of universal specification).
- The axiom of regularity (foundation) - an axiom designed to avoid Russell's paradox.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter3

export SetTheory (Set Object)

variable [SetTheory]

/-- Axiom 3.8 (Universal specification) -/
abbrev axiom_of_universal_specification : Prop :=
  ∀ P : Object → Prop, ∃ A : Set, ∀ x : Object, x ∈ A ↔ P x

theorem Russells_paradox : ¬ axiom_of_universal_specification := by
  -- This proof is written to follow the structure of the original text.
  intro h
  set P : Object → Prop := fun x ↦ ∃ X:Set, x = X ∧ x ∉ X
  obtain ⟨Ω, hΩ⟩ := h P
  by_cases h: (Ω:Object) ∈ Ω
  . have : P (Ω:Object) := (hΩ _).mp h
    obtain ⟨ Ω', ⟨ hΩ1, hΩ2⟩ ⟩ := this
    simp at hΩ1
    rw [←hΩ1] at hΩ2
    contradiction
  have : P (Ω:Object) := by use Ω
  rw [←hΩ] at this
  contradiction

/-- Axiom 3.9 (Regularity) -/
theorem SetTheory.Set.axiom_of_regularity {A:Set} (h: A ≠ ∅) :
    ∃ x:A, ∀ S:Set, x.val = S → Disjoint S A := by
  obtain ⟨x, h, h'⟩ := regularity_axiom A (nonempty_def h)
  use ⟨x, h⟩
  intro S hS; specialize h' S hS
  rw [disjoint_iff, eq_empty_iff_forall_notMem]
  contrapose! h'; simp at h'
  aesop

/--
  Exercise 3.2.1.  The spirit of the exercise is to establish these results without using either
  Russell's paradox, or the empty set.
-/
theorem SetTheory.Set.emptyset_exists (h: axiom_of_universal_specification):
    ∃ (X:Set), ∀ x, x ∉ X := by
  -- [Exercise solution]
  obtain ⟨X, hX⟩ := h (fun _ ↦ False)
  use X
  intro x hx
  exact (hX x).mp hx

/--
  Exercise 3.2.1.  The spirit of the exercise is to establish these results without using either
  Russell's paradox, or the singleton set.
-/
theorem SetTheory.Set.singleton_exists (h: axiom_of_universal_specification) (x:Object):
    ∃ (X:Set), ∀ y, y ∈ X ↔ y = x := by
  -- [Exercise solution]
  obtain ⟨X, hX⟩ := h (fun y ↦ y = x)
  exact ⟨X, hX⟩

/--
  Exercise 3.2.1.  The spirit of the exercise is to establish these results without using either
  Russell's paradox, or the pair set.
-/
theorem SetTheory.Set.pair_exists (h: axiom_of_universal_specification) (x₁ x₂:Object):
    ∃ (X:Set), ∀ y, y ∈ X ↔ y = x₁ ∨ y = x₂ := by
  -- [Exercise solution]
  obtain ⟨X, hX⟩ := h (fun y ↦ y = x₁ ∨ y = x₂)
  exact ⟨X, hX⟩

/--
  Exercise 3.2.1. The spirit of the exercise is to establish these results without using either
  Russell's paradox, or the union operation.
-/
theorem SetTheory.Set.union_exists (h: axiom_of_universal_specification) (A B:Set):
    ∃ (Z:Set), ∀ z, z ∈ Z ↔ z ∈ A ∨ z ∈ B := by
  -- [Exercise solution]
  obtain ⟨Z, hZ⟩ := h (fun z ↦ z ∈ A ∨ z ∈ B)
  exact ⟨Z, hZ⟩

/--
  Exercise 3.2.1. The spirit of the exercise is to establish these results without using either
  Russell's paradox, or the specify operation.
-/
theorem SetTheory.Set.specify_exists (h: axiom_of_universal_specification) (A:Set) (P: A → Prop):
    ∃ (Z:Set), ∀ z, z ∈ Z ↔ ∃ h : z ∈ A, P ⟨ z, h ⟩ := by
  -- [Exercise solution]
  obtain ⟨Z, hZ⟩ := h (fun z ↦ ∃ hz : z ∈ A, P ⟨z, hz⟩)
  exact ⟨Z, hZ⟩

/--
  Exercise 3.2.1. The spirit of the exercise is to establish these results without using either
  Russell's paradox, or the replace operation.
-/
theorem SetTheory.Set.replace_exists (h: axiom_of_universal_specification) (A:Set)
  (P: A → Object → Prop) (hP: ∀ x y y', P x y ∧ P x y' → y = y') :
    ∃ (Z:Set), ∀ y, y ∈ Z ↔ ∃ a : A, P a y := by
  -- [Exercise solution]
  let _ := hP
  obtain ⟨Z, hZ⟩ := h (fun y ↦ ∃ a : A, P a y)
  exact ⟨Z, hZ⟩

/-- Exercise 3.2.2 (no set contains itself) -/
theorem SetTheory.Set.not_mem_self (A:Set) : (A:Object) ∉ A := by
  -- [Exercise solution]
  have hne : ({(A:Object)}:Set) ≠ ∅ :=
    nonempty_of_inhabited ((mem_singleton (A:Object) (A:Object)).mpr rfl)
  obtain ⟨x, hx⟩ := axiom_of_regularity hne
  have hx_eq : x.val = (A:Object) := (mem_singleton x.val (A:Object)).mp x.property
  have hdisj : Disjoint A ({(A:Object)}:Set) := hx A hx_eq
  rw [disjoint_iff, eq_empty_iff_forall_notMem] at hdisj
  intro hmem
  apply hdisj (A:Object)
  rw [mem_inter]
  exact ⟨hmem, (mem_singleton (A:Object) (A:Object)).mpr rfl⟩

/-- Exercise 3.2.2 (no two sets contain each other) -/
theorem SetTheory.Set.not_mem_mem (A B:Set) : (A:Object) ∉ B ∨ (B:Object) ∉ A := by
  -- [Exercise solution]
  have hne : ({(A:Object), (B:Object)}:Set) ≠ ∅ :=
    nonempty_of_inhabited ((mem_pair (A:Object) (A:Object) (B:Object)).mpr (Or.inl rfl))
  obtain ⟨x, hx⟩ := axiom_of_regularity hne
  have hx_mem : x.val = (A:Object) ∨ x.val = (B:Object) :=
    (mem_pair x.val (A:Object) (B:Object)).mp x.property
  have mem_disjoint : ∀ {X Y : Set},
      x.val = (X:Object) → (Y:Object) ∈ ({(A:Object), (B:Object)}:Set) → (Y:Object) ∉ X := by
    intro X Y hX hY hYX
    have hdisj : Disjoint X ({(A:Object), (B:Object)}:Set) := hx X hX
    rw [disjoint_iff, eq_empty_iff_forall_notMem] at hdisj
    apply hdisj (Y:Object)
    rw [mem_inter]
    exact ⟨hYX, hY⟩
  rcases hx_mem with hA | hB
  . right
    exact mem_disjoint hA ((mem_pair (B:Object) (A:Object) (B:Object)).mpr (Or.inr rfl))
  . left
    exact mem_disjoint hB ((mem_pair (A:Object) (A:Object) (B:Object)).mpr (Or.inl rfl))

/-- Exercise 3.2.3 (universal specification) -/
theorem SetTheory.Set.univ_iff : axiom_of_universal_specification ↔
  ∃ (U:Set), ∀ x, x ∈ U := by
  -- [Exercise solution]
  constructor
  . intro h
    obtain ⟨U, hU⟩ := h (fun _ ↦ True)
    use U
    intro x
    exact (hU x).mpr trivial
  . intro ⟨U, hU⟩ P
    use U.specify (fun x ↦ P x.val)
    intro x
    rw [specification_axiom'']
    constructor
    . intro ⟨_, hP⟩
      exact hP
    . intro hP
      exact ⟨hU x, hP⟩

/-- Exercise 3.2.3 (there is no universal set) -/
theorem SetTheory.Set.no_univ : ¬ ∃ (U:Set), ∀ (x:Object), x ∈ U := by
  -- [Exercise solution]
  intro h
  apply Russells_paradox
  exact univ_iff.mpr h


end Chapter3
