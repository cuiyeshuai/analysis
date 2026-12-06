import Mathlib.Tactic
import Analysis.Section_8_4

set_option doc.verso.suggestions false

/-!
# Analysis I, Section 8.5: Ordered sets

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Review of {name}`PartialOrder`, {name}`LinearOrder`, and {name}`WellFoundedLT`, with some API.
- Strong induction.
- Zorn's lemma.

-/

namespace Chapter8

/-- Definition 8.5.1 - Here we just review the Mathlib {name}`PartialOrder` class. -/

example {X:Type} [PartialOrder X] (x:X) : x ≤ x := le_refl x
example {X:Type} [PartialOrder X] {x y:X} (h₁: x ≤ y) (h₂: y ≤ x) : x = y := antisymm h₁ h₂
example {X:Type} [PartialOrder X] {x y z:X} (h₁: x ≤ y) (h₂: y ≤ z) : x ≤ z := le_trans h₁ h₂
example {X:Type} [PartialOrder X] (x y:X) : x < y ↔ x ≤ y ∧ x ≠ y := lt_iff_le_and_ne

@[implicit_reducible] def PartialOrder.mk {X:Type} [LE X]
  (hrefl: ∀ x:X, x ≤ x)
  (hantisymm: ∀ x y:X, x ≤ y → y ≤ x → x = y)
  (htrans: ∀ x y z:X, x ≤ y → y ≤ z → x ≤ z) : PartialOrder X :=
{
  le := (· ≤ ·)
  le_refl := hrefl
  le_antisymm := hantisymm
  le_trans := htrans
}

example {X:Type} : PartialOrder (Set X) := by infer_instance
example {X:Type} (A B: Set X) : A ≤ B ↔ A ⊆ B := by rfl

/-- Definition 8.5.3.  Here we just review the Mathlib {name}`LinearOrder` class. -/
example {X:Type} [LinearOrder X] : PartialOrder X := by infer_instance
def IsTotal (X:Type) [PartialOrder X] : Prop := ∀ x y:X, x ≤ y ∨ y ≤ x
example {X:Type} [LinearOrder X] : IsTotal X := le_total

open Classical in
@[implicit_reducible] noncomputable def LinearOrder.mk {X:Type} [PartialOrder X]
  (htotal: IsTotal X) : LinearOrder X :=
{
   le_total := htotal
   toDecidableLE := decRel LE.le
}

/- Examples 8.5.4 -/
#check (inferInstance : LinearOrder ℕ)
#check (inferInstance : LinearOrder ℚ)
#check (inferInstance : LinearOrder ℝ)
#check (inferInstance : LinearOrder EReal)


@[implicit_reducible] noncomputable def LinearOrder.subtype {X:Type} [LinearOrder X] (A: Set X) : LinearOrder A :=
LinearOrder.mk (by
  -- [Exercise solution]
  intro ⟨x, _⟩ ⟨y, _⟩
  exact le_total x y
  )

theorem IsTotal.subtype {X:Type} [PartialOrder X] {A: Set X} (hA: IsTotal X) : IsTotal A := by
  intro ⟨ x, hx ⟩ ⟨ y, hy ⟩
  specialize hA x y; simp_all

theorem IsTotal.subset {X:Type} [PartialOrder X] {A B: Set X} (hA: IsTotal A) (hAB: B ⊆ A) : IsTotal B := by
  intro ⟨ x, hx ⟩ ⟨ y, hy ⟩
  specialize hA ⟨ x, hAB hx ⟩ ⟨ y, hAB hy ⟩; simp_all

abbrev X_8_5_4 : Set (Set ℕ) := { {1,2}, {2}, {2,3}, {2,3,4}, {5} }
example : ¬ IsTotal X_8_5_4 := by
  -- [Exercise solution]
  intro h
  have h12 : ({1, 2} : Set ℕ) ∈ X_8_5_4 := by simp [X_8_5_4]
  have h23 : ({2, 3} : Set ℕ) ∈ X_8_5_4 := by simp [X_8_5_4]
  rcases h ⟨{1, 2}, h12⟩ ⟨{2, 3}, h23⟩ with hle | hle
  · have : (1 : ℕ) ∈ ({2, 3} : Set ℕ) := hle (by simp)
    simp at this
  · have : (3 : ℕ) ∈ ({1, 2} : Set ℕ) := hle (by simp)
    simp at this

/-- Definition 8.5.5 (Maximal and minimal elements).  Here we use Mathlib's {name}`IsMax` and {name}`IsMin`. -/
theorem IsMax.iff {X:Type} [PartialOrder X] (x:X) :
  IsMax x ↔ ¬ ∃ y, x < y := by rw [isMax_iff_forall_not_lt]; grind

theorem IsMin.iff {X:Type} [PartialOrder X] (x:X) :
  IsMin x ↔ ¬ ∃ y, x > y := by rw [isMin_iff_forall_not_lt]; grind

/-- Examples 8.5.6 -/
example : IsMin (⟨ {2}, by aesop ⟩ : X_8_5_4) := by
  -- [Exercise solution]
  intro ⟨y, hy⟩ hle
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · have : (1 : ℕ) ∈ ({2} : Set ℕ) := hle (by simp)
    simp at this
  · exact le_rfl
  · have : (3 : ℕ) ∈ ({2} : Set ℕ) := hle (by simp)
    simp at this
  · have : (3 : ℕ) ∈ ({2} : Set ℕ) := hle (by simp)
    simp at this
  · have : (5 : ℕ) ∈ ({2} : Set ℕ) := hle (by simp)
    simp at this
example : IsMax (⟨ {1,2}, by aesop ⟩ : X_8_5_4) := by
  -- [Exercise solution]
  intro ⟨y, hy⟩ hle
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact le_rfl
  · have : (1 : ℕ) ∈ ({2} : Set ℕ) := hle (by simp)
    simp at this
  · have : (1 : ℕ) ∈ ({2, 3} : Set ℕ) := hle (by simp)
    simp at this
  · have : (1 : ℕ) ∈ ({2, 3, 4} : Set ℕ) := hle (by simp)
    simp at this
  · have : (1 : ℕ) ∈ ({5} : Set ℕ) := hle (by simp)
    simp at this
example : IsMax (⟨ {2,3,4}, by aesop ⟩ : X_8_5_4) := by
  -- [Exercise solution]
  intro ⟨y, hy⟩ hle
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · have : (3 : ℕ) ∈ ({1, 2} : Set ℕ) := hle (by simp)
    simp at this
  · have : (3 : ℕ) ∈ ({2} : Set ℕ) := hle (by simp)
    simp at this
  · have : (4 : ℕ) ∈ ({2, 3} : Set ℕ) := hle (by simp)
    simp at this
  · exact le_rfl
  · have : (2 : ℕ) ∈ ({5} : Set ℕ) := hle (by simp)
    simp at this
example : IsMin (⟨ {5}, by aesop ⟩ : X_8_5_4) ∧ IsMax (⟨ {5}, by aesop ⟩ : X_8_5_4) := by
  -- [Exercise solution]
  constructor
  · intro ⟨y, hy⟩ hle
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · have : (1 : ℕ) ∈ ({5} : Set ℕ) := hle (by simp)
      simp at this
    · have : (2 : ℕ) ∈ ({5} : Set ℕ) := hle (by simp)
      simp at this
    · have : (2 : ℕ) ∈ ({5} : Set ℕ) := hle (by simp)
      simp at this
    · have : (2 : ℕ) ∈ ({5} : Set ℕ) := hle (by simp)
      simp at this
    · exact le_rfl
  · intro ⟨y, hy⟩ hle
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · have : (5 : ℕ) ∈ ({1, 2} : Set ℕ) := hle (by simp)
      simp at this
    · have : (5 : ℕ) ∈ ({2} : Set ℕ) := hle (by simp)
      simp at this
    · have : (5 : ℕ) ∈ ({2, 3} : Set ℕ) := hle (by simp)
      simp at this
    · have : (5 : ℕ) ∈ ({2, 3, 4} : Set ℕ) := hle (by simp)
      simp at this
    · exact le_rfl
example : ¬ IsMin (⟨ {2,3}, by aesop ⟩ : X_8_5_4) ∧ ¬ IsMax (⟨ {2,3}, by aesop ⟩ : X_8_5_4) := by
  -- [Exercise solution]
  constructor
  · rw [IsMin.iff]
    push Not
    refine ⟨⟨{2}, by aesop⟩, ?_⟩
    change (⟨{2}, _⟩ : X_8_5_4) < ⟨{2, 3}, _⟩
    rw [Subtype.mk_lt_mk]
    refine ⟨by simp, ?_⟩
    intro h
    have : (3 : ℕ) ∈ ({2} : Set ℕ) := h (by simp)
    simp at this
  · rw [IsMax.iff]
    push Not
    refine ⟨⟨{2, 3, 4}, by aesop⟩, ?_⟩
    rw [Subtype.mk_lt_mk]
    refine ⟨by simp, ?_⟩
    intro h
    have : (4 : ℕ) ∈ ({2, 3} : Set ℕ) := h (by simp)
    simp at this

/-- Example 8.5.7 -/
example : IsMin (0:ℕ) := by
  -- [Exercise solution]
  intro n _
  exact Nat.zero_le n
example (n:ℕ) : ¬ IsMax n := by
  -- [Exercise solution]
  rw [IsMax.iff]
  push Not
  exact ⟨n + 1, Nat.lt_succ_self n⟩
example (n:ℤ): ¬ IsMin n ∧ ¬ IsMax n := by
  -- [Exercise solution]
  constructor
  · rw [IsMin.iff]
    push Not
    exact ⟨n - 1, by omega⟩
  · rw [IsMax.iff]
    push Not
    exact ⟨n + 1, by omega⟩

/-- Definition 8.5.8.  We use `[LinearOrder X] [WellFoundedLT X]` to describe well-ordered sets. -/
theorem WellFoundedLT.iff (X:Type) [LinearOrder X] :
  WellFoundedLT X ↔ ∀ A:Set X, A.Nonempty → ∃ x:A, IsMin x := by
  unfold WellFoundedLT IsMin
  rw [WellFounded.wellFounded_iff_has_min]
  peel with A hA; constructor
  . intro ⟨ x, hxA, h ⟩; use ⟨ x, hxA ⟩; intro ⟨ y, hy ⟩ this; specialize h y hy
    simp at *; order
  intro ⟨ ⟨ x, hx ⟩, h ⟩; refine ⟨ _, hx, ?_ ⟩; intro y hy; specialize h (b := ⟨ _, hy ⟩)
  simp at h; contrapose! h; simp [h]; order

theorem WellFoundedLT.iff' {X:Type} [PartialOrder X] (h: IsTotal X) :
  WellFoundedLT X ↔ ∀ A:Set X, A.Nonempty → ∃ x:A, IsMin x := @iff X (LinearOrder.mk h)

/-- Example 8.5.9 -/
example : WellFoundedLT ℕ := by
  rw [WellFoundedLT.iff]
  intro A hA; use ⟨ _, (Nat.min_spec hA).1 ⟩
  simp [IsMin]; grind [Nat.min_spec]

/-- Exercise 8.1.2 -/
example : ¬ WellFoundedLT ℤ := by
  -- [Exercise solution]
  rw [WellFoundedLT.iff]
  push Not
  refine ⟨.univ, Set.univ_nonempty, ?_⟩
  intro ⟨x, _⟩
  rw [IsMin.iff]
  push Not
  refine ⟨⟨x - 1, Set.mem_univ _⟩, ?_⟩
  change (⟨x - 1, Set.mem_univ _⟩ : (Set.univ : Set ℤ)) < ⟨x, _⟩
  rw [Subtype.mk_lt_mk]
  omega
example : ¬ WellFoundedLT ℚ := by
  -- [Exercise solution]
  rw [WellFoundedLT.iff]
  push Not
  refine ⟨.univ, Set.univ_nonempty, ?_⟩
  intro ⟨x, _⟩
  rw [IsMin.iff]
  push Not
  refine ⟨⟨x - 1, Set.mem_univ _⟩, ?_⟩
  change (⟨x - 1, Set.mem_univ _⟩ : (Set.univ : Set ℚ)) < ⟨x, _⟩
  rw [Subtype.mk_lt_mk]
  linarith
example : ¬ WellFoundedLT ℝ := by
  -- [Exercise solution]
  rw [WellFoundedLT.iff]
  push Not
  refine ⟨.univ, Set.univ_nonempty, ?_⟩
  intro ⟨x, _⟩
  rw [IsMin.iff]
  push Not
  refine ⟨⟨x - 1, Set.mem_univ _⟩, ?_⟩
  change (⟨x - 1, Set.mem_univ _⟩ : (Set.univ : Set ℝ)) < ⟨x, _⟩
  rw [Subtype.mk_lt_mk]
  linarith

/-- Exercise 8.5.8 (i) -/
theorem IsMax.ofFinite {X:Type} [LinearOrder X] [Finite X] [Nonempty X] : ∃ x:X, IsMax x := by
  -- [Exercise solution]
  let _ := Fintype.ofFinite X
  obtain ⟨x, _, hx⟩ := Finset.univ.exists_max_image (id : X → X) Finset.univ_nonempty
  exact ⟨x, fun y _ ↦ hx y (Finset.mem_univ y)⟩

/-- Exercise 8.5.8 (ii) -/
theorem IsMin.ofFinite {X:Type} [LinearOrder X] [Finite X] [Nonempty X] : ∃ x:X, IsMin x := by
  -- [Exercise solution]
  let _ := Fintype.ofFinite X
  obtain ⟨x, _, hx⟩ := Finset.univ.exists_min_image (id : X → X) Finset.univ_nonempty
  exact ⟨x, fun y _ ↦ hx y (Finset.mem_univ y)⟩

/-- Exercise 8.5.8 (iii) -/
theorem WellFoundedLT.ofFinite {X:Type} [LinearOrder X] [Finite X] : WellFoundedLT X := by
  -- [Exercise solution]
  rw [WellFoundedLT.iff]
  intro A hA
  have : Nonempty A := hA.to_subtype
  exact IsMin.ofFinite

example {X:Type} [LinearOrder X] [WellFoundedLT X] (A: Set X) : WellFoundedLT A := by
  -- [Exercise solution]
  rw [WellFoundedLT.iff]
  intro B ⟨⟨b, hb⟩, hbB⟩
  obtain ⟨⟨m, hm_img⟩, hm_min⟩ :=
    (WellFoundedLT.iff X).mp inferInstance (Subtype.val '' B) ⟨b, ⟨⟨b, hb⟩, hbB, rfl⟩⟩
  obtain ⟨⟨m', hm'A⟩, hm'B, rfl⟩ := hm_img
  refine ⟨⟨⟨m', hm'A⟩, hm'B⟩, ?_⟩
  intro ⟨⟨y, hyA⟩, hyB⟩ hle
  exact hm_min (b := ⟨y, ⟨⟨y, hyA⟩, hyB, rfl⟩⟩) hle

theorem WellFoundedLT.subset {X:Type} [PartialOrder X] {A B: Set X} (hA: IsTotal A) [hwell: WellFoundedLT A] (hAB: B ⊆ A) : WellFoundedLT B := by
  set hAlin : LinearOrder A := LinearOrder.mk hA
  set hBlin : LinearOrder B := LinearOrder.mk (hA.subset hAB)
  rw [iff' hA] at hwell; rw [iff' (hA.subset hAB)]; intro C hC
  have ⟨ ⟨ ⟨ x, hx ⟩, hx' ⟩, hmin ⟩ := hwell ((B.embeddingOfSubset _ hAB) '' C) (by aesop)
  simp at hx'; obtain ⟨y, hy, hyC, this⟩ := hx'; use ⟨ _, hyC ⟩
  have hyx : y = x := congrArg Subtype.val this
  subst hyx
  intro ⟨ ⟨ a, ha_B ⟩, ha_C ⟩ h
  exact hmin (b := ⟨ ⟨ a, hAB ha_B ⟩, ⟨ ⟨ a, ha_B ⟩, ha_C, rfl ⟩ ⟩) h

/-- Proposition 8.5.10 / Exercise 8.5.10 -/
theorem WellFoundedLT.strong_induction {X:Type} [LinearOrder X] [WellFoundedLT X] {P:X → Prop}
  (h: ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n := by
  -- [Exercise solution]
  by_contra! h_not
  let A : Set X := { n : X | ¬ P n }
  have hA : A.Nonempty := h_not
  obtain ⟨⟨n, hn⟩, hmin⟩ := (WellFoundedLT.iff X).mp inferInstance A hA
  apply hn
  apply h
  intro m hmn
  by_contra hm
  have hmA : m ∈ A := hm
  have hnm : n ≤ m := hmin (b := ⟨m, hmA⟩) hmn.le
  exact hmn.not_ge hnm

/-- Definition 8.5.12 (Upper bounds and strict upper bounds) -/
abbrev IsUpperBound {X:Type} [PartialOrder X] (A:Set X) (x:X) : Prop :=
  ∀ y ∈ A, y ≤ x

/-- Connection with Mathlib's {name}`upperBounds` -/
theorem IsUpperBound.iff {X:Type} [PartialOrder X] (A:Set X) (x:X) :
  IsUpperBound A x ↔ x ∈ upperBounds A := by simp [IsUpperBound, upperBounds]

abbrev IsStrictUpperBound {X:Type} [PartialOrder X] (A:Set X) (x:X) : Prop :=
  IsUpperBound A x ∧ x ∉ A

theorem IsStrictUpperBound.iff {X:Type} [PartialOrder X] (A:Set X) (x:X) :
  IsStrictUpperBound A x ↔ ∀ y ∈ A, y < x := by
  -- [Exercise solution]
  constructor
  · rintro ⟨hub, hnot⟩ y hy
    refine lt_of_le_of_ne (hub y hy) ?_
    rintro rfl
    exact hnot hy
  · intro hlt
    refine ⟨fun y hy ↦ (hlt y hy).le, ?_⟩
    intro hx
    exact (hlt x hx).false

theorem IsStrictUpperBound.iff' {X:Type} [PartialOrder X] (A:Set X) (x:X) :
  IsStrictUpperBound A x ↔ x ∈ upperBounds A \ A := by
  simp [IsStrictUpperBound, IsUpperBound.iff]

example : IsUpperBound (.Icc 1 2: Set ℝ) 2 := by
  -- [Exercise solution]
  intro y hy
  exact hy.2

example : ¬ IsStrictUpperBound (.Icc 1 2: Set ℝ) 2 := by
  -- [Exercise solution]
  intro h
  exact h.2 (by norm_num)

example : IsStrictUpperBound (.Icc 1 2: Set ℝ) 3 := by
  -- [Exercise solution]
  rw [IsStrictUpperBound.iff]
  intro y hy
  linarith [hy.2]

/-- A convenient way to simplify the notion of having {name}`x₀` as a minimal element. -/
theorem IsMin.iff_lowerbound {X:Type} [PartialOrder X] {Y: Set X} (hY: IsTotal Y) (x₀ : X) : (∃ hx₀ : x₀ ∈ Y, IsMin (⟨ x₀, hx₀ ⟩:Y)) ↔ x₀ ∈ Y ∧ ∀ x ∈ Y, x₀ ≤ x := by
  constructor
  . rintro ⟨ hx₀, hmin ⟩; simp [IsMin, hx₀] at *
    peel hmin with x hx _; specialize hY ⟨ _, hx ⟩ ⟨ _, hx₀ ⟩; aesop
  intro h; use h.1; simp [IsMin]; aesop

theorem IsMin.iff_lowerbound' {X:Type} [PartialOrder X] {Y: Set X} (hY: IsTotal Y) : (∃ x₀ : Y, IsMin x₀) ↔ ∃ x₀, x₀ ∈ Y ∧ ∀ x ∈ Y, x₀ ≤ x := by
  constructor
  . intro ⟨ ⟨ x₀, hx₀ ⟩, hmin ⟩
    have : ∃ (hx₀ : x₀ ∈ Y), IsMin (⟨ _, hx₀ ⟩:Y) := by use hx₀
    rw [iff_lowerbound hY x₀] at this; use x₀
  intro ⟨ x₀, hx₀, hmin ⟩; obtain ⟨hx₀, _⟩ := (iff_lowerbound hY x₀).mpr ⟨ hx₀, hmin ⟩; use ⟨ _, hx₀ ⟩

/-- Exercise 8.5.11 -/
example {X:Type} [PartialOrder X] {Y Y':Set X} (hY: IsTotal Y) (hY': IsTotal Y') (hY_well: WellFoundedLT Y) (hY'_well: WellFoundedLT Y') (hYY': IsTotal (Y ∪ Y': Set X)) : WellFoundedLT (Y ∪ Y': Set X) := by
  -- [Exercise solution]
  let _lin : LinearOrder (Y ∪ Y' : Set X) := LinearOrder.mk hYY'
  rw [WellFoundedLT.iff' hYY']
  intro A ⟨⟨a, ha⟩, haA⟩
  let B : Set X := Subtype.val '' A
  have hB_sub : B ⊆ Y ∪ Y' := by
    rintro x ⟨⟨y, hy⟩, _, rfl⟩
    exact hy
  have hB_ne : B.Nonempty := ⟨a, ⟨a, ha⟩, haA, rfl⟩
  suffices hminB : ∃ m ∈ B, ∀ x ∈ B, m ≤ x by
    obtain ⟨m, hmB, hm_le⟩ := hminB
    obtain ⟨⟨m', hm'⟩, hm'A, rfl⟩ := hmB
    rw [IsMin.iff_lowerbound' (IsTotal.subtype hYY')]
    refine ⟨⟨m', hm'⟩, hm'A, ?_⟩
    intro ⟨x, hx⟩ hxA
    exact hm_le x ⟨⟨x, hx⟩, hxA, rfl⟩
  by_cases hBY : (B ∩ Y).Nonempty
  · have hBY_sub : B ∩ Y ⊆ Y := Set.inter_subset_right
    have hBY_ne : ({y : Y | (y : X) ∈ B ∩ Y} : Set Y).Nonempty := by
      obtain ⟨y, hyB, hyY⟩ := hBY
      exact ⟨⟨y, hyY⟩, hyB, hyY⟩
    have hY_min := (WellFoundedLT.iff' hY).mp hY_well {y : Y | (y : X) ∈ B ∩ Y} hBY_ne
    rw [IsMin.iff_lowerbound' (IsTotal.subtype (IsTotal.subset hY (Set.Subset.refl _)))] at hY_min
    obtain ⟨⟨y₀, hy₀Y⟩, hy₀BY, hy₀_le⟩ := hY_min
    by_cases hBY' : (B ∩ Y').Nonempty
    · have hBY'_ne : ({y : Y' | (y : X) ∈ B ∩ Y'} : Set Y').Nonempty := by
        obtain ⟨y, hyB, hyY'⟩ := hBY'
        exact ⟨⟨y, hyY'⟩, hyB, hyY'⟩
      have hY'_min := (WellFoundedLT.iff' hY').mp hY'_well {y : Y' | (y : X) ∈ B ∩ Y'} hBY'_ne
      rw [IsMin.iff_lowerbound' (IsTotal.subtype (IsTotal.subset hY' (Set.Subset.refl _)))] at hY'_min
      obtain ⟨⟨y₁, hy₁Y'⟩, hy₁BY', hy₁_le⟩ := hY'_min
      rcases hYY' ⟨y₀, Or.inl hy₀Y⟩ ⟨y₁, Or.inr hy₁Y'⟩ with h01 | h10
      · refine ⟨y₀, hy₀BY.1, ?_⟩
        intro x hxB
        rcases hB_sub hxB with hxY | hxY'
        · exact hy₀_le ⟨x, hxY⟩ ⟨hxB, hxY⟩
        · exact le_trans h01 (hy₁_le ⟨x, hxY'⟩ ⟨hxB, hxY'⟩)
      · refine ⟨y₁, hy₁BY'.1, ?_⟩
        intro x hxB
        rcases hB_sub hxB with hxY | hxY'
        · exact le_trans h10 (hy₀_le ⟨x, hxY⟩ ⟨hxB, hxY⟩)
        · exact hy₁_le ⟨x, hxY'⟩ ⟨hxB, hxY'⟩
    · refine ⟨y₀, hy₀BY.1, ?_⟩
      intro x hxB
      rcases hB_sub hxB with hxY | hxY'
      · exact hy₀_le ⟨x, hxY⟩ ⟨hxB, hxY⟩
      · exfalso
        exact hBY' ⟨x, hxB, hxY'⟩
  · have hBY' : (B ∩ Y').Nonempty := by
      obtain ⟨b, hbB⟩ := hB_ne
      rcases hB_sub hbB with hbY | hbY'
      · exfalso
        exact hBY ⟨b, hbB, hbY⟩
      · exact ⟨b, hbB, hbY'⟩
    have hBY'_ne : ({y : Y' | (y : X) ∈ B ∩ Y'} : Set Y').Nonempty := by
      obtain ⟨y, hyB, hyY'⟩ := hBY'
      exact ⟨⟨y, hyY'⟩, hyB, hyY'⟩
    have hY'_min := (WellFoundedLT.iff' hY').mp hY'_well {y : Y' | (y : X) ∈ B ∩ Y'} hBY'_ne
    rw [IsMin.iff_lowerbound' (IsTotal.subtype (IsTotal.subset hY' (Set.Subset.refl _)))] at hY'_min
    obtain ⟨⟨y₁, hy₁Y'⟩, hy₁BY', hy₁_le⟩ := hY'_min
    refine ⟨y₁, hy₁BY'.1, ?_⟩
    intro x hxB
    rcases hB_sub hxB with hxY | hxY'
    · exfalso
      exact hBY ⟨x, hxB, hxY⟩
    · exact hy₁_le ⟨x, hxY'⟩ ⟨hxB, hxY'⟩

/-- Lemma 8.5.14 -/
theorem WellFoundedLT.partialOrder {X:Type} [PartialOrder X] (x₀ : X) : ∃ Y : Set X, IsTotal Y ∧ WellFoundedLT Y ∧ (∃ hx₀ : x₀ ∈ Y, IsMin (⟨ x₀, hx₀ ⟩: Y)) ∧ ¬ ∃ x, IsStrictUpperBound Y x := by
  -- This proof is based on the original text with some technical simplifications.

  -- The class of well-ordered subsets `Y` of `X` that contain `x₀` as a minimal element is not named in the text,
  -- but it is convenient to give it a name (`Ω₀`) for the formalization.  Here we use `IsMin.iff_lowerbound` to
  -- simplify the notion of minimality.
  let Ω₀ := { Y : Set X | IsTotal Y ∧ WellFoundedLT Y ∧ x₀ ∈ Y ∧ ∀ x ∈ Y, x₀ ≤ x}
  suffices : ∃ Y ∈ Ω₀, ¬ ∃ x, IsStrictUpperBound Y x
  . have ⟨ Y, ⟨ hY, hY'⟩, hstrict ⟩ := this; use Y, hY
    rw [IsMin.iff_lowerbound hY x₀]; tauto
  by_contra! hs
  let s : Ω₀ → X := fun Y ↦ (hs Y Y.property).choose
  replace hs (Y:Ω₀) : IsStrictUpperBound Y (s Y) := (hs Y Y.property).choose_spec

  have hpt: {x₀} ∈ Ω₀ := by
    have htotal : IsTotal ({x₀}: Set X) := by simp [IsTotal]
    let _lin : LinearOrder ({x₀}: Set X) := LinearOrder.mk htotal
    simp [Ω₀, htotal]; apply WellFoundedLT.ofFinite
  let pt : Ω₀ := ⟨ _, hpt ⟩

  -- The operation of sending a set `Y` in `Ω₀` to the smaller set `{y ∈ Y.val | y < x}`, which is also
  -- in `Ω₀` if `x ∈ Y.val \ {x₀}`, is not named explicitly in the text, but we give it a name `F` for
  -- the formalization.
  have hF {Y:Set X} (hY: Y ∈ Ω₀) {x:X} (hxy : x ∈ Y \ {x₀}) : {y ∈ Y | y < x} ∈ Ω₀ := by
    simp [Ω₀, IsTotal] at hY ⊢; obtain ⟨_, hmin⟩ := hY.2.2; simp_all
    constructor
    . convert WellFoundedLT.subset (hwell := hY.2) (B := {y ∈ Y | y < x}) _ _
      . intro ⟨ _, _ ⟩ ⟨ _, _ ⟩; simp; solve_by_elim [hY.1]
      intro _; simp; tauto
    have := hmin _ hxy.1; contrapose! hxy; order
  classical
  let F : Ω₀ → X → Ω₀ := fun Y x ↦ if hxy : x ∈ Y.val \ {x₀} then ⟨ {y ∈ (Y:Set X) | y < x}, hF Y.property hxy ⟩ else pt
  replace hF {Y : Ω₀} {x : X} (hxy : x ∈ (Y:Set X) \ {x₀}) : F Y x = { y ∈ (Y:Set X) | y < x } := by
    simp_all [F]

  -- The set `Ω` captures the notion of a `good set`.
  set Ω := { Y : Ω₀ | ∀ x ∈ (Y:Set X) \ {x₀}, x = s (F Y x) }
  have hΩ : pt ∈ Ω := by
    -- [Exercise solution]
    intro x hx
    simp [pt] at hx

  -- Exercise 8.5.13
  have ex_8_5_13 {Y Y':Ω} (x:X) (h: x ∈ (Y':Set X) \ Y) : IsStrictUpperBound Y x := by
    -- [Exercise solution]
    obtain ⟨hxY', hxY⟩ := h
    have hYΩ₀ := Y.1.property
    have hY'Ω₀ := Y'.1.property
    let T : Set X :=
      { y ∈ (Y : Set X) | y ∉ (Y' : Set X) ∨ { u ∈ (Y : Set X) | u < y } ≠ { u ∈ (Y' : Set X) | u < y } }
    have hT_empty : T = ∅ := by
      by_contra hT_ne
      obtain ⟨y₀, hy₀T⟩ := Set.nonempty_iff_ne_empty.mpr hT_ne
      have hY_min := (WellFoundedLT.iff' hYΩ₀.1).mp hYΩ₀.2.1
        { y : (Y : Set X) | (y : X) ∈ T } ⟨⟨y₀, hy₀T.1⟩, hy₀T⟩
      rw [IsMin.iff_lowerbound' (IsTotal.subtype (IsTotal.subset hYΩ₀.1 (Set.Subset.refl _)))] at hY_min
      obtain ⟨⟨y, hyY⟩, hyT, hy_min⟩ := hY_min
      dsimp at hyT
      have hy_ne_x₀ : y ≠ x₀ := by
        rintro rfl
        rcases hyT.2 with hnot | hne
        · exact hnot hY'Ω₀.2.2.1
        · apply hne
          ext u
          simp only [Set.mem_setOf_eq, and_congr_left_iff]
          intro hu
          constructor
          · intro huY
            have hle := hYΩ₀.2.2.2 u huY
            exact False.elim (hu.not_ge hle)
          · intro huY'
            have hle := hY'Ω₀.2.2.2 u huY'
            exact False.elim (hu.not_ge hle)
      let A : Set X := { u ∈ (Y : Set X) | u < y }
      have hA_sub_Y' : A ⊆ (Y' : Set X) := by
        intro u ⟨huY, huy⟩
        by_contra huY'
        have huT : u ∈ T := ⟨huY, Or.inl huY'⟩
        have hle := hy_min ⟨u, huY⟩ huT
        exact huy.not_ge hle
      have hY'_diff_A_ne : ({ z : (Y' : Set X) | (z : X) ∉ A } : Set (Y' : Set X)).Nonempty :=
        ⟨⟨x, hxY'⟩, fun hxA ↦ hxY hxA.1⟩
      have hY'_min := (WellFoundedLT.iff' hY'Ω₀.1).mp hY'Ω₀.2.1
        { z : (Y' : Set X) | (z : X) ∉ A } hY'_diff_A_ne
      rw [IsMin.iff_lowerbound' (IsTotal.subtype (IsTotal.subset hY'Ω₀.1 (Set.Subset.refl _)))] at hY'_min
      obtain ⟨⟨m, hmY'⟩, hmA, hm_min⟩ := hY'_min
      dsimp at hmA
      have hx₀_lt_y : x₀ < y := lt_of_le_of_ne (hYΩ₀.2.2.2 y hyY) hy_ne_x₀.symm
      have hx₀A : x₀ ∈ A := ⟨hYΩ₀.2.2.1, hx₀_lt_y⟩
      have hm_ne_x₀ : m ≠ x₀ := by
        rintro rfl
        exact hmA hx₀A
      have hFY_eq : (F Y.1 y : Set X) = A := hF ⟨hyY, hy_ne_x₀⟩
      have hFY'_eq : (F Y'.1 m : Set X) = { v ∈ (Y' : Set X) | v < m } := hF ⟨hmY', hm_ne_x₀⟩
      have hF_eq_set : (F Y'.1 m : Set X) = A := by
        rw [hFY'_eq]
        ext u
        constructor
        · rintro ⟨huY', hum⟩
          by_contra huA
          exact hum.not_ge (hm_min ⟨u, huY'⟩ huA)
        · intro huA
          have huY' := hA_sub_Y' huA
          refine ⟨huY', ?_⟩
          rcases hY'Ω₀.1 ⟨u, huY'⟩ ⟨m, hmY'⟩ with hum | hmu
          · refine lt_of_le_of_ne hum ?_
            rintro rfl
            exact hmA huA
          · have hmu_lt : m < u := lt_of_le_of_ne hmu (by rintro rfl; exact hmA huA)
            have hu_not_T : u ∉ T := fun huT ↦ huA.2.not_ge (hy_min ⟨u, huA.1⟩ huT)
            have hu_eq : { v ∈ (Y : Set X) | v < u } = { v ∈ (Y' : Set X) | v < u } := by
              by_contra hne
              exact hu_not_T ⟨huA.1, Or.inr hne⟩
            have hm_in : m ∈ { v ∈ (Y' : Set X) | v < u } := ⟨hmY', hmu_lt⟩
            rw [← hu_eq] at hm_in
            exact False.elim (hmA ⟨hm_in.1, lt_trans hm_in.2 huA.2⟩)
      have hF_eq : F Y.1 y = F Y'.1 m := Subtype.val_injective (hFY_eq.trans hF_eq_set.symm)
      have hy_eq_m : y = m := by
        calc y = s (F Y.1 y) := Y.property y ⟨hyY, hy_ne_x₀⟩
          _ = s (F Y'.1 m) := by rw [hF_eq]
          _ = m := (Y'.property m ⟨hmY', hm_ne_x₀⟩).symm
      rcases hyT.2 with hnot | hne
      · apply hnot
        rw [hy_eq_m]
        exact hmY'
      · apply hne
        change A = { v ∈ (Y' : Set X) | v < y }
        have hFY'_eq' : { v ∈ (Y' : Set X) | v < m } = { v ∈ (Y' : Set X) | v < y } := by
          rw [hy_eq_m]
        exact hF_eq_set.symm.trans (hFY'_eq.trans hFY'_eq')
    rw [IsStrictUpperBound.iff]
    intro y hyY
    have hy_not_T : y ∉ T := by rw [hT_empty]; simp
    have hyY' : y ∈ (Y' : Set X) := by
      by_contra hnot
      exact hy_not_T ⟨hyY, Or.inl hnot⟩
    have hy_eq : { u ∈ (Y : Set X) | u < y } = { u ∈ (Y' : Set X) | u < y } := by
      by_contra hne
      exact hy_not_T ⟨hyY, Or.inr hne⟩
    rcases hY'Ω₀.1 ⟨y, hyY'⟩ ⟨x, hxY'⟩ with hyx | hxy
    · refine lt_of_le_of_ne hyx ?_
      rintro rfl
      exact hxY hyY
    · have hxy_lt : x < y := lt_of_le_of_ne hxy (by rintro rfl; exact hxY hyY)
      have hx_in : x ∈ { u ∈ (Y' : Set X) | u < y } := ⟨hxY', hxy_lt⟩
      rw [← hy_eq] at hx_in
      exact False.elim (hxY hx_in.1)

  have : IsTotal Ω := by
    unfold IsTotal; by_contra!; obtain ⟨ ⟨ ⟨ Y, hY1 ⟩, hY2 ⟩, ⟨ ⟨ Y', hY'1⟩, hY'2 ⟩, h1, h2 ⟩ := this
    simp_all [Set.not_subset]
    obtain ⟨x₁, hx₁, hx₁'⟩ := h1; obtain ⟨x₂, hx₂, hx₂'⟩ := h2
    observe h1 : IsStrictUpperBound Y x₂
    observe h2 : IsStrictUpperBound Y' x₁
    simp [IsStrictUpperBound.iff] at h1 h2
    specialize h1 _ hx₁; specialize h2 _ hx₂; order
  set Y_infty : Set X := ⋃ Y:Ω, Y
  have hmem : x₀ ∈ Y_infty := by simp [Y_infty]; use pt; grind
  have hmin {x:X} (hx: x ∈ Y_infty) : x₀ ≤ x := by
    -- [Exercise solution]
    simp [Y_infty] at hx
    obtain ⟨Y, ⟨hYΩ₀, _⟩, hxY⟩ := hx
    exact hYΩ₀.2.2.2 x hxY
  have htotal : IsTotal Y_infty := by
    intro ⟨ x, hx ⟩ ⟨ x', hx'⟩; simp [Y_infty] at hx hx'
    obtain ⟨ Y, ⟨ hYΩ₀, hYΩ ⟩, hxY ⟩ := hx; obtain ⟨ Y', ⟨ hY'Ω₀, hY'Ω ⟩, hxY' ⟩ := hx'
    specialize this ⟨ _, hYΩ ⟩ ⟨ _, hY'Ω ⟩; simp [Ω₀] at this ⊢ hYΩ₀ hY'Ω₀
    obtain this | this := this
    . replace hY'Ω₀ := hY'Ω₀.1 ⟨ _, this hxY ⟩ ⟨ _, hxY' ⟩; simpa using hY'Ω₀
    replace hYΩ₀ := hYΩ₀.1 ⟨ _, hxY ⟩ ⟨ _, this hxY' ⟩; simpa using hYΩ₀
  have hwell : WellFoundedLT Y_infty := by
    rw [iff' htotal]; intro A ⟨ ⟨a, ha⟩, haA ⟩
    simp [Y_infty] at ha; obtain ⟨ Y, ⟨hYΩ₀, hYΩ⟩, haY ⟩ := ha
    simp [Ω₀, iff' hYΩ₀.1] at hYΩ₀
    obtain ⟨b, hb, hbY, hbmin⟩ := hYΩ₀.2.1 {x:Y | ∃ x':A, (x:X) = x'} (by use ⟨ _, haY ⟩; simp [ha, haA])
    simp at hbY; obtain ⟨hbY_infty, hbA⟩ := hbY
    rw [IsMin.iff_lowerbound' (IsTotal.subtype htotal)]
    use ⟨ _, hbY_infty ⟩, hbA; intro ⟨ x, hx ⟩ hxA
    simp [Y_infty] at hx ⊢; obtain ⟨ Y', ⟨ hY'Ω₀, hY'Ω ⟩, hxY' ⟩ := hx
    -- [Exercise solution]
    by_cases hxY : x ∈ (Y : Set X)
    · rcases hYΩ₀.1 ⟨b, hb⟩ ⟨x, hxY⟩ with hbx | hxb
      · exact hbx
      · exact hbmin (b := ⟨⟨x, hxY⟩, ⟨⟨x, hx⟩, hxA⟩, rfl⟩) hxb
    · have hY_mem : Y ∈ Ω₀ :=
        ⟨hYΩ₀.1, (iff' hYΩ₀.1).mpr (fun A hA ↦ let ⟨a, ha, haA, hmin⟩ := hYΩ₀.2.1 A hA; ⟨⟨⟨a, ha⟩, haA⟩, hmin⟩), hYΩ₀.2.2⟩
      have hsub := ex_8_5_13 (Y := ⟨⟨Y, hY_mem⟩, hYΩ⟩) (Y' := ⟨⟨Y', hY'Ω₀⟩, hY'Ω⟩) x ⟨hxY', hxY⟩
      exact hsub.1 b hb
  have hY_inftyΩ₀ : Y_infty ∈ Ω₀ := by
    -- [Exercise solution]
    exact ⟨htotal, hwell, hmem, fun _ hx ↦ hmin hx⟩
  set sY_infty : X := s ⟨ _, hY_inftyΩ₀ ⟩
  have hYs_total : IsTotal (Y_infty ∪ {sY_infty} : Set X) := by
    -- [Exercise solution]
    intro ⟨x, hx⟩ ⟨y, hy⟩
    have hsub := (hs ⟨_, hY_inftyΩ₀⟩).1
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · exact htotal ⟨x, hx⟩ ⟨y, hy⟩
    · exact Or.inl (hsub x hx)
    · exact Or.inr (hsub y hy)
    · exact Or.inl le_rfl
  have hYs_well : WellFoundedLT (Y_infty ∪ {sY_infty} : Set X) := by
    -- [Exercise solution]
    rw [iff' hYs_total]
    intro A ⟨⟨a, ha⟩, haA⟩
    by_cases hAY : (Subtype.val '' A ∩ Y_infty).Nonempty
    · obtain ⟨y, hyA, hyY⟩ := hAY
      obtain ⟨⟨y', hy'⟩, hy'A, rfl⟩ := hyA
      have hY_min := (iff' htotal).mp hwell { z : Y_infty | ∃ z' : A, (z : X) = z' }
        ⟨⟨y', hyY⟩, ⟨⟨⟨y', hy'⟩, hy'A⟩, rfl⟩⟩
      rw [IsMin.iff_lowerbound' (IsTotal.subtype htotal)] at hY_min
      obtain ⟨⟨m, hmY⟩, ⟨⟨⟨m', hm'⟩, hm'A⟩, hmm'⟩, hm_le⟩ := hY_min
      dsimp at hmm'
      subst hmm'
      rw [IsMin.iff_lowerbound' (IsTotal.subtype hYs_total)]
      refine ⟨⟨m, Or.inl hmY⟩, hm'A, ?_⟩
      intro ⟨x, hx⟩ hxA
      rcases hx with hxY | rfl
      · exact hm_le ⟨x, hxY⟩ ⟨⟨⟨x, Or.inl hxY⟩, hxA⟩, rfl⟩
      · exact (hs ⟨_, hY_inftyΩ₀⟩).1 m hmY
    · rw [IsMin.iff_lowerbound' (IsTotal.subtype hYs_total)]
      have ha_eq : a = sY_infty := by
        rcases ha with haY | rfl
        · exfalso
          exact hAY ⟨a, ⟨⟨a, Or.inl haY⟩, haA, rfl⟩, haY⟩
        · rfl
      subst ha_eq
      refine ⟨⟨sY_infty, Or.inr rfl⟩, haA, ?_⟩
      intro ⟨x, hx⟩ hxA
      rcases hx with hxY | rfl
      · exfalso
        exact hAY ⟨x, ⟨⟨x, Or.inl hxY⟩, hxA, rfl⟩, hxY⟩
      · exact le_rfl
  have hYs_mem : x₀ ∈ Y_infty ∪ {sY_infty} := by
    -- [Exercise solution]
    exact Or.inl hmem
  have hYs_min : ∀ x ∈ Y_infty ∪ {sY_infty}, x₀ ≤ x := by
    -- [Exercise solution]
    rintro x (hx | rfl)
    · exact hmin hx
    · exact (hs ⟨_, hY_inftyΩ₀⟩).1 x₀ hmem
  have hYs_Ω₀ : (Y_infty ∪ {sY_infty}) ∈ Ω₀ := by
    simpa [-Set.union_singleton, Ω₀, hYs_total, hYs_well, hYs_mem]
  specialize hs ⟨ _, hY_inftyΩ₀ ⟩
  simp [IsStrictUpperBound.iff] at hs
  have hYs_Ω : ⟨ _, hYs_Ω₀ ⟩ ∈ Ω := by
    simp [Ω, -Set.mem_insert_iff, -and_imp]
    intro x hx hxx₀
    rcases hx with rfl | hx
    . unfold sY_infty; congr 1
      symm; apply Subtype.val_injective; convert hF _ using 1
      . ext; simp; constructor
        . grind
        rintro ⟨ _ | _, _ ⟩
        . order
        assumption
      simp; specialize hs (y := x₀) (by simp [hmem]); order
    have hx' := hx; simp [Y_infty] at hx'; obtain ⟨ Y, ⟨hYΩ₀, hYΩ⟩, hxY ⟩ := hx'
    have hYΩ' := hYΩ; simp [Ω] at hYΩ
    convert hYΩ _ hxY hxx₀ using 2
    apply Subtype.val_injective
    rw [hF, hF]
    . ext y; simp [Y_infty]; intro hyx; constructor
      . rintro (rfl | ⟨ Y', ⟨hY'Ω₀, hY'Ω⟩, hyY' ⟩)
        . specialize hs _ hx; order
        by_contra!
        specialize ex_8_5_13 (Y := ⟨_, hYΩ'⟩) (Y' := ⟨_, hY'Ω⟩) y (by grind)
        rw [IsStrictUpperBound.iff] at ex_8_5_13
        specialize ex_8_5_13 x (by simp [hxY]); order
      grind
    all_goals simp [hxY, hx, hxx₀]
  have hs_mem : sY_infty ∈ Y_infty := Set.mem_iUnion_of_mem ⟨ _, hYs_Ω ⟩ (by simp)
  specialize hs _ hs_mem; order


/-- Lemma 8.5.15 (Zorn's lemma) / Exercise 8.5.14 -/
theorem Zorns_lemma {X:Type} [PartialOrder X] [Nonempty X]
  (hchain: ∀ Y:Set X, IsTotal Y ∧ Y.Nonempty → ∃ x, IsUpperBound Y x) : ∃ x:X, IsMax x := by
  -- [Exercise solution]
  let x₀ : X := Classical.arbitrary X
  obtain ⟨Y, hY_total, _, ⟨hx₀, _⟩, hno⟩ := WellFoundedLT.partialOrder x₀
  obtain ⟨u, hu⟩ := hchain Y ⟨hY_total, ⟨x₀, hx₀⟩⟩
  refine ⟨u, ?_⟩
  rw [IsMax.iff]
  rintro ⟨v, huv⟩
  apply hno
  refine ⟨v, ?_⟩
  rw [IsStrictUpperBound.iff]
  intro y hy
  exact lt_of_le_of_lt (hu y hy) huv

/-- Exercise 8.5.1 -/
def empty_set_partial_order [h₀: LE Empty] : Decidable (∃ h : PartialOrder Empty, h.le = h₀.le) := by
  -- [Exercise solution]
  exact isTrue ⟨{
    le := h₀.le
    lt := fun x _ ↦ x.elim
    le_refl := fun x ↦ x.elim
    le_antisymm := fun x ↦ x.elim
    le_trans := fun x ↦ x.elim
    lt_iff_le_not_ge := fun x ↦ x.elim
  }, rfl⟩

def empty_set_linear_order [h₀: LE Empty] : Decidable (∃ h : LinearOrder Empty, h.le = h₀.le) := by
  -- [Exercise solution]
  let p : PartialOrder Empty := {
    le := h₀.le
    lt := fun x _ ↦ x.elim
    le_refl := fun x ↦ x.elim
    le_antisymm := fun x ↦ x.elim
    le_trans := fun x ↦ x.elim
    lt_iff_le_not_ge := fun x ↦ x.elim
  }
  exact isTrue ⟨@LinearOrder.mk Empty p (fun x ↦ x.elim), rfl⟩

def empty_set_well_order [h₀: LT Empty]: Decidable (Nonempty (WellFoundedLT Empty)) := by
  -- [Exercise solution]
  refine isTrue ⟨⟨?_⟩⟩
  intro x
  exact x.elim

/-- Exercise 8.5.2 -/
example : ∃ (X:Type) (h₀: LE X), (∀ x:X, x ≤ x) ∧ (∀ x y:X, x ≤ y → y ≤ x → x = y) ∧ ¬ (∀ x y z:X, x ≤ y → y ≤ z → x ≤ z) := by
  -- [Exercise solution]
  refine ⟨Fin 3, ⟨fun x y ↦ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)⟩, ?_, ?_, ?_⟩
  · intro x
    exact Or.inl rfl
  · intro x y hxy hyx
    fin_cases x <;> fin_cases y <;> simp_all
  · intro htrans
    have h02 := htrans 0 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    simp at h02

example : ∃ (X:Type) (h₀: LE X), (∀ x:X, x ≤ x) ∧ (∀ x y z:X, x ≤ y → y ≤ z → x ≤ z) ∧ ¬ (∀ x y:X, x ≤ y → y ≤ x → x = y) := by
  -- [Exercise solution]
  refine ⟨Bool, ⟨fun _ _ ↦ True⟩, fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial, ?_⟩
  intro hanti
  have h := hanti true false trivial trivial
  cases h

example : ∃ (X:Type) (h₀: LE X), (∀ x y:X, x ≤ y → y ≤ x → x = y) ∧ (∀ x y z:X, x ≤ y → y ≤ z → x ≤ z) ∧ ¬ (∀ x:X, x ≤ x) := by
  -- [Exercise solution]
  refine ⟨Bool, ⟨fun _ _ ↦ False⟩, fun _ _ h _ ↦ h.elim, fun _ _ _ h _ ↦ h.elim, ?_⟩
  intro hrefl
  exact hrefl true

/-- Exercise 8.5.3: The divisibility ordering on PNat. -/
@[reducible] def PNat.divOrder : PartialOrder PNat where
  le x y := ∃ n : PNat, y = n * x
  lt x y := (∃ n : PNat, y = n * x) ∧ ¬∃ n : PNat, x = n * y
  le_refl := by
    -- [Exercise solution]
    intro x
    exact ⟨1, (one_mul x).symm⟩
  le_antisymm := by
    -- [Exercise solution]
    intro x y ⟨n, hn⟩ ⟨m, hm⟩
    have hmul_pnat : x = (m * n) * x := by
      calc x = m * y := hm
        _ = m * (n * x) := by rw [hn]
        _ = (m * n) * x := (mul_assoc m n x).symm
    have hmul : (x : ℕ) = (m : ℕ) * (n : ℕ) * (x : ℕ) := by
      simpa [PNat.mul_coe] using congrArg PNat.val hmul_pnat
    have hmn : (m : ℕ) * (n : ℕ) = 1 := by
      have hx : 0 < (x : ℕ) := x.pos
      nlinarith
    have hn1 : (n : ℕ) = 1 := Nat.eq_one_of_mul_eq_one_left hmn
    have hn_pnat : n = 1 := PNat.eq hn1
    rw [hn, hn_pnat, one_mul]
  le_trans := by
    -- [Exercise solution]
    intro x y z ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨m * n, by rw [hm, hn, mul_assoc]⟩
  lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl

theorem PNat.divOrder_exists :
    ∃ (h₀ : PartialOrder PNat), h₀.le = (fun x y ↦ ∃ n, y = n * x) :=
  ⟨PNat.divOrder, rfl⟩

theorem PNat.divOrder_not_linear :
    ¬∃ (h₀ : LinearOrder PNat), h₀.le = (fun x y ↦ ∃ n, y = n * x) := by
  -- [Exercise solution]
  rintro ⟨h₀, hle⟩
  have htot := h₀.le_total 2 3
  rw [hle] at htot
  rcases htot with ⟨n, hn⟩ | ⟨n, hn⟩
  · have hnat : (3 : ℕ) = (n : ℕ) * 2 := congrArg PNat.val hn
    omega
  · have hnat : (2 : ℕ) = (n : ℕ) * 3 := congrArg PNat.val hn
    omega

/-- Exercise 8.5.4 -/
example : ¬ ∃ x : {x:ℝ| x > 0}, IsMin x := by
  -- [Exercise solution]
  rintro ⟨⟨x, hx⟩, hmin⟩
  have hx' : x > 0 := hx
  have hy : (x / 2 : ℝ) > 0 := by linarith
  have hle : (⟨x, hx⟩ : {x : ℝ | x > 0}) ≤ ⟨x / 2, hy⟩ := hmin (b := ⟨x / 2, hy⟩) (by change x / 2 ≤ x; linarith)
  change x ≤ x / 2 at hle
  linarith

/-- Exercise 8.5.5 -/
example {X Y:Type} [PartialOrder Y] (f:X → Y) : ∃ h₀: PartialOrder X, h₀.le = (fun x y ↦ f x < f y ∨ x = y) := by
  -- [Exercise solution]
  refine ⟨{
    le := fun x y ↦ f x < f y ∨ x = y
    le_refl := fun _ ↦ Or.inr rfl
    le_antisymm := by
      intro x y hxy hyx
      rcases hxy with h1 | rfl
      · rcases hyx with h2 | rfl
        · exact (lt_asymm h1 h2).elim
        · rfl
      · rfl
    le_trans := by
      intro x y z hxy hyz
      rcases hxy with h1 | rfl
      · rcases hyz with h2 | rfl
        · exact Or.inl (lt_trans h1 h2)
        · exact Or.inl h1
      · exact hyz
  }, rfl⟩

def Ex_8_5_5_b : Decidable (∀ (X Y:Type) (h: LinearOrder Y) (f:X → Y), ∃ h₀: LinearOrder X, h₀.le = (fun x y ↦ f x < f y ∨ x = y)) := by
  -- [Exercise solution]
  refine isFalse ?_
  intro H
  obtain ⟨h₀, hle⟩ := H Bool Unit inferInstance (fun _ ↦ ())
  rcases h₀.le_total true false with h | h <;>
  · rw [hle] at h
    simp at h

-- Final part of Exercise 8.5.5; if the answer to the previous part is "no", modify the hypotheses to make it true.

/-- Exercise 8.5.6 -/
abbrev OrderIdeals (X: Type) [PartialOrder X] : Set (Set X) := .Iic '' (.univ : Set X)

noncomputable def OrderIdeals.iso {X: Type} [PartialOrder X] : X ≃o OrderIdeals X := {
  toFun x := ⟨ .Iic x, by simp ⟩
  invFun := fun S ↦
    -- [Exercise solution]
    S.property.choose
  left_inv := by
    -- [Exercise solution]
    intro x
    have hspec : Set.Iic (⟨Set.Iic x, by simp⟩ : OrderIdeals X).property.choose = Set.Iic x :=
      (⟨Set.Iic x, by simp⟩ : OrderIdeals X).property.choose_spec.2
    have h1 : x ∈ Set.Iic (⟨Set.Iic x, by simp⟩ : OrderIdeals X).property.choose := by
      rw [hspec]
      exact le_rfl
    have h2' : (⟨Set.Iic x, by simp⟩ : OrderIdeals X).property.choose ∈
        Set.Iic (⟨Set.Iic x, by simp⟩ : OrderIdeals X).property.choose := le_rfl
    rw [hspec] at h2'
    exact le_antisymm h2' h1
  right_inv := by
    -- [Exercise solution]
    intro S
    apply Subtype.val_injective
    exact S.property.choose_spec.2
  map_rel_iff' := by
    -- [Exercise solution]
    intro a b
    change (Set.Iic a ⊆ Set.Iic b) ↔ a ≤ b
    constructor
    · intro h
      exact h le_rfl
    · intro hab x hxa
      exact le_trans hxa hab
  }

/-- Exercise 8.5.7 -/
example {Y:Type} [LinearOrder Y] {x y:Y} (hx: IsMin x) (hy: IsMin y) : x = y := by
  -- [Exercise solution]
  rcases le_total x y with h | h
  · exact le_antisymm h (hy h)
  · exact le_antisymm (hx h) h

example {Y:Type} [LinearOrder Y] {x y:Y} (hx: IsMax x) (hy: IsMax y) : x = y := by
  -- [Exercise solution]
  rcases le_total x y with h | h
  · exact le_antisymm h (hx h)
  · exact le_antisymm (hy h) h

/-- Exercise 8.5.9 -/
example {X:Type} [LinearOrder X] (hmin: ∀ Y: Set X, Y.Nonempty → ∃ x:Y, IsMin x) (hmax: ∀ Y: Set X, Y.Nonempty → ∃ x:Y, IsMax x) : Finite X := by
  -- [Exercise solution]
  by_cases hne : Nonempty X
  · let T : Set X := { x : X | ¬ Finite (Set.Iic x) }
    have hT : T = ∅ := by
      by_contra hT_ne
      obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hT_ne
      obtain ⟨⟨a, haT⟩, ha_min⟩ := hmin T ⟨a₀, ha₀⟩
      by_cases hIio : (Set.Iio a).Nonempty
      · obtain ⟨⟨b, hb_lt⟩, hb_max⟩ := hmax (Set.Iio a) hIio
        have hb_not_T : b ∉ T := by
          intro hbT
          have hab : (⟨a, haT⟩ : T) ≤ ⟨b, hbT⟩ := by
            rcases le_total a b with h | h
            · exact h
            · exact ha_min (b := ⟨b, hbT⟩) h
          exact hb_lt.not_ge hab
        have hfin_b : Set.Finite (Set.Iic b) := by
          simpa [T, Set.Finite] using hb_not_T
        have hIic_eq : Set.Iic a = Set.Iic b ∪ {a} := by
          ext z
          simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · intro hza
            rcases lt_or_eq_of_le hza with hlt | rfl
            · left
              rcases le_total z b with hzb | hbz
              · exact hzb
              · exact hb_max (b := ⟨z, hlt⟩) hbz
            · right; rfl
          · rintro (hzb | rfl)
            · exact le_trans hzb hb_lt.le
            · exact le_rfl
        have hfin_a : Set.Finite (Set.Iic a) := by
          rw [hIic_eq]
          exact hfin_b.union (Set.finite_singleton a)
        exact haT hfin_a.to_subtype
      · rw [Set.not_nonempty_iff_eq_empty] at hIio
        have hIic_eq : Set.Iic a = {a} := by
          ext z
          simp only [Set.mem_Iic, Set.mem_singleton_iff]
          constructor
          · intro hza
            rcases lt_or_eq_of_le hza with hlt | rfl
            · exfalso
              have : z ∈ (∅ : Set X) := by rw [← hIio]; exact hlt
              exact this
            · rfl
          · rintro rfl; exact le_rfl
        have hfin_a : Set.Finite (Set.Iic a) := by
          rw [hIic_eq]
          exact Set.finite_singleton a
        exact haT hfin_a.to_subtype
    obtain ⟨⟨m, _⟩, hm_max⟩ := hmax Set.univ Set.univ_nonempty
    have hm_not_T : m ∉ T := by rw [hT]; simp
    have hfin_m : Set.Finite (Set.Iic m) := by
      simpa [T, Set.Finite] using hm_not_T
    have hIic_univ : Set.Iic m = Set.univ := by
      ext z
      simp only [Set.mem_Iic, Set.mem_univ, iff_true]
      rcases le_total z m with hzm | hmz
      · exact hzm
      · exact hm_max (b := ⟨z, trivial⟩) hmz
    rw [hIic_univ] at hfin_m
    exact Set.finite_univ_iff.mp hfin_m
  · have : IsEmpty X := not_nonempty_iff.mp hne
    exact Finite.of_subsingleton


/-- Exercise 8.5.12.  Here we make a copy of Mathlib's {name}`Lex` wrapper for lexicographical orderings.  This wrapper is needed
because products `X × Y` of ordered sets are given the default instance of the product partial order instead of
the lexicographical one. -/
def Lex' (α : Type) := α

instance Lex'.partialOrder {X Y: Type} [PartialOrder X] [PartialOrder Y] : PartialOrder (Lex' (X × Y)) := {
  le := fun ⟨ x, y ⟩ ⟨ x', y' ⟩ ↦ (x < x') ∨ (x = x' ∧ y ≤ y')
  le_refl := by
    -- [Exercise solution]
    intro ⟨x, y⟩
    exact Or.inr ⟨rfl, le_rfl⟩
  le_antisymm := by
    -- [Exercise solution]
    intro ⟨x, y⟩ ⟨x', y'⟩ h1 h2
    rcases h1 with hlt1 | ⟨rfl, hle1⟩
    · rcases h2 with hlt2 | ⟨h_eq, _⟩
      · exact (lt_asymm hlt1 hlt2).elim
      · exact (ne_of_lt hlt1 h_eq.symm).elim
    · rcases h2 with hlt2 | ⟨_, hle2⟩
      · exact (ne_of_lt hlt2 rfl).elim
      · congr 1
        exact le_antisymm hle1 hle2
  le_trans := by
    -- [Exercise solution]
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x₃, y₃⟩ h12 h23
    rcases h12 with h1 | ⟨rfl, h1⟩
    · rcases h23 with h2 | ⟨rfl, _⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl h1
    · rcases h23 with h2 | ⟨rfl, h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨rfl, le_trans h1 h2⟩
}

instance Lex'.linearOrder {X Y:Type} [LinearOrder X] [LinearOrder Y] : LinearOrder (Lex' (X × Y)) :=
  -- [Exercise solution]
  { Lex'.partialOrder with
    le_total := by
      intro ⟨x, y⟩ ⟨x', y'⟩
      rcases lt_trichotomy x x' with h | rfl | h
      · exact Or.inl (Or.inl h)
      · rcases le_total y y' with hy | hy
        · exact Or.inl (Or.inr ⟨rfl, hy⟩)
        · exact Or.inr (Or.inr ⟨rfl, hy⟩)
      · exact Or.inr (Or.inl h)
    toDecidableLE := fun ⟨x, y⟩ ⟨x', y'⟩ ↦ inferInstanceAs (Decidable (x < x' ∨ x = x' ∧ y ≤ y')) }

instance Lex'.WellFoundedLT {X Y:Type} [LinearOrder X] [WellFoundedLT X] [LinearOrder Y] [WellFoundedLT Y]:
  WellFoundedLT (Lex' (X × Y)) := by
  -- [Exercise solution]
  rw [WellFoundedLT.iff]
  intro A ⟨⟨x₁, y₁⟩, hA⟩
  let A₁ : Set X := { x : X | ∃ y : Y, (⟨x, y⟩ : Lex' (X × Y)) ∈ A }
  have hA₁ : A₁.Nonempty := ⟨x₁, y₁, hA⟩
  obtain ⟨⟨x₀, hx₀A₁⟩, hx₀_min⟩ := (WellFoundedLT.iff X).mp inferInstance A₁ hA₁
  let A₂ : Set Y := { y : Y | (⟨x₀, y⟩ : Lex' (X × Y)) ∈ A }
  have hA₂ : A₂.Nonempty := hx₀A₁
  obtain ⟨⟨y₀, hy₀A₂⟩, hy₀_min⟩ := (WellFoundedLT.iff Y).mp inferInstance A₂ hA₂
  refine ⟨⟨⟨x₀, y₀⟩, hy₀A₂⟩, ?_⟩
  intro ⟨⟨x, y⟩, hxyA⟩ hle
  rcases hle with hlt | ⟨hx_eq, hyle⟩
  · have hxA₁ : x ∈ A₁ := ⟨y, hxyA⟩
    have hx₀_le : (⟨x₀, hx₀A₁⟩ : A₁) ≤ ⟨x, hxA₁⟩ := by
      rcases le_total x₀ x with h | h
      · exact h
      · exact hx₀_min (b := ⟨x, hxA₁⟩) h
    exact (hlt.not_ge hx₀_le).elim
  · subst hx_eq
    have hyA₂ : y ∈ A₂ := hxyA
    have hy₀_le : (⟨y₀, hy₀A₂⟩ : A₂) ≤ ⟨y, hyA₂⟩ := hy₀_min (b := ⟨y, hyA₂⟩) hyle
    exact Or.inr ⟨rfl, hy₀_le⟩


/-- Exercise 8.5.15 -/
theorem inj_trichotomy {X Y : Type}
    (h : ¬∃ f : X → Y, Function.Injective f) :
    ∃ g : Y → X, Function.Injective g := by
  -- [Exercise solution]
  rcases le_total (Cardinal.mk X) (Cardinal.mk Y) with hle | hle
  · rw [Cardinal.le_def] at hle
    obtain ⟨f⟩ := hle
    exact (h ⟨f, f.injective⟩).elim
  · rw [Cardinal.le_def] at hle
    obtain ⟨g⟩ := hle
    exact ⟨g, g.injective⟩

/-- Exercise 8.5.16: The set of partial orderings on X, ordered by "coarser than",
is itself a partial order. -/
instance PartialOrder.coarserOrder (X : Type) : PartialOrder (PartialOrder X) where
  le p1 p2 := ∀ x y : X, p1.le x y → p2.le x y
  le_refl := by simp
  le_trans p1 p2 p3 h12 h23 := fun x y h => h23 x y (h12 x y h)
  le_antisymm p1 p2 h12 h21 := by ext x y; exact ⟨h12 x y, h21 x y⟩

/-- The divisibility ordering on PNat is coarser than the usual ordering. -/
example : PNat.divOrder ≤ (inferInstance : PartialOrder PNat) := by
  intro x y h
  obtain ⟨n, rfl⟩ := h
  show x ≤ n * x
  exact Nat.le_mul_of_pos_left x n.pos

/-- The discrete ordering (x ≤ y ↔ x = y) is the unique minimal element. -/
@[reducible] def PartialOrder.discrete (X : Type) : PartialOrder X where
  le x y := x = y
  le_refl := fun _ ↦ rfl
  le_antisymm := fun _ _ h _ ↦ h
  le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2

theorem PartialOrder.discrete_isBot (X : Type) (p : PartialOrder X) :
    PartialOrder.discrete X ≤ p := by
  -- [Exercise solution]
  rintro x y rfl
  exact p.le_refl x

theorem PartialOrder.discrete_isMin (X : Type) :
    @IsMin (PartialOrder X) (coarserOrder X).toPreorder.toLE
      (PartialOrder.discrete X) := by
  -- [Exercise solution]
  intro p _
  exact discrete_isBot X p

theorem PartialOrder.discrete_unique_min (X : Type) (p : PartialOrder X)
    (h : @IsMin (PartialOrder X) (coarserOrder X).toPreorder.toLE p) :
    p = discrete X := by
  -- [Exercise solution]
  exact le_antisymm (h (discrete_isBot X p)) (discrete_isBot X p)

/-- A partial ordering is maximal in the coarser order iff it is total. -/
theorem PartialOrder.isMax_iff_isTotal (X : Type) (p : PartialOrder X) :
    @IsMax (PartialOrder X) (coarserOrder X).toPreorder.toLE p ↔
    @IsTotal X p := by
  -- [Exercise solution]
  constructor
  · intro hmax
    by_contra hnot
    simp only [IsTotal, not_forall, not_or] at hnot
    obtain ⟨a, b, hab, hba⟩ := hnot
    let q : PartialOrder X := @PartialOrder.mk X ⟨fun x y ↦ p.le x y ∨ (p.le x a ∧ p.le b y)⟩
      (fun x ↦ Or.inl (p.le_refl x))
      (by
        intro x y hxy hyx
        rcases hxy with hxy | ⟨hxa, hby⟩
        · rcases hyx with hyx | ⟨hya, hbx⟩
          · exact p.le_antisymm x y hxy hyx
          · exact False.elim (hba (p.le_trans b y a (p.le_trans b x y hbx hxy) hya))
        · rcases hyx with hyx | ⟨hya, hbx⟩
          · exact False.elim (hba (p.le_trans b x a (p.le_trans b y x hby hyx) hxa))
          · exact False.elim (hba (p.le_trans b y a hby hya)))
      (by
        intro x y z hxy hyz
        rcases hxy with hxy | ⟨hxa, hby⟩
        · rcases hyz with hyz | ⟨hya, hbz⟩
          · exact Or.inl (p.le_trans x y z hxy hyz)
          · exact Or.inr ⟨p.le_trans x y a hxy hya, hbz⟩
        · rcases hyz with hyz | ⟨_, hbz⟩
          · exact Or.inr ⟨hxa, p.le_trans b y z hby hyz⟩
          · exact Or.inr ⟨hxa, hbz⟩)
    have hpq : p ≤ q := fun _ _ h ↦ Or.inl h
    have hqp : q ≤ p := hmax hpq
    exact hab (hqp a b (Or.inr ⟨p.le_refl a, p.le_refl b⟩))
  · intro htot q hpq x y hqxy
    rcases htot x y with hpxy | hpyx
    · exact hpxy
    · have hqyx : q.le y x := hpq y x hpyx
      have heq : x = y := q.le_antisymm x y hqxy hqyx
      subst heq
      exact p.le_refl x

/-- Any partial ordering extends to a total ordering (by Zorn's lemma). -/
theorem PartialOrder.extends_to_total (X : Type) (p : PartialOrder X) :
    ∃ q : PartialOrder X, p ≤ q ∧ @IsTotal X q := by
  -- [Exercise solution]
  let P := { q : PartialOrder X // p ≤ q }
  haveI : Nonempty P := ⟨⟨p, le_rfl⟩⟩
  have hchain : ∀ C : Set P, IsTotal C ∧ C.Nonempty → ∃ ub : P, IsUpperBound C ub := by
    intro C ⟨hCtot, ⟨⟨q_init, hq_init⟩, hq_mem⟩⟩
    let q₀ : PartialOrder X := @PartialOrder.mk X ⟨fun x y ↦ ∃ q ∈ C, q.1.le x y⟩
      (fun x ↦ ⟨⟨q_init, hq_init⟩, hq_mem, q_init.le_refl x⟩)
      (by
        intro x y ⟨q₁, hq₁, h1⟩ ⟨q₂, hq₂, h2⟩
        rcases hCtot ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ with h12 | h21
        · exact q₂.1.le_antisymm x y (h12 x y h1) h2
        · exact q₁.1.le_antisymm x y h1 (h21 y x h2))
      (by
        intro x y z ⟨q₁, hq₁, h1⟩ ⟨q₂, hq₂, h2⟩
        rcases hCtot ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ with h12 | h21
        · exact ⟨q₂, hq₂, q₂.1.le_trans x y z (h12 x y h1) h2⟩
        · exact ⟨q₁, hq₁, q₁.1.le_trans x y z h1 (h21 y z h2)⟩)
    have hq₀_ge_p : p ≤ q₀ := fun x y hxy ↦ ⟨⟨q_init, hq_init⟩, hq_mem, hq_init x y hxy⟩
    refine ⟨⟨q₀, hq₀_ge_p⟩, ?_⟩
    intro q hq x y hxy
    exact ⟨q, hq, hxy⟩
  obtain ⟨⟨q, hpq⟩, hmax⟩ := Zorns_lemma hchain
  refine ⟨q, hpq, ?_⟩
  rw [← isMax_iff_isTotal]
  intro r hqr
  have hpr : p ≤ r := le_trans hpq hqr
  exact hmax (b := ⟨r, hpr⟩) hqr

/-- Exercise 8.5.17: Use Zorn's lemma to reprove Exercise 8.4.2 -/
theorem exists_set_singleton_intersect' {I U : Type} {X : I → Set U}
    (h : Set.PairwiseDisjoint .univ X) (hne : ∀ α, Nonempty (X α)) :
    ∃ Y : Set U, ∀ α, Nat.card (Y ∩ X α : Set U) = 1 := by
  -- [Exercise solution]
  let P := { Y : Set U // ∀ α, (Y ∩ X α).Subsingleton }
  haveI : Nonempty P := ⟨⟨∅, fun α ↦ by simp⟩⟩
  have hchain : ∀ C : Set P, IsTotal C ∧ C.Nonempty → ∃ ub : P, IsUpperBound C ub := by
    intro C ⟨hCtot, _⟩
    let Y₀ : Set U := ⋃ Y ∈ C, (Y : Set U)
    have hY₀ : ∀ α, (Y₀ ∩ X α).Subsingleton := by
      intro α u ⟨huY₀, huα⟩ v ⟨hvY₀, hvα⟩
      simp only [Y₀, Set.mem_iUnion, exists_prop] at huY₀ hvY₀
      obtain ⟨Y₁, hY₁C, huY₁⟩ := huY₀
      obtain ⟨Y₂, hY₂C, hvY₂⟩ := hvY₀
      rcases hCtot ⟨Y₁, hY₁C⟩ ⟨Y₂, hY₂C⟩ with h12 | h21
      · exact Y₂.property α ⟨h12 huY₁, huα⟩ ⟨hvY₂, hvα⟩
      · exact Y₁.property α ⟨huY₁, huα⟩ ⟨h21 hvY₂, hvα⟩
    refine ⟨⟨Y₀, hY₀⟩, ?_⟩
    intro Y hYC u hu
    exact Set.mem_biUnion hYC hu
  obtain ⟨⟨M, hM⟩, hM_max⟩ := Zorns_lemma hchain
  refine ⟨M, ?_⟩
  intro α
  have hne_inter : (M ∩ X α).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    obtain ⟨x, hxα⟩ := hne α
    let M' : Set U := M ∪ {x}
    have hM' : ∀ β, (M' ∩ X β).Subsingleton := by
      intro β u ⟨huM', huβ⟩ v ⟨hvM', hvβ⟩
      by_cases hβα : β = α
      · subst hβα
        rcases huM' with huM | rfl
        · exfalso
          have : u ∈ (∅ : Set U) := by rw [← h_empty]; exact ⟨huM, huβ⟩
          exact this
        · rcases hvM' with hvM | rfl
          · exfalso
            have : v ∈ (∅ : Set U) := by rw [← h_empty]; exact ⟨hvM, hvβ⟩
            exact this
          · rfl
      · have hdisj := h (Set.mem_univ α) (Set.mem_univ β) (Ne.symm hβα)
        rcases huM' with huM | rfl
        · rcases hvM' with hvM | rfl
          · exact hM β ⟨huM, huβ⟩ ⟨hvM, hvβ⟩
          · exact False.elim (Set.disjoint_left.mp hdisj hxα hvβ)
        · exact False.elim (Set.disjoint_left.mp hdisj hxα huβ)
    have hle : (⟨M, hM⟩ : P) ≤ ⟨M', hM'⟩ := Set.subset_union_left
    have hge : (⟨M', hM'⟩ : P) ≤ ⟨M, hM⟩ := hM_max hle
    have hxM : x ∈ M := hge (Set.mem_union_right M (Set.mem_singleton x))
    have : x ∈ (∅ : Set U) := by rw [← h_empty]; exact ⟨hxM, hxα⟩
    exact this
  obtain ⟨x, hx⟩ := hne_inter
  have heq : (M ∩ X α : Set U) = {x} := (hM α).eq_singleton_of_mem hx
  rw [heq]
  simp

/-- Exercise 8.5.18 -/
theorem hausdorff_of_zorns_lemma {X : Type} [PartialOrder X] :
    ∃ M : Set X, Maximal (fun (S : Set X) => IsTotal S) M := by
  -- [Exercise solution]
  let P := { S : Set X // IsTotal S }
  haveI : Nonempty P := ⟨⟨∅, fun ⟨_, h⟩ ↦ h.elim⟩⟩
  have hchain : ∀ C : Set P, IsTotal C ∧ C.Nonempty → ∃ ub : P, IsUpperBound C ub := by
    intro C ⟨hCtot, _⟩
    let S₀ : Set X := ⋃ S ∈ C, (S : Set X)
    have hS₀ : IsTotal S₀ := by
      intro ⟨x, hx⟩ ⟨y, hy⟩
      simp only [S₀, Set.mem_iUnion, exists_prop] at hx hy
      obtain ⟨S₁, hS₁C, hxS₁⟩ := hx
      obtain ⟨S₂, hS₂C, hyS₂⟩ := hy
      rcases hCtot ⟨S₁, hS₁C⟩ ⟨S₂, hS₂C⟩ with h12 | h21
      · exact S₂.property ⟨x, h12 hxS₁⟩ ⟨y, hyS₂⟩
      · exact S₁.property ⟨x, hxS₁⟩ ⟨y, h21 hyS₂⟩
    refine ⟨⟨S₀, hS₀⟩, ?_⟩
    intro S hSC x hx
    exact Set.mem_biUnion hSC hx
  obtain ⟨⟨M, hM⟩, hM_max⟩ := Zorns_lemma hchain
  refine ⟨M, hM, ?_⟩
  intro S hS hMS
  exact hM_max (b := ⟨S, hS⟩) hMS

theorem zorns_lemma_of_hausdorff {X : Type} [PartialOrder X] [Nonempty X]
    (hhausdorff : ∃ M : Set X, Maximal (fun (S : Set X) => IsTotal S) M)
    (hchain : ∀ Y : Set X, IsTotal Y ∧ Y.Nonempty → ∃ x, IsUpperBound Y x) :
    ∃ x : X, IsMax x := by
  -- [Exercise solution]
  obtain ⟨M, hM_tot, hM_max⟩ := hhausdorff
  have hM_ne : M.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    let x₀ : X := Classical.arbitrary X
    have htot : IsTotal ({x₀} : Set X) := by simp [IsTotal]
    have hsub : M ⊆ {x₀} := by rw [h_empty]; exact Set.empty_subset _
    have hx₀M : x₀ ∈ M := hM_max htot hsub (Set.mem_singleton x₀)
    rw [h_empty] at hx₀M
    exact hx₀M
  obtain ⟨u, hu⟩ := hchain M ⟨hM_tot, hM_ne⟩
  refine ⟨u, ?_⟩
  rw [IsMax.iff]
  rintro ⟨v, huv⟩
  have htot : IsTotal (M ∪ {v} : Set X) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hM_tot ⟨a, ha⟩ ⟨b, hb⟩
    · rw [Set.mem_singleton_iff] at hb
      exact Or.inl (show a ≤ b from by rw [hb]; exact le_trans (hu a ha) huv.le)
    · rw [Set.mem_singleton_iff] at ha
      exact Or.inr (show b ≤ a from by rw [ha]; exact le_trans (hu b hb) huv.le)
    · exact Or.inl (show a ≤ b from by rw [ha, hb])
  have hvM : v ∈ M := hM_max htot Set.subset_union_left (Set.mem_union_right M (Set.mem_singleton v))
  exact huv.not_ge (hu v hvM)

/-- Exercise 8.5.19: A well-ordered subset of X: a subset with a linear order and
well-foundedness. -/
structure WellOrderedSubset (X : Type) where
  carrier : Set X
  ord : LinearOrder carrier
  wf : @WellFoundedLT carrier ord.toLT

/-- (W, ≤) is an initial segment of (W', ≤') if W ⊆ W', the orderings agree on W,
and W = \{y ∈ W' : y <' x\} for some x ∈ W'. -/
def WellOrderedSubset.IsInitialSegment {X : Type}
    (W W' : WellOrderedSubset X) : Prop :=
  ∃ x : W'.carrier,
    W.carrier = Subtype.val '' {z : W'.carrier | W'.ord.lt z x} ∧
    ∀ (a b : W.carrier) (ha : a.1 ∈ W'.carrier) (hb : b.1 ∈ W'.carrier),
      W.ord.le a b ↔ W'.ord.le ⟨a, ha⟩ ⟨b, hb⟩

theorem WellOrderedSubset.IsInitialSegment.subset {X : Type}
    {W W' : WellOrderedSubset X} (h : W.IsInitialSegment W') :
    W.carrier ⊂ W'.carrier := by
  -- [Exercise solution]
  let _ := W'.ord
  obtain ⟨x, hx_eq, _⟩ := h
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [hx_eq] at ha
    obtain ⟨z, _, rfl⟩ := ha
    exact z.2
  · intro hsub
    have hxW : x.1 ∈ W.carrier := hsub x.2
    rw [hx_eq] at hxW
    obtain ⟨z, hz_lt, hz_eq⟩ := hxW
    have hzx : z = x := Subtype.val_injective hz_eq
    subst hzx
    exact lt_irrefl z hz_lt

/-- The ordering on well-ordered subsets: equal or initial segment. -/
instance WellOrderedSubset.instPartialOrder (X : Type) :
    PartialOrder (WellOrderedSubset X) where
  le W W' := W = W' ∨ W.IsInitialSegment W'
  le_refl := fun W ↦ Or.inl rfl
  le_antisymm := by
    intro W W' h1 h2
    rcases h1 with rfl | h1
    · rfl
    rcases h2 with rfl | h2
    · rfl
    exact (h1.subset.asymm h2.subset).elim
  le_trans := by
    -- [Exercise solution]
    intro W₁ W₂ W₃ h12 h23
    rcases h12 with rfl | h12
    · exact h23
    rcases h23 with rfl | h23
    · exact Or.inr h12
    right
    let _ := W₂.ord
    let _ := W₃.ord
    obtain ⟨x₂, hx₂_eq, hord12⟩ := h12
    obtain ⟨x₃, hx₃_eq, hord23⟩ := h23
    have hx₃_mem := Set.ext_iff.mp hx₃_eq
    have hx₂_mem_img : x₂.1 ∈ Subtype.val '' {z : W₃.carrier | W₃.ord.lt z x₃} := (hx₃_mem x₂.1).mp x₂.2
    have hx₂_in_W₃ : x₂.1 ∈ W₃.carrier := by
      obtain ⟨z, _, hz_eq⟩ := hx₂_mem_img
      exact hz_eq ▸ z.2
    have hx₂_lt_x₃ : W₃.ord.lt ⟨x₂.1, hx₂_in_W₃⟩ x₃ := by
      obtain ⟨z, hz_lt, hz_eq⟩ := hx₂_mem_img
      have hzeq : (⟨x₂.1, hx₂_in_W₃⟩ : W₃.carrier) = z := Subtype.val_injective hz_eq.symm
      rw [hzeq]
      exact hz_lt
    refine ⟨⟨x₂.1, hx₂_in_W₃⟩, ?_, ?_⟩
    · ext a
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · intro ha
        rw [hx₂_eq] at ha
        obtain ⟨z₂, hz₂_lt, rfl⟩ := ha
        have hz₂_in_W₃ : z₂.1 ∈ W₃.carrier := by
          obtain ⟨z₃, _, hz₃_eq⟩ := (hx₃_mem z₂.1).mp z₂.2
          exact hz₃_eq ▸ z₃.2
        refine ⟨⟨z₂.1, hz₂_in_W₃⟩, ?_, rfl⟩
        show W₃.ord.lt ⟨z₂.1, hz₂_in_W₃⟩ ⟨x₂.1, hx₂_in_W₃⟩
        rw [@lt_iff_le_and_ne _ W₃.ord.toPartialOrder]
        refine ⟨(hord23 z₂ x₂ hz₂_in_W₃ hx₂_in_W₃).mp (@le_of_lt _ W₂.ord.toPreorder _ _ hz₂_lt), ?_⟩
        intro heq
        exact @ne_of_lt _ W₂.ord.toPreorder _ _ hz₂_lt (Subtype.val_injective (congrArg (Subtype.val : W₃.carrier → X) heq))
      · rintro ⟨z₃, hz₃_lt, rfl⟩
        have hz₃_lt_x₃ : W₃.ord.lt z₃ x₃ := @lt_trans _ W₃.ord.toPreorder _ _ _ hz₃_lt hx₂_lt_x₃
        have hz₃_in_W₂ : z₃.1 ∈ W₂.carrier := by
          rw [hx₃_eq]
          exact ⟨z₃, hz₃_lt_x₃, rfl⟩
        rw [hx₂_eq]
        refine ⟨⟨z₃.1, hz₃_in_W₂⟩, ?_, rfl⟩
        show W₂.ord.lt ⟨z₃.1, hz₃_in_W₂⟩ x₂
        rw [@lt_iff_le_and_ne _ W₂.ord.toPartialOrder]
        refine ⟨(hord23 ⟨z₃.1, hz₃_in_W₂⟩ x₂ z₃.2 hx₂_in_W₃).mpr (@le_of_lt _ W₃.ord.toPreorder _ _ hz₃_lt), ?_⟩
        intro heq
        exact @ne_of_lt _ W₃.ord.toPreorder _ _ hz₃_lt (Subtype.val_injective (congrArg (Subtype.val : W₂.carrier → X) heq))
    · intro a b ha hb
      have ha₂ : a.1 ∈ W₂.carrier := (IsInitialSegment.subset ⟨x₂, hx₂_eq, hord12⟩).subset a.2
      have hb₂ : b.1 ∈ W₂.carrier := (IsInitialSegment.subset ⟨x₂, hx₂_eq, hord12⟩).subset b.2
      exact (hord12 a b ha₂ hb₂).trans (hord23 ⟨a.1, ha₂⟩ ⟨b.1, hb₂⟩ ha hb)

/-- The empty well-ordered subset. -/
def WellOrderedSubset.empty (X : Type) : WellOrderedSubset X where
  carrier := ∅
  ord := { PartialOrder.discrete (∅ : Set X) with
    le_total := fun ⟨_, h⟩ ↦ h.elim
    toDecidableLE := fun ⟨_, h⟩ ↦ h.elim }
  wf := ⟨fun ⟨_, h⟩ ↦ h.elim⟩

theorem WellOrderedSubset.empty_isMin (X : Type) :
    @IsMin (WellOrderedSubset X) (instPartialOrder X).toPreorder.toLE
      (empty X) := by
  -- [Exercise solution]
  intro W hW
  rcases hW with rfl | ⟨x, _, _⟩
  · exact Or.inl rfl
  · exact x.2.elim

/-- The maximal elements are precisely the well-orderings of all of X. -/
theorem WellOrderedSubset.isMax_iff_full (X : Type) (W : WellOrderedSubset X) :
    @IsMax (WellOrderedSubset X) (instPartialOrder X).toPreorder.toLE W ↔
    W.carrier = Set.univ := by
  -- [Exercise solution]
  constructor
  · intro hmax
    by_contra hnot
    have hne : (Set.univ \ W.carrier).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      apply hnot
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hx
      have : x ∈ (∅ : Set X) := by rw [← hempty]; exact ⟨trivial, hx⟩
      exact this
    obtain ⟨x₀, _, hx₀W⟩ := hne
    classical
    let le' : ↥(W.carrier ∪ {x₀}) → ↥(W.carrier ∪ {x₀}) → Prop := fun a b ↦
      if ha : a.1 ∈ W.carrier then
        if hb : b.1 ∈ W.carrier then W.ord.le ⟨a.1, ha⟩ ⟨b.1, hb⟩ else True
      else b.1 = x₀
    let p_ord' : PartialOrder (↥(W.carrier ∪ {x₀})) :=
      @PartialOrder.mk (↥(W.carrier ∪ {x₀})) ⟨le'⟩
        (by
          intro ⟨a, ha⟩
          show le' ⟨a, ha⟩ ⟨a, ha⟩
          by_cases haW : a ∈ W.carrier
          · simp [le', haW, W.ord.le_refl]
          · have ha_eq : a = x₀ := by rcases ha with h | rfl; exact (haW h).elim; rfl
            simp [le', haW, ha_eq])
        (by
          intro ⟨a, ha⟩ ⟨b, hb⟩ hab hba
          change le' ⟨a, ha⟩ ⟨b, hb⟩ at hab
          change le' ⟨b, hb⟩ ⟨a, ha⟩ at hba
          by_cases haW : a ∈ W.carrier <;> by_cases hbW : b ∈ W.carrier
          · simp only [le', haW, hbW, ↓reduceDIte] at hab hba
            have heq : (⟨a, haW⟩ : W.carrier) = ⟨b, hbW⟩ := W.ord.le_antisymm ⟨a, haW⟩ ⟨b, hbW⟩ hab hba
            exact Subtype.ext (congrArg (Subtype.val : W.carrier → X) heq)
          · simp only [le', haW, hbW, ↓reduceDIte] at hba
            exact (hx₀W (hba ▸ haW)).elim
          · simp only [le', haW, hbW, ↓reduceDIte] at hab
            exact (hx₀W (hab ▸ hbW)).elim
          · have ha_eq : a = x₀ := by rcases ha with h | rfl; exact (haW h).elim; rfl
            have hb_eq : b = x₀ := by rcases hb with h | rfl; exact (hbW h).elim; rfl
            exact Subtype.ext (ha_eq.trans hb_eq.symm))
        (by
          intro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc
          change le' ⟨a, ha⟩ ⟨b, hb⟩ at hab
          change le' ⟨b, hb⟩ ⟨c, hc⟩ at hbc
          show le' ⟨a, ha⟩ ⟨c, hc⟩
          by_cases haW : a ∈ W.carrier <;> by_cases hbW : b ∈ W.carrier <;> by_cases hcW : c ∈ W.carrier
          · simp only [le', haW, hbW, hcW, ↓reduceDIte] at hab hbc ⊢
            exact W.ord.le_trans ⟨a, haW⟩ ⟨b, hbW⟩ ⟨c, hcW⟩ hab hbc
          · simp [le', haW, hcW]
          · simp only [le', haW, hbW, hcW, ↓reduceDIte] at hbc
            exact (hx₀W (hbc ▸ hcW)).elim
          · simp [le', haW, hcW]
          · simp only [le', haW, hbW, hcW, ↓reduceDIte] at hab
            exact (hx₀W (hab ▸ hbW)).elim
          · simp only [le', haW, hbW, hcW, ↓reduceDIte] at hab
            exact (hx₀W (hab ▸ hbW)).elim
          · simp only [le', haW, hbW, hcW, ↓reduceDIte] at hbc
            exact (hx₀W (hbc ▸ hcW)).elim
          · have hc_eq : c = x₀ := by rcases hc with h | rfl; exact (hcW h).elim; rfl
            simp [le', haW, hc_eq])
    let ord' : LinearOrder (↥(W.carrier ∪ {x₀})) :=
      @LinearOrder.mk (↥(W.carrier ∪ {x₀})) p_ord' (by
        intro ⟨a, ha⟩ ⟨b, hb⟩
        show le' ⟨a, ha⟩ ⟨b, hb⟩ ∨ le' ⟨b, hb⟩ ⟨a, ha⟩
        by_cases haW : a ∈ W.carrier <;> by_cases hbW : b ∈ W.carrier
        · rcases W.ord.le_total ⟨a, haW⟩ ⟨b, hbW⟩ with hab | hba
          · exact Or.inl (by simp [le', haW, hbW, hab])
          · exact Or.inr (by simp [le', haW, hbW, hba])
        · exact Or.inl (by simp [le', haW, hbW])
        · exact Or.inr (by simp [le', haW, hbW])
        · have hb_eq : b = x₀ := by rcases hb with h | rfl; exact (hbW h).elim; rfl
          exact Or.inl (by simp [le', haW, hb_eq]))
    have hwf' : @WellFoundedLT (↥(W.carrier ∪ {x₀})) ord'.toLT := by
      let _ := ord'
      rw [WellFoundedLT.iff]
      intro A ⟨⟨a, ha⟩, haA⟩
      by_cases hAW : (Subtype.val '' A ∩ W.carrier).Nonempty
      · obtain ⟨y, hyA, hyW⟩ := hAW
        obtain ⟨⟨y', hy'⟩, hy'A, rfl⟩ := hyA
        let _ := W.ord
        have _ := W.wf
        obtain ⟨⟨⟨m, hmW⟩, hmA⟩, hm_min⟩ :=
          (WellFoundedLT.iff W.carrier).mp W.wf { z : W.carrier | ∃ z' : A, (z : X) = z' }
            ⟨⟨y', hyW⟩, ⟨⟨⟨y', hy'⟩, hy'A⟩, rfl⟩⟩
        obtain ⟨⟨⟨m', hm'⟩, hm'A⟩, hmm'⟩ := hmA
        dsimp at hmm'
        subst hmm'
        refine ⟨⟨⟨m, Or.inl hmW⟩, hm'A⟩, ?_⟩
        intro ⟨⟨x, hx⟩, hxA⟩ hle
        change le' ⟨x, hx⟩ ⟨m, Or.inl hmW⟩ at hle
        show le' ⟨m, Or.inl hmW⟩ ⟨x, hx⟩
        by_cases hxW : x ∈ W.carrier
        · have hleW : W.ord.le ⟨x, hxW⟩ ⟨m, hmW⟩ := by simpa [le', hxW, hmW] using hle
          have hminW := hm_min (b := ⟨⟨x, hxW⟩, ⟨⟨⟨x, Or.inl hxW⟩, hxA⟩, rfl⟩⟩) hleW
          simpa [le', hxW, hmW] using hminW
        · simp only [le', hxW, ↓reduceDIte] at hle
          exact (hx₀W (hle ▸ hmW)).elim
      · have ha_eq : a = x₀ := by
          rcases ha with haW | rfl
          · exfalso
            exact hAW ⟨a, ⟨⟨a, Or.inl haW⟩, haA, rfl⟩, haW⟩
          · rfl
        have hx₀A : (⟨x₀, Or.inr rfl⟩ : ↥(W.carrier ∪ {x₀})) ∈ A := by
          convert haA using 1
          exact Subtype.ext ha_eq.symm
        refine ⟨⟨⟨x₀, Or.inr rfl⟩, hx₀A⟩, ?_⟩
        intro ⟨⟨x, hx⟩, hxA⟩ _
        change le' ⟨x₀, Or.inr rfl⟩ ⟨x, hx⟩
        rcases hx with hxW | hx_eq
        · exfalso
          exact hAW ⟨x, ⟨⟨x, Or.inl hxW⟩, hxA, rfl⟩, hxW⟩
        · rw [Set.mem_singleton_iff] at hx_eq
          simp [le', hx₀W, hx_eq]
    let W' : WellOrderedSubset X := ⟨W.carrier ∪ {x₀}, ord', hwf'⟩
    have hseg : W.IsInitialSegment W' := by
      refine ⟨⟨x₀, Or.inr rfl⟩, ?_, ?_⟩
      · ext y
        simp only [Set.mem_image, Set.mem_setOf_eq]
        constructor
        · intro hyW
          refine ⟨⟨y, Or.inl hyW⟩, ?_, rfl⟩
          rw [@lt_iff_le_and_ne _ ord'.toPartialOrder]
          refine ⟨by change le' ⟨y, Or.inl hyW⟩ ⟨x₀, Or.inr rfl⟩; simp [le', hyW, hx₀W], ?_⟩
          intro heq
          have hyx₀ : y = x₀ := congrArg Subtype.val heq
          exact hx₀W (hyx₀ ▸ hyW)
        · rintro ⟨⟨y, hy⟩, hy_lt, rfl⟩
          rcases hy with hyW | hy_eq
          · exact hyW
          · rw [Set.mem_singleton_iff] at hy_eq
            have h_eq : (⟨y, Or.inr hy_eq⟩ : W'.carrier) = ⟨x₀, Or.inr rfl⟩ := Subtype.ext hy_eq
            rw [h_eq] at hy_lt
            exact (@lt_irrefl _ ord'.toPreorder ⟨x₀, Or.inr rfl⟩ hy_lt).elim
      · intro a b ha hb
        change _ ↔ le' ⟨a.1, ha⟩ ⟨b.1, hb⟩
        simp only [le', a.2, b.2, ↓reduceDIte]
    have hle : W ≤ W' := Or.inr hseg
    have hge : W' ≤ W := hmax hle
    rcases hge with h_eq | hseg'
    · have : x₀ ∈ W.carrier := by rw [← h_eq]; exact Or.inr rfl
      exact hx₀W this
    · have hsub : W'.carrier ⊂ W.carrier := hseg'.subset
      exact hx₀W (hsub.subset (Or.inr rfl))
  · intro hfull W' hle
    rcases hle with rfl | hseg
    · exact Or.inl rfl
    · exfalso
      have hssub : W.carrier ⊂ W'.carrier := hseg.subset
      rw [hfull] at hssub
      exact hssub.2 (Set.subset_univ _)

/-- The well-ordering principle: every set has a well-ordering. -/
theorem well_ordering_principle (X : Type) :
    ∃ (l : LinearOrder X), @WellFoundedLT X l.toLT := by
  -- [Exercise solution]
  haveI : Nonempty (WellOrderedSubset X) := ⟨WellOrderedSubset.empty X⟩
  have hchain : ∀ C : Set (WellOrderedSubset X), IsTotal C ∧ C.Nonempty →
      ∃ ub : WellOrderedSubset X, IsUpperBound C ub := by
    intro C ⟨hCtot, hCne⟩
    by_cases hhasmax : ∃ W_max ∈ C, ∀ W ∈ C, W ≤ W_max
    · obtain ⟨W_max, _, hmax⟩ := hhasmax
      exact ⟨W_max, hmax⟩
    · push Not at hhasmax
      have hsucc : ∀ W ∈ C, ∃ W' ∈ C, W.IsInitialSegment W' := by
        intro W hWC
        obtain ⟨W', hW'C, hnot⟩ := hhasmax W hWC
        rcases hCtot ⟨W, hWC⟩ ⟨W', hW'C⟩ with hWW' | hW'W
        · rcases hWW' with rfl | hseg
          · exact (hnot (Or.inl rfl)).elim
          · exact ⟨W', hW'C, hseg⟩
        · exact (hnot hW'W).elim
      let U : Set X := ⋃ W ∈ C, W.carrier
      have hagree : ∀ W₁ ∈ C, ∀ W₂ ∈ C, ∀ (a b : X)
          (ha₁ : a ∈ W₁.carrier) (hb₁ : b ∈ W₁.carrier)
          (ha₂ : a ∈ W₂.carrier) (hb₂ : b ∈ W₂.carrier),
          W₁.ord.le ⟨a, ha₁⟩ ⟨b, hb₁⟩ ↔ W₂.ord.le ⟨a, ha₂⟩ ⟨b, hb₂⟩ := by
        intro W₁ hW₁ W₂ hW₂ a b ha₁ hb₁ ha₂ hb₂
        rcases hCtot ⟨W₁, hW₁⟩ ⟨W₂, hW₂⟩ with h12 | h21
        · rcases h12 with rfl | ⟨_, _, hord⟩
          · rfl
          · exact hord ⟨a, ha₁⟩ ⟨b, hb₁⟩ ha₂ hb₂
        · rcases h21 with rfl | ⟨_, _, hord⟩
          · rfl
          · exact (hord ⟨a, ha₂⟩ ⟨b, hb₂⟩ ha₁ hb₁).symm
      classical
      let p_ordU : PartialOrder U :=
        @PartialOrder.mk U
          ⟨fun a b ↦ ∃ W ∈ C, ∃ (ha : a.1 ∈ W.carrier) (hb : b.1 ∈ W.carrier),
            W.ord.le ⟨a.1, ha⟩ ⟨b.1, hb⟩⟩
          (by
            intro ⟨a, ha⟩
            simp only [U, Set.mem_iUnion, exists_prop] at ha
            obtain ⟨W, hWC, haW⟩ := ha
            exact ⟨W, hWC, haW, haW, W.ord.le_refl ⟨a, haW⟩⟩)
          (by
            intro ⟨a, _⟩ ⟨b, _⟩ ⟨W₁, hW₁, ha₁, hb₁, h1⟩ ⟨W₂, hW₂, hb₂, ha₂, h2⟩
            have h2' := (hagree W₁ hW₁ W₂ hW₂ b a hb₁ ha₁ hb₂ ha₂).mpr h2
            have heq : (⟨a, ha₁⟩ : W₁.carrier) = ⟨b, hb₁⟩ := W₁.ord.le_antisymm ⟨a, ha₁⟩ ⟨b, hb₁⟩ h1 h2'
            exact Subtype.ext (congrArg (Subtype.val : W₁.carrier → X) heq))
          (by
            intro ⟨a, _⟩ ⟨b, _⟩ ⟨c, _⟩ ⟨W₁, hW₁, ha₁, hb₁, h1⟩ ⟨W₂, hW₂, hb₂, hc₂, h2⟩
            rcases hCtot ⟨W₁, hW₁⟩ ⟨W₂, hW₂⟩ with h12 | h21
            · have ha₂ : a ∈ W₂.carrier := by
                rcases h12 with rfl | hseg
                · exact ha₁
                · exact hseg.subset.subset ha₁
              have h1' := (hagree W₁ hW₁ W₂ hW₂ a b ha₁ hb₁ ha₂ hb₂).mp h1
              exact ⟨W₂, hW₂, ha₂, hc₂, W₂.ord.le_trans ⟨a, ha₂⟩ ⟨b, hb₂⟩ ⟨c, hc₂⟩ h1' h2⟩
            · have hc₁ : c ∈ W₁.carrier := by
                rcases h21 with rfl | hseg
                · exact hc₂
                · exact hseg.subset.subset hc₂
              have h2' := (hagree W₂ hW₂ W₁ hW₁ b c hb₂ hc₂ hb₁ hc₁).mp h2
              exact ⟨W₁, hW₁, ha₁, hc₁, W₁.ord.le_trans ⟨a, ha₁⟩ ⟨b, hb₁⟩ ⟨c, hc₁⟩ h1 h2'⟩)
      let ordU : LinearOrder U :=
        @LinearOrder.mk U p_ordU (by
          intro ⟨a, ha⟩ ⟨b, hb⟩
          simp only [U, Set.mem_iUnion, exists_prop] at ha hb
          obtain ⟨W₁, hW₁, ha₁⟩ := ha
          obtain ⟨W₂, hW₂, hb₂⟩ := hb
          rcases hCtot ⟨W₁, hW₁⟩ ⟨W₂, hW₂⟩ with h12 | h21
          · have ha₂ : a ∈ W₂.carrier := by
              rcases h12 with rfl | hseg
              · exact ha₁
              · exact hseg.subset.subset ha₁
            rcases W₂.ord.le_total ⟨a, ha₂⟩ ⟨b, hb₂⟩ with hab | hba
            · exact Or.inl ⟨W₂, hW₂, ha₂, hb₂, hab⟩
            · exact Or.inr ⟨W₂, hW₂, hb₂, ha₂, hba⟩
          · have hb₁ : b ∈ W₁.carrier := by
              rcases h21 with rfl | hseg
              · exact hb₂
              · exact hseg.subset.subset hb₂
            rcases W₁.ord.le_total ⟨a, ha₁⟩ ⟨b, hb₁⟩ with hab | hba
            · exact Or.inl ⟨W₁, hW₁, ha₁, hb₁, hab⟩
            · exact Or.inr ⟨W₁, hW₁, hb₁, ha₁, hba⟩)
      have hwfU : @WellFoundedLT U ordU.toLT := by
        let _ := ordU
        rw [WellFoundedLT.iff]
        intro A ⟨⟨a, ha⟩, haA⟩
        simp only [U, Set.mem_iUnion, exists_prop] at ha
        obtain ⟨W, hWC, haW⟩ := ha
        let _ := W.ord
        have _ := W.wf
        obtain ⟨⟨⟨m, hmW⟩, hmA⟩, hm_min⟩ :=
          (WellFoundedLT.iff W.carrier).mp W.wf { z : W.carrier | ∃ z' : A, (z : X) = z' }
            ⟨⟨a, haW⟩, ⟨⟨⟨a, Set.mem_biUnion hWC haW⟩, haA⟩, rfl⟩⟩
        obtain ⟨⟨⟨m', hm'⟩, hm'A⟩, hmm'⟩ := hmA
        dsimp at hmm'
        subst hmm'
        refine ⟨⟨⟨m, Set.mem_biUnion hWC hmW⟩, hm'A⟩, ?_⟩
        intro ⟨⟨x, hxU⟩, hxA⟩ hle
        by_cases hxW : x ∈ W.carrier
        · obtain ⟨W₁, hW₁, hx₁, hm₁, hxm⟩ := hle
          have hxmW : W.ord.le ⟨x, hxW⟩ ⟨m, hmW⟩ :=
            (hagree W₁ hW₁ W hWC x m hx₁ hm₁ hxW hmW).mp hxm
          have hmxW : W.ord.le ⟨m, hmW⟩ ⟨x, hxW⟩ :=
            hm_min (b := ⟨⟨x, hxW⟩, ⟨⟨⟨x, hxU⟩, hxA⟩, rfl⟩⟩) hxmW
          exact ⟨W, hWC, hmW, hxW, hmxW⟩
        · obtain ⟨W₁, hW₁, hx₁, hm₁, hxm⟩ := hle
          rcases hCtot ⟨W, hWC⟩ ⟨W₁, hW₁⟩ with hWW₁ | hW₁W
          · rcases hWW₁ with rfl | ⟨z, hz_eq, hord⟩
            · exact (hxW hx₁).elim
            · exfalso
              have hm_lt_z : W₁.ord.lt ⟨m, hm₁⟩ z := by
                have hmW' : m ∈ W.carrier := hmW
                rw [hz_eq] at hmW'
                obtain ⟨z', hz'_lt, hz'_eq⟩ := hmW'
                have : (⟨m, hm₁⟩ : W₁.carrier) = z' := Subtype.val_injective hz'_eq.symm
                rw [this]
                exact hz'_lt
              have hx_lt_z : W₁.ord.lt ⟨x, hx₁⟩ z := @lt_of_le_of_lt _ W₁.ord.toPreorder _ _ _ hxm hm_lt_z
              have hx_in_W : x ∈ W.carrier := by
                rw [hz_eq]
                exact ⟨⟨x, hx₁⟩, hx_lt_z, rfl⟩
              exact hxW hx_in_W
          · have hxW' : x ∈ W.carrier := by
              rcases hW₁W with rfl | hseg
              · exact hx₁
              · exact hseg.subset.subset hx₁
            exact (hxW hxW').elim
      let W_sup : WellOrderedSubset X := ⟨U, ordU, hwfU⟩
      refine ⟨W_sup, ?_⟩
      intro W hWC
      right
      obtain ⟨W', hW'C, x, hx_eq, hord⟩ := hsucc W hWC
      have hxU : x.1 ∈ U := Set.mem_biUnion hW'C x.2
      refine ⟨⟨x.1, hxU⟩, ?_, ?_⟩
      · ext y
        simp only [Set.mem_image, Set.mem_setOf_eq]
        constructor
        · intro hyW
          rw [hx_eq] at hyW
          obtain ⟨z, hz_lt, rfl⟩ := hyW
          have hzU : z.1 ∈ U := Set.mem_biUnion hW'C z.2
          refine ⟨⟨z.1, hzU⟩, ?_, rfl⟩
          show ordU.lt ⟨z.1, hzU⟩ ⟨x.1, hxU⟩
          rw [@lt_iff_le_and_ne _ ordU.toPartialOrder]
          refine ⟨⟨W', hW'C, z.2, x.2, @le_of_lt _ W'.ord.toPreorder _ _ hz_lt⟩, ?_⟩
          intro heq
          exact @ne_of_lt _ W'.ord.toPreorder _ _ hz_lt (Subtype.val_injective (congrArg (Subtype.val : U → X) heq))
        · rintro ⟨⟨y, hyU⟩, hy_lt, rfl⟩
          rw [@lt_iff_le_and_ne _ ordU.toPartialOrder] at hy_lt
          obtain ⟨⟨W₁, hW₁, hy₁, hx₁, hyx₁⟩, hne⟩ := hy_lt
          rcases hCtot ⟨W', hW'C⟩ ⟨W₁, hW₁⟩ with hW'₁ | h₁W'
          · rcases hW'₁ with rfl | ⟨z, hz_eq, _⟩
            · have hy_lt_x : W'.ord.lt ⟨y, hy₁⟩ x := by
                rw [@lt_iff_le_and_ne _ W'.ord.toPartialOrder]
                refine ⟨hyx₁, ?_⟩
                intro heq
                exact hne (Subtype.val_injective (congrArg (Subtype.val : W'.carrier → X) heq))
              rw [hx_eq]
              exact ⟨⟨y, hy₁⟩, hy_lt_x, rfl⟩
            · have hx_lt_z : W₁.ord.lt ⟨x.1, hx₁⟩ z := by
                obtain ⟨z', hz'_lt, hz'_eq⟩ := (Set.ext_iff.mp hz_eq x.1).mp x.2
                have : (⟨x.1, hx₁⟩ : W₁.carrier) = z' := Subtype.val_injective hz'_eq.symm
                rw [this]
                exact hz'_lt
              have hy_lt_z : W₁.ord.lt ⟨y, hy₁⟩ z := @lt_of_le_of_lt _ W₁.ord.toPreorder _ _ _ hyx₁ hx_lt_z
              have hyW' : y ∈ W'.carrier := by
                rw [hz_eq]
                exact ⟨⟨y, hy₁⟩, hy_lt_z, rfl⟩
              have hyx' : W'.ord.le ⟨y, hyW'⟩ x := (hagree W₁ hW₁ W' hW'C y x.1 hy₁ hx₁ hyW' x.2).mp hyx₁
              have hy_lt_x : W'.ord.lt ⟨y, hyW'⟩ x := by
                rw [@lt_iff_le_and_ne _ W'.ord.toPartialOrder]
                refine ⟨hyx', ?_⟩
                intro heq
                exact hne (Subtype.val_injective (congrArg (Subtype.val : W'.carrier → X) heq))
              rw [hx_eq]
              exact ⟨⟨y, hyW'⟩, hy_lt_x, rfl⟩
          · have hyW' : y ∈ W'.carrier := by
              rcases h₁W' with rfl | hseg
              · exact hy₁
              · exact hseg.subset.subset hy₁
            have hyx' : W'.ord.le ⟨y, hyW'⟩ x := (hagree W₁ hW₁ W' hW'C y x.1 hy₁ hx₁ hyW' x.2).mp hyx₁
            have hy_lt_x : W'.ord.lt ⟨y, hyW'⟩ x := by
              rw [@lt_iff_le_and_ne _ W'.ord.toPartialOrder]
              refine ⟨hyx', ?_⟩
              intro heq
              exact hne (Subtype.val_injective (congrArg (Subtype.val : W'.carrier → X) heq))
            rw [hx_eq]
            exact ⟨⟨y, hyW'⟩, hy_lt_x, rfl⟩
      · intro a b haU hbU
        constructor
        · intro hab
          have ha' : a.1 ∈ W'.carrier := (WellOrderedSubset.IsInitialSegment.subset ⟨x, hx_eq, hord⟩).subset a.2
          have hb' : b.1 ∈ W'.carrier := (WellOrderedSubset.IsInitialSegment.subset ⟨x, hx_eq, hord⟩).subset b.2
          exact ⟨W', hW'C, ha', hb', (hord a b ha' hb').mp hab⟩
        · rintro ⟨W₁, hW₁, ha₁, hb₁, hab₁⟩
          have ha' : a.1 ∈ W'.carrier := (WellOrderedSubset.IsInitialSegment.subset ⟨x, hx_eq, hord⟩).subset a.2
          have hb' : b.1 ∈ W'.carrier := (WellOrderedSubset.IsInitialSegment.subset ⟨x, hx_eq, hord⟩).subset b.2
          exact (hord a b ha' hb').mpr ((hagree W₁ hW₁ W' hW'C a.1 b.1 ha₁ hb₁ ha' hb').mp hab₁)
  obtain ⟨W_max, hmax⟩ := Zorns_lemma hchain
  have hfull : W_max.carrier = Set.univ := (WellOrderedSubset.isMax_iff_full X W_max).mp hmax
  let e : X ≃ W_max.carrier :=
    { toFun := fun x ↦ ⟨x, by rw [hfull]; trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let p_l : PartialOrder X :=
    @PartialOrder.mk X ⟨fun x y ↦ W_max.ord.le (e x) (e y)⟩
      (fun x ↦ W_max.ord.le_refl (e x))
      (fun x y hxy hyx ↦ e.injective (W_max.ord.le_antisymm (e x) (e y) hxy hyx))
      (fun x y z hxy hyz ↦ W_max.ord.le_trans (e x) (e y) (e z) hxy hyz)
  let l : LinearOrder X :=
    @LinearOrder.mk X p_l (fun x y ↦ W_max.ord.le_total (e x) (e y))
  refine ⟨l, ?_⟩
  let _ := W_max.ord
  have _ := W_max.wf
  let _ := l
  rw [WellFoundedLT.iff]
  intro A ⟨a, haA⟩
  obtain ⟨⟨m, hm⟩, hm_min⟩ :=
    (WellFoundedLT.iff W_max.carrier).mp W_max.wf (e '' A) ⟨e a, a, haA, rfl⟩
  obtain ⟨m₀, hm₀A, hm₀_eq⟩ := hm
  have hm_val : m₀ = m.1 := congrArg Subtype.val hm₀_eq
  rw [hm_val] at hm₀A
  refine ⟨⟨m.1, hm₀A⟩, ?_⟩
  intro ⟨y, hyA⟩ hle
  have hle' : W_max.ord.le (e y) m := by
    have : W_max.ord.le (e y) (e m.1) := hle
    simpa [e] using this
  have hmin' := hm_min (b := ⟨e y, y, hyA, rfl⟩) hle'
  exact hmin'

/-- Well-ordering principle implies axiom of choice. Well-order the disjoint union
`Σ i, X i`, then pick the minimum of each fiber. -/
theorem axiom_of_choice_of_well_ordering
    (hwo : ∀ T : Type, ∃ (l : LinearOrder T), @WellFoundedLT T l.toLT)
    {I : Type} {X : I → Type} (hne : ∀ i, Nonempty (X i)) :
    Nonempty (∀ i, X i) := by
  -- [Exercise solution]
  obtain ⟨l, hwf⟩ := hwo (Σ i : I, X i)
  letI := l
  haveI := hwf
  have hmin : ∀ i : I, ∃ x : X i, True := by
    intro i
    obtain ⟨x⟩ := hne i
    exact ⟨x, trivial⟩
  have hfib : ∀ i : I, ∃ p : (Σ j, X j), p.1 = i := by
    intro i
    obtain ⟨x⟩ := hne i
    exact ⟨⟨i, x⟩, rfl⟩
  have hchoice : ∀ i : I, ∃ (x : X i), IsMin (⟨⟨i, x⟩, rfl⟩ : { p : Σ j, X j | p.1 = i }) := by
    intro i
    obtain ⟨⟨p, hp⟩, hp_min⟩ := (WellFoundedLT.iff (Σ j, X j)).mp hwf { p | p.1 = i }
      (by obtain ⟨x⟩ := hne i; exact ⟨⟨i, x⟩, rfl⟩)
    rcases p with ⟨j, y⟩
    dsimp at hp
    subst hp
    exact ⟨y, hp_min⟩
  exact ⟨fun i ↦ Classical.choose (hchoice i)⟩

/-- Exercise 8.5.20 -/
theorem maximal_disjoint_subcollection {X : Type} (Ω : Set (Set X)) (hne : ∅ ∉ Ω) :
    ∃ Ω' ⊆ Ω, Ω'.Pairwise Disjoint ∧
      (∀ C ∈ Ω, ∃ A ∈ Ω', (C ∩ A).Nonempty) := by
  -- [Exercise solution]
  let P := { Ω' : Set (Set X) // Ω' ⊆ Ω ∧ Ω'.Pairwise Disjoint }
  haveI : Nonempty P := ⟨⟨∅, Set.empty_subset Ω, Set.pairwise_empty _⟩⟩
  have hchain : ∀ C : Set P, IsTotal C ∧ C.Nonempty → ∃ ub : P, IsUpperBound C ub := by
    intro C ⟨hCtot, _⟩
    let Ω₀ : Set (Set X) := ⋃ Ω' ∈ C, (Ω' : Set (Set X))
    have hΩ₀_sub : Ω₀ ⊆ Ω := by
      intro A hA
      simp only [Ω₀, Set.mem_iUnion, exists_prop] at hA
      obtain ⟨Ω', hΩ'C, hAΩ'⟩ := hA
      exact Ω'.property.1 hAΩ'
    have hΩ₀_disj : Ω₀.Pairwise Disjoint := by
      intro A hA B hB hAB
      simp only [Ω₀, Set.mem_iUnion, exists_prop] at hA hB
      obtain ⟨Ω₁, hΩ₁C, hAΩ₁⟩ := hA
      obtain ⟨Ω₂, hΩ₂C, hBΩ₂⟩ := hB
      rcases hCtot ⟨Ω₁, hΩ₁C⟩ ⟨Ω₂, hΩ₂C⟩ with h12 | h21
      · exact Ω₂.property.2 (h12 hAΩ₁) hBΩ₂ hAB
      · exact Ω₁.property.2 hAΩ₁ (h21 hBΩ₂) hAB
    refine ⟨⟨Ω₀, hΩ₀_sub, hΩ₀_disj⟩, ?_⟩
    intro Ω' hΩ'C A hA
    exact Set.mem_biUnion hΩ'C hA
  obtain ⟨⟨Ω', hΩ'sub, hΩ'disj⟩, hmax⟩ := Zorns_lemma hchain
  refine ⟨Ω', hΩ'sub, hΩ'disj, ?_⟩
  intro C hCΩ
  by_contra hnot
  push Not at hnot
  have hC_ne : C ≠ ∅ := fun h ↦ hne (h ▸ hCΩ)
  have hC_notin : C ∉ Ω' := by
    intro hCΩ'
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hC_ne
    have : x ∈ (∅ : Set X) := by rw [← hnot C hCΩ']; exact ⟨hx, hx⟩
    exact this
  let Ω'' : Set (Set X) := Ω' ∪ {C}
  have hΩ''_sub : Ω'' ⊆ Ω := Set.union_subset hΩ'sub (Set.singleton_subset_iff.mpr hCΩ)
  have hΩ''_disj : Ω''.Pairwise Disjoint := by
    intro A hA B hB hAB
    rcases hA with hA | rfl <;> rcases hB with hB | rfl
    · exact hΩ'disj hA hB hAB
    · exact Set.disjoint_iff_inter_eq_empty.mpr (by rw [Set.inter_comm]; exact hnot A hA)
    · exact Set.disjoint_iff_inter_eq_empty.mpr (hnot B hB)
    · exact (hAB rfl).elim
  have hle : (⟨Ω', hΩ'sub, hΩ'disj⟩ : P) ≤ ⟨Ω'', hΩ''_sub, hΩ''_disj⟩ := Set.subset_union_left
  have hge : (⟨Ω'', hΩ''_sub, hΩ''_disj⟩ : P) ≤ ⟨Ω', hΩ'sub, hΩ'disj⟩ := hmax hle
  exact hC_notin (hge (Set.mem_union_right Ω' (Set.mem_singleton C)))

/-- The maximal disjoint subcollection property implies Exercise 8.4.2, hence is
equivalent to the axiom of choice. -/
theorem exists_set_singleton_intersect_of_maximal_disjoint
    (hmds : ∀ (X : Type) (Ω : Set (Set X)), ∅ ∉ Ω →
      ∃ Ω' ⊆ Ω, Ω'.Pairwise Disjoint ∧
        (∀ C ∈ Ω, ∃ A ∈ Ω', (C ∩ A).Nonempty))
    {I U : Type} {X : I → Set U}
    (h : Set.PairwiseDisjoint .univ X) (hne : ∀ α, Nonempty (X α)) :
    ∃ Y : Set U, ∀ α, Nat.card (Y ∩ X α : Set U) = 1 := by
  -- [Exercise solution]
  let Ω : Set (Set (I ⊕ U)) :=
    { S : Set (I ⊕ U) | ∃ α : I, ∃ x ∈ X α, S = {Sum.inl α, Sum.inr x} }
  have hne_empty : ∅ ∉ Ω := by
    rintro ⟨α, x, _, hS⟩
    have : Sum.inl α ∈ (∅ : Set (I ⊕ U)) := by rw [hS]; simp
    exact this
  obtain ⟨Ω', hΩ'sub, hΩ'disj, hΩ'max⟩ := hmds (I ⊕ U) Ω hne_empty
  let Y : Set U := { u : U | ∃ A ∈ Ω', Sum.inr u ∈ A }
  refine ⟨Y, ?_⟩
  intro α
  have h_ex : ∃ y ∈ Y ∩ X α, True := by
    obtain ⟨x, hxα⟩ := hne α
    have hCΩ : ({Sum.inl α, Sum.inr x} : Set (I ⊕ U)) ∈ Ω := ⟨α, x, hxα, rfl⟩
    obtain ⟨A, hAΩ', z, hzC, hzA⟩ := hΩ'max _ hCΩ
    obtain ⟨β, y, hyβ, rfl⟩ := hΩ'sub hAΩ'
    have hβα : β = α := by
      rcases hzC with rfl | rfl
      · rcases hzA with h1 | h2
        · exact (Sum.inl.inj h1).symm
        · cases h2
      · rcases hzA with h1 | h2
        · cases h1
        · have hxy : x = y := Sum.inr.inj h2
          by_contra hne_ba
          have hdisj := h (Set.mem_univ α) (Set.mem_univ β) (Ne.symm hne_ba)
          exact Set.disjoint_left.mp hdisj hxα (hxy ▸ hyβ)
    rcases hβα with rfl
    refine ⟨y, ⟨⟨{Sum.inl β, Sum.inr y}, hAΩ', by simp⟩, hyβ⟩, trivial⟩
  obtain ⟨y, hy, _⟩ := h_ex
  have heq : (Y ∩ X α : Set U) = {y} := by
    ext u
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨A₁, hA₁Ω', huA₁⟩, huα⟩
      obtain ⟨A₂, hA₂Ω', hyA₂⟩ := hy.1
      obtain ⟨β₁, z₁, hz₁β₁, rfl⟩ := hΩ'sub hA₁Ω'
      obtain ⟨β₂, z₂, hz₂β₂, rfl⟩ := hΩ'sub hA₂Ω'
      have hβ₁α : β₁ = α := by
        rcases huA₁ with h1 | h2
        · cases h1
        · have h1 : u = z₁ := Sum.inr.inj h2
          by_contra hne_ba
          have hdisj := h (Set.mem_univ β₁) (Set.mem_univ α) hne_ba
          exact Set.disjoint_left.mp hdisj (h1 ▸ hz₁β₁) huα
      have hβ₂α : β₂ = α := by
        rcases hyA₂ with h1 | h2
        · cases h1
        · have h1 : y = z₂ := Sum.inr.inj h2
          by_contra hne_ba
          have hdisj := h (Set.mem_univ β₂) (Set.mem_univ α) hne_ba
          exact Set.disjoint_left.mp hdisj (h1 ▸ hz₂β₂) hy.2
      subst β₁
      subst β₂
      have hA_eq : ({Sum.inl α, Sum.inr z₁} : Set (I ⊕ U)) = {Sum.inl α, Sum.inr z₂} := by
        by_contra hne_A
        have hdisj := hΩ'disj hA₁Ω' hA₂Ω' hne_A
        exact Set.disjoint_left.mp hdisj (Set.mem_insert (Sum.inl α) _) (Set.mem_insert (Sum.inl α) _)
      have huz₁ : u = z₁ := by rcases huA₁ with h1 | h2; cases h1; exact Sum.inr.inj h2
      have hyz₂ : y = z₂ := by rcases hyA₂ with h1 | h2; cases h1; exact Sum.inr.inj h2
      have hz_in : (Sum.inr z₁ : I ⊕ U) ∈ ({Sum.inl α, Sum.inr z₂} : Set (I ⊕ U)) := by
        rw [← hA_eq]; simp
      rcases hz_in with h1 | h2
      · cases h1
      · exact huz₁.trans ((Sum.inr.inj h2).trans hyz₂.symm)
    · rintro rfl
      exact hy
  rw [heq]
  simp

end Chapter8
