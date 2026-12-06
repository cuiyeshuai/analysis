import Mathlib.Tactic
import Analysis.Section_3_1

/-!
# Analysis I, Section 3.4: Images and inverse images

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Images and inverse images of (Mathlib) functions, within the framework of Section 3.1 set
  theory. (The Section 3.3 functions are now deprecated and will not be used further.)
- Connection with Mathlib's image {syntax term}`f '' S` and preimage {syntax term}`f ⁻¹' S` notions.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter3

export SetTheory (Set Object nat)

variable [SetTheory]

/-- Definition 3.4.1.  Interestingly, the definition does not require {lean}`S` to be a subset of {lean}`X`. -/
abbrev SetTheory.Set.image {X Y:Set} (f:X → Y) (S: Set) : Set :=
  X.replace (P := fun x y ↦ f x = y ∧ x.val ∈ S) (by simp_all)

/-- Definition 3.4.1 -/
theorem SetTheory.Set.mem_image {X Y:Set} (f:X → Y) (S: Set) (y:Object) :
    y ∈ image f S ↔ ∃ x:X, x.val ∈ S ∧ f x = y := by
  grind [replacement_axiom]

/-- Alternate definition of image using axiom of specification -/
theorem SetTheory.Set.image_eq_specify {X Y:Set} (f:X → Y) (S: Set) :
    image f S = Y.specify (fun y ↦ ∃ x:X, x.val ∈ S ∧ f x = y) := by
  -- [Exercise solution]
  ext y
  rw [mem_image, specification_axiom'']
  constructor
  · rintro ⟨x, hxS, hfx⟩
    have hy : y ∈ Y := by rw [← hfx]; exact (f x).property
    use hy, x, hxS
    exact Subtype.ext hfx
  · rintro ⟨_, x, hxS, hfx⟩
    exact ⟨x, hxS, congrArg Subtype.val hfx⟩

/--
  Connection with Mathlib's notion of image.  Note the need to utilize the {name}`Subtype.val` coercion
  to make everything type consistent.
-/
theorem SetTheory.Set.image_eq_image {X Y:Set} (f:X → Y) (S: Set):
    (image f S: _root_.Set Object) = Subtype.val '' (f '' {x | x.val ∈ S}) := by
  ext; simp; grind

theorem SetTheory.Set.image_in_codomain {X Y:Set} (f:X → Y) (S: Set) :
    image f S ⊆ Y := by intro _ h; rw [mem_image] at h; grind

/-- Example 3.4.2 -/
abbrev f_3_4_2 : nat → nat := fun n ↦ (2*n:ℕ)

theorem SetTheory.Set.image_f_3_4_2 : image f_3_4_2 {1,2,3} = {2,4,6} := by
  ext; simp only [mem_image, mem_triple, f_3_4_2]
  constructor
  · rintro ⟨_, (_ | _ | _), rfl⟩ <;> simp_all
  rintro (_ | _ | _); map_tacs [use 1; use 2; use 3]
  all_goals simp_all

/-- Example 3.4.3 is written using Mathlib's notion of image. -/
example : (fun n:ℤ ↦ n^2) '' {-1,0,1,2} = {0,1,4} := by aesop

theorem SetTheory.Set.mem_image_of_eval {X Y:Set} (f:X → Y) (S: Set) (x:X) :
    x.val ∈ S → (f x).val ∈ image f S := by
  -- [Exercise solution]
  intro hx
  rw [mem_image]
  exact ⟨x, hx, rfl⟩

theorem SetTheory.Set.mem_image_of_eval_counter :
    ∃ (X Y:Set) (f:X → Y) (S: Set) (x:X), ¬((f x).val ∈ image f S → x.val ∈ S) := by
  -- [Exercise solution]
  use {0, 1}, {0}, (fun _ ↦ ⟨0, by simp⟩), {0}, ⟨1, by simp⟩
  simp

/--
  Definition 3.4.4 (inverse images).
  Again, it is not required that {lean}`U` be a subset of {lean}`Y`.
-/
abbrev SetTheory.Set.preimage {X Y:Set} (f:X → Y) (U: Set) : Set := X.specify (P := fun x ↦ (f x).val ∈ U)

@[simp]
theorem SetTheory.Set.mem_preimage {X Y:Set} (f:X → Y) (U: Set) (x:X) :
    x.val ∈ preimage f U ↔ (f x).val ∈ U := by rw [specification_axiom']

/--
  A version of {name}`mem_preimage` that does not require {lean}`x` to be of type {lean}`X`.
-/
theorem SetTheory.Set.mem_preimage' {X Y:Set} (f:X → Y) (U: Set) (x:Object) :
    x ∈ preimage f U ↔ ∃ x': X, x'.val = x ∧ (f x').val ∈ U := by
  constructor
  . intro h; by_cases hx: x ∈ X
    . use ⟨ x, hx ⟩; have := mem_preimage f U ⟨ _, hx ⟩; simp_all
    . grind [specification_axiom]
  . rintro ⟨ x', rfl, hfx' ⟩; rwa [mem_preimage]

/-- Connection with Mathlib's notion of preimage. -/
theorem SetTheory.Set.preimage_eq {X Y:Set} (f:X → Y) (U: Set) :
    ((preimage f U): _root_.Set Object) = Subtype.val '' (f⁻¹' {y | y.val ∈ U}) := by
  ext; simp

theorem SetTheory.Set.preimage_in_domain {X Y:Set} (f:X → Y) (U: Set) :
    (preimage f U) ⊆ X := by intro _ _; aesop

/-- Example 3.4.6 -/
theorem SetTheory.Set.preimage_f_3_4_2 : preimage f_3_4_2 {2,4,6} = {1,2,3} := by
  ext; simp only [mem_preimage', mem_triple, f_3_4_2]; constructor
  · rintro ⟨x, rfl, (_ | _ | _)⟩ <;> simp_all <;> omega
  rintro (rfl | rfl | rfl); map_tacs [use 1; use 2; use 3]
  all_goals simp

theorem SetTheory.Set.image_preimage_f_3_4_2 :
    image f_3_4_2 (preimage f_3_4_2 {1,2,3}) ≠ {1,2,3} := by
  -- [Exercise solution]
  intro h
  have h1 : (1:Object) ∈ ({1,2,3}:Set) := by simp
  rw [← h, mem_image] at h1
  obtain ⟨x, _, hx⟩ := h1
  simp only [f_3_4_2, nat_coe_eq_iff', nat_equiv_coe_of_coe] at hx
  omega

/-- Example 3.4.7 (using the Mathlib notion of preimage) -/
example : (fun n:ℤ ↦ n^2) ⁻¹' {0,1,4} = {-2,-1,0,1,2} := by
  ext; refine ⟨ ?_, by aesop ⟩; rintro (_ | _ | h)
  on_goal 3 => have : 2 ^ 2 = (4:ℤ) := (by norm_num); rw [←h, sq_eq_sq_iff_eq_or_eq_neg] at this
  all_goals aesop

example : (fun n:ℤ ↦ n^2) ⁻¹' ((fun n:ℤ ↦ n^2) '' {-1,0,1,2}) ≠ {-1,0,1,2} := by
  -- [Exercise solution]
  intro h
  have h_mem : (-2 : ℤ) ∈ (fun n:ℤ ↦ n^2) ⁻¹' ((fun n:ℤ ↦ n^2) '' {-1,0,1,2}) := by
    simp only [_root_.Set.mem_preimage, _root_.Set.mem_image]
    use 2
    norm_num
  rw [h] at h_mem
  simp at h_mem

instance SetTheory.Set.inst_pow : Pow Set Set where
  pow := pow

@[coe]
def SetTheory.Set.coe_of_fun {X Y:Set} (f: X → Y) : Object := function_to_object X Y f

/-- This coercion has to be a {name}`CoeOut` rather than a
{name}`Coe` because the input type {lean}`X → Y` contains
parameters not present in the output type {name}`Object` -/
instance SetTheory.Set.inst_coe_of_fun {X Y:Set} : CoeOut (X → Y) Object where
  coe := coe_of_fun

@[simp]
theorem SetTheory.Set.coe_of_fun_inj {X Y:Set} (f g:X → Y) : (f:Object) = (g:Object) ↔ f = g := by
  simp [coe_of_fun]

/-- Axiom 3.11 (Power set axiom) -/
@[simp]
theorem SetTheory.Set.powerset_axiom {X Y:Set} (F:Object) :
    F ∈ (X ^ Y) ↔ ∃ f: Y → X, f = F := SetTheory.powerset_axiom X Y F

/-- Example 3.4.9 -/
abbrev f_3_4_9_a : ({4,7}:Set) → ({0,1}:Set) := fun x ↦ ⟨ 0, by simp ⟩

open Classical in
noncomputable abbrev f_3_4_9_b : ({4,7}:Set) → ({0,1}:Set) :=
  fun x ↦ if x.val = 4 then ⟨ 0, by simp ⟩ else ⟨ 1, by simp ⟩

open Classical in
noncomputable abbrev f_3_4_9_c : ({4,7}:Set) → ({0,1}:Set) :=
  fun x ↦ if x.val = 4 then ⟨ 1, by simp ⟩ else ⟨ 0, by simp ⟩

abbrev f_3_4_9_d : ({4,7}:Set) → ({0,1}:Set) := fun x ↦ ⟨ 1, by simp ⟩

theorem SetTheory.Set.example_3_4_9 (F:Object) :
    F ∈ ({0,1}:Set) ^ ({4,7}:Set) ↔ F = f_3_4_9_a
    ∨ F = f_3_4_9_b ∨ F = f_3_4_9_c ∨ F = f_3_4_9_d := by
  rw [powerset_axiom]
  refine ⟨?_, by aesop ⟩
  rintro ⟨f, rfl⟩
  have h1 := (f ⟨4, by simp⟩).property
  have h2 := (f ⟨7, by simp⟩).property
  simp [coe_of_fun_inj] at *
  obtain _ | _ := h1 <;> obtain _ | _ := h2
  map_tacs [left; (right;left); (right;right;left); (right;right;right)]
  all_goals ext ⟨_, hx⟩; simp at hx; grind

/-- Exercise 3.4.6 (i). One needs to provide a suitable definition of the power set here. -/
def SetTheory.Set.powerset (X:Set) : Set :=
  -- [Exercise solution]
  (({0,1} ^ X): Set).replace
    (P := fun F y ↦ ∃ f : X → ({0,1}:Set), (f : Object) = F.val ∧ y = (X.specify (fun x ↦ (f x).val = 1) : Set))
    (by
      rintro F y y' ⟨⟨f, hf, rfl⟩, ⟨f', hf', rfl⟩⟩
      have hff' : (f : Object) = (f' : Object) := hf.trans hf'.symm
      rw [coe_of_fun_inj] at hff'
      subst hff'
      rfl)

open Classical in
/-- Exercise 3.4.6 (i) -/
@[simp]
theorem SetTheory.Set.mem_powerset {X:Set} (x:Object) :
    x ∈ powerset X ↔ ∃ Y:Set, x = Y ∧ Y ⊆ X := by
  -- [Exercise solution]
  rw [powerset, replacement_axiom]
  constructor
  · rintro ⟨F, f, _, rfl⟩
    refine ⟨X.specify (fun t ↦ (f t).val = 1), rfl, specify_subset _⟩
  · rintro ⟨Y, rfl, hYX⟩
    let f : X → ({0,1}:Set) := fun t ↦ if t.val ∈ Y then ⟨1, by simp⟩ else ⟨0, by simp⟩
    have hf : (f : Object) ∈ ({0,1}:Set) ^ X := by
      rw [powerset_axiom]
      exact ⟨f, rfl⟩
    refine ⟨⟨(f : Object), hf⟩, f, rfl, ?_⟩
    rw [coe_eq_iff]
    ext z
    rw [specification_axiom'']
    constructor
    · intro hz
      have hzX : z ∈ X := hYX z hz
      refine ⟨hzX, ?_⟩
      simp [f, hz]
    · rintro ⟨hzX, hfz⟩
      by_cases hzY : z ∈ Y
      · exact hzY
      · simp [f, hzY] at hfz

/-- Lemma 3.4.10 -/
theorem SetTheory.Set.exists_powerset (X:Set) :
   ∃ (Z: Set), ∀ x, x ∈ Z ↔ ∃ Y:Set, x = Y ∧ Y ⊆ X := by
  use powerset X; apply mem_powerset

/- As noted in errata, Exercise 3.4.6 (ii) is replaced by Exercise 3.5.11. -/

/-- Remark 3.4.11 -/
theorem SetTheory.Set.powerset_of_triple (a b c x:Object) :
    x ∈ powerset {a,b,c}
    ↔ x = (∅:Set)
    ∨ x = ({a}:Set)
    ∨ x = ({b}:Set)
    ∨ x = ({c}:Set)
    ∨ x = ({a,b}:Set)
    ∨ x = ({a,c}:Set)
    ∨ x = ({b,c}:Set)
    ∨ x = ({a,b,c}:Set) := by
  simp only [mem_powerset, subset_def, mem_triple]
  refine ⟨ ?_, by aesop ⟩
  rintro ⟨Y, rfl, hY⟩; by_cases a ∈ Y <;> by_cases b ∈ Y <;> by_cases c ∈ Y
  on_goal 8 => left
  on_goal 4 => right; left
  on_goal 6 => right; right; left
  on_goal 7 => right; right; right; left
  on_goal 2 => right; right; right; right; left
  on_goal 3 => right; right; right; right; right; left
  on_goal 5 => right; right; right; right; right; right; left
  on_goal 1 => right; right; right; right; right; right; right
  all_goals congr; ext; simp; grind

/-- Axiom 3.12 (Union) -/
theorem SetTheory.Set.union_axiom (A: Set) (x:Object) :
    x ∈ union A ↔ ∃ (S:Set), x ∈ S ∧ (S:Object) ∈ A := SetTheory.union_axiom A x

/-- Example 3.4.12 -/
theorem SetTheory.Set.example_3_4_12 :
    union { (({2,3}:Set):Object), (({3,4}:Set):Object), (({4,5}:Set):Object) } = {2,3,4,5} := by
  -- [Exercise solution]
  ext x
  rw [union_axiom]
  simp only [mem_triple, coe_eq_iff]
  constructor
  · rintro ⟨S, hxS, rfl | rfl | rfl⟩ <;> simp_all [mem_insert, mem_singleton] <;> tauto
  · intro hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨{2, 3}, by simp, by left; rfl⟩
    · exact ⟨{2, 3}, by simp, by left; rfl⟩
    · exact ⟨{3, 4}, by simp, by right; left; rfl⟩
    · exact ⟨{4, 5}, by simp, by right; right; rfl⟩

/-- Connection with Mathlib union -/
theorem SetTheory.Set.union_eq (A: Set) :
    (union A : _root_.Set Object) =
    ⋃₀ { S : _root_.Set Object | ∃ S':Set, S = S' ∧ (S':Object) ∈ A } := by
  ext; simp [union_axiom, Set.mem_sUnion]; aesop

/-- Indexed union -/
abbrev SetTheory.Set.iUnion (I: Set) (A: I → Set) : Set :=
  union (I.replace (P := fun α S ↦ S = A α) (by intro _ _ _ ⟨h1, h2⟩; exact h1.trans h2.symm))

theorem SetTheory.Set.mem_iUnion {I:Set} (A: I → Set) (x:Object) :
    x ∈ iUnion I A ↔ ∃ α:I, x ∈ A α := by
  rw [union_axiom]; constructor
  . simp_all [replacement_axiom]
  grind [replacement_axiom]

open Classical in
noncomputable abbrev SetTheory.Set.index_example : ({1,2,3}:Set) → Set :=
  fun i ↦ if i.val = 1 then {2,3} else if i.val = 2 then {3,4} else {4,5}

theorem SetTheory.Set.iUnion_example : iUnion {1,2,3} index_example = {2,3,4,5} := by
  apply ext; intros; simp [mem_iUnion, index_example, Insert.insert]
  refine ⟨ by aesop, ?_ ⟩; rintro (_ | _ | _); map_tacs [use 1; use 2; use 3]
  all_goals aesop

/-- Connection with Mathlib indexed union -/
theorem SetTheory.Set.iUnion_eq (I: Set) (A: I → Set) :
    (iUnion I A : _root_.Set Object) = ⋃ α, (A α: _root_.Set Object) := by
  ext; simp [mem_iUnion]

theorem SetTheory.Set.iUnion_of_empty (A: (∅:Set) → Set) : iUnion (∅:Set) A = ∅ := by
  -- [Exercise solution]
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨α, _⟩
    exact absurd α.property (not_mem_empty α.val)
  · intro hx
    exact absurd hx (not_mem_empty x)

/-- Indexed intersection -/
noncomputable abbrev SetTheory.Set.nonempty_choose {I:Set} (hI: I ≠ ∅) : I :=
  ⟨(nonempty_def hI).choose, (nonempty_def hI).choose_spec⟩

abbrev SetTheory.Set.iInter' (I:Set) (β:I) (A: I → Set) : Set :=
  (A β).specify (P := fun x ↦ ∀ α:I, x.val ∈ A α)

noncomputable abbrev SetTheory.Set.iInter (I: Set) (hI: I ≠ ∅) (A: I → Set) : Set :=
  iInter' I (nonempty_choose hI) A

theorem SetTheory.Set.mem_iInter {I:Set} (hI: I ≠ ∅) (A: I → Set) (x:Object) :
    x ∈ iInter I hI A ↔ ∀ α:I, x ∈ A α := by
  -- [Exercise solution]
  rw [iInter, iInter', specification_axiom'']
  constructor
  · rintro ⟨_, h⟩ α
    exact h α
  · intro h
    exact ⟨h (nonempty_choose hI), h⟩

/-- Exercise 3.4.1 -/
theorem SetTheory.Set.preimage_eq_image_of_inv {X Y V:Set} (f:X → Y) (f_inv: Y → X)
  (hf: Function.LeftInverse f_inv f ∧ Function.RightInverse f_inv f) (hV: V ⊆ Y) :
    image f_inv V = preimage f V := by
  -- [Exercise solution]
  let _ := hV
  ext x
  rw [mem_image, mem_preimage']
  constructor
  · rintro ⟨y, hyV, hfy⟩
    refine ⟨f_inv y, hfy, ?_⟩
    rw [hf.2 y]
    exact hyV
  · rintro ⟨x', rfl, hfx'⟩
    refine ⟨f x', hfx', ?_⟩
    rw [hf.1 x']

/- Exercise 3.4.2.  State and prove an assertion connecting `preimage f (image f S)` and `S`. -/
-- theorem SetTheory.Set.preimage_of_image {X Y:Set} (f:X → Y) (S: Set) (hS: S ⊆ X) : sorry := by sorry

/- Exercise 3.4.2.  State and prove an assertion connecting `image f (preimage f U)` and `U`.
Interestingly, it is not needed for U to be a subset of Y. -/
-- theorem SetTheory.Set.image_of_preimage {X Y:Set} (f:X → Y) (U: Set) : sorry := by sorry

/- Exercise 3.4.2.  State and prove an assertion connecting `preimage f (image f (preimage f U))` and `preimage f U`.
Interestingly, it is not needed for U to be a subset of Y. -/
-- theorem SetTheory.Set.preimage_of_image_of_preimage {X Y:Set} (f:X → Y) (U: Set) : sorry := by sorry

/--
  Exercise 3.4.3.
-/
theorem SetTheory.Set.image_of_inter {X Y:Set} (f:X → Y) (A B: Set) :
    image f (A ∩ B) ⊆ (image f A) ∩ (image f B) := by
  -- [Exercise solution]
  intro y hy
  rw [mem_image] at hy
  obtain ⟨x, hxAB, rfl⟩ := hy
  rw [mem_inter] at hxAB ⊢
  constructor
  · exact mem_image_of_eval f A x hxAB.1
  · exact mem_image_of_eval f B x hxAB.2

theorem SetTheory.Set.image_of_diff {X Y:Set} (f:X → Y) (A B: Set) :
    (image f A) \ (image f B) ⊆ image f (A \ B) := by
  -- [Exercise solution]
  intro y hy
  rw [mem_sdiff, mem_image, mem_image] at hy
  obtain ⟨⟨x, hxA, rfl⟩, hyB⟩ := hy
  rw [mem_image]
  refine ⟨x, ?_, rfl⟩
  rw [mem_sdiff]
  refine ⟨hxA, ?_⟩
  intro hxB
  apply hyB
  exact ⟨x, hxB, rfl⟩

theorem SetTheory.Set.image_of_union {X Y:Set} (f:X → Y) (A B: Set) :
    image f (A ∪ B) = (image f A) ∪ (image f B) := by
  -- [Exercise solution]
  ext y
  rw [mem_union, mem_image, mem_image, mem_image]
  constructor
  · rintro ⟨x, hxAB, rfl⟩
    rw [mem_union] at hxAB
    rcases hxAB with hxA | hxB
    · left; exact ⟨x, hxA, rfl⟩
    · right; exact ⟨x, hxB, rfl⟩
  · rintro (⟨x, hxA, rfl⟩ | ⟨x, hxB, rfl⟩)
    · exact ⟨x, (mem_union x.val A B).mpr (Or.inl hxA), rfl⟩
    · exact ⟨x, (mem_union x.val A B).mpr (Or.inr hxB), rfl⟩

def SetTheory.Set.image_of_inter' : Decidable (∀ X Y:Set, ∀ f:X → Y, ∀ A B: Set, image f (A ∩ B) = (image f A) ∩ (image f B)) := by
  -- [Exercise solution]
  -- The first line of this construction should be either `apply isTrue` or `apply isFalse`
  apply isFalse
  intro h
  specialize h {0, 1} {0} (fun _ ↦ ⟨0, by simp⟩) {0} {1}
  have h0 : (0:Object) ∈ image (fun (_ : ({0, 1}:Set)) ↦ (⟨0, by simp⟩ : ({0}:Set))) {0} ∩
      image (fun (_ : ({0, 1}:Set)) ↦ (⟨0, by simp⟩ : ({0}:Set))) {1} := by
    rw [mem_inter, mem_image, mem_image]
    constructor
    · exact ⟨⟨0, by simp⟩, by simp, rfl⟩
    · exact ⟨⟨1, by simp⟩, by simp, rfl⟩
  rw [← h, mem_image] at h0
  obtain ⟨x, hx, _⟩ := h0
  rw [mem_inter, mem_singleton, mem_singleton] at hx
  have h01 : (0:Object) = 1 := hx.1.symm.trans hx.2
  simp at h01

def SetTheory.Set.image_of_diff' : Decidable (∀ X Y:Set, ∀ f:X → Y, ∀ A B: Set, image f (A \ B) = (image f A) \ (image f B)) := by
  -- [Exercise solution]
  -- The first line of this construction should be either `apply isTrue` or `apply isFalse`
  apply isFalse
  intro h
  specialize h {0, 1} {0} (fun _ ↦ ⟨0, by simp⟩) {0} {1}
  have h0 : (0:Object) ∈ image (fun (_ : ({0, 1}:Set)) ↦ (⟨0, by simp⟩ : ({0}:Set))) ({0} \ {1}) := by
    rw [mem_image]
    refine ⟨⟨0, by simp⟩, ?_, rfl⟩
    rw [mem_sdiff]
    simp
  rw [h, mem_sdiff] at h0
  apply h0.2
  rw [mem_image]
  exact ⟨⟨1, by simp⟩, by simp, rfl⟩

/-- Exercise 3.4.4 -/
theorem SetTheory.Set.preimage_of_inter {X Y:Set} (f:X → Y) (A B: Set) :
    preimage f (A ∩ B) = (preimage f A) ∩ (preimage f B) := by
  -- [Exercise solution]
  ext x
  simp only [mem_preimage', mem_inter]
  constructor
  · rintro ⟨x', rfl, hxA, hxB⟩
    exact ⟨⟨x', rfl, hxA⟩, ⟨x', rfl, hxB⟩⟩
  · rintro ⟨⟨x', rfl, hxA⟩, ⟨x'', hx'', hxB⟩⟩
    have : x' = x'' := Subtype.ext hx''.symm
    subst this
    exact ⟨x', rfl, hxA, hxB⟩

theorem SetTheory.Set.preimage_of_union {X Y:Set} (f:X → Y) (A B: Set) :
    preimage f (A ∪ B) = (preimage f A) ∪ (preimage f B) := by
  -- [Exercise solution]
  ext x
  simp only [mem_preimage', mem_union]
  constructor
  · rintro ⟨x', rfl, hxA | hxB⟩
    · left; exact ⟨x', rfl, hxA⟩
    · right; exact ⟨x', rfl, hxB⟩
  · rintro (⟨x', rfl, hxA⟩ | ⟨x', rfl, hxB⟩)
    · exact ⟨x', rfl, Or.inl hxA⟩
    · exact ⟨x', rfl, Or.inr hxB⟩

theorem SetTheory.Set.preimage_of_diff {X Y:Set} (f:X → Y) (A B: Set) :
    preimage f (A \ B) = (preimage f A) \ (preimage f B)  := by
  -- [Exercise solution]
  ext x
  simp only [mem_preimage', mem_sdiff]
  constructor
  · rintro ⟨x', rfl, hxA, hxB⟩
    refine ⟨⟨x', rfl, hxA⟩, ?_⟩
    rintro ⟨x'', hx'', hxB'⟩
    have : x' = x'' := Subtype.ext hx''.symm
    subst this
    exact hxB hxB'
  · rintro ⟨⟨x', rfl, hxA⟩, hxB⟩
    refine ⟨x', rfl, hxA, ?_⟩
    intro hxB'
    exact hxB ⟨x', rfl, hxB'⟩

/-- Exercise 3.4.5 (image of a preimage) -/
theorem SetTheory.Set.image_preimage_of_surj {X Y:Set} (f:X → Y) :
    (∀ S, S ⊆ Y → image f (preimage f S) = S) ↔ Function.Surjective f := by
  -- [Exercise solution]
  constructor
  · intro h y
    have hS : ({y.val} : Set) ⊆ Y := by
      intro z hz
      rw [mem_singleton] at hz
      rw [hz]
      exact y.property
    have himg := h {y.val} hS
    have hy : y.val ∈ ({y.val} : Set) := by simp
    rw [← himg, mem_image] at hy
    obtain ⟨x, _, hfx⟩ := hy
    exact ⟨x, Subtype.ext hfx⟩
  · intro hsurj S hSY
    ext y
    constructor
    · intro hy
      rw [mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [mem_preimage] at hx
      exact hx
    · intro hy
      have hyY : y ∈ Y := hSY y hy
      obtain ⟨x, hx⟩ := hsurj ⟨y, hyY⟩
      rw [mem_image]
      refine ⟨x, ?_, congrArg Subtype.val hx⟩
      rw [mem_preimage, hx]
      exact hy

/-- Exercise 3.4.5 (preimage of an image) -/
theorem SetTheory.Set.preimage_image_of_inj {X Y:Set} (f:X → Y) :
    (∀ S, S ⊆ X → preimage f (image f S) = S) ↔ Function.Injective f := by
  -- [Exercise solution]
  constructor
  · intro h x₁ x₂ hfx
    have hS : ({x₁.val} : Set) ⊆ X := by
      intro z hz
      rw [mem_singleton] at hz
      rw [hz]
      exact x₁.property
    have hpre := h {x₁.val} hS
    have hx₂ : x₂.val ∈ preimage f (image f {x₁.val}) := by
      rw [mem_preimage, ← hfx]
      exact mem_image_of_eval f {x₁.val} x₁ (by simp)
    rw [hpre, mem_singleton] at hx₂
    exact (Subtype.ext hx₂).symm
  · intro hinj S hSX
    ext x
    constructor
    · intro hx
      rw [mem_preimage'] at hx
      obtain ⟨x', rfl, hfx'⟩ := hx
      rw [mem_image] at hfx'
      obtain ⟨x'', hx'', hfx''⟩ := hfx'
      have hx_eq : x'' = x' := hinj (Subtype.ext hfx'')
      rw [← hx_eq]
      exact hx''
    · intro hx
      have hxX : x ∈ X := hSX x hx
      rw [mem_preimage']
      refine ⟨⟨x, hxX⟩, rfl, ?_⟩
      exact mem_image_of_eval f S ⟨x, hxX⟩ hx

/-- Helper lemma for Exercise 3.4.7. -/
@[simp]
lemma SetTheory.Set.mem_powerset' {S S' : Set} : (S': Object) ∈ S.powerset ↔ S' ⊆ S := by
  simp [mem_powerset]

/-- Another helper lemma for Exercise 3.4.7. -/
lemma SetTheory.Set.mem_union_powerset_replace_iff {S : Set} {P : S.powerset → Object → Prop} {hP : _} {x : Object} :
    x ∈ union (S.powerset.replace (P := P) hP) ↔
    ∃ (S' : S.powerset) (U : Set), P S' U ∧ x ∈ U := by
  grind [union_axiom, replacement_axiom]

/-- Exercise 3.4.7 -/
theorem SetTheory.Set.partial_functions {X Y:Set} :
    ∃ Z:Set, ∀ F:Object, F ∈ Z ↔ ∃ X' Y':Set, X' ⊆ X ∧ Y' ⊆ Y ∧ ∃ f: X' → Y', F = f := by
  -- [Exercise solution]
  let P_Y (X' : Set) : Y.powerset → Object → Prop :=
    fun y' u ↦ ∃ Y' : Set, (Y' : Object) = y'.val ∧ u = ((Y' ^ X' : Set) : Object)
  have hP_Y (X' : Set) : ∀ y' u u', P_Y X' y' u ∧ P_Y X' y' u' → u = u' := by
    rintro y' u u' ⟨⟨Y₁, hY₁, rfl⟩, ⟨Y₂, hY₂, rfl⟩⟩
    have : Y₁ = Y₂ := coe_eq (hY₁.trans hY₂.symm)
    subst this
    rfl
  let U_Y (X' : Set) : Set := union (Y.powerset.replace (P := P_Y X') (hP_Y X'))
  let P_X : X.powerset → Object → Prop :=
    fun x' u ↦ ∃ X' : Set, (X' : Object) = x'.val ∧ u = (U_Y X' : Object)
  have hP_X : ∀ x' u u', P_X x' u ∧ P_X x' u' → u = u' := by
    rintro x' u u' ⟨⟨X₁, hX₁, rfl⟩, ⟨X₂, hX₂, rfl⟩⟩
    have : X₁ = X₂ := coe_eq (hX₁.trans hX₂.symm)
    subst this
    rfl
  use union (X.powerset.replace (P := P_X) hP_X)
  intro F
  rw [mem_union_powerset_replace_iff]
  constructor
  · rintro ⟨x', Ux, ⟨X', hX', hUx⟩, hFUx⟩
    have hUx' : Ux = U_Y X' := coe_eq hUx
    rw [hUx', mem_union_powerset_replace_iff] at hFUx
    obtain ⟨y', Uy, ⟨Y', hY', hUy⟩, hFUy⟩ := hFUx
    have hUy' : Uy = Y' ^ X' := coe_eq hUy
    rw [hUy', powerset_axiom] at hFUy
    obtain ⟨f, rfl⟩ := hFUy
    have hX'sub : X' ⊆ X := by rw [← mem_powerset', hX']; exact x'.property
    have hY'sub : Y' ⊆ Y := by rw [← mem_powerset', hY']; exact y'.property
    exact ⟨X', Y', hX'sub, hY'sub, f, rfl⟩
  · rintro ⟨X', Y', hX'sub, hY'sub, f, rfl⟩
    have hx' : (X' : Object) ∈ X.powerset := mem_powerset'.mpr hX'sub
    have hy' : (Y' : Object) ∈ Y.powerset := mem_powerset'.mpr hY'sub
    refine ⟨⟨X', hx'⟩, U_Y X', ⟨X', rfl, rfl⟩, ?_⟩
    rw [mem_union_powerset_replace_iff]
    refine ⟨⟨Y', hy'⟩, Y' ^ X', ⟨Y', rfl, rfl⟩, ?_⟩
    rw [powerset_axiom]
    exact ⟨f, rfl⟩

/--
  Exercise 3.4.8.  The point of this exercise is to prove it without using the
  pairwise union operation {kw (of := «term_∪_»)}`∪`.
-/
theorem SetTheory.Set.union_pair_exists (X Y:Set) : ∃ Z:Set, ∀ x, x ∈ Z ↔ (x ∈ X ∨ x ∈ Y) := by
  -- [Exercise solution]
  let I : Set := Nat.specify (fun n ↦ (n : ℕ) = 0 ∨ (n : ℕ) = 1)
  let A : I → Set := fun i ↦ by
    classical
    exact if i.val = (0 : Object) then X else Y
  use iUnion I A
  intro x
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    dsimp [A] at hi
    split_ifs at hi with h0
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (hxX | hxY)
    · have h0I : ((0 : Nat) : Object) ∈ I := by
        rw [specification_axiom'']
        refine ⟨(0 : Nat).property, ?_⟩
        left
        exact nat_equiv_coe_of_coe 0
      refine ⟨⟨((0 : Nat) : Object), h0I⟩, ?_⟩
      dsimp [A]
      simp [hxX]
    · have h1I : ((1 : Nat) : Object) ∈ I := by
        rw [specification_axiom'']
        refine ⟨(1 : Nat).property, ?_⟩
        right
        exact nat_equiv_coe_of_coe 1
      refine ⟨⟨((1 : Nat) : Object), h1I⟩, ?_⟩
      dsimp [A]
      have h10 : ((1 : Nat) : Object) ≠ (0 : Object) := by
        simp
      simp [h10, hxY]

/-- Exercise 3.4.9 -/
theorem SetTheory.Set.iInter'_insensitive {I:Set} (β β':I) (A: I → Set) :
    iInter' I β A = iInter' I β' A := by
  -- [Exercise solution]
  ext x
  simp only [iInter', specification_axiom'']
  constructor
  · rintro ⟨_, h⟩
    exact ⟨h β', h⟩
  · rintro ⟨_, h⟩
    exact ⟨h β, h⟩

/-- Exercise 3.4.10 (union over a union of index sets) -/
theorem SetTheory.Set.union_iUnion {I J:Set} (A: (I ∪ J:Set) → Set) :
    iUnion I (fun α ↦ A ⟨ α.val, by simp [α.property]⟩)
    ∪ iUnion J (fun α ↦ A ⟨ α.val, by simp [α.property]⟩)
    = iUnion (I ∪ J) A := by
  -- [Exercise solution]
  ext x
  rw [mem_union, mem_iUnion, mem_iUnion, mem_iUnion]
  constructor
  · rintro (⟨α, hα⟩ | ⟨α, hα⟩)
    · exact ⟨⟨α.val, by simp [α.property]⟩, hα⟩
    · exact ⟨⟨α.val, by simp [α.property]⟩, hα⟩
  · rintro ⟨α, hα⟩
    have hIJ : α.val ∈ I ∨ α.val ∈ J := (mem_union α.val I J).mp α.property
    rcases hIJ with hI | hJ
    · left; exact ⟨⟨α.val, hI⟩, hα⟩
    · right; exact ⟨⟨α.val, hJ⟩, hα⟩

/-- Exercise 3.4.10 (a union of nonempty index sets is nonempty) -/
theorem SetTheory.Set.union_of_nonempty {I J:Set} (hI: I ≠ ∅) (hJ: J ≠ ∅) : I ∪ J ≠ ∅ := by
  -- [Exercise solution]
  let _ := hJ
  obtain ⟨x, hx⟩ := nonempty_def hI
  apply nonempty_of_inhabited (x := x)
  rw [mem_union]
  exact Or.inl hx

/-- Exercise 3.4.10 (intersection over a union of index sets) -/
theorem SetTheory.Set.inter_iInter {I J:Set} (hI: I ≠ ∅) (hJ: J ≠ ∅) (A: (I ∪ J:Set) → Set) :
    iInter I hI (fun α ↦ A ⟨ α.val, by simp [α.property]⟩)
    ∩ iInter J hJ (fun α ↦ A ⟨ α.val, by simp [α.property]⟩)
    = iInter (I ∪ J) (union_of_nonempty hI hJ) A := by
  -- [Exercise solution]
  ext x
  rw [mem_inter, mem_iInter, mem_iInter, mem_iInter]
  constructor
  · rintro ⟨h1, h2⟩ α
    have hIJ : α.val ∈ I ∨ α.val ∈ J := (mem_union α.val I J).mp α.property
    rcases hIJ with hI' | hJ'
    · exact h1 ⟨α.val, hI'⟩
    · exact h2 ⟨α.val, hJ'⟩
  · intro h
    constructor
    · intro α
      exact h ⟨α.val, by simp [α.property]⟩
    · intro α
      exact h ⟨α.val, by simp [α.property]⟩

/-- Exercise 3.4.11 (complement of a union) -/
theorem SetTheory.Set.compl_iUnion {X I: Set} (hI: I ≠ ∅) (A: I → Set) :
    X \ iUnion I A = iInter I hI (fun α ↦ X \ A α) := by
  -- [Exercise solution]
  ext x
  rw [mem_sdiff, mem_iUnion, mem_iInter]
  constructor
  · rintro ⟨hxX, hnot⟩ α
    rw [mem_sdiff]
    refine ⟨hxX, ?_⟩
    intro hxA
    exact hnot ⟨α, hxA⟩
  · intro h
    have hxX : x ∈ X := ((mem_sdiff x X (A (nonempty_choose hI))).mp (h (nonempty_choose hI))).1
    refine ⟨hxX, ?_⟩
    rintro ⟨α, hxA'⟩
    have hα := h α
    rw [mem_sdiff] at hα
    exact hα.2 hxA'

/-- Exercise 3.4.11 (complement of an intersection) -/
theorem SetTheory.Set.compl_iInter {X I: Set} (hI: I ≠ ∅) (A: I → Set) :
    X \ iInter I hI A = iUnion I (fun α ↦ X \ A α) := by
  -- [Exercise solution]
  ext x
  rw [mem_sdiff, mem_iInter, mem_iUnion]
  constructor
  · rintro ⟨hxX, hnot⟩
    rw [not_forall] at hnot
    obtain ⟨α, hxA⟩ := hnot
    refine ⟨α, ?_⟩
    rw [mem_sdiff]
    exact ⟨hxX, hxA⟩
  · rintro ⟨α, hx⟩
    rw [mem_sdiff] at hx
    refine ⟨hx.1, ?_⟩
    intro h
    exact hx.2 (h α)

end Chapter3
