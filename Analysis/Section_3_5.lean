import Mathlib.Tactic
import Analysis.Section_3_1
import Analysis.Section_3_2
import Analysis.Section_3_4

/-!
# Analysis I, Section 3.5: Cartesian products

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Ordered pairs and n-tuples.
- Cartesian products and n-fold products.
- Finite choice.
- Connections with Mathlib counterparts such as {name}`Set.pi` and {name}`Set.prod`.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter3

export SetTheory (Set Object nat)

variable [SetTheory]

open SetTheory.Set

/-- Definition 3.5.1 (Ordered pair).  One could also have used {lean}`Object × Object` to
define {name}`OrderedPair` here. -/
@[ext]
structure OrderedPair where
  fst: Object
  snd: Object

#check OrderedPair.ext

/-- Definition 3.5.1 (Ordered pair) -/
@[simp]
theorem OrderedPair.eq (x y x' y' : Object) :
    (⟨ x, y ⟩ : OrderedPair) = (⟨ x', y' ⟩ : OrderedPair) ↔ x = x' ∧ y = y' := by aesop

/-- Helper lemma for Exercise 3.5.1 -/
lemma SetTheory.Set.pair_eq_singleton_iff {a b c: Object} : {a, b} = ({c}: Set) ↔
    a = c ∧ b = c := by
  -- [Exercise solution]
  constructor
  · intro h
    have ha : a ∈ ({c}:Set) := by rw [← h]; simp
    have hb : b ∈ ({c}:Set) := by rw [← h]; simp
    simp only [mem_singleton] at ha hb
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb, pair_self]

/-- Exercise 3.5.1, first part -/
def OrderedPair.toObject : OrderedPair ↪ Object where
  toFun p := ({ (({p.fst}:Set):Object), (({p.fst, p.snd}:Set):Object) }:Set)
  inj' := by
    -- [Exercise solution]
    intro p q h
    dsimp at h
    rw [coe_eq_iff] at h
    rcases pair_eq_pair h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [coe_eq_iff] at h1 h2
      have hfst : p.fst = q.fst := by
        have : p.fst ∈ ({q.fst}:Set) := by rw [← h1]; simp
        simpa using this
      rw [hfst] at h2
      rcases pair_eq_pair h2 with ⟨_, hsnd⟩ | ⟨h3, h4⟩
      · exact OrderedPair.ext hfst hsnd
      · have hsnd : p.snd = q.snd := by rw [h4, h3]
        exact OrderedPair.ext hfst hsnd
    · rw [coe_eq_iff] at h1 h2
      have hq : q.fst = p.fst ∧ q.snd = p.fst := (pair_eq_singleton_iff.mp h1.symm)
      have hp : p.fst = q.fst ∧ p.snd = q.fst := (pair_eq_singleton_iff.mp h2)
      exact OrderedPair.ext hp.1 (hp.2.trans (hp.1.symm.trans hq.2.symm))

instance OrderedPair.inst_coeObject : Coe OrderedPair Object where
  coe := toObject

/--
  A technical operation, turning a object $`x` and a set $`Y` to a set $`{x} × Y`, needed to define
  the full Cartesian product
-/
abbrev SetTheory.Set.slice (x:Object) (Y:Set) : Set :=
  Y.replace (P := fun y z ↦ z = (⟨x, y⟩:OrderedPair)) (by grind)

@[simp]
theorem SetTheory.Set.mem_slice (x z:Object) (Y:Set) :
    z ∈ (SetTheory.Set.slice x Y) ↔ ∃ y:Y, z = (⟨x, y⟩:OrderedPair) := replacement_axiom _ _

/-- Definition 3.5.4 (Cartesian product) -/
abbrev SetTheory.Set.cartesian (X Y:Set) : Set :=
  union (X.replace (P := fun x z ↦ z = slice x Y) (by intro _ _ _ ⟨h1, h2⟩; exact h1.trans h2.symm))

/-- This instance enables the ×ˢ notation for Cartesian product. -/
instance SetTheory.Set.inst_SProd : SProd Set Set Set where
  sprod := cartesian

example (X Y:Set) : X ×ˢ Y = SetTheory.Set.cartesian X Y := rfl

@[simp]
theorem SetTheory.Set.mem_cartesian (z:Object) (X Y:Set) :
    z ∈ X ×ˢ Y ↔ ∃ x:X, ∃ y:Y, z = (⟨x, y⟩:OrderedPair) := by
  simp only [SProd.sprod, union_axiom]; constructor
  . intro ⟨ S, hz, hS ⟩; rw [replacement_axiom] at hS; obtain ⟨ x, hx ⟩ := hS
    use x; simp_all
  rintro ⟨ x, y, rfl ⟩; use slice x Y; refine ⟨ by simp, ?_ ⟩
  rw [replacement_axiom]; use x

noncomputable abbrev SetTheory.Set.fst {X Y:Set} (z:X ×ˢ Y) : X :=
  ((mem_cartesian _ _ _).mp z.property).choose

noncomputable abbrev SetTheory.Set.snd {X Y:Set} (z:X ×ˢ Y) : Y :=
  (exists_comm.mp ((mem_cartesian _ _ _).mp z.property)).choose

theorem SetTheory.Set.pair_eq_fst_snd {X Y:Set} (z:X ×ˢ Y) :
    z.val = (⟨ fst z, snd z ⟩:OrderedPair) := by
  have := (mem_cartesian _ _ _).mp z.property
  obtain ⟨ y, hy: z.val = (⟨ fst z, y ⟩:OrderedPair)⟩ := this.choose_spec
  obtain ⟨ x, hx: z.val = (⟨ x, snd z ⟩:OrderedPair)⟩ := (exists_comm.mp this).choose_spec
  simp_all [EmbeddingLike.apply_eq_iff_eq]

/-- This equips an {name}`OrderedPair` with proofs that $`x ∈ X` and $`y ∈ Y`. -/
def SetTheory.Set.mk_cartesian {X Y:Set} (x:X) (y:Y) : X ×ˢ Y :=
  ⟨(⟨ x, y ⟩:OrderedPair), by simp⟩

@[simp]
theorem SetTheory.Set.fst_of_mk_cartesian {X Y:Set} (x:X) (y:Y) :
    fst (mk_cartesian x y) = x := by
  let z := mk_cartesian x y; have := (mem_cartesian _ _ _).mp z.property
  obtain ⟨ y', hy: z.val = (⟨ fst z, y' ⟩:OrderedPair) ⟩ := this.choose_spec
  simp [z, mk_cartesian, Subtype.val_inj] at *; rw [←hy.1]

@[simp]
theorem SetTheory.Set.snd_of_mk_cartesian {X Y:Set} (x:X) (y:Y) :
    snd (mk_cartesian x y) = y := by
  let z := mk_cartesian x y; have := (mem_cartesian _ _ _).mp z.property
  obtain ⟨ x', hx: z.val = (⟨ x', snd z ⟩:OrderedPair) ⟩ := (exists_comm.mp this).choose_spec
  simp [z, mk_cartesian, Subtype.val_inj] at *; rw [←hx.2]

@[simp]
theorem SetTheory.Set.mk_cartesian_fst_snd_eq {X Y: Set} (z: X ×ˢ Y) :
    (mk_cartesian (fst z) (snd z)) = z := by
  rw [mk_cartesian, Subtype.mk.injEq, pair_eq_fst_snd]

/--
  {given -show}`x : X, y : Y`
  Connections with the Mathlib set product, which consists of Lean pairs like {lean}`(x, y)`
  equipped with a proof that {name}`x` is in the left set, and {name}`y` is in the right set.
  Lean pairs like {lean}`(x, y)` are similar to our {name}`OrderedPair`, but more general.
-/
noncomputable abbrev SetTheory.Set.prod_equiv_prod (X Y:Set) :
    ((X ×ˢ Y):_root_.Set Object) ≃ (X:_root_.Set Object) ×ˢ (Y:_root_.Set Object) where
  toFun z := ⟨(fst z, snd z), by simp⟩
  invFun z := mk_cartesian ⟨z.val.1, z.prop.1⟩ ⟨z.val.2, z.prop.2⟩
  left_inv _ := by simp
  right_inv _ := by simp

/-- Example 3.5.5 -/
example : ({1, 2}: Set) ×ˢ ({3, 4, 5}: Set) = ({
  ((mk_cartesian (1: Nat) (3: Nat)): Object),
  ((mk_cartesian (1: Nat) (4: Nat)): Object),
  ((mk_cartesian (1: Nat) (5: Nat)): Object),
  ((mk_cartesian (2: Nat) (3: Nat)): Object),
  ((mk_cartesian (2: Nat) (4: Nat)): Object),
  ((mk_cartesian (2: Nat) (5: Nat)): Object)
}: Set) := by ext; aesop

/-- Example 3.5.5 / Exercise 3.6.5. There is a bijection between {lean}`X ×ˢ Y` and {lean}`Y ×ˢ X`. -/
noncomputable abbrev SetTheory.Set.prod_commutator (X Y:Set) : X ×ˢ Y ≃ Y ×ˢ X where
  -- [Exercise solution]
  toFun p := mk_cartesian (snd p) (fst p)
  invFun p := mk_cartesian (snd p) (fst p)
  left_inv p := by simp
  right_inv p := by simp

/-- Example 3.5.5. A function of two variables can be thought of as a function of a pair. -/
noncomputable abbrev SetTheory.Set.curry_equiv {X Y Z:Set} : (X → Y → Z) ≃ (X ×ˢ Y → Z) where
  toFun f z := f (fst z) (snd z)
  invFun f x y := f (mk_cartesian x y)
  left_inv _ := by ext; simp
  right_inv _ := by simp

/-- Definition 3.5.6.  The indexing set {name}`I` plays the role of $`{ i : 1 ≤ i ≤ n }` in the text.
    See Exercise 3.5.10 below for some connections between this concept and the preceding notion
    of Cartesian product and ordered pair.  -/
abbrev SetTheory.Set.tuple {I:Set} {X: I → Set} (x: ∀ i, X i) : Object :=
  ((fun i ↦ ⟨ x i, by rw [mem_iUnion]; use i; exact (x i).property ⟩):I → iUnion I X)

/-- Definition 3.5.6 (indexed product) -/
abbrev SetTheory.Set.iProd {I: Set} (X: I → Set) : Set :=
  ((iUnion I X)^I).specify (fun t ↦ ∃ x : ∀ i, X i, t = tuple x)

/-- Definition 3.5.6 (membership in an indexed product) -/
theorem SetTheory.Set.mem_iProd {I: Set} {X: I → Set} (t:Object) :
    t ∈ iProd X ↔ ∃ x: ∀ i, X i, t = tuple x := by
  simp only [iProd, specification_axiom'']; constructor
  . intro ⟨ ht, x, h ⟩; use x
  intro ⟨ x, hx ⟩
  have h : t ∈ (I.iUnion X)^I := by simp [hx]
  use h, x

theorem SetTheory.Set.tuple_mem_iProd {I: Set} {X: I → Set} (x: ∀ i, X i) :
    tuple x ∈ iProd X := by rw [mem_iProd]; use x

@[simp]
theorem SetTheory.Set.tuple_inj {I:Set} {X: I → Set} (x y: ∀ i, X i) :
    tuple x = tuple y ↔ x = y := by
  -- [Exercise solution]
  constructor
  · intro h
    rw [coe_of_fun_inj] at h
    ext i
    have hi := congrFun h i
    simp only [Subtype.ext_iff] at hi
    exact hi
  · rintro rfl
    rfl

/-- Example 3.5.8. There is a bijection between {lean}`(X ×ˢ Y) ×ˢ Z` and {lean}`X ×ˢ (Y ×ˢ Z)`. -/
noncomputable abbrev SetTheory.Set.prod_associator (X Y Z:Set) : (X ×ˢ Y) ×ˢ Z ≃ X ×ˢ (Y ×ˢ Z) where
  toFun p := mk_cartesian (fst (fst p)) (mk_cartesian (snd (fst p)) (snd p))
  invFun p := mk_cartesian (mk_cartesian (fst p) (fst (snd p))) (snd (snd p))
  left_inv _ := by simp
  right_inv _ := by simp

/--
  Example 3.5.10 (a). I suspect most of the equivalences will require classical reasoning and only be
  defined non-computably, but would be happy to learn of counterexamples.
-/
noncomputable abbrev SetTheory.Set.singleton_iProd_equiv (i:Object) (X:Set) :
    iProd (fun _:({i}:Set) ↦ X) ≃ X where
  -- [Exercise solution]
  toFun t := ((mem_iProd _).mp t.property).choose ⟨i, by simp⟩
  invFun x := ⟨tuple (fun _ ↦ x), tuple_mem_iProd _⟩
  left_inv t := by
    have h := (mem_iProd _).mp t.property
    apply Subtype.ext
    rw [h.choose_spec, tuple_inj]
    ext j
    have hj : j = ⟨i, by simp⟩ := Subtype.ext ((mem_singleton _ _).mp j.property)
    rw [hj]
  right_inv x := by
    dsimp
    generalize_proofs h _
    have hx := (tuple_inj _ _).mp h.choose_spec
    exact (congrFun hx ⟨i, by simp⟩).symm

/-- Example 3.5.10 (b) -/
abbrev SetTheory.Set.empty_iProd_equiv (X: (∅:Set) → Set) : iProd X ≃ Unit where
  -- [Exercise solution]
  toFun _ := ()
  invFun _ := ⟨tuple (fun i ↦ False.elim (not_mem_empty i.val i.property)), tuple_mem_iProd _⟩
  left_inv t := by
    obtain ⟨x, hx⟩ := (mem_iProd _).mp t.property
    apply Subtype.ext
    rw [hx, tuple_inj]
    ext i
    exact False.elim (not_mem_empty i.val i.property)
  right_inv u := by cases u; rfl

/-- Example 3.5.10 (c) -/
noncomputable abbrev SetTheory.Set.iProd_of_const_equiv (I:Set) (X: Set) :
    iProd (fun _:I ↦ X) ≃ (I → X) where
  -- [Exercise solution]
  toFun t := ((mem_iProd _).mp t.property).choose
  invFun f := ⟨tuple f, tuple_mem_iProd f⟩
  left_inv t := by
    apply Subtype.ext
    exact ((mem_iProd _).mp t.property).choose_spec.symm
  right_inv f := by
    dsimp
    generalize_proofs h
    exact ((tuple_inj _ _).mp h.choose_spec).symm

open Classical in
/-- Example 3.5.10 (d) -/
noncomputable abbrev SetTheory.Set.iProd_equiv_prod (X: ({0,1}:Set) → Set) :
    iProd X ≃ (X ⟨ 0, by simp ⟩) ×ˢ (X ⟨ 1, by simp ⟩) where
  -- [Exercise solution]
  toFun t :=
    let x := ((mem_iProd _).mp t.property).choose
    mk_cartesian (x ⟨0, by simp⟩) (x ⟨1, by simp⟩)
  invFun p :=
    ⟨tuple (fun i ↦
      if h0 : i.val = 0 then
        ⟨(fst p).val, by rw [show i = ⟨0, by simp⟩ from Subtype.ext h0]; exact (fst p).property⟩
      else
        ⟨(snd p).val, by
          have h1 : i.val = 1 := ((mem_pair _ _ _).mp i.property).resolve_left h0
          rw [show i = ⟨1, by simp⟩ from Subtype.ext h1]; exact (snd p).property⟩),
      tuple_mem_iProd _⟩
  left_inv t := by
    have h := (mem_iProd _).mp t.property
    apply Subtype.ext
    rw [h.choose_spec, tuple_inj]
    ext i
    dsimp
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte, fst_of_mk_cartesian]
      exact congrArg (fun j ↦ (h.choose j).val) (Subtype.ext h0).symm
    · simp only [h0, ↓reduceDIte, snd_of_mk_cartesian]
      have h1 : i.val = 1 := ((mem_pair _ _ _).mp i.property).resolve_left h0
      exact congrArg (fun j ↦ (h.choose j).val) (Subtype.ext h1).symm
  right_inv p := by
    dsimp
    generalize_proofs _ _ _ _ h
    have hx := (tuple_inj _ _).mp h.choose_spec
    have hx0 : h.choose ⟨0, by simp⟩ = fst p := by
      rw [← congrFun hx ⟨0, by simp⟩]
      simp
    have hx1 : h.choose ⟨1, by simp⟩ = snd p := by
      rw [← congrFun hx ⟨1, by simp⟩]
      simp
    rw [hx0, hx1, mk_cartesian_fst_snd_eq]

open Classical in
/-- Example 3.5.10 (e) -/
noncomputable abbrev SetTheory.Set.iProd_equiv_prod_triple (X: ({0,1,2}:Set) → Set) :
    iProd X ≃ (X ⟨ 0, by simp ⟩) ×ˢ (X ⟨ 1, by simp ⟩) ×ˢ (X ⟨ 2, by simp ⟩) where
  -- [Exercise solution]
  toFun t :=
    let x := ((mem_iProd _).mp t.property).choose
    mk_cartesian (x ⟨0, by simp⟩) (mk_cartesian (x ⟨1, by simp⟩) (x ⟨2, by simp⟩))
  invFun p :=
    ⟨tuple (fun i ↦
      if h0 : i.val = 0 then
        ⟨(fst p).val, by rw [show i = ⟨0, by simp⟩ from Subtype.ext h0]; exact (fst p).property⟩
      else if h1 : i.val = 1 then
        ⟨(fst (snd p)).val, by rw [show i = ⟨1, by simp⟩ from Subtype.ext h1]; exact (fst (snd p)).property⟩
      else
        ⟨(snd (snd p)).val, by
          have hi := (mem_triple _ _ _ _).mp i.property
          have h2 : i.val = 2 := by tauto
          rw [show i = ⟨2, by simp⟩ from Subtype.ext h2]; exact (snd (snd p)).property⟩),
      tuple_mem_iProd _⟩
  left_inv t := by
    have h := (mem_iProd _).mp t.property
    apply Subtype.ext
    rw [h.choose_spec, tuple_inj]
    ext i
    dsimp
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte, fst_of_mk_cartesian]
      exact congrArg (fun j ↦ (h.choose j).val) (Subtype.ext h0).symm
    · by_cases h1 : i.val = 1
      · simp [h1]
        have hi : i = ⟨1, by simp⟩ := Subtype.ext h1
        exact congrArg (fun j ↦ (h.choose j).val) hi.symm
      · simp only [h0, h1, ↓reduceDIte, snd_of_mk_cartesian]
        have hi_mem := (mem_triple _ _ _ _).mp i.property
        have h2 : i.val = 2 := by tauto
        have hi : i = ⟨2, by simp⟩ := Subtype.ext h2
        exact congrArg (fun j ↦ (h.choose j).val) hi.symm
  right_inv p := by
    dsimp
    generalize_proofs _ _ _ _ _ _ h
    have hx := (tuple_inj _ _).mp h.choose_spec
    have hx0 : h.choose ⟨0, by simp⟩ = fst p := by
      rw [← congrFun hx ⟨0, by simp⟩]
      simp
    have hx1 : h.choose ⟨1, by simp⟩ = fst (snd p) := by
      rw [← congrFun hx ⟨1, by simp⟩]
      simp
    have hx2 : h.choose ⟨2, by simp⟩ = snd (snd p) := by
      rw [← congrFun hx ⟨2, by simp⟩]
      simp
    rw [hx0, hx1, hx2, mk_cartesian_fst_snd_eq, mk_cartesian_fst_snd_eq]

/-- Connections with Mathlib's {name}`Set.pi` -/
noncomputable abbrev SetTheory.Set.iProd_equiv_pi (I:Set) (X: I → Set) :
    iProd X ≃ Set.pi .univ (fun i:I ↦ ((X i):_root_.Set Object)) where
  toFun t := ⟨fun i ↦ ((mem_iProd _).mp t.property).choose i, by simp⟩
  invFun x :=
    ⟨tuple fun i ↦ ⟨x.val i, by have := x.property i; simpa⟩, by apply tuple_mem_iProd⟩
  left_inv t := by ext; rw [((mem_iProd _).mp t.property).choose_spec, tuple_inj]
  right_inv x := by
    ext; dsimp
    generalize_proofs _ h
    rw [←(tuple_inj _ _).mp h.choose_spec]


/-
remark: there are also additional relations between these equivalences, but this begins to drift
into the field of higher order category theory, which we will not pursue here.
-/

/--
  Here we set up some an analogue of Mathlib {lean}`Fin n` types within the Chapter 3 Set Theory,
  with rudimentary API.
-/
abbrev SetTheory.Set.Fin (n:ℕ) : Set := nat.specify (fun m ↦ (m:ℕ) < n)

theorem SetTheory.Set.mem_Fin (n:ℕ) (x:Object) : x ∈ Fin n ↔ ∃ m, m < n ∧ x = m := by
  rw [specification_axiom'']; constructor
  . intro ⟨ h1, h2 ⟩; use ↑(⟨ x, h1 ⟩:nat); simp [h2]
  intro ⟨ m, hm, h ⟩
  use (by rw [h, ←Object.ofnat_eq]; exact (m:nat).property)
  grind [Object.ofnat_eq''']

abbrev SetTheory.Set.Fin_mk (n m:ℕ) (h: m < n): Fin n := ⟨ m, by rw [mem_Fin]; use m ⟩

theorem SetTheory.Set.mem_Fin' {n:ℕ} (x:Fin n) : ∃ m, ∃ h : m < n, x = Fin_mk n m h := by
  obtain ⟨m, hm, this⟩ := (mem_Fin _ _).mp x.property; use m, hm
  simp [Fin_mk, ←Subtype.val_inj, this]

@[coe]
noncomputable abbrev SetTheory.Set.Fin.toNat {n:ℕ} (i: Fin n) : ℕ := (mem_Fin' i).choose

noncomputable instance SetTheory.Set.Fin.inst_coeNat {n:ℕ} : CoeOut (Fin n) ℕ where
  coe := toNat

theorem SetTheory.Set.Fin.toNat_spec {n:ℕ} (i: Fin n) :
    ∃ h : i < n, i = Fin_mk n i h := (mem_Fin' i).choose_spec

theorem SetTheory.Set.Fin.toNat_lt {n:ℕ} (i: Fin n) : i < n := (toNat_spec i).choose

@[simp]
theorem SetTheory.Set.Fin.coe_toNat {n:ℕ} (i: Fin n) : ((i:ℕ):Object) = (i:Object) := by
  set j := (i:ℕ); obtain ⟨ h, h':i = Fin_mk n j h ⟩ := toNat_spec i; rw [h']

@[simp low]
lemma SetTheory.Set.Fin.coe_inj {n:ℕ} {i j: Fin n} : i = j ↔ (i:ℕ) = (j:ℕ) := by
  constructor
  · simp_all
  obtain ⟨_, hi⟩ := toNat_spec i
  obtain ⟨_, hj⟩ := toNat_spec j
  grind

@[simp]
theorem SetTheory.Set.Fin.coe_eq_iff {n:ℕ} (i: Fin n) {j:ℕ} : (i:Object) = (j:Object) ↔ i = j := by
  constructor
  · intro h
    rw [Subtype.coe_eq_iff] at h
    obtain ⟨_, rfl⟩ := h
    simp [←Object.natCast_inj]
  aesop

@[simp]
theorem SetTheory.Set.Fin.coe_eq_iff' {n m:ℕ} (i: Fin n) (hi : ↑i ∈ Fin m) : ((⟨i, hi⟩ : Fin m):ℕ) = (i:ℕ) := by
  obtain ⟨val, property⟩ := i
  simp only [toNat, Subtype.mk.injEq, exists_prop]
  generalize_proofs h1 h2
  suffices : (h1.choose: Object) = h2.choose
  · aesop
  have := h1.choose_spec
  have := h2.choose_spec
  grind

@[simp]
theorem SetTheory.Set.Fin.toNat_mk {n:ℕ} (m:ℕ) (h: m < n) : (Fin_mk n m h : ℕ) = m := by
  have := coe_toNat (Fin_mk n m h)
  rwa [Object.natCast_inj] at this

abbrev SetTheory.Set.Fin_embed (n N:ℕ) (h: n ≤ N) (i: Fin n) : Fin N := ⟨ i.val, by
  have := i.property; rw [mem_Fin] at *; grind
⟩

/-- Connections with Mathlib's {lean}`Fin n` -/
noncomputable abbrev SetTheory.Set.Fin.Fin_equiv_Fin (n:ℕ) : Fin n ≃ _root_.Fin n where
  toFun m := _root_.Fin.mk m (toNat_lt m)
  invFun m := Fin_mk n m.val m.isLt
  left_inv m := (toNat_spec m).2.symm
  right_inv m := by simp

/-- Lemma 3.5.11 (finite choice) -/
theorem SetTheory.Set.finite_choice {n:ℕ} {X: Fin n → Set} (h: ∀ i, X i ≠ ∅) : iProd X ≠ ∅ := by
  -- This proof broadly follows the one in the text
  -- (although it is more convenient to induct from 0 rather than 1)
  induction n with
  | zero =>
    have : Fin 0 = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      grind [specification_axiom'']
    have empty (i:Fin 0) : X i := False.elim (by rw [this] at i; exact not_mem_empty i i.property)
    apply nonempty_of_inhabited (x := tuple empty); rw [mem_iProd]; use empty
  | succ n hn =>
    set X' : Fin n → Set := fun i ↦ X (Fin_embed n (n+1) (by linarith) i)
    have hX' (i: Fin n) : X' i ≠ ∅ := h _
    obtain ⟨x'_obj, hx'⟩ := nonempty_def (hn hX')
    rw [mem_iProd] at hx'; obtain ⟨ x', rfl ⟩ := hx'
    set last : Fin (n+1) := Fin_mk (n+1) n (by linarith)
    obtain ⟨a, ha⟩ := nonempty_def (h last)
    have x : ∀ i, X i := fun i =>
      if h : i = n then
        have : i = last := by ext; simpa [←Fin.coe_toNat, last]
        ⟨a, by grind⟩
      else
        have : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Fin.toNat_lt i)) h
        let i' := Fin_mk n i this
        have : X i = X' i' := by simp [X', i', Fin_embed]
        ⟨x' i', by grind⟩
    exact nonempty_of_inhabited (tuple_mem_iProd x)

/-- Exercise 3.5.1, second part (requires axiom of regularity) -/
abbrev OrderedPair.toObject' : OrderedPair ↪ Object where
  toFun p := ({ p.fst, (({p.fst, p.snd}:Set):Object) }:Set)
  inj' := by
    -- [Exercise solution]
    intro p q h
    dsimp at h
    rw [coe_eq_iff] at h
    rcases pair_eq_pair h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [coe_eq_iff] at h2
      rw [h1] at h2
      rcases pair_eq_pair h2 with ⟨_, hsnd⟩ | ⟨h3, h4⟩
      · exact OrderedPair.ext h1 hsnd
      · exact OrderedPair.ext h1 (h4.trans h3)
    · exfalso
      have hp : (({q.fst, q.snd}:Set):Object) ∈ ({p.fst, p.snd}:Set) := by
        rw [← h1]; simp
      have hq : (({p.fst, p.snd}:Set):Object) ∈ ({q.fst, q.snd}:Set) := by
        rw [h2]; simp
      rcases not_mem_mem ({p.fst, p.snd}:Set) ({q.fst, q.snd}:Set) with hnot | hnot
      · exact hnot hq
      · exact hnot hp

/-- An alternate definition of a tuple, used in Exercise 3.5.2 -/
structure SetTheory.Set.Tuple (n:ℕ) where
  X: Set
  x: Fin n → X
  surj: Function.Surjective x

/--
  Custom extensionality lemma for Exercise 3.5.2.
  Placing {attr}`@[ext]` on the structure would generate a lemma requiring proof of {lit}`t.x = t'.x`,
  but these functions have different types when {lean}`t.X ≠ t'.X`. This lemma handles that part.
-/
@[ext]
lemma SetTheory.Set.Tuple.ext {n:ℕ} {t t':Tuple n}
    (hX : t.X = t'.X)
    (hx : ∀ n : Fin n, ((t.x n):Object) = ((t'.x n):Object)) :
    t = t' := by
  have ⟨_, _, _⟩ := t; have ⟨_, _, _⟩ := t'; subst hX; congr; ext; grind

/-- Exercise 3.5.2 -/
theorem SetTheory.Set.Tuple.eq {n:ℕ} (t t':Tuple n) :
    t = t' ↔ ∀ n : Fin n, ((t.x n):Object) = ((t'.x n):Object) := by
  -- [Exercise solution]
  constructor
  · rintro rfl _
    rfl
  · intro hx
    have hX : t.X = t'.X := by
      ext y
      constructor
      · intro hy
        obtain ⟨i, hi⟩ := t.surj ⟨y, hy⟩
        have hyi : y = (t.x i : Object) := congrArg Subtype.val hi.symm
        rw [hyi, hx i]
        exact (t'.x i).property
      · intro hy
        obtain ⟨i, hi⟩ := t'.surj ⟨y, hy⟩
        have hyi : y = (t'.x i : Object) := congrArg Subtype.val hi.symm
        rw [hyi, ← hx i]
        exact (t.x i).property
    exact Tuple.ext hX hx

noncomputable abbrev SetTheory.Set.iProd_equiv_tuples (n:ℕ) (X: Fin n → Set) :
    iProd X ≃ { t:Tuple n // ∀ i, (t.x i:Object) ∈ X i } where
  -- [Exercise solution]
  toFun p :=
    let x := ((mem_iProd _).mp p.property).choose
    let S : Set := (iUnion (Fin n) X).specify (fun y ↦ ∃ i : Fin n, (x i).val = y.val)
    let t : Tuple n := {
      X := S
      x := fun i ↦ ⟨(x i).val, by
        rw [specification_axiom'']
        refine ⟨?_, i, rfl⟩
        rw [mem_iUnion]
        exact ⟨i, (x i).property⟩⟩
      surj := by
        intro ⟨y, hy⟩
        rw [specification_axiom''] at hy
        obtain ⟨_, i, hi⟩ := hy
        exact ⟨i, Subtype.ext hi⟩
    }
    ⟨t, fun i ↦ (x i).property⟩
  invFun t := ⟨tuple (fun i ↦ ⟨(t.val.x i).val, t.property i⟩), tuple_mem_iProd _⟩
  left_inv p := by
    have h := (mem_iProd _).mp p.property
    apply Subtype.ext
    rw [h.choose_spec]
  right_inv t := by
    apply Subtype.ext
    dsimp
    rw [Tuple.eq]
    intro i
    generalize_proofs _ h _ _
    have hx := (tuple_inj _ _).mp h.choose_spec
    exact congrArg Subtype.val (congrFun hx i).symm

/--
  Exercise 3.5.3. The spirit here is to avoid direct rewrites (which make all of these claims
  trivial), and instead use {name}`OrderedPair.eq` or {name}`SetTheory.Set.tuple_inj`
-/
theorem OrderedPair.refl (p: OrderedPair) : p = p := by
  -- [Exercise solution]
  obtain ⟨x, y⟩ := p
  rw [OrderedPair.eq]
  exact ⟨rfl, rfl⟩

theorem OrderedPair.symm (p q: OrderedPair) : p = q ↔ q = p := by
  -- [Exercise solution]
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [OrderedPair.eq]
  tauto

theorem OrderedPair.trans {p q r: OrderedPair} (hpq: p=q) (hqr: q=r) : p=r := by
  -- [Exercise solution]
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  obtain ⟨x'', y''⟩ := r
  rw [OrderedPair.eq] at hpq hqr ⊢
  exact ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩

theorem SetTheory.Set.tuple_refl {I:Set} {X: I → Set} (a: ∀ i, X i) :
    tuple a = tuple a := by
  -- [Exercise solution]
  rw [tuple_inj]

theorem SetTheory.Set.tuple_symm {I:Set} {X: I → Set} (a b: ∀ i, X i) :
    tuple a = tuple b ↔ tuple b = tuple a := by
  -- [Exercise solution]
  simp only [tuple_inj]
  exact eq_comm

theorem SetTheory.Set.tuple_trans {I:Set} {X: I → Set} {a b c: ∀ i, X i}
  (hab: tuple a = tuple b) (hbc : tuple b = tuple c) :
    tuple a = tuple c := by
  -- [Exercise solution]
  rw [tuple_inj] at hab hbc ⊢
  exact hab.trans hbc

/-- Exercise 3.5.4 (a) -/
theorem SetTheory.Set.prod_union (A B C:Set) : A ×ˢ (B ∪ C) = (A ×ˢ B) ∪ (A ×ˢ C) := by
  -- [Exercise solution]
  ext z
  simp only [mem_union, mem_cartesian]
  constructor
  · rintro ⟨x, y, rfl⟩
    rcases (mem_union _ _ _).mp y.property with hyB | hyC
    · left; exact ⟨x, ⟨y.val, hyB⟩, rfl⟩
    · right; exact ⟨x, ⟨y.val, hyC⟩, rfl⟩
  · rintro (⟨x, y, rfl⟩ | ⟨x, y, rfl⟩)
    · exact ⟨x, ⟨y.val, (mem_union _ _ _).mpr (Or.inl y.property)⟩, rfl⟩
    · exact ⟨x, ⟨y.val, (mem_union _ _ _).mpr (Or.inr y.property)⟩, rfl⟩

/-- Exercise 3.5.4 (b) -/
theorem SetTheory.Set.prod_inter (A B C:Set) : A ×ˢ (B ∩ C) = (A ×ˢ B) ∩ (A ×ˢ C) := by
  -- [Exercise solution]
  ext z
  simp only [mem_inter, mem_cartesian]
  constructor
  · rintro ⟨x, y, rfl⟩
    obtain ⟨hyB, hyC⟩ := (mem_inter _ _ _).mp y.property
    exact ⟨⟨x, ⟨y.val, hyB⟩, rfl⟩, ⟨x, ⟨y.val, hyC⟩, rfl⟩⟩
  · rintro ⟨⟨x, y, rfl⟩, ⟨x', y', heq⟩⟩
    have hxy := OrderedPair.toObject.inj' heq
    rw [OrderedPair.eq, Subtype.coe_inj] at hxy
    have hyC : y.val ∈ C := by rw [hxy.2]; exact y'.property
    exact ⟨x, ⟨y.val, (mem_inter _ _ _).mpr ⟨y.property, hyC⟩⟩, rfl⟩

/-- Exercise 3.5.4 (c) -/
theorem SetTheory.Set.prod_diff (A B C:Set) : A ×ˢ (B \ C) = (A ×ˢ B) \ (A ×ˢ C) := by
  -- [Exercise solution]
  ext z
  simp only [mem_sdiff, mem_cartesian]
  constructor
  · rintro ⟨x, y, rfl⟩
    obtain ⟨hyB, hyC⟩ := (mem_sdiff _ _ _).mp y.property
    refine ⟨⟨x, ⟨y.val, hyB⟩, rfl⟩, ?_⟩
    rintro ⟨x', y', heq⟩
    have hxy := OrderedPair.toObject.inj' heq
    rw [OrderedPair.eq] at hxy
    apply hyC
    rw [hxy.2]
    exact y'.property
  · rintro ⟨⟨x, y, rfl⟩, hnot⟩
    have hyC : y.val ∉ C := by
      intro hyC
      apply hnot
      exact ⟨x, ⟨y.val, hyC⟩, rfl⟩
    exact ⟨x, ⟨y.val, (mem_sdiff _ _ _).mpr ⟨y.property, hyC⟩⟩, rfl⟩

/-- Exercise 3.5.4 (d) -/
theorem SetTheory.Set.union_prod (A B C:Set) : (A ∪ B) ×ˢ C = (A ×ˢ C) ∪ (B ×ˢ C) := by
  -- [Exercise solution]
  ext z
  simp only [mem_union, mem_cartesian]
  constructor
  · rintro ⟨x, y, rfl⟩
    rcases (mem_union _ _ _).mp x.property with hxA | hxB
    · left; exact ⟨⟨x.val, hxA⟩, y, rfl⟩
    · right; exact ⟨⟨x.val, hxB⟩, y, rfl⟩
  · rintro (⟨x, y, rfl⟩ | ⟨x, y, rfl⟩)
    · exact ⟨⟨x.val, (mem_union _ _ _).mpr (Or.inl x.property)⟩, y, rfl⟩
    · exact ⟨⟨x.val, (mem_union _ _ _).mpr (Or.inr x.property)⟩, y, rfl⟩

/-- Exercise 3.5.4 (e) -/
theorem SetTheory.Set.inter_prod (A B C:Set) : (A ∩ B) ×ˢ C = (A ×ˢ C) ∩ (B ×ˢ C) := by
  -- [Exercise solution]
  ext z
  simp only [mem_inter, mem_cartesian]
  constructor
  · rintro ⟨x, y, rfl⟩
    obtain ⟨hxA, hxB⟩ := (mem_inter _ _ _).mp x.property
    exact ⟨⟨⟨x.val, hxA⟩, y, rfl⟩, ⟨⟨x.val, hxB⟩, y, rfl⟩⟩
  · rintro ⟨⟨x, y, rfl⟩, ⟨x', y', heq⟩⟩
    have hxy := OrderedPair.toObject.inj' heq
    rw [OrderedPair.eq] at hxy
    have hxB : x.val ∈ B := by rw [hxy.1]; exact x'.property
    exact ⟨⟨x.val, (mem_inter _ _ _).mpr ⟨x.property, hxB⟩⟩, y, rfl⟩

/-- Exercise 3.5.4 (f) -/
theorem SetTheory.Set.diff_prod (A B C:Set) : (A \ B) ×ˢ C = (A ×ˢ C) \ (B ×ˢ C) := by
  -- [Exercise solution]
  ext z
  simp only [mem_sdiff, mem_cartesian]
  constructor
  · rintro ⟨x, y, rfl⟩
    obtain ⟨hxA, hxB⟩ := (mem_sdiff _ _ _).mp x.property
    refine ⟨⟨⟨x.val, hxA⟩, y, rfl⟩, ?_⟩
    rintro ⟨x', y', heq⟩
    have hxy := OrderedPair.toObject.inj' heq
    rw [OrderedPair.eq] at hxy
    apply hxB
    rw [hxy.1]
    exact x'.property
  · rintro ⟨⟨x, y, rfl⟩, hnot⟩
    have hxB : x.val ∉ B := by
      intro hxB
      apply hnot
      exact ⟨⟨x.val, hxB⟩, y, rfl⟩
    exact ⟨⟨x.val, (mem_sdiff _ _ _).mpr ⟨x.property, hxB⟩⟩, y, rfl⟩

/-- Exercise 3.5.5 (a) -/
theorem SetTheory.Set.inter_of_prod (A B C D:Set) :
    (A ×ˢ B) ∩ (C ×ˢ D) = (A ∩ C) ×ˢ (B ∩ D) := by
  -- [Exercise solution]
  ext z
  simp only [mem_inter, mem_cartesian]
  constructor
  · rintro ⟨⟨x, y, rfl⟩, ⟨x', y', heq⟩⟩
    have hxy := OrderedPair.toObject.inj' heq
    rw [OrderedPair.eq] at hxy
    have hxC : x.val ∈ C := by rw [hxy.1]; exact x'.property
    have hyD : y.val ∈ D := by rw [hxy.2]; exact y'.property
    exact ⟨⟨x.val, (mem_inter _ _ _).mpr ⟨x.property, hxC⟩⟩,
           ⟨y.val, (mem_inter _ _ _).mpr ⟨y.property, hyD⟩⟩, rfl⟩
  · rintro ⟨x, y, rfl⟩
    obtain ⟨hxA, hxC⟩ := (mem_inter _ _ _).mp x.property
    obtain ⟨hyB, hyD⟩ := (mem_inter _ _ _).mp y.property
    exact ⟨⟨⟨x.val, hxA⟩, ⟨y.val, hyB⟩, rfl⟩, ⟨⟨x.val, hxC⟩, ⟨y.val, hyD⟩, rfl⟩⟩

/-- Exercise 3.5.5 (b) -/
def SetTheory.Set.union_of_prod :
  Decidable (∀ (A B C D:Set), (A ×ˢ B) ∪ (C ×ˢ D) = (A ∪ C) ×ˢ (B ∪ D)) := by
  -- [Exercise solution]
  -- the first line of this construction should be `apply isTrue` or `apply isFalse`.
  apply isFalse
  intro h
  specialize h {0} {0} {1} {1}
  have hmem : ((⟨0, 1⟩ : OrderedPair) : Object) ∈ ({0} ∪ {1} : Set) ×ˢ ({0} ∪ {1} : Set) := by
    rw [mem_cartesian]
    exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩, rfl⟩
  rw [← h, mem_union] at hmem
  rcases hmem with h1 | h2
  · rw [mem_cartesian] at h1
    obtain ⟨x, y, heq⟩ := h1
    have hxy := OrderedPair.toObject.inj' heq
    rw [OrderedPair.eq] at hxy
    have hy : (y : Object) = 0 := (mem_singleton _ _).mp y.property
    rw [hy] at hxy
    simp at hxy
  · rw [mem_cartesian] at h2
    obtain ⟨x, y, heq⟩ := h2
    have hxy := OrderedPair.toObject.inj' heq
    rw [OrderedPair.eq] at hxy
    have hx : (x : Object) = 1 := (mem_singleton _ _).mp x.property
    rw [hx] at hxy
    simp at hxy

/-- Exercise 3.5.5 (c) -/
def SetTheory.Set.diff_of_prod :
  Decidable (∀ (A B C D:Set), (A ×ˢ B) \ (C ×ˢ D) = (A \ C) ×ˢ (B \ D)) := by
  -- [Exercise solution]
  -- the first line of this construction should be `apply isTrue` or `apply isFalse`.
  apply isFalse
  intro h
  specialize h {0} {0} {0} ∅
  have hmem : ((⟨0, 0⟩ : OrderedPair) : Object) ∈ (({0} : Set) ×ˢ ({0} : Set)) \ (({0} : Set) ×ˢ (∅ : Set)) := by
    rw [mem_sdiff]
    constructor
    · rw [mem_cartesian]
      exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩, rfl⟩
    · rw [mem_cartesian]
      rintro ⟨_, y, _⟩
      exact not_mem_empty y.val y.property
  rw [h, mem_cartesian] at hmem
  obtain ⟨x, _, _⟩ := hmem
  have hx := (mem_sdiff _ _ _).mp x.property
  exact hx.2 hx.1

/--
  Exercise 3.5.6.
-/
theorem SetTheory.Set.prod_subset_prod {A B C D:Set}
  (hA: A ≠ ∅) (hB: B ≠ ∅) (hC: C ≠ ∅) (hD: D ≠ ∅) :
    A ×ˢ B ⊆ C ×ˢ D ↔ A ⊆ C ∧ B ⊆ D := by
  -- [Exercise solution]
  let _ := hC
  let _ := hD
  constructor
  · intro h
    obtain ⟨a, ha⟩ := nonempty_def hA
    obtain ⟨b, hb⟩ := nonempty_def hB
    constructor
    · intro x hx
      have hmem : ((⟨x, b⟩ : OrderedPair) : Object) ∈ A ×ˢ B := by
        rw [mem_cartesian]
        exact ⟨⟨x, hx⟩, ⟨b, hb⟩, rfl⟩
      have hmem' := h _ hmem
      rw [mem_cartesian] at hmem'
      obtain ⟨c, d, heq⟩ := hmem'
      have hxy := OrderedPair.toObject.inj' heq
      rw [OrderedPair.eq] at hxy
      rw [hxy.1]
      exact c.property
    · intro y hy
      have hmem : ((⟨a, y⟩ : OrderedPair) : Object) ∈ A ×ˢ B := by
        rw [mem_cartesian]
        exact ⟨⟨a, ha⟩, ⟨y, hy⟩, rfl⟩
      have hmem' := h _ hmem
      rw [mem_cartesian] at hmem'
      obtain ⟨c, d, heq⟩ := hmem'
      have hxy := OrderedPair.toObject.inj' heq
      rw [OrderedPair.eq] at hxy
      rw [hxy.2]
      exact d.property
  · rintro ⟨hAC, hBD⟩ z hz
    rw [mem_cartesian] at hz ⊢
    obtain ⟨a, b, rfl⟩ := hz
    exact ⟨⟨a.val, hAC _ a.property⟩, ⟨b.val, hBD _ b.property⟩, rfl⟩

def SetTheory.Set.prod_subset_prod' :
  Decidable (∀ (A B C D:Set), A ×ˢ B ⊆ C ×ˢ D ↔ A ⊆ C ∧ B ⊆ D) := by
  -- [Exercise solution]
  -- the first line of this construction should be `apply isTrue` or `apply isFalse`.
  apply isFalse
  intro h
  specialize h ∅ {0} ∅ ∅
  have hsub : (∅ : Set) ×ˢ ({0} : Set) ⊆ (∅ : Set) ×ˢ (∅ : Set) := by
    intro z hz
    rw [mem_cartesian] at hz
    obtain ⟨x, _, _⟩ := hz
    exact False.elim (not_mem_empty x.val x.property)
  have hBD := (h.mp hsub).2
  exact not_mem_empty 0 (hBD 0 (by simp))

/-- Exercise 3.5.7 -/
theorem SetTheory.Set.direct_sum {X Y Z:Set} (f: Z → X) (g: Z → Y) :
    ∃! h: Z → X ×ˢ Y, fst ∘ h = f ∧ snd ∘ h = g := by
  -- [Exercise solution]
  use fun z ↦ mk_cartesian (f z) (g z)
  constructor
  · constructor
    · funext z
      dsimp
      exact fst_of_mk_cartesian (f z) (g z)
    · funext z
      dsimp
      exact snd_of_mk_cartesian (f z) (g z)
  · intro h' ⟨hf, hg⟩
    funext z
    rw [← mk_cartesian_fst_snd_eq (h' z), ← hf, ← hg]
    rfl

/-- Exercise 3.5.8 -/
@[simp]
theorem SetTheory.Set.iProd_empty_iff {n:ℕ} {X: Fin n → Set} :
    iProd X = ∅ ↔ ∃ i, X i = ∅ := by
  -- [Exercise solution]
  constructor
  · intro h
    by_contra! hne
    exact absurd h (finite_choice hne)
  · rintro ⟨i, hi⟩
    rw [eq_empty_iff_forall_notMem]
    intro t ht
    rw [mem_iProd] at ht
    obtain ⟨x, _⟩ := ht
    have hxi : (x i).val ∈ (∅ : Set) := by
      rw [← hi]
      exact (x i).property
    exact not_mem_empty _ hxi

/-- Exercise 3.5.9 -/
theorem SetTheory.Set.iUnion_inter_iUnion {I J: Set} (A: I → Set) (B: J → Set) :
    (iUnion I A) ∩ (iUnion J B) = iUnion (I ×ˢ J) (fun p ↦ (A (fst p)) ∩ (B (snd p))) := by
  -- [Exercise solution]
  ext x
  simp only [mem_inter, mem_iUnion]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    use mk_cartesian i j
    simp [hi, hj]
  · rintro ⟨p, hpA, hpB⟩
    exact ⟨⟨fst p, hpA⟩, ⟨snd p, hpB⟩⟩

abbrev SetTheory.Set.graph {X Y:Set} (f: X → Y) : Set :=
  (X ×ˢ Y).specify (fun p ↦ (f (fst p) = snd p))

/-- Exercise 3.5.10 -/
theorem SetTheory.Set.graph_inj {X Y:Set} (f f': X → Y) :
    graph f = graph f' ↔ f = f' := by
  -- [Exercise solution]
  constructor
  · intro h
    funext x
    have hx : ((mk_cartesian x (f x) : X ×ˢ Y) : Object) ∈ graph f := by
      rw [graph, specification_axiom'']
      refine ⟨(mk_cartesian x (f x)).property, ?_⟩
      simp [fst_of_mk_cartesian, snd_of_mk_cartesian]
    rw [h, graph, specification_axiom''] at hx
    obtain ⟨_, hfx⟩ := hx
    simp only [fst_of_mk_cartesian, snd_of_mk_cartesian] at hfx
    exact hfx.symm
  · rintro rfl
    rfl

theorem SetTheory.Set.is_graph {X Y G:Set} (hG: G ⊆ X ×ˢ Y)
  (hvert: ∀ x:X, ∃! y:Y, ((⟨x,y⟩:OrderedPair):Object) ∈ G) :
    ∃! f: X → Y, G = graph f := by
  -- [Exercise solution]
  let f : X → Y := fun x ↦ (hvert x).exists.choose
  have hf_spec : ∀ x : X, ((⟨x, f x⟩ : OrderedPair) : Object) ∈ G :=
    fun x ↦ (hvert x).exists.choose_spec
  have hG_eq : G = graph f := by
    ext p
    rw [graph, specification_axiom'']
    constructor
    · intro hp
      have hpXY : p ∈ X ×ˢ Y := hG p hp
      use hpXY
      let q : X ×ˢ Y := ⟨p, hpXY⟩
      have hq_mem : ((⟨fst q, snd q⟩ : OrderedPair) : Object) ∈ G := by
        rw [← pair_eq_fst_snd q]
        exact hp
      exact (hvert (fst q)).unique (hf_spec (fst q)) hq_mem
    · rintro ⟨hpXY, hfeq⟩
      let q : X ×ˢ Y := ⟨p, hpXY⟩
      have hp_eq : p = ((⟨fst q, f (fst q)⟩ : OrderedPair) : Object) := by
        change q.val = _
        rw [pair_eq_fst_snd q, hfeq]
      rw [hp_eq]
      exact hf_spec (fst q)
  use f
  constructor
  · exact hG_eq
  · intro f' hf'
    have hff' : graph f = graph f' := hG_eq.symm.trans hf'
    exact ((graph_inj f f').mp hff').symm

/--
  Exercise 3.5.11. This trivially follows from {name}`SetTheory.Set.powerset_axiom`, but the
  exercise is to derive it from {name}`SetTheory.Set.exists_powerset` instead.
-/
theorem SetTheory.Set.powerset_axiom' (X Y:Set) :
    ∃! S:Set, ∀(F:Object), F ∈ S ↔ ∃ f: Y → X, f = F := by
  -- [Exercise solution]
  obtain ⟨P, hP⟩ := exists_powerset (Y ×ˢ X)
  let P_graphs : Set := P.specify (fun G ↦ ∃ f : Y → X, (graph f : Object) = G.val)
  let R : P_graphs → Object → Prop :=
    fun G F ↦ ∃ f : Y → X, (graph f : Object) = G.val ∧ (f : Object) = F
  have hR : ∀ G F F', R G F ∧ R G F' → F = F' := by
    rintro G F F' ⟨⟨f, hfG, rfl⟩, ⟨f', hf'G, rfl⟩⟩
    have hgraph : (graph f : Object) = (graph f' : Object) := hfG.trans hf'G.symm
    rw [coe_eq_iff, graph_inj] at hgraph
    rw [hgraph]
  let S : Set := P_graphs.replace hR
  use S
  constructor
  · intro F
    rw [replacement_axiom]
    constructor
    · rintro ⟨_, f, _, rfl⟩
      exact ⟨f, rfl⟩
    · rintro ⟨f, rfl⟩
      have hfP : (graph f : Object) ∈ P := (hP _).mpr ⟨graph f, rfl, specify_subset _⟩
      have hfPg : (graph f : Object) ∈ P_graphs := by
        rw [specification_axiom'']
        exact ⟨hfP, f, rfl⟩
      exact ⟨⟨(graph f : Object), hfPg⟩, f, rfl, rfl⟩
  · intro S' hS'
    ext F
    rw [hS' F, replacement_axiom]
    constructor
    · rintro ⟨f, rfl⟩
      have hfP : (graph f : Object) ∈ P := (hP _).mpr ⟨graph f, rfl, specify_subset _⟩
      have hfPg : (graph f : Object) ∈ P_graphs := by
        rw [specification_axiom'']
        exact ⟨hfP, f, rfl⟩
      exact ⟨⟨(graph f : Object), hfPg⟩, f, rfl, rfl⟩
    · rintro ⟨_, f, _, rfl⟩
      exact ⟨f, rfl⟩

/-- Exercise 3.5.12, with errata from web site incorporated -/
theorem SetTheory.Set.recursion (X: Set) (f: nat → X → X) (c:X) :
    ∃! a: nat → X, a 0 = c ∧ ∀ n, a (n + 1:ℕ) = f n (a n) := by
  -- [Exercise solution]
  let g : ℕ → X := Nat.rec c (fun k x ↦ f (k : nat) x)
  let a : nat → X := fun n ↦ g (n : ℕ)
  have ha0 : a 0 = c := by
    change g ((0 : nat) : ℕ) = c
    rw [nat_equiv_coe_of_coe'' 0]
    rfl
  have hasucc : ∀ n : ℕ, a (n + 1 : ℕ) = f n (a n) := by
    intro n
    dsimp only [a]
    simp only [nat_equiv_coe_of_coe]
    rfl
  use a
  constructor
  · exact ⟨ha0, hasucc⟩
  · intro a' ⟨ha'0, ha'succ⟩
    funext n
    induction hk : (n : ℕ) generalizing n with
    | zero =>
      have hn : n = 0 := by
        rw [← nat_equiv_coe_of_coe' n, hk]
        rfl
      rw [hn, ha'0, ha0]
    | succ k ih =>
      have hn : n = ((k + 1 : ℕ) : nat) := by
        rw [← nat_equiv_symm_inj, nat_equiv_coe_of_coe, hk]
      rw [hn, ha'succ k, hasucc k, ih (k : nat) (nat_equiv_coe_of_coe k)]

/-- Exercise 3.5.13 -/
theorem SetTheory.Set.nat_unique (nat':Set) (zero:nat') (succ:nat' → nat')
  (succ_ne: ∀ n:nat', succ n ≠ zero) (succ_of_ne: ∀ n m:nat', n ≠ m → succ n ≠ succ m)
  (ind: ∀ P: nat' → Prop, P zero → (∀ n, P n → P (succ n)) → ∀ n, P n) :
    ∃! f : nat → nat', Function.Bijective f ∧ f 0 = zero
    ∧ ∀ (n:nat) (n':nat'), f n = n' ↔ f (n+1:ℕ) = succ n' := by
  -- [Exercise solution]
  have nat_coe_eq {m:nat} {n} : (m:ℕ) = n → m = n := by aesop
  have nat_coe_eq_zero {m:nat} : (m:ℕ) = 0 → m = 0 := nat_coe_eq
  obtain ⟨f, hf⟩ := recursion nat' (fun _ n' ↦ succ n') zero
  apply existsUnique_of_exists_of_unique
  · use f
    constructor
    · constructor
      · intro x1 x2 heq
        induction hx1 : (x1 : ℕ) generalizing x1 x2 with
        | zero =>
          have hx1_zero : x1 = 0 := nat_coe_eq_zero hx1
          rw [hx1_zero, hf.1.1] at heq
          cases hx2 : (x2 : ℕ) with
          | zero => exact hx1_zero.trans (nat_coe_eq_zero hx2).symm
          | succ j =>
            have hx2' : x2 = ((j + 1 : ℕ) : nat) := nat_coe_eq hx2
            rw [hx2', hf.1.2 j] at heq
            exact False.elim (succ_ne _ heq.symm)
        | succ i ih =>
          have hx1' : x1 = ((i + 1 : ℕ) : nat) := nat_coe_eq hx1
          rw [hx1', hf.1.2 i] at heq
          cases hx2 : (x2 : ℕ) with
          | zero =>
            have hx2_zero : x2 = 0 := nat_coe_eq_zero hx2
            rw [hx2_zero, hf.1.1] at heq
            exact False.elim (succ_ne _ heq)
          | succ j =>
            have hx2' : x2 = ((j + 1 : ℕ) : nat) := nat_coe_eq hx2
            rw [hx2', hf.1.2 j] at heq
            have hij : f (i : nat) = f (j : nat) := by
              by_contra hne
              exact succ_of_ne _ _ hne heq
            have hij_nat : (i : nat) = (j : nat) := ih hij (nat_equiv_coe_of_coe i)
            have hij_eq : i = j := (nat_equiv_inj i j).mp hij_nat
            rw [hx1', hx2', hij_eq]
      · intro b
        refine ind (fun b ↦ ∃ a : nat, f a = b) ?_ ?_ b
        · exact ⟨0, hf.1.1⟩
        · rintro n' ⟨a, ha⟩
          exact ⟨(a + 1 : ℕ), by rw [hf.1.2 (a : ℕ), nat_equiv_coe_of_coe' a, ha]⟩
    · constructor
      · exact hf.1.1
      · intro n n'
        constructor
        · intro h
          rw [hf.1.2 (n : ℕ), nat_equiv_coe_of_coe' n, h]
        · intro h
          rw [hf.1.2 (n : ℕ), nat_equiv_coe_of_coe' n] at h
          by_contra hne
          exact succ_of_ne _ _ hne h
  · intro g1 g2 ⟨_, hg1_0, hg1_succ⟩ ⟨_, hg2_0, hg2_succ⟩
    have hg1 : g1 = f := hf.2 g1 ⟨hg1_0, fun n ↦ by
      have h := (hg1_succ (n : nat) (g1 (n : nat))).mp rfl
      simpa only [nat_equiv_coe_of_coe] using h⟩
    have hg2 : g2 = f := hf.2 g2 ⟨hg2_0, fun n ↦ by
      have h := (hg2_succ (n : nat) (g2 (n : nat))).mp rfl
      simpa only [nat_equiv_coe_of_coe] using h⟩
    exact hg1.trans hg2.symm


end Chapter3
