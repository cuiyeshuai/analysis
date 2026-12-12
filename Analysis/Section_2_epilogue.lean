import Mathlib.Tactic
import Analysis.Section_2_3

/-!
# Analysis I, Chapter 2 epilogue: Isomorphism with the Mathlib natural numbers

In this (technical) epilogue, we show that the "Chapter 2" natural numbers {name}`Chapter2.Nat` are
isomorphic in various senses to the standard natural numbers {lean}`ℕ`.

After this epilogue, {name}`Chapter2.Nat` will be deprecated, and we will instead use the standard
natural numbers {lean}`ℕ` throughout.  In particular, one should use the full Mathlib API for {lean}`ℕ` for
all subsequent chapters, in lieu of the {name}`Chapter2.Nat` API.

Filling the sorries here requires both the {name}`Chapter2.Nat` API and the Mathlib API for the standard
natural numbers {lean}`ℕ`.  As such, they are excellent exercises to prepare you for the aforementioned
transition.

In second half of this section we also give a fully axiomatic treatment of the natural numbers
via the Peano axioms. The treatment in the preceding three sections was only partially axiomatic,
because we used a specific construction {name}`Chapter2.Nat` of the natural numbers that was an inductive
type, and used that inductive type to construct a recursor.  Here, we give some exercises to show
how one can accomplish the same tasks directly from the Peano axioms, without knowing the specific
implementation of the natural numbers.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

/-- Converting a Chapter 2 natural number to a Mathlib natural number. -/
abbrev Chapter2.Nat.toNat (n : Chapter2.Nat) : ℕ := match n with
  | zero => 0
  | succ k => k.toNat + 1

lemma Chapter2.Nat.zero_toNat : (0 : Chapter2.Nat).toNat = 0 := rfl

lemma Chapter2.Nat.succ_toNat (n : Chapter2.Nat) : (n++).toNat = n.toNat + 1 := rfl

/-- The conversion is a bijection. Here we use the existing capability (from Section 2.1) to map
the Mathlib natural numbers to the Chapter 2 natural numbers. -/
abbrev Chapter2.Nat.equivNat : Chapter2.Nat ≃ ℕ where
  toFun := toNat
  invFun n := (n:Chapter2.Nat)
  left_inv n := by
    induction n with
    | zero => rfl
    | succ k hk =>
      simp [hk]
      rw [succ_eq_add_one]
  right_inv n := by
    induction n with
    | zero => rfl
    | succ k hk =>
      simp [←succ_eq_add_one, hk]

/-- The conversion preserves addition. -/
abbrev Chapter2.Nat.map_add : ∀ (n m : Nat), (n + m).toNat = n.toNat + m.toNat := by
  intro n m
  induction n with
  | zero =>
    rw [show zero = 0 from rfl, zero_add, _root_.Nat.zero_add]
  | succ k hk =>
    -- [Exercise solution]
    rw [show succ k = k++ from rfl, succ_add, succ_toNat, succ_toNat, hk]
    ring

/-- The conversion preserves multiplication. -/
abbrev Chapter2.Nat.map_mul : ∀ (n m : Nat), (n * m).toNat = n.toNat * m.toNat := by
  intro n m
  -- [Exercise solution]
  induction n with
  | zero =>
    rw [show zero = 0 from rfl, zero_mul, zero_toNat, _root_.Nat.zero_mul]
  | succ k hk =>
    rw [show succ k = k++ from rfl, succ_mul, map_add, succ_toNat, hk]
    ring

/-- The conversion preserves order. -/
abbrev Chapter2.Nat.map_le_map_iff : ∀ {n m : Nat}, n.toNat ≤ m.toNat ↔ n ≤ m := by
  intro n m
  -- [Exercise solution]
  constructor
  · intro h
    obtain ⟨d, hd⟩ := _root_.Nat.exists_eq_add_of_le h
    rw [le_iff]
    use (d : Chapter2.Nat)
    apply equivNat.injective
    change m.toNat = (n + (d : Chapter2.Nat)).toNat
    have h_inv : (d : Chapter2.Nat).toNat = d := equivNat.right_inv d
    rw [map_add, h_inv, hd]
  intro h
  rw [le_iff] at h
  obtain ⟨d, rfl⟩ := h
  rw [map_add]
  exact _root_.Nat.le_add_right n.toNat d.toNat

abbrev Chapter2.Nat.equivNat_ordered_ring : Chapter2.Nat ≃+*o ℕ where
  toEquiv := equivNat
  map_add' := map_add
  map_mul' := map_mul
  map_le_map_iff' := map_le_map_iff

/-- The conversion preserves exponentiation. -/
lemma Chapter2.Nat.pow_eq_pow (n m : Chapter2.Nat) :
    n.toNat ^ m.toNat = (n^m).toNat := by
  -- [Exercise solution]
  induction m with
  | zero =>
    rw [show zero = 0 from rfl, zero_toNat, pow_zero]
    rfl
  | succ k hk =>
    rw [show succ k = k++ from rfl, succ_toNat, pow_succ, map_mul, ← hk, _root_.Nat.pow_succ]


/-- The Peano axioms for an abstract type {name}`Nat` -/
@[ext]
structure PeanoAxioms where
  Nat : Type
  zero : Nat -- Axiom 2.1
  succ : Nat → Nat -- Axiom 2.2
  succ_ne : ∀ n : Nat, succ n ≠ zero -- Axiom 2.3
  succ_cancel : ∀ {n m : Nat}, succ n = succ m → n = m -- Axiom 2.4
  induction : ∀ (P : Nat → Prop),
    P zero → (∀ n : Nat, P n → P (succ n)) → ∀ n : Nat, P n -- Axiom 2.5

namespace PeanoAxioms

/-- The Chapter 2 natural numbers obey the Peano axioms. -/
def Chapter2_Nat : PeanoAxioms where
  Nat := Chapter2.Nat
  zero := Chapter2.Nat.zero
  succ := Chapter2.Nat.succ
  succ_ne := Chapter2.Nat.succ_ne
  succ_cancel := Chapter2.Nat.succ_cancel
  induction := Chapter2.Nat.induction

/-- The Mathlib natural numbers obey the Peano axioms. -/
def Mathlib_Nat : PeanoAxioms where
  Nat := ℕ
  zero := 0
  succ := Nat.succ
  succ_ne := Nat.succ_ne_zero
  succ_cancel := Nat.succ_inj.mp
  induction _ := Nat.rec

/-- One can map the Mathlib natural numbers into any other structure obeying the Peano axioms. -/
abbrev natCast (P : PeanoAxioms) : ℕ → P.Nat := fun n ↦ match n with
  | Nat.zero => P.zero
  | Nat.succ k => P.succ (natCast P k)

/-- One can start the proof here with {syntax tactic}`unfold Function.Injective`, although it is not strictly necessary. -/
theorem natCast_injective (P : PeanoAxioms) : Function.Injective P.natCast := by
  -- [Exercise solution]
  intro n m h
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ j => exact False.elim (P.succ_ne (P.natCast j) h.symm)
  | succ k ih =>
    cases m with
    | zero => exact False.elim (P.succ_ne (P.natCast k) h)
    | succ j =>
      congr 1
      exact ih (P.succ_cancel h)

/-- One can start the proof here with {syntax tactic}`unfold Function.Surjective`, although it is not strictly necessary. -/
theorem natCast_surjective (P : PeanoAxioms) : Function.Surjective P.natCast := by
  -- [Exercise solution]
  apply P.induction (fun x ↦ ∃ n : ℕ, P.natCast n = x)
  · exact ⟨0, rfl⟩
  intro x ⟨n, hn⟩
  exact ⟨n + 1, by simp [natCast, hn]⟩

/-- The notion of an equivalence between two structures obeying the Peano axioms.
    The symbol {kw (of := «term_≃_»)}`≃` is an alias for Mathlib's {name}`Equiv` class; for instance {lean}`P.Nat ≃ Q.Nat` is
    an alias for {lean}`_root_.Equiv P.Nat Q.Nat`. -/
class Equiv (P Q : PeanoAxioms) where
  equiv : P.Nat ≃ Q.Nat
  equiv_zero : equiv P.zero = Q.zero
  equiv_succ : ∀ n : P.Nat, equiv (P.succ n) = Q.succ (equiv n)

/-- This exercise will require application of Mathlib's API for the {name}`Equiv` class.
    Some of this API can be invoked automatically via the {tactic}`simp` tactic. -/
abbrev Equiv.symm {P Q: PeanoAxioms} (equiv : Equiv P Q) : Equiv Q P where
  equiv := equiv.equiv.symm
  equiv_zero := by
    -- [Exercise solution]
    apply equiv.equiv.injective
    simp [equiv.equiv_zero]
  equiv_succ n := by
    -- [Exercise solution]
    apply equiv.equiv.injective
    simp [equiv.equiv_succ]

/-- This exercise will require application of Mathlib's API for the {name}`Equiv` class.
    Some of this API can be invoked automatically via the {tactic}`simp` tactic. -/
abbrev Equiv.trans {P Q R: PeanoAxioms} (equiv1 : Equiv P Q) (equiv2 : Equiv Q R) : Equiv P R where
  equiv := equiv1.equiv.trans equiv2.equiv
  equiv_zero := by
    -- [Exercise solution]
    simp [equiv1.equiv_zero, equiv2.equiv_zero]
  equiv_succ n := by
    -- [Exercise solution]
    simp [equiv1.equiv_succ, equiv2.equiv_succ]

/-- Useful Mathlib tools for inverting bijections include {name}`Function.surjInv` and {name}`Function.invFun`. -/
noncomputable abbrev Equiv.fromNat (P : PeanoAxioms) : Equiv Mathlib_Nat P where
  equiv := {
    toFun := P.natCast
    invFun :=
      -- [Exercise solution]
      Function.surjInv P.natCast_surjective
    left_inv := by
      -- [Exercise solution]
      exact Function.leftInverse_surjInv ⟨P.natCast_injective, P.natCast_surjective⟩
    right_inv := by
      -- [Exercise solution]
      exact Function.rightInverse_surjInv P.natCast_surjective
  }
  equiv_zero := by
    -- [Exercise solution]
    rfl
  equiv_succ n := by
    -- [Exercise solution]
    rfl

/-- The task here is to establish that any two structures obeying the Peano axioms are equivalent. -/
noncomputable abbrev Equiv.mk' (P Q : PeanoAxioms) : Equiv P Q := by
  -- [Exercise solution]
  exact (Equiv.fromNat P).symm.trans (Equiv.fromNat Q)

/-- There is only one equivalence between any two structures obeying the Peano axioms. -/
theorem Equiv.uniq {P Q : PeanoAxioms} (equiv1 equiv2 : PeanoAxioms.Equiv P Q) :
    equiv1 = equiv2 := by
  obtain ⟨equiv1, equiv_zero1, equiv_succ1⟩ := equiv1
  obtain ⟨equiv2, equiv_zero2, equiv_succ2⟩ := equiv2
  congr
  ext n
  -- [Exercise solution]
  revert n; apply P.induction
  · rw [equiv_zero1, equiv_zero2]
  intro n ih
  rw [equiv_succ1, equiv_succ2, ih]

/-- A sample result: recursion is well-defined on any structure obeying the Peano axioms -/
theorem Nat.recurse_uniq {P : PeanoAxioms} (f: P.Nat → P.Nat → P.Nat) (c: P.Nat) :
    ∃! (a: P.Nat → P.Nat), a P.zero = c ∧ ∀ n, a (P.succ n) = f n (a n) := by
  -- [Exercise solution]
  let e := Equiv.fromNat P
  let g : ℕ → P.Nat := fun k ↦ Nat.rec c (fun m acc ↦ f (e.equiv m) acc) k
  let a₀ : P.Nat → P.Nat := fun n ↦ g (e.equiv.symm n)
  apply ExistsUnique.intro a₀
  · constructor
    · change g (e.symm.equiv P.zero) = c
      rw [e.symm.equiv_zero]
      rfl
    · intro n
      change g (e.symm.equiv (P.succ n)) = f n (g (e.equiv.symm n))
      rw [e.symm.equiv_succ]
      change f (e.equiv (e.equiv.symm n)) (g (e.equiv.symm n)) = f n (g (e.equiv.symm n))
      rw [e.equiv.apply_symm_apply]
  intro a ⟨h0, hsucc⟩
  funext n
  revert n; apply P.induction
  · rw [h0]
    change c = g (e.symm.equiv P.zero)
    rw [e.symm.equiv_zero]
    rfl
  intro n ih
  rw [hsucc, ih]
  change f n (g (e.equiv.symm n)) = g (e.symm.equiv (P.succ n))
  rw [e.symm.equiv_succ]
  change f n (g (e.equiv.symm n)) = f (e.equiv (e.equiv.symm n)) (g (e.equiv.symm n))
  rw [e.equiv.apply_symm_apply]

end PeanoAxioms
