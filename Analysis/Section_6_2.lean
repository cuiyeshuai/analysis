import Mathlib.Tactic
import Analysis.Section_5_5
import Analysis.Section_5_epilogue

/-!
# Analysis I, Section 6.2: The extended real number system

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Some API for Mathlib's extended reals {name}`EReal`, particularly with regard to the supremum
  operation {name}`sSup` and infimum operation {name}`sInf`.

-/

open EReal
open scoped Pointwise

/-- Definition 6.2.1 -/
theorem EReal.def (x:EReal) : (∃ (y:Real), y = x) ∨ x = ⊤ ∨ x = ⊥ := by
  revert x
  simp [EReal.forall]

theorem EReal.real_neq_infty (x:ℝ) : (x:EReal) ≠ ⊤ := coe_ne_top _

theorem EReal.real_neq_neg_infty (x:ℝ) : (x:EReal) ≠ ⊥ := coe_ne_bot _

theorem EReal.infty_neq_neg_infty : (⊤:EReal) ≠ (⊥:EReal) := add_top_iff_ne_bot.mp rfl

abbrev EReal.IsFinite (x:EReal) : Prop := ∃ (y:Real), y = x

abbrev EReal.IsInfinite (x:EReal) : Prop := x = ⊤ ∨ x = ⊥

theorem EReal.infinite_iff_not_finite (x:EReal): x.IsInfinite ↔ ¬ x.IsFinite := by
  obtain ⟨ y, rfl ⟩ | rfl | rfl := EReal.def x <;> simp [IsFinite, IsInfinite]

/-- Definition 6.2.2 (Negation of extended reals) -/
theorem EReal.neg_of_real (x:Real) : -(x:EReal) = (-x:ℝ) := rfl

#check EReal.neg_top
#check EReal.neg_bot

/-- Definition 6.2.3 (Ordering of extended reals) -/
theorem EReal.le_iff (x y:EReal) :
    x ≤ y ↔ (∃ (x' y':Real), x = x' ∧ y = y' ∧ x' ≤ y') ∨ y = ⊤ ∨ x = ⊥ := by
  obtain ⟨ x', rfl ⟩ | rfl | rfl := EReal.def x <;> obtain ⟨ y', rfl ⟩ | rfl | rfl := EReal.def y <;> simp <;> tauto

/-- Definition 6.2.3 (Ordering of extended reals) -/
theorem EReal.lt_iff (x y:EReal) : x < y ↔ x ≤ y ∧ x ≠ y := lt_iff_le_and_ne

#check EReal.coe_lt_coe_iff

/-- Examples 6.2.4 -/
example : (3:EReal) ≤ (5:EReal) := by rw [le_iff]; left; use (3:ℝ), (5:ℝ); norm_cast


/-- Examples 6.2.4 -/
example : (3:EReal) < ⊤ := by rw [lt_iff]; exact ⟨le_top, real_neq_infty 3⟩


/-- Examples 6.2.4 -/
example : (⊥:EReal) < ⊤ := bot_lt_top


/-- Examples 6.2.4 -/
example : ¬ (3:EReal) ≤ ⊥ := by
  by_contra h
  simp at h
  exact real_neq_neg_infty 3 h

#check instCompleteLinearOrderEReal

/-- Proposition 6.2.5(a) / Exercise 6.2.1 -/
theorem EReal.refl (x:EReal) : x ≤ x := by
  -- [Exercise solution]
  rw [EReal.le_iff]
  obtain ⟨x', rfl⟩ | rfl | rfl := EReal.def x
  · left; exact ⟨x', x', rfl, rfl, le_rfl⟩
  · right; left; rfl
  · right; right; rfl

/-- Proposition 6.2.5(b) / Exercise 6.2.1 -/
theorem EReal.trichotomy (x y:EReal) : x < y ∨ x = y ∨ x > y := by
  -- [Exercise solution]
  obtain ⟨x', rfl⟩ | rfl | rfl := EReal.def x <;>
  obtain ⟨y', rfl⟩ | rfl | rfl := EReal.def y
  · rcases lt_trichotomy x' y' with h | rfl | h
    · left; exact EReal.coe_lt_coe_iff.mpr h
    · right; left; rfl
    · right; right; exact EReal.coe_lt_coe_iff.mpr h
  · left; exact EReal.coe_lt_top x'
  · right; right; exact EReal.bot_lt_coe x'
  · right; right; exact EReal.coe_lt_top y'
  · right; left; rfl
  · right; right; exact bot_lt_top
  · left; exact EReal.bot_lt_coe y'
  · left; exact bot_lt_top
  · right; left; rfl

/-- Proposition 6.2.5(b') / Exercise 6.2.1 -/
theorem EReal.not_lt_and_eq (x y:EReal) : ¬ (x < y ∧ x = y) := by
  -- [Exercise solution]
  rintro ⟨hlt, rfl⟩
  rw [EReal.lt_iff] at hlt
  exact hlt.2 rfl

/-- Proposition 6.2.5(b'') / Exercise 6.2.1 -/
theorem EReal.not_gt_and_eq (x y:EReal) : ¬ (x > y ∧ x = y) := by
  -- [Exercise solution]
  rintro ⟨hgt, rfl⟩
  rw [gt_iff_lt, EReal.lt_iff] at hgt
  exact hgt.2 rfl

/-- Proposition 6.2.5(b''') / Exercise 6.2.1 -/
theorem EReal.not_lt_and_gt (x y:EReal) : ¬ (x < y ∧ x > y) := by
  -- [Exercise solution]
  rintro ⟨hlt, hgt⟩
  exact lt_asymm hlt hgt

/-- Proposition 6.2.5(c) / Exercise 6.2.1 -/
theorem EReal.trans {x y z:EReal} (hxy : x ≤ y) (hyz: y ≤ z) : x ≤ z := by
  -- [Exercise solution]
  rw [EReal.le_iff] at hxy hyz ⊢
  rcases hxy with ⟨x', y', rfl, rfl, hxy'⟩ | rfl | rfl
  · rcases hyz with ⟨y'', z', hy'', rfl, hyz'⟩ | rfl | hybot
    · left
      rw [EReal.coe_eq_coe_iff] at hy''
      subst hy''
      exact ⟨x', z', rfl, rfl, hxy'.trans hyz'⟩
    · right; left; rfl
    · exact absurd hybot (EReal.real_neq_neg_infty y')
  · rcases hyz with ⟨y', z', hy', rfl, _⟩ | rfl | hybot
    · exact absurd hy' (EReal.real_neq_infty y').symm
    · right; left; rfl
    · exact absurd hybot EReal.infty_neq_neg_infty
  · right; right; rfl

/-- Proposition 6.2.5(d) / Exercise 6.2.1 -/
theorem EReal.neg_of_lt {x y:EReal} (hxy : x ≤ y): -y ≤ -x := by
  -- [Exercise solution]
  rw [EReal.le_iff] at hxy ⊢
  rcases hxy with ⟨x', y', rfl, rfl, hxy'⟩ | rfl | rfl
  · left; exact ⟨-y', -x', rfl, rfl, neg_le_neg hxy'⟩
  · right; right; exact EReal.neg_top
  · right; left; exact EReal.neg_bot

/-- Definition 6.2.6 -/
theorem EReal.sup_of_bounded_nonempty {E: Set ℝ} (hbound: BddAbove E) (hnon: E.Nonempty) :
    sSup ((fun (x:ℝ) ↦ (x:EReal)) '' E) = sSup E := calc
  _ = sSup
      ((fun (x:WithTop ℝ) ↦ (x:WithBot (WithTop ℝ))) '' ((fun (x:ℝ) ↦ (x:WithTop ℝ)) '' E)) := by
    rw [←Set.image_comp]; congr
  _ = sSup ((fun (x:ℝ) ↦ (x:WithTop ℝ)) '' E) := by
    symm; apply WithBot.coe_sSup'
    . simp [hnon]
    exact WithTop.coe_mono.map_bddAbove hbound
  _ = ((sSup E : ℝ) : WithTop ℝ) := by congr; symm; exact WithTop.coe_sSup' hbound
  _ = _ := rfl

/-- Definition 6.2.6 -/
theorem EReal.sup_of_unbounded_nonempty {E: Set ℝ} (hunbound: ¬ BddAbove E) (hnon: E.Nonempty) :
    sSup ((fun (x:ℝ) ↦ (x:EReal)) '' E) = ⊤ := by
  erw [sSup_eq_top]
  intro b hb
  obtain ⟨ y, rfl ⟩ | rfl | rfl := EReal.def b
  . simp; contrapose! hunbound; exact ⟨ y, hunbound ⟩
  . exact absurd hb (lt_irrefl _)
  exact ⟨↑hnon.choose, Set.mem_image_of_mem _ hnon.choose_spec, bot_lt_coe _⟩

/-- Definition 6.2.6 -/
theorem EReal.sup_of_empty : sSup (∅:Set EReal) = ⊥ := sSup_empty

/-- Definition 6.2.6 -/
theorem EReal.sup_of_infty_mem {E: Set EReal} (hE: ⊤ ∈ E) : sSup E = ⊤ := csSup_eq_top_of_top_mem hE

/-- Definition 6.2.6 -/
theorem EReal.sup_of_neg_infty_mem {E: Set EReal} : sSup E = sSup (E \ {⊥}) := (sSup_sdiff_singleton_bot _).symm

theorem EReal.inf_eq_neg_sup (E: Set EReal) : sInf E = - sSup (-E) := by
  simp_rw [←isGLB_iff_sInf_eq, isGLB_iff_le_iff, EReal.le_neg]
  intro b
  simp [lowerBounds]

/-- Example 6.2.7 -/
noncomputable abbrev Example_6_2_7 : Set EReal := { x | ∃ n:ℕ, x = -((n+1):EReal)} ∪ {⊥}

example : sSup Example_6_2_7 = -1 := by
  rw [EReal.sup_of_neg_infty_mem]
  -- [Exercise solution]
  apply le_antisymm
  · apply sSup_le
    intro x hx
    rcases hx with ⟨⟨n, rfl⟩ | rfl, hne⟩
    · have h1 : (1 : EReal) ≤ (n : EReal) + 1 := by norm_cast; omega
      exact EReal.neg_of_lt h1
    · exact absurd rfl hne
  · apply le_sSup
    refine ⟨Or.inl ⟨0, ?_⟩, ?_⟩
    · norm_num
    · exact EReal.real_neq_neg_infty (-1)

example : sInf Example_6_2_7 = ⊥ := by
  rw [EReal.inf_eq_neg_sup]
  -- [Exercise solution]
  have htop : (⊤ : EReal) ∈ -Example_6_2_7 := by
    rw [Set.mem_neg, EReal.neg_top]
    exact Or.inr rfl
  rw [EReal.sup_of_infty_mem htop, EReal.neg_top]

/-- Example 6.2.8 -/
abbrev Example_6_2_8 : Set EReal := { x | ∃ n:ℕ, x = (1 - (10:ℝ)^(-(n:ℤ)-1):Real)}

example : sInf Example_6_2_8 = (0.9:ℝ) := by
  -- [Exercise solution]
  apply le_antisymm
  · apply sInf_le
    use 0
    norm_num
  · apply le_sInf
    rintro x ⟨n, rfl⟩
    rw [EReal.coe_le_coe_iff]
    have hexp : -(n : ℤ) - 1 ≤ -1 := by omega
    have hpow : (10 : ℝ) ^ (-(n : ℤ) - 1) ≤ (10 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) hexp
    have hten : (10 : ℝ) ^ (-1 : ℤ) = (0.1 : ℝ) := by norm_num
    rw [hten] at hpow
    linarith

example : sSup Example_6_2_8 = 1 := by
  -- [Exercise solution]
  apply le_antisymm
  · apply sSup_le
    rintro x ⟨n, rfl⟩
    have hpos : (0 : ℝ) ≤ (10 : ℝ) ^ (-(n : ℤ) - 1) := by positivity
    have hle : (1 - (10 : ℝ) ^ (-(n : ℤ) - 1) : ℝ) ≤ 1 := by linarith
    exact EReal.coe_le_coe_iff.mpr hle
  · by_contra hlt
    push Not at hlt
    have h09 : ((0.9 : ℝ) : EReal) ≤ sSup Example_6_2_8 := by
      apply le_sSup
      use 0
      norm_num
    obtain ⟨m, hm⟩ | hm | hm := EReal.def (sSup Example_6_2_8)
    · rw [← hm] at hlt
      have hm_lt : m < 1 := EReal.coe_lt_coe_iff.mp hlt
      have hdiff : 0 < 1 - m := by linarith
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hdiff (by norm_num : (1 / 10 : ℝ) < 1)
      have hpow_le : (10 : ℝ) ^ (-(n : ℤ) - 1) ≤ (1 / 10 : ℝ) ^ n := by
        have h1 : (10 : ℝ) ^ (-(n : ℤ) - 1) = (1 / 10 : ℝ) ^ (n + 1) := by
          rw [show (-(n : ℤ) - 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
            one_div, inv_pow]
        rw [h1]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hmem : ((1 - (10 : ℝ) ^ (-(n : ℤ) - 1) : ℝ) : EReal) ∈ Example_6_2_8 := ⟨n, rfl⟩
      have hle_sup := le_sSup hmem
      rw [← hm, EReal.coe_le_coe_iff] at hle_sup
      linarith
    · rw [hm] at hlt
      exact not_lt_of_ge le_top hlt
    · rw [hm] at h09
      exact EReal.real_neq_neg_infty 0.9 (le_bot_iff.mp h09)

/-- Example 6.2.9 -/
abbrev Example_6_2_9 : Set EReal := { x | ∃ n:ℕ, x = n+1}

example : sInf Example_6_2_9 = 1 := by
  -- [Exercise solution]
  apply le_antisymm
  · apply sInf_le
    use 0
    simp
  · apply le_sInf
    rintro x ⟨n, rfl⟩
    norm_cast
    omega

example : sSup Example_6_2_9 = ⊤ := by
  -- [Exercise solution]
  rw [sSup_eq_top]
  intro b hb
  obtain ⟨y, rfl⟩ | rfl | rfl := EReal.def b
  · obtain ⟨n, hn⟩ := exists_nat_gt y
    refine ⟨(n : EReal) + 1, ⟨n, rfl⟩, ?_⟩
    have hy : (y : EReal) < ((n + 1 : ℕ) : EReal) := by
      rw [← EReal.coe_natCast, EReal.coe_lt_coe_iff]
      push_cast
      linarith
    simpa [Nat.cast_add] using hy
  · exact absurd hb (lt_irrefl _)
  · refine ⟨1, ⟨0, by simp⟩, ?_⟩
    exact EReal.bot_lt_coe 1

example : sInf (∅ : Set EReal) = ⊤ := by
  -- [Exercise solution]
  rw [EReal.inf_eq_neg_sup]
  simp

example (E: Set EReal) : sSup E < sInf E ↔ E = ∅ := by
  -- [Exercise solution]
  constructor
  · intro h
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have h1 : sInf E ≤ x := sInf_le hx
    have h2 : x ≤ sSup E := le_sSup hx
    exact not_lt_of_ge (h1.trans h2) h
  · rintro rfl
    rw [EReal.sup_of_empty, EReal.inf_eq_neg_sup]
    simp

/-- Theorem 6.2.11 (a) / Exercise 6.2.2 -/
theorem EReal.mem_le_sup (E: Set EReal) {x:EReal} (hx: x ∈ E) : x ≤ sSup E := by
  -- [Exercise solution]
  exact le_sSup hx

/-- Theorem 6.2.11 (a') / Exercise 6.2.2 -/
theorem EReal.mem_ge_inf (E: Set EReal) {x:EReal} (hx: x ∈ E) : sInf E ≤ x := by
  -- [Exercise solution]
  rw [EReal.inf_eq_neg_sup]
  have hneg : -x ∈ -E := by simpa using hx
  have hle : -x ≤ sSup (-E) := EReal.mem_le_sup (-E) hneg
  simpa using EReal.neg_of_lt hle

/-- Theorem 6.2.11 (b) / Exercise 6.2.2 -/
theorem EReal.sup_le_upper (E: Set EReal) {M:EReal} (hM: M ∈ upperBounds E) : sSup E ≤ M := by
  -- [Exercise solution]
  exact sSup_le hM

/-- Theorem 6.2.11 (c) / Exercise 6.2.2 -/
theorem EReal.inf_ge_lower (E: Set EReal) {M:EReal} (hM: M ∈ lowerBounds E) : sInf E ≥ M := by
  -- [Exercise solution]
  rw [ge_iff_le, EReal.inf_eq_neg_sup]
  have hnegM : -M ∈ upperBounds (-E) := by
    intro y hy
    rw [Set.mem_neg] at hy
    simpa using EReal.neg_of_lt (hM hy)
  have hle : sSup (-E) ≤ -M := EReal.sup_le_upper (-E) hnegM
  simpa using EReal.neg_of_lt hle

#check isLUB_iff_sSup_eq
#check isGLB_iff_sInf_eq

/-- Not in textbook: identify the Chapter 5 extended reals with the Mathlib {name}`EReal`.
-/
noncomputable abbrev Chapter5.ExtendedReal.toEReal (x:ExtendedReal) : EReal := match x with
  | real r => ((Real.equivR r):EReal)
  | infty => ⊤
  | neg_infty => ⊥

theorem Chapter5.ExtendedReal.coe_inj : Function.Injective toEReal := by
  -- [Exercise solution]
  intro x y h
  cases x <;> cases y <;> simp only [toEReal] at h
  · rfl
  · exact absurd h (EReal.real_neq_neg_infty _).symm
  · exact absurd h EReal.infty_neq_neg_infty.symm
  · exact absurd h (EReal.real_neq_neg_infty _)
  · rw [EReal.coe_eq_coe_iff] at h
    exact congrArg ExtendedReal.real (Real.equivR.injective h)
  · exact absurd h (EReal.real_neq_infty _)
  · exact absurd h EReal.infty_neq_neg_infty
  · exact absurd h (EReal.real_neq_infty _).symm
  · rfl

theorem Chapter5.ExtendedReal.coe_surj : Function.Surjective toEReal := by
  -- [Exercise solution]
  intro y
  obtain ⟨y', rfl⟩ | rfl | rfl := EReal.def y
  · use ExtendedReal.real (Real.equivR.symm y')
    simp only [toEReal, Equiv.apply_symm_apply]
  · exact ⟨ExtendedReal.infty, rfl⟩
  · exact ⟨ExtendedReal.neg_infty, rfl⟩

noncomputable abbrev Chapter5.ExtendedReal.equivEReal : Chapter5.ExtendedReal ≃ EReal where
  toFun := toEReal
  invFun x :=
    -- [Exercise solution]
    if x = ⊤ then ExtendedReal.infty
    else if x = ⊥ then ExtendedReal.neg_infty
    else ExtendedReal.real (Real.equivR.symm x.toReal)
  left_inv x := by
    -- [Exercise solution]
    cases x with
    | neg_infty => simp [toEReal]
    | real r =>
      simp only [toEReal, EReal.coe_ne_top, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe,
        Equiv.symm_apply_apply]
    | infty => simp [toEReal]
  right_inv x := by
    -- [Exercise solution]
    obtain ⟨r, rfl⟩ | rfl | rfl := EReal.def x
    · simp only [toEReal, EReal.coe_ne_top, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe,
        Equiv.apply_symm_apply]
    · simp [toEReal]
    · simp [toEReal]
