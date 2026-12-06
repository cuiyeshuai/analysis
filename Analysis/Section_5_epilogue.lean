import Mathlib.Tactic
import Analysis.Section_5_6

/-!
# Analysis I, Chapter 5 epilogue: Isomorphism with the Mathlib real numbers

In this (technical) epilogue, we show that the "Chapter 5" real numbers {name}`Chapter5.Real` are
isomorphic in various standard senses to the standard real numbers {lean}`ℝ`.  This we do by matching
both structures with Dedekind cuts of the (Mathlib) rational numbers {lean}`ℚ`.

From this point onwards, {name}`Chapter5.Real` will be deprecated, and we will use the standard real
numbers {lean}`ℝ` instead.  In particular, one should use the full Mathlib API for {lean}`ℝ` for all
subsequent chapters, in lieu of the {name}`Chapter5.Real` API.

Filling the {syntax term}`sorry`s here requires both the {name}`Chapter5.Real` API and the Mathlib API for the standard
real numbers {lean}`ℝ`.  As such, they are excellent exercises to prepare you for the aforementioned
transition.

## Tips from past users

Users of the companion who have completed the exercises in this section are welcome to send their tips for future users in this section as PRs.

- (Add tip here)

-/

namespace Chapter5


@[ext]
structure DedekindCut where
  E : Set ℚ
  nonempty : E.Nonempty
  bounded : BddAbove E
  lower: IsLowerSet E
  nomax : ∀ q ∈ E, ∃ r ∈ E, r > q

theorem isLowerSet_iff (E: Set ℚ) : IsLowerSet E ↔ ∀ q r, r < q → q ∈ E → r ∈ E :=
  isLowerSet_iff_forall_lt

abbrev Real.toSet_Rat (x:Real) : Set ℚ := { q | (q:Real) < x }

lemma Real.toSet_Rat_nonempty (x:Real) : x.toSet_Rat.Nonempty := by
  -- [Exercise solution]
  obtain ⟨q, _, hq⟩ := Real.rat_between (sub_lt_self x zero_lt_one)
  exact ⟨q, hq⟩

lemma Real.toSet_Rat_bounded (x:Real) : BddAbove x.toSet_Rat := by
  -- [Exercise solution]
  obtain ⟨M, hM, _⟩ := Real.rat_between (lt_add_one x)
  refine ⟨M, fun q hq ↦ ?_⟩
  exact le_of_lt ((Real.lt_of_coe q M).mpr (lt_trans hq hM))

lemma Real.toSet_Rat_lower (x:Real) : IsLowerSet x.toSet_Rat := by
  -- [Exercise solution]
  rw [isLowerSet_iff]
  intro q r hrq hq
  exact lt_trans ((Real.lt_of_coe r q).mp hrq) hq

lemma Real.toSet_Rat_nomax {x:Real} : ∀ q ∈ x.toSet_Rat, ∃ r ∈ x.toSet_Rat, r > q := by
  -- [Exercise solution]
  intro q hq
  obtain ⟨r, hqr, hrx⟩ := Real.rat_between hq
  exact ⟨r, hrx, (Real.lt_of_coe q r).mpr hqr⟩

abbrev Real.toCut (x:Real) : DedekindCut :=
 {
   E := x.toSet_Rat
   nonempty := x.toSet_Rat_nonempty
   bounded := x.toSet_Rat_bounded
   lower := x.toSet_Rat_lower
   nomax := x.toSet_Rat_nomax
 }

abbrev DedekindCut.toSet_Real (c: DedekindCut) : Set Real := (fun (q:ℚ) ↦ (q:Real)) '' c.E

lemma DedekindCut.toSet_Real_nonempty (c: DedekindCut) : c.toSet_Real.Nonempty := by
  -- [Exercise solution]
  obtain ⟨q, hq⟩ := c.nonempty
  exact ⟨(q:Real), q, hq, rfl⟩

lemma DedekindCut.toSet_Real_bounded (c: DedekindCut) : BddAbove c.toSet_Real := by
  -- [Exercise solution]
  obtain ⟨M, hM⟩ := c.bounded
  refine ⟨(M:Real), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases lt_or_eq_of_le (hM hq) with hlt | rfl
  · exact le_of_lt ((Real.lt_of_coe q M).mp hlt)
  · exact le_rfl

noncomputable abbrev DedekindCut.toReal (c: DedekindCut) : Real := sSup c.toSet_Real

lemma DedekindCut.toReal_isLUB (c: DedekindCut) : IsLUB c.toSet_Real c.toReal :=
  ExtendedReal.sSup_of_bounded c.toSet_Real_nonempty c.toSet_Real_bounded

noncomputable abbrev Real.equivCut : Real ≃ DedekindCut where
  toFun := toCut
  invFun := DedekindCut.toReal
  left_inv x := by
    -- [Exercise solution]
    have h1 := x.toCut.toReal_isLUB
    have h2 : IsLUB x.toCut.toSet_Real x := by
      constructor
      · rintro _ ⟨q, hq, rfl⟩
        exact le_of_lt hq
      · intro M hM
        by_contra hlt
        push Not at hlt
        obtain ⟨q, hMq, hqx⟩ := Real.rat_between hlt
        have hqM : (q:Real) ≤ M := hM ⟨q, hqx, rfl⟩
        exact not_lt_of_ge hqM hMq
    exact Real.LUB_unique h1 h2
  right_inv c := by
    -- [Exercise solution]
    ext q
    change (q:Real) < c.toReal ↔ q ∈ c.E
    constructor
    · intro hq
      by_contra hnot
      have hub : (q:Real) ∈ upperBounds c.toSet_Real := by
        rintro _ ⟨r, hr, rfl⟩
        by_contra hlt
        push Not at hlt
        have hqr : q < r := (Real.lt_of_coe q r).mpr hlt
        exact hnot ((isLowerSet_iff c.E).mp c.lower r q hqr hr)
      have hle : c.toReal ≤ (q:Real) := c.toReal_isLUB.2 hub
      exact not_lt_of_ge hle hq
    · intro hq
      obtain ⟨r, hr, hqr⟩ := c.nomax q hq
      have hlt : (q:Real) < (r:Real) := (Real.lt_of_coe q r).mp hqr
      have hle : (r:Real) ≤ c.toReal := c.toReal_isLUB.1 ⟨r, hr, rfl⟩
      exact lt_of_lt_of_le hlt hle

end Chapter5

/-- Now to develop analogous results for the Mathlib reals. -/

abbrev Real.toSet_Rat (x:ℝ) : Set ℚ := { q | (q:ℝ) < x }

lemma Real.toSet_Rat_nonempty (x:ℝ) : x.toSet_Rat.Nonempty := by
  -- [Exercise solution]
  exact exists_rat_lt x

lemma Real.toSet_Rat_bounded (x:ℝ) : BddAbove x.toSet_Rat := by
  -- [Exercise solution]
  obtain ⟨M, hM⟩ := exists_rat_gt x
  refine ⟨M, fun q hq ↦ ?_⟩
  exact le_of_lt (Rat.cast_lt.mp (lt_trans hq hM))

lemma Real.toSet_Rat_lower (x:ℝ) : IsLowerSet x.toSet_Rat := by
  -- [Exercise solution]
  rw [Chapter5.isLowerSet_iff]
  intro q r hrq (hq : (q:ℝ) < x)
  exact lt_trans (Rat.cast_lt.mpr hrq) hq

lemma Real.toSet_Rat_nomax (x:ℝ) : ∀ q ∈ x.toSet_Rat, ∃ r ∈ x.toSet_Rat, r > q := by
  -- [Exercise solution]
  intro q (hq : (q:ℝ) < x)
  obtain ⟨r, hqr, hrx⟩ := exists_rat_btwn hq
  exact ⟨r, hrx, Rat.cast_lt.mp hqr⟩

abbrev Real.toCut (x:ℝ) : Chapter5.DedekindCut :=
 {
   E := x.toSet_Rat
   nonempty := x.toSet_Rat_nonempty
   bounded := x.toSet_Rat_bounded
   lower := x.toSet_Rat_lower
   nomax := x.toSet_Rat_nomax
 }

namespace Chapter5

abbrev DedekindCut.toSet_R (c: DedekindCut) : Set ℝ := (fun (q:ℚ) ↦ (q:ℝ)) '' c.E

lemma DedekindCut.toSet_R_nonempty (c: DedekindCut) : c.toSet_R.Nonempty := by
  -- [Exercise solution]
  obtain ⟨q, hq⟩ := c.nonempty
  exact ⟨(q:ℝ), q, hq, rfl⟩

lemma DedekindCut.toSet_R_bounded (c: DedekindCut) : BddAbove c.toSet_R := by
  -- [Exercise solution]
  obtain ⟨M, hM⟩ := c.bounded
  refine ⟨(M:ℝ), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact Rat.cast_le.mpr (hM hq)

noncomputable abbrev DedekindCut.toR (c: DedekindCut) : ℝ := sSup c.toSet_R

lemma DedekindCut.toR_isLUB (c: DedekindCut) : IsLUB c.toSet_R c.toR :=
  isLUB_csSup c.toSet_R_nonempty c.toSet_R_bounded

end Chapter5

noncomputable abbrev Real.equivCut : ℝ ≃ Chapter5.DedekindCut where
  toFun := _root_.Real.toCut
  invFun := Chapter5.DedekindCut.toR
  left_inv x := by
    -- [Exercise solution]
    have h1 := x.toCut.toR_isLUB
    have h2 : IsLUB x.toCut.toSet_R x := by
      constructor
      · rintro _ ⟨q, hq, rfl⟩
        exact le_of_lt hq
      · intro M hM
        by_contra hlt
        push Not at hlt
        obtain ⟨q, hMq, hqx⟩ := exists_rat_btwn hlt
        have hqM : (q:ℝ) ≤ M := hM ⟨q, hqx, rfl⟩
        exact not_lt_of_ge hqM hMq
    exact h1.unique h2
  right_inv c := by
    -- [Exercise solution]
    ext q
    change (q:ℝ) < c.toR ↔ q ∈ c.E
    constructor
    · intro hq
      by_contra hnot
      have hub : (q:ℝ) ∈ upperBounds c.toSet_R := by
        rintro _ ⟨r, hr, rfl⟩
        by_contra hlt
        push Not at hlt
        have hqr : q < r := Rat.cast_lt.mp hlt
        exact hnot ((Chapter5.isLowerSet_iff c.E).mp c.lower r q hqr hr)
      have hle : c.toR ≤ (q:ℝ) := c.toR_isLUB.2 hub
      exact not_lt_of_ge hle hq
    · intro hq
      obtain ⟨r, hr, hqr⟩ := c.nomax q hq
      have hlt : (q:ℝ) < (r:ℝ) := Rat.cast_lt.mpr hqr
      have hle : (r:ℝ) ≤ c.toR := c.toR_isLUB.1 ⟨r, hr, rfl⟩
      exact lt_of_lt_of_le hlt hle

namespace Chapter5

/-- The isomorphism between the {name}`Chapter5.Real` numbers and the Mathlib reals. -/
noncomputable abbrev Real.equivR : Real ≃ ℝ := Real.equivCut.trans _root_.Real.equivCut.symm

lemma Real.equivR_iff (x : Real) (y : ℝ) : y = Real.equivR x ↔ y.toCut = x.toCut := by
  simp only [equivR, Equiv.trans_apply, Equiv.eq_symm_apply]
  rfl

-- In order to use this definition, we need some machinery
-----

-- We start by showing it works for ratCasts
theorem Real.equivR_ratCast {q: ℚ} : equivR q = (q: ℝ) := by
  -- [Exercise solution]
  symm
  rw [Real.equivR_iff]
  ext r
  change (r:ℝ) < (q:ℝ) ↔ (r:Real) < (q:Real)
  rw [Rat.cast_lt, ← Real.lt_of_coe]

lemma Real.equivR_nat {n: ℕ} : equivR n = (n: ℝ) := equivR_ratCast
lemma Real.equivR_int {n: ℤ} : equivR n = (n: ℝ) := equivR_ratCast

----

-- We then want to set up a way to convert from the Real `LIM` to the ℝ `Real.mk`
-- To do this we need a few things:

-- Convertion between the notions of Cauchy Sequences
theorem Sequence.IsCauchy.to_IsCauSeq {a: ℕ → ℚ} (ha: IsCauchy a) : IsCauSeq _root_.abs a := by
  -- [Exercise solution]
  rw [Sequence.IsCauchy.coe] at ha
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (half_pos hε)
  refine ⟨N, fun j hj ↦ ?_⟩
  have h1 : _root_.abs (a j - a N) ≤ ε / 2 := hN j hj N (le_refl N)
  linarith

-- Convertion of an `IsCauchy` to a `CauSeq`
abbrev Sequence.IsCauchy.CauSeq {a: ℕ → ℚ} : (ha: IsCauchy a) → CauSeq ℚ _root_.abs :=
  (⟨a, ·.to_IsCauSeq⟩)

-- We then set up the conversion from Sequence.Equiv to CauSeq.LimZero because
-- it is the equivalence relation
example {a b: CauSeq ℚ abs} : a ≈ b ↔ CauSeq.LimZero (a - b) := by rfl

theorem Sequence.Equiv.LimZero {a b: ℕ → ℚ} (ha: IsCauchy a) (hb: IsCauchy b) (h:Equiv a b)
  : CauSeq.LimZero (ha.CauSeq - hb.CauSeq) := by
    -- [Exercise solution]
    rw [Sequence.equiv_iff] at h
    intro ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : _root_.abs (a n - b n) ≤ ε / 2 := hN n hn
    change _root_.abs (a n - b n) < ε
    linarith

-- We can now use it to convert between different functions in Real.mk
theorem Real.mk_eq_mk {a b: ℕ → ℚ} (ha : Sequence.IsCauchy a) (hb : Sequence.IsCauchy b) (hab: Sequence.Equiv a b)
  : Real.mk ha.CauSeq = Real.mk hb.CauSeq := Real.mk_eq.mpr (hab.LimZero ha hb)

-- Both directions of the equivalence
theorem Sequence.Equiv_iff_LimZero {a b: ℕ → ℚ} (ha: IsCauchy a) (hb: IsCauchy b)
  : Equiv a b ↔ CauSeq.LimZero (ha.CauSeq - hb.CauSeq) := by
    refine ⟨(·.LimZero ha hb), ?_⟩
    -- [Exercise solution]
    intro h
    rw [Sequence.equiv_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    exact le_of_lt (hN n hn)

----
-- We create some cauchy sequences with useful properties

-- We show that for any sequence, it will eventually be arbitrarily close to its LIM
open Real in
theorem Sequence.difference_approaches_zero {a: ℕ → ℚ} (ha: Sequence.IsCauchy a) :
  ∀ε > 0, ∃N, ∀n ≥ N, |LIM a - a n| ≤ (ε: ℚ) := by
    -- [Exercise solution]
    intro ε hε
    have ha' := (Sequence.IsCauchy.coe a).mp ha
    obtain ⟨N, hN⟩ := ha' ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_le_iff]
    have h_upper : LIM a ≤ (a n : Real) + (ε : Real) := by
      apply Real.LIM_of_le' ha
      refine ⟨N, fun k hk ↦ ?_⟩
      have hkn : |a k - a n| ≤ ε := hN k hk n hn
      have hk_le : a k ≤ a n + ε := by linarith [le_abs_self (a k - a n)]
      have hcast : ((a k : ℚ) : Real) ≤ ((a n + ε : ℚ) : Real) := by
        rcases lt_or_eq_of_le hk_le with hlt | heq
        · exact le_of_lt ((Real.lt_of_coe _ _).mp hlt)
        · rw [heq]
      rw [← Real.ratCast_add] at hcast
      exact hcast
    have h_lower : (a n : Real) - (ε : Real) ≤ LIM a := by
      have h_neg : LIM (-a) ≤ -(a n : Real) + (ε : Real) := by
        apply Real.LIM_of_le' (Sequence.IsCauchy.neg a ha)
        refine ⟨N, fun k hk ↦ ?_⟩
        have hkn : |a k - a n| ≤ ε := hN k hk n hn
        have hk_le : (-a) k ≤ -a n + ε := by
          change -a k ≤ -a n + ε
          linarith [neg_le_abs (a k - a n)]
        have hcast : (((-a) k : ℚ) : Real) ≤ ((-a n + ε : ℚ) : Real) := by
          rcases lt_or_eq_of_le hk_le with hlt | heq
          · exact le_of_lt ((Real.lt_of_coe _ _).mp hlt)
          · rw [heq]
        have hrhs : ((-a n + ε : ℚ) : Real) = -(a n : Real) + (ε : Real) := by
          rw [← Real.ratCast_add, ← Real.neg_ratCast]
        exact le_trans hcast (le_of_eq hrhs)
      rw [← Real.neg_LIM a ha] at h_neg
      linarith
    exact ⟨h_lower, h_upper⟩

-- There exists a Cauchy sequence entirely above the LIM
theorem Real.exists_equiv_above {a: ℕ → ℚ} (ha: Sequence.IsCauchy a)
  : ∃(b: ℕ → ℚ), Sequence.IsCauchy b ∧ Sequence.Equiv a b ∧ ∀n, LIM a ≤ b n := by
    -- [Exercise solution]
    have h_ex : ∀ n : ℕ, ∃ q : ℚ, LIM a < (q : Real) ∧ (q : Real) < LIM a + ((1 / ((n : ℚ) + 1) : ℚ) : Real) := by
      intro n
      apply Real.rat_between
      have hpos : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
      have hposR : (0 : Real) < ((1 / ((n : ℚ) + 1) : ℚ) : Real) := (Real.lt_of_coe 0 _).mp hpos
      linarith
    choose b hb1 hb2 using h_ex
    have hab : Sequence.Equiv a b := by
      rw [Sequence.equiv_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Sequence.difference_approaches_zero ha (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ N₂) hn
      have hn2 : N₂ ≤ n := le_trans (le_max_right N₁ N₂) hn
      have h1 : |LIM a - (a n : Real)| ≤ ((ε / 2 : ℚ) : Real) := hN₁ n hn1
      have h2_rat : (1 / ((n : ℚ) + 1) : ℚ) < ε / 2 := by
        have hle : (1 / ((n : ℚ) + 1) : ℚ) ≤ 1 / ((N₂ : ℚ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.add_le_add_right hn2 1
        exact lt_of_le_of_lt hle hN₂
      have h2 : |(b n : Real) - LIM a| < ((ε / 2 : ℚ) : Real) := by
        rw [_root_.abs_of_pos (sub_pos.mpr (hb1 n))]
        have hltR : ((1 / ((n : ℚ) + 1) : ℚ) : Real) < ((ε / 2 : ℚ) : Real) :=
          (Real.lt_of_coe _ _).mp h2_rat
        linarith [hb2 n]
      have hdiffR : |((a n - b n : ℚ) : Real)| < (ε : Real) := by
        rw [← Real.ratCast_sub]
        have htri : |(a n : Real) - (b n : Real)| ≤ |LIM a - (a n : Real)| + |(b n : Real) - LIM a| := by
          calc |(a n : Real) - (b n : Real)|
              = |-(LIM a - (a n : Real)) - ((b n : Real) - LIM a)| := by ring_nf
            _ ≤ |-(LIM a - (a n : Real))| + |(b n : Real) - LIM a| := abs_sub _ _
            _ = |LIM a - (a n : Real)| + |(b n : Real) - LIM a| := by rw [abs_neg]
        have heps : ((ε / 2 : ℚ) : Real) + ((ε / 2 : ℚ) : Real) = (ε : Real) := by
          rw [Real.ratCast_add, add_halves]
        linarith
      by_contra hgt
      push Not at hgt
      have hgtR : (ε : Real) < |((a n - b n : ℚ) : Real)| := by
        have : (ε : ℚ) < |a n - b n| := hgt
        calc (ε : Real) < ((|a n - b n| : ℚ) : Real) := (Real.lt_of_coe _ _).mp this
          _ = |((a n - b n : ℚ) : Real)| := by
            rcases le_total 0 (a n - b n) with hnonneg | hnonpos
            · rw [abs_of_nonneg hnonneg, abs_of_nonneg]
              rcases lt_or_eq_of_le hnonneg with hlt | heq
              · exact le_of_lt ((Real.lt_of_coe 0 _).mp hlt)
              · rw [← heq]; rfl
            · rw [abs_of_nonpos hnonpos, abs_of_nonpos, Real.neg_ratCast]
              rcases lt_or_eq_of_le hnonpos with hlt | heq
              · exact le_of_lt ((Real.lt_of_coe _ 0).mp hlt)
              · rw [heq]; rfl
      exact not_lt_of_ge (le_of_lt hdiffR) hgtR
    have hb_cauchy : Sequence.IsCauchy b := (Sequence.isCauchy_of_equiv hab).mp ha
    exact ⟨b, hb_cauchy, hab, fun n ↦ le_of_lt (hb1 n)⟩

-- There exists a Cauchy sequence entirely below the LIM
theorem Real.exists_equiv_below {a: ℕ → ℚ} (ha: Sequence.IsCauchy a)
  : ∃(b: ℕ → ℚ), Sequence.IsCauchy b ∧ Sequence.Equiv a b ∧ ∀n, b n ≤ LIM a := by
    -- [Exercise solution]
    obtain ⟨b', hb'_cauchy, hab', hb'_ge⟩ := Real.exists_equiv_above (Sequence.IsCauchy.neg a ha)
    refine ⟨-b', Sequence.IsCauchy.neg b' hb'_cauchy, ?_, ?_⟩
    · rw [Sequence.equiv_iff] at hab' ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hab' ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h_abs : |a n - (-b') n| = |(-a) n - b' n| := by
        change |a n - -b' n| = |-a n - b' n|
        rw [← abs_neg]
        ring_nf
      rw [h_abs]
      exact hN n hn
    · intro n
      have h1 : LIM (-a) ≤ (b' n : Real) := hb'_ge n
      rw [← Real.neg_LIM a ha] at h1
      have h2 : ((-b' n : ℚ) : Real) = -(b' n : Real) := (Real.neg_ratCast (b' n)).symm
      change ((-b' n : ℚ) : Real) ≤ LIM a
      rw [h2]
      linarith

----

-- useful theorems for the following proof
#check Real.mk_le
#check Real.mk_le_of_forall_le
#check Real.mk_const

-- Transform a `Real` to an `ℝ` by going through Cauchy Sequences
-- we can use the conversion of Real.mk_eq to use different sequences to show different parts
theorem Real.equivR_eq' {a: ℕ → ℚ} (ha: Sequence.IsCauchy a)
  : (LIM a).equivR = Real.mk ha.CauSeq := by
    by_cases hq: ∃(q: ℚ), q = LIM a
    · -- [Exercise solution]
      obtain ⟨q, hq⟩ := hq
      rw [← hq, Real.equivR_ratCast]
      have hconst : Sequence.IsCauchy (fun _ : ℕ ↦ q) := Sequence.IsCauchy.const q
      have heq : Sequence.Equiv (fun _ : ℕ ↦ q) a := by
        have hlim : LIM (fun _ : ℕ ↦ q) = LIM a := by rw [← Real.ratCast_def, hq]
        exact (Real.LIM_eq_LIM hconst ha).mp hlim
      rw [← Real.mk_eq_mk hconst ha heq]
      exact Real.mk_const.symm
    show sSup (Rat.cast '' (LIM a).toSet_Rat) = _
    refine IsLUB.csSup_eq ⟨?_, ?_⟩ (Set.Nonempty.image _ <| Real.toSet_Rat_nonempty _)
    · -- show that `Real.mk ha.CauSeq` is an upper bound
      intro _ hy
      obtain ⟨y, hy, h⟩ := Set.mem_image _ _ _ |>.mp hy
      rw [← h, show (y: ℝ) = Real.mk (CauSeq.const _ y) from rfl]
      -- [Exercise solution]
      obtain ⟨b, hb, hab, hb_ge⟩ := Real.exists_equiv_above ha
      rw [Real.mk_eq_mk ha hb hab]
      rw [← neg_le_neg_iff, ← Real.mk_neg, ← Real.mk_neg]
      apply Real.mk_le_of_forall_le
      refine ⟨0, fun n _ ↦ ?_⟩
      have hyb : (y : Real) < (b n : Real) := lt_of_lt_of_le hy (hb_ge n)
      have hyb_rat : y < b n := (Real.lt_of_coe y (b n)).mpr hyb
      change ((-b n : ℚ) : ℝ) ≤ -(Real.mk (CauSeq.const _ y))
      rw [Real.mk_const]
      exact_mod_cast neg_le_neg (le_of_lt hyb_rat)
    -- show that for any other upper bound, `Real.mk ha.CauSeq` is smaller
    intro M hM
    -- [Exercise solution]
    obtain ⟨b, hb, hab, hb_le⟩ := Real.exists_equiv_below ha
    rw [Real.mk_eq_mk ha hb hab]
    apply Real.mk_le_of_forall_le
    refine ⟨0, fun n _ ↦ ?_⟩
    have hbn_lt : (b n : Real) < LIM a := by
      refine lt_of_le_of_ne (hb_le n) ?_
      intro heq
      exact hq ⟨b n, heq⟩
    exact hM ⟨b n, hbn_lt, rfl⟩

lemma Real.equivR_eq (x: Real) : ∃(a : ℕ → ℚ) (ha: Sequence.IsCauchy a),
  x = LIM a ∧ x.equivR = Real.mk ha.CauSeq := by
    obtain ⟨a, ha, rfl⟩ := x.eq_lim
    exact ⟨a, ha, rfl, equivR_eq' ha⟩

/-- The isomorphism preserves order and ring operations. -/
noncomputable abbrev Real.equivR_ordered_ring : Real ≃+*o ℝ where
  toEquiv := equivR
  map_add' := by
    -- [Exercise solution]
    intro x y
    change equivR (x + y) = equivR x + equivR y
    obtain ⟨a, ha, rfl, hax⟩ := Real.equivR_eq x
    obtain ⟨b, hb, rfl, hby⟩ := Real.equivR_eq y
    rw [Real.LIM_add ha hb, Real.equivR_eq' (Sequence.IsCauchy.add ha hb), hax, hby]
    rfl
  map_mul' := by
    -- [Exercise solution]
    intro x y
    change equivR (x * y) = equivR x * equivR y
    obtain ⟨a, ha, rfl, hax⟩ := Real.equivR_eq x
    obtain ⟨b, hb, rfl, hby⟩ := Real.equivR_eq y
    rw [Real.LIM_mul ha hb, Real.equivR_eq' (Sequence.IsCauchy.mul ha hb), hax, hby]
    rfl
  map_le_map_iff' := by
    -- [Exercise solution]
    intro x y
    change equivR x ≤ equivR y ↔ x ≤ y
    have hx_cut : (equivR x).toCut = x.toCut := (Real.equivR_iff x (equivR x)).mp rfl
    have hy_cut : (equivR y).toCut = y.toCut := (Real.equivR_iff y (equivR y)).mp rfl
    constructor
    · intro hle
      by_contra hlt
      push Not at hlt
      obtain ⟨q, hqy, hqx⟩ := Real.rat_between hlt
      have hqx_R : q ∈ (equivR x).toSet_Rat := by
        change q ∈ (equivR x).toCut.E
        rw [hx_cut]
        exact hqx
      change (q : ℝ) < equivR x at hqx_R
      have hqy_R : q ∈ (equivR y).toSet_Rat := lt_of_lt_of_le hqx_R hle
      change q ∈ (equivR y).toCut.E at hqy_R
      rw [hy_cut] at hqy_R
      exact not_lt_of_gt hqy hqy_R
    · intro hle
      by_contra hlt
      push Not at hlt
      obtain ⟨q, hqy, hqx⟩ := exists_rat_btwn hlt
      have hqx_R : q ∈ (equivR x).toSet_Rat := hqx
      change q ∈ (equivR x).toCut.E at hqx_R
      rw [hx_cut] at hqx_R
      have hqy_real : (q : Real) < y := lt_of_lt_of_le hqx_R hle
      have hqy_R : q ∈ (equivR y).toSet_Rat := by
        change q ∈ (equivR y).toCut.E
        rw [hy_cut]
        exact hqy_real
      exact not_lt_of_gt hqy hqy_R

-- helpers for converting properties between Real and ℝ
lemma Real.equivR_map_mul {x y : Real} : equivR (x * y) = equivR x * equivR y :=
  equivR_ordered_ring.map_mul _ _

lemma Real.equivR_map_inv {x: Real} : equivR (x⁻¹) = (equivR x)⁻¹ :=
  map_inv₀ equivR_ordered_ring _

theorem Real.equivR_map_pos {x: Real} : 0 < x ↔ 0 < equivR x := by
  -- [Exercise solution]
  have h0 : equivR 0 = 0 := equivR_ratCast
  rw [← h0]
  exact (map_lt_map_iff equivR_ordered_ring).symm

theorem Real.equivR_map_nonneg {x: Real} : 0 ≤ x ↔ 0 ≤ equivR x := by
  -- [Exercise solution]
  have h0 : equivR 0 = 0 := equivR_ratCast
  rw [← h0]
  exact (map_le_map_iff equivR_ordered_ring).symm


-- Showing equivalence of the different pows
theorem Real.pow_of_equivR (x:Real) (n:ℕ) : equivR (x^n) = (equivR x)^n := by
  -- [Exercise solution]
  exact map_pow equivR_ordered_ring x n

theorem Real.zpow_of_equivR (x:Real) (n:ℤ) : equivR (x^n) = (equivR x)^n := by
  -- [Exercise solution]
  exact map_zpow₀ equivR_ordered_ring x n

theorem Real.ratPow_of_equivR (x:Real) (q:ℚ) (hx : x > 0): equivR (x^q) = (equivR x)^(q:ℝ) := by
  -- [Exercise solution]
  set n : ℕ := q.den
  have hn : n ≥ 1 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero q.den_nz)
  set y : Real := x.root n
  have hy_pos : 0 < y := (Real.root_pos (le_of_lt hx) hn).mpr hx
  have hyn : y ^ n = x := Real.pow_of_root (le_of_lt hx) hn
  have hyR_pos : 0 < equivR y := Real.equivR_map_pos.mp hy_pos
  have hxR_eq : equivR x = (equivR y) ^ n := by
    rw [← hyn, Real.pow_of_equivR]
  have hq_cast : (q : ℝ) = (q.num : ℝ) / (n : ℝ) := by
    have hq_eq : (q : ℚ) = (q.num : ℚ) / (n : ℚ) := (Rat.num_div_den q).symm
    exact_mod_cast hq_eq
  calc equivR (x ^ q)
      = equivR (y ^ q.num) := rfl
    _ = (equivR y) ^ q.num := Real.zpow_of_equivR y q.num
    _ = (equivR y) ^ (q.num : ℝ) := (Real.rpow_intCast (equivR y) q.num).symm
    _ = (equivR y) ^ ((n : ℝ) * ((q.num : ℝ) / (n : ℝ))) := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        rw [mul_div_cancel₀ _ hn_ne]
    _ = ((equivR y) ^ (n : ℝ)) ^ ((q.num : ℝ) / (n : ℝ)) := by
        rw [Real.rpow_mul (le_of_lt hyR_pos)]
    _ = ((equivR y) ^ n) ^ (q : ℝ) := by
        rw [Real.rpow_natCast, ← hq_cast]
    _ = (equivR x) ^ (q : ℝ) := by
        rw [hxR_eq]


end Chapter5
