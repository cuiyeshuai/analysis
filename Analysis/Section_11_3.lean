import Mathlib.Tactic
import Analysis.Section_9_6
import Analysis.Section_11_2

/-!
# Analysis I, Section 11.3: Upper and lower Riemann integrals

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- The upper and lower Riemann integral; the Riemann integral.
- Upper and lower Riemann sums.

-/

namespace Chapter11
open BoundedInterval Chapter9

/-- Definition 11.3.1 (Majorization of functions) -/
abbrev MajorizesOn (g f:ℝ → ℝ) (I: BoundedInterval) : Prop := ∀ x ∈ (I:Set ℝ), f x ≤ g x

abbrev MinorizesOn (g f:ℝ → ℝ) (I: BoundedInterval) : Prop := ∀ x ∈ (I:Set ℝ), g x ≤ f x

theorem MinorizesOn.iff (g f:ℝ → ℝ) (I: BoundedInterval) : MinorizesOn g f I ↔ MajorizesOn f g I := by rfl

/-- Definition 11.3.2 (Upper and lower Riemann integrals ). -/
noncomputable abbrev upper_integral (f:ℝ → ℝ) (I: BoundedInterval) : ℝ :=
  sInf ((PiecewiseConstantOn.integ · I) '' {g | MajorizesOn g f I ∧ PiecewiseConstantOn g I})

noncomputable abbrev lower_integral (f:ℝ → ℝ) (I: BoundedInterval) : ℝ :=
  sSup ((PiecewiseConstantOn.integ · I) '' {g | MinorizesOn g f I ∧ PiecewiseConstantOn g I})

theorem upper_integral_congr {f g:ℝ → ℝ} {I: BoundedInterval} (h: Set.EqOn f g I) :
  upper_integral f I = upper_integral g I := by
  simp [upper_integral]; congr! 2; ext; simp; grind

theorem lower_integral_congr {f g:ℝ → ℝ} {I: BoundedInterval} (h: Set.EqOn f g I) :
  lower_integral f I = lower_integral g I := by
  simp [lower_integral]; congr! 2; ext; simp; grind

lemma integral_bound_upper_of_bounded {f:ℝ → ℝ} {M:ℝ} {I: BoundedInterval} (h: ∀ x ∈ (I:Set ℝ), |f x| ≤ M) : M * |I|ₗ ∈ (PiecewiseConstantOn.integ · I) '' {g | MajorizesOn g f I ∧ PiecewiseConstantOn g I} := by
  simp
  refine' ⟨ fun _ ↦ M , ⟨ ⟨ _, _ ⟩, PiecewiseConstantOn.integ_const _ _ ⟩ ⟩
  . grind [abs_le']
  apply (ConstantOn.of_const (c := M) _).piecewiseConstantOn; simp

lemma integral_bound_lower_of_bounded {f:ℝ → ℝ} {M:ℝ} {I: BoundedInterval} (h: ∀ x ∈ (I:Set ℝ), |f x| ≤ M) : -M * |I|ₗ ∈ (PiecewiseConstantOn.integ · I) '' {g | MinorizesOn g f I ∧ PiecewiseConstantOn g I} := by
  simp
  refine' ⟨ fun _ ↦ -M , ⟨ ⟨ _, _ ⟩, by convert PiecewiseConstantOn.integ_const _ _ using 1; simp ⟩ ⟩
  . grind [abs_le']
  exact (ConstantOn.of_const (c := -M) (by simp)).piecewiseConstantOn

lemma integral_bound_upper_nonempty {f:ℝ → ℝ} {I: BoundedInterval} (h: BddOn f I) : ((PiecewiseConstantOn.integ · I) '' {g | MajorizesOn g f I ∧ PiecewiseConstantOn g I}).Nonempty :=
  ⟨ _, integral_bound_upper_of_bounded h.choose_spec ⟩

lemma integral_bound_lower_nonempty {f:ℝ → ℝ} {I: BoundedInterval} (h: BddOn f I) : ((PiecewiseConstantOn.integ · I) '' {g | MinorizesOn g f I ∧ PiecewiseConstantOn g I}).Nonempty :=
  ⟨ _, integral_bound_lower_of_bounded h.choose_spec ⟩

lemma integral_bound_lower_le_upper {f:ℝ → ℝ} {I: BoundedInterval} {a b:ℝ}
  (ha: a ∈ (PiecewiseConstantOn.integ · I) '' {g | MajorizesOn g f I ∧ PiecewiseConstantOn g I})
  (hb: b ∈ (PiecewiseConstantOn.integ · I) '' {g | MinorizesOn g f I ∧ PiecewiseConstantOn g I})
  : b ≤ a:= by
    obtain ⟨ g, ⟨ ⟨ hmaj, hgp⟩, rfl ⟩ ⟩ := ha
    obtain ⟨ h, ⟨ ⟨ hmin, hhp⟩, rfl ⟩ ⟩ := hb
    apply hhp.integ_mono _ hgp; intro x hx; linarith [hmin _ hx, hmaj _ hx]

lemma integral_bound_below {f:ℝ → ℝ} {I: BoundedInterval} (h: BddOn f I) :
  BddBelow ((PiecewiseConstantOn.integ · I) '' {g | MajorizesOn g f I ∧ PiecewiseConstantOn g I}) := by
    rw [bddBelow_def]; use (integral_bound_lower_nonempty h).some
    intro a ha; exact integral_bound_lower_le_upper ha (integral_bound_lower_nonempty h).some_mem

lemma integral_bound_above {f:ℝ → ℝ} {I: BoundedInterval} (h: BddOn f I) :
  BddAbove ((PiecewiseConstantOn.integ · I) '' {g | MinorizesOn g f I ∧ PiecewiseConstantOn g I}) := by
    rw [bddAbove_def]; use (integral_bound_upper_nonempty h).some
    intro b hb; exact integral_bound_lower_le_upper (integral_bound_upper_nonempty h).some_mem hb

/-- Lemma 11.3.3.  The proof has been reorganized somewhat from the textbook. -/
lemma le_lower_integral {f:ℝ → ℝ} {I: BoundedInterval} {M:ℝ} (h: ∀ x ∈ (I:Set ℝ), |f x| ≤ M) :
  -M * |I|ₗ ≤ lower_integral f I :=
  le_csSup (integral_bound_above (BddOn.of_bounded h)) (integral_bound_lower_of_bounded h)

lemma lower_integral_le_upper {f:ℝ → ℝ} {I: BoundedInterval} (h: BddOn f I) :
  lower_integral f I ≤ upper_integral f I := by
  apply csSup_le (integral_bound_lower_nonempty h)
  intros
  apply le_csInf (integral_bound_upper_nonempty h)
  intros
  solve_by_elim [integral_bound_lower_le_upper]

lemma upper_integral_le {f:ℝ → ℝ} {I: BoundedInterval} {M:ℝ} (h: ∀ x ∈ (I:Set ℝ), |f x| ≤ M) :
  upper_integral f I ≤ M * |I|ₗ :=
  csInf_le (integral_bound_below (BddOn.of_bounded h)) (integral_bound_upper_of_bounded h)

lemma upper_integral_le_integ {f g:ℝ → ℝ} {I: BoundedInterval} (hf: BddOn f I)
  (hfg: MajorizesOn g f I) (hg: PiecewiseConstantOn g I) :
  upper_integral f I ≤ hg.integ' := by
  apply csInf_le (integral_bound_below hf) _
  use g; simpa [hg]

lemma integ_le_lower_integral {f h:ℝ → ℝ} {I: BoundedInterval} (hf: BddOn f I)
  (hfh: MinorizesOn h f I) (hg: PiecewiseConstantOn h I) :
  hg.integ' ≤ lower_integral f I := by
  apply le_csSup (integral_bound_above hf) _
  use h; simpa [hg]

lemma lt_of_gt_upper_integral {f:ℝ → ℝ} {I: BoundedInterval} (hf: BddOn f I)
  {X:ℝ} (hX: upper_integral f I < X ) :
  ∃ g, MajorizesOn g f I ∧ PiecewiseConstantOn g I ∧ PiecewiseConstantOn.integ g I < X := by
  obtain ⟨Y, hY, hYX⟩ := exists_lt_of_csInf_lt (integral_bound_upper_nonempty hf) hX
  simp at hY; aesop

lemma gt_of_lt_lower_integral {f:ℝ → ℝ} {I: BoundedInterval} (hf: BddOn f I)
  {X:ℝ} (hX: X < lower_integral f I) :
  ∃ h, MinorizesOn h f I ∧ PiecewiseConstantOn h I ∧ X < PiecewiseConstantOn.integ h I := by
  obtain ⟨Y, hY, hYX⟩ := exists_lt_of_lt_csSup (integral_bound_lower_nonempty hf) hX
  simp at hY; aesop

/-- Definition 11.3.4 (Riemann integral)
As we permit junk values, the simplest definition for the Riemann integral is the upper integral. -/
noncomputable abbrev integ (f:ℝ → ℝ) (I: BoundedInterval) : ℝ := upper_integral f I

theorem integ_congr {f g:ℝ → ℝ} {I: BoundedInterval} (h: Set.EqOn f g I) :
  integ f I = integ g I := upper_integral_congr h

noncomputable abbrev IntegrableOn (f:ℝ → ℝ) (I: BoundedInterval) : Prop :=
  BddOn f I ∧ lower_integral f I = upper_integral f I

/-- Lemma 11.3.7 / Exercise 11.3.3 -/
theorem integ_of_piecewise_const {f:ℝ → ℝ} {I: BoundedInterval} (hf: PiecewiseConstantOn f I) :
  IntegrableOn f I ∧ integ f I = hf.integ' := by
  -- [Exercise solution]
  have ⟨P, hP⟩ := hf
  have hbdd : BddOn f I := by
    use ∑ J ∈ P.intervals, |constant_value_on f (J : Set ℝ)|
    intro x hx
    obtain ⟨J, ⟨hJ, hxJ⟩, _⟩ := P.exists_unique x hx
    have hfx : f x = constant_value_on f (J : Set ℝ) := (hP J hJ).eq hxJ
    rw [hfx]
    exact Finset.single_le_sum (f := fun K : BoundedInterval ↦ |constant_value_on f (K : Set ℝ)|)
      (fun K _ ↦ abs_nonneg _) hJ
  have hmaj : MajorizesOn f f I := by
    intro x _
    exact le_rfl
  have hmin : MinorizesOn f f I := by
    intro x _
    exact le_rfl
  have h_upper : upper_integral f I ≤ hf.integ' := upper_integral_le_integ hbdd hmaj hf
  have h_lower : hf.integ' ≤ lower_integral f I := integ_le_lower_integral hbdd hmin hf
  have h_le : lower_integral f I ≤ upper_integral f I := lower_integral_le_upper hbdd
  have h_eq1 : lower_integral f I = upper_integral f I := by linarith
  have h_eq2 : integ f I = hf.integ' := by
    change upper_integral f I = hf.integ'
    linarith
  exact ⟨⟨hbdd, h_eq1⟩, h_eq2⟩

/-- Remark 11.3.8 -/
theorem integ_on_subsingleton {f:ℝ → ℝ} {I: BoundedInterval} (hI: |I|ₗ = 0) :
  IntegrableOn f I ∧ integ f I = 0 := by
  observe : Subsingleton I.toSet
  observe hconst : ConstantOn f I
  convert integ_of_piecewise_const hconst.piecewiseConstantOn
  simp [PiecewiseConstantOn.integ_const' hconst, hI]

/-- Definition 11.3.9 (Riemann sums).  The restriction to positive length J is not needed thanks to various junk value conventions. -/
noncomputable abbrev upper_riemann_sum (f:ℝ → ℝ) {I: BoundedInterval} (P: Partition I) : ℝ :=
  ∑ J ∈ P.intervals, (sSup (f '' (J:Set ℝ))) * |J|ₗ

noncomputable abbrev lower_riemann_sum (f:ℝ → ℝ) {I: BoundedInterval} (P: Partition I) : ℝ :=
  ∑ J ∈ P.intervals, (sInf (f '' (J:Set ℝ))) * |J|ₗ

/-- Lemma 11.3.11 / Exercise 11.3.4 -/
theorem upper_riemann_sum_le {f g: ℝ → ℝ} {I:BoundedInterval} (P: Partition I)
  (hgf: MajorizesOn g f I) (hg: PiecewiseConstantWith g P) :
  upper_riemann_sum f P ≤ integ g I := by
  -- [Exercise solution]
  have hgon : PiecewiseConstantOn g I := ⟨P, hg⟩
  have hinteg : integ g I = PiecewiseConstantWith.integ g P := by
    rw [(integ_of_piecewise_const hgon).2]
    exact PiecewiseConstantOn.integ_def hg
  rw [hinteg]
  apply Finset.sum_le_sum
  intro J hJ
  by_cases hne : (J : Set ℝ).Nonempty
  · have hsup : sSup (f '' (J : Set ℝ)) ≤ constant_value_on g (J : Set ℝ) := by
      apply csSup_le (hne.image f)
      rintro y ⟨x, hxJ, rfl⟩
      have hxI : x ∈ (I : Set ℝ) := P.contains J hJ x hxJ
      have hle : f x ≤ g x := hgf x hxI
      have hgx : g x = constant_value_on g (J : Set ℝ) := (hg J hJ).eq hxJ
      linarith
    exact mul_le_mul_of_nonneg_right hsup (BoundedInterval.length_nonneg J)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [BoundedInterval.length_of_empty hne]
    simp

theorem lower_riemann_sum_ge {f h: ℝ → ℝ} {I:BoundedInterval} (P: Partition I)
  (hfh: MinorizesOn h f I) (hg: PiecewiseConstantWith h P) :
  integ h I ≤ lower_riemann_sum f P := by
  -- [Exercise solution]
  have hhon : PiecewiseConstantOn h I := ⟨P, hg⟩
  have hinteg : integ h I = PiecewiseConstantWith.integ h P := by
    rw [(integ_of_piecewise_const hhon).2]
    exact PiecewiseConstantOn.integ_def hg
  rw [hinteg]
  apply Finset.sum_le_sum
  intro J hJ
  by_cases hne : (J : Set ℝ).Nonempty
  · have hinf : constant_value_on h (J : Set ℝ) ≤ sInf (f '' (J : Set ℝ)) := by
      apply le_csInf (hne.image f)
      rintro y ⟨x, hxJ, rfl⟩
      have hxI : x ∈ (I : Set ℝ) := P.contains J hJ x hxJ
      have hle : h x ≤ f x := hfh x hxI
      have hhx : h x = constant_value_on h (J : Set ℝ) := (hg J hJ).eq hxJ
      linarith
    exact mul_le_mul_of_nonneg_right hinf (BoundedInterval.length_nonneg J)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [BoundedInterval.length_of_empty hne]
    simp

/-- Proposition 11.3.12 / Exercise 11.3.5 -/
theorem upper_integ_le_upper_sum {f:ℝ → ℝ} {I:BoundedInterval} (hf: BddOn f I)
  (P: Partition I): upper_integral f I ≤ upper_riemann_sum f P := by
  -- [Exercise solution]
  classical
  let g : ℝ → ℝ := fun x ↦
    if h : ∃ J ∈ P.intervals, x ∈ J then sSup (f '' (h.choose : Set ℝ)) else 0
  have hg_val : ∀ J ∈ P.intervals, ∀ x ∈ J, g x = sSup (f '' (J : Set ℝ)) := by
    intro J hJ x hxJ
    have hxI : x ∈ I := P.contains J hJ x hxJ
    dsimp only [g]
    split_ifs with h'
    · rw [(P.exists_unique x hxI).unique h'.choose_spec ⟨hJ, hxJ⟩]
    · exact False.elim (h' ⟨J, hJ, hxJ⟩)
  have hmaj : MajorizesOn g f I := by
    intro x hxI
    obtain ⟨J, ⟨hJ, hxJ⟩, _⟩ := P.exists_unique x hxI
    rw [hg_val J hJ x hxJ]
    apply le_csSup
    · obtain ⟨M, hM⟩ := hf
      use M
      rintro y ⟨z, hzJ, rfl⟩
      have hzI : z ∈ (I : Set ℝ) := P.contains J hJ z hzJ
      exact (abs_le.mp (hM z hzI)).2
    · exact ⟨x, hxJ, rfl⟩
  have hgP : PiecewiseConstantWith g P := by
    intro J hJ
    apply ConstantOn.of_const (c := sSup (f '' (J : Set ℝ)))
    intro x hxJ
    exact hg_val J hJ x hxJ
  have hgon : PiecewiseConstantOn g I := ⟨P, hgP⟩
  have hinteg : hgon.integ' = upper_riemann_sum f P := by
    dsimp only [PiecewiseConstantOn.integ']
    rw [PiecewiseConstantOn.integ_def hgP]
    apply Finset.sum_congr rfl
    intro J hJ
    by_cases hne : (J : Set ℝ).Nonempty
    · have hconst : constant_value_on g (J : Set ℝ) = sSup (f '' (J : Set ℝ)) := by
        apply ConstantOn.const_eq hne
        intro x hxJ
        exact hg_val J hJ x hxJ
      rw [hconst]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [BoundedInterval.length_of_empty hne]
      simp
  rw [← hinteg]
  exact upper_integral_le_integ hf hmaj hgon

theorem upper_integ_eq_inf_upper_sum {f:ℝ → ℝ} {I:BoundedInterval} (hf: BddOn f I) :
  upper_integral f I = sInf (.range (fun P : Partition I ↦ upper_riemann_sum f P)) := by
  -- [Exercise solution]
  apply le_antisymm
  · apply le_csInf
    · exact ⟨upper_riemann_sum f ⊥, ⟨⊥, rfl⟩⟩
    · rintro _ ⟨P, rfl⟩
      exact upper_integ_le_upper_sum hf P
  · apply le_csInf (integral_bound_upper_nonempty hf)
    rintro _ ⟨g, ⟨hgf, hg⟩, rfl⟩
    have ⟨P, hP⟩ := hg
    have hbdd : BddBelow (Set.range (fun Q : Partition I ↦ upper_riemann_sum f Q)) := by
      use upper_integral f I
      rintro _ ⟨Q, rfl⟩
      exact upper_integ_le_upper_sum hf Q
    calc sInf (Set.range (fun Q : Partition I ↦ upper_riemann_sum f Q))
        ≤ upper_riemann_sum f P := csInf_le hbdd ⟨P, rfl⟩
      _ ≤ integ g I := upper_riemann_sum_le P hgf hP
      _ = PiecewiseConstantOn.integ g I := (integ_of_piecewise_const hg).2

theorem lower_integ_ge_lower_sum {f:ℝ → ℝ} {I:BoundedInterval} (hf: BddOn f I)
  (P: Partition I): lower_riemann_sum f P ≤ lower_integral f I := by
  -- [Exercise solution]
  classical
  let h : ℝ → ℝ := fun x ↦
    if hp : ∃ J ∈ P.intervals, x ∈ J then sInf (f '' (hp.choose : Set ℝ)) else 0
  have hh_val : ∀ J ∈ P.intervals, ∀ x ∈ J, h x = sInf (f '' (J : Set ℝ)) := by
    intro J hJ x hxJ
    have hxI : x ∈ I := P.contains J hJ x hxJ
    dsimp only [h]
    split_ifs with h'
    · rw [(P.exists_unique x hxI).unique h'.choose_spec ⟨hJ, hxJ⟩]
    · exact False.elim (h' ⟨J, hJ, hxJ⟩)
  have hmin : MinorizesOn h f I := by
    intro x hxI
    obtain ⟨J, ⟨hJ, hxJ⟩, _⟩ := P.exists_unique x hxI
    rw [hh_val J hJ x hxJ]
    apply csInf_le
    · obtain ⟨M, hM⟩ := hf
      use -M
      rintro y ⟨z, hzJ, rfl⟩
      have hzI : z ∈ (I : Set ℝ) := P.contains J hJ z hzJ
      exact (abs_le.mp (hM z hzI)).1
    · exact ⟨x, hxJ, rfl⟩
  have hhP : PiecewiseConstantWith h P := by
    intro J hJ
    apply ConstantOn.of_const (c := sInf (f '' (J : Set ℝ)))
    intro x hxJ
    exact hh_val J hJ x hxJ
  have hhon : PiecewiseConstantOn h I := ⟨P, hhP⟩
  have hinteg : hhon.integ' = lower_riemann_sum f P := by
    dsimp only [PiecewiseConstantOn.integ']
    rw [PiecewiseConstantOn.integ_def hhP]
    apply Finset.sum_congr rfl
    intro J hJ
    by_cases hne : (J : Set ℝ).Nonempty
    · have hconst : constant_value_on h (J : Set ℝ) = sInf (f '' (J : Set ℝ)) := by
        apply ConstantOn.const_eq hne
        intro x hxJ
        exact hh_val J hJ x hxJ
      rw [hconst]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [BoundedInterval.length_of_empty hne]
      simp
  rw [← hinteg]
  exact integ_le_lower_integral hf hmin hhon

theorem lower_integ_eq_sup_lower_sum {f:ℝ → ℝ} {I:BoundedInterval} (hf: BddOn f I) :
  lower_integral f I = sSup (.range (fun P : Partition I ↦ lower_riemann_sum f P)) := by
  -- [Exercise solution]
  apply le_antisymm
  · apply csSup_le (integral_bound_lower_nonempty hf)
    rintro _ ⟨h, ⟨hfh, hh⟩, rfl⟩
    have ⟨P, hP⟩ := hh
    have hbdd : BddAbove (Set.range (fun Q : Partition I ↦ lower_riemann_sum f Q)) := by
      use lower_integral f I
      rintro _ ⟨Q, rfl⟩
      exact lower_integ_ge_lower_sum hf Q
    calc PiecewiseConstantOn.integ h I
        = integ h I := (integ_of_piecewise_const hh).2.symm
      _ ≤ lower_riemann_sum f P := lower_riemann_sum_ge P hfh hP
      _ ≤ sSup (Set.range (fun Q : Partition I ↦ lower_riemann_sum f Q)) :=
          le_csSup hbdd ⟨P, rfl⟩
  · apply csSup_le
    · exact ⟨lower_riemann_sum f ⊥, ⟨⊥, rfl⟩⟩
    · rintro _ ⟨P, rfl⟩
      exact lower_integ_ge_lower_sum hf P

/-- Exercise 11.3.1 (i) -/
theorem MajorizesOn.trans {f g h: ℝ → ℝ} {I: BoundedInterval}
  (hfg: MajorizesOn f g I) (hgh: MajorizesOn g h I) : MajorizesOn f h I := by
  -- [Exercise solution]
  intro x hx
  exact le_trans (hgh x hx) (hfg x hx)

/-- Exercise 11.3.1 (ii) -/
theorem MajorizesOn.anti_symm {f g: ℝ → ℝ} {I: BoundedInterval}:
  (∀ x ∈ (I:Set ℝ), f x = g x) ↔ MajorizesOn f g I ∧ MajorizesOn g f I := by
  -- [Exercise solution]
  constructor
  · intro heq
    constructor
    · intro x hx
      rw [heq x hx]
    · intro x hx
      rw [heq x hx]
  · rintro ⟨hfg, hgf⟩ x hx
    exact le_antisymm (hgf x hx) (hfg x hx)

/-- Exercise 11.3.2 -/
def MajorizesOn.of_add : Decidable ( ∀ (f g h:ℝ → ℝ) (I:BoundedInterval) (hfg: MajorizesOn f g I),
 MajorizesOn (f+h) (g+h) I) := by
  -- [Exercise solution]
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`.
  apply isTrue
  intro f g h I hfg x hx
  show g x + h x ≤ f x + h x
  linarith [hfg x hx]

def MajorizesOn.of_mul : Decidable ( ∀ (f g h:ℝ → ℝ) (I:BoundedInterval) (hfg: MajorizesOn f g I),
 MajorizesOn (f*h) (g*h) I) := by
  -- [Exercise solution]
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`.
  apply isFalse
  intro H
  have hmaj : MajorizesOn (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 1) := by
    intro x _
    norm_num
  have hmul := H (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -1) (Icc 0 1) hmaj
  have h0 := hmul 0 (by simp)
  norm_num at h0

def MajorizesOn.of_smul : Decidable ( ∀ (f g:ℝ → ℝ) (c:ℝ) (I:BoundedInterval) (hfg: MajorizesOn f g I),
 MajorizesOn (c • f) (c • g) I) := by
  -- [Exercise solution]
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`.
  apply isFalse
  intro H
  have hmaj : MajorizesOn (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 1) := by
    intro x _
    norm_num
  have hsmul := H (fun _ ↦ 1) (fun _ ↦ 0) (-1) (Icc 0 1) hmaj
  have h0 := hsmul 0 (by simp)
  norm_num at h0


end Chapter11
