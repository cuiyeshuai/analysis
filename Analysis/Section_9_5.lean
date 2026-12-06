import Mathlib.Tactic
import Mathlib.Basic.Real.Sign
import Analysis.Section_9_3
import Analysis.Section_9_4

/-!
# Analysis I, Section 9.5: Left and right limits

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Left and right limits.
-/

namespace Chapter9

/-- Definition 9.5.1.  We give left and right limits the "junk" value of 0 if the limit does not exist. -/
abbrev RightLimitExists (X: Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) : Prop := ∃ L, (nhdsWithin x₀ (X ∩ .Ioi x₀)).Tendsto f (nhds L)

open Classical in
noncomputable abbrev right_limit (X: Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) : ℝ := if h : RightLimitExists X f x₀ then h.choose else 0

abbrev LeftLimitExists (X: Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) : Prop := ∃ L, (nhdsWithin x₀ (X ∩ .Iio x₀)).Tendsto f (nhds L)

open Classical in
noncomputable abbrev left_limit (X: Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) : ℝ := if h: LeftLimitExists X f x₀ then h.choose else 0

theorem right_limit.eq {X: Set ℝ} {f: ℝ → ℝ} {x₀:ℝ} {L:ℝ} (had: AdherentPt x₀ (X ∩ .Ioi x₀))
  (h: (nhdsWithin x₀ (X ∩ .Ioi x₀)).Tendsto f (nhds L)) : RightLimitExists X f x₀ ∧ right_limit X f x₀ = L := by
  have h' : RightLimitExists X f x₀ := by use L
  simp [right_limit, h']
  have hne : (nhdsWithin x₀ (X ∩ .Ioi x₀)).NeBot := by
    rwa [←mem_closure_iff_nhdsWithin_neBot, closure_def']
  exact tendsto_nhds_unique h'.choose_spec h

theorem left_limit.eq {X: Set ℝ} {f: ℝ → ℝ} {x₀:ℝ} {L:ℝ} (had: AdherentPt x₀ (X ∩ .Iio x₀))
  (h: (nhdsWithin x₀ (X ∩ .Iio x₀)).Tendsto f (nhds L)) : LeftLimitExists X f x₀ ∧ left_limit X f x₀ = L := by
  have h' : LeftLimitExists X f x₀ := by use L
  simp [left_limit, h']
  have hne : (nhdsWithin x₀ (X ∩ .Iio x₀)).NeBot := by
    rwa [←mem_closure_iff_nhdsWithin_neBot, closure_def']
  exact tendsto_nhds_unique h'.choose_spec h

theorem right_limit.eq' {X: Set ℝ} {f: ℝ → ℝ} {x₀:ℝ} (h: RightLimitExists X f x₀) :
  (nhdsWithin x₀ (X ∩ .Ioi x₀)).Tendsto f (nhds (right_limit X f x₀)) := by
  simp [right_limit, h]; exact h.choose_spec

theorem left_limit.eq' {X: Set ℝ} {f: ℝ → ℝ} {x₀:ℝ} (h: LeftLimitExists X f x₀) :
  (nhdsWithin x₀ (X ∩ .Iio x₀)).Tendsto f (nhds (left_limit X f x₀)) := by
  simp [left_limit, h]; exact h.choose_spec

private lemma adherentPt_univ_Ioi_zero : AdherentPt 0 ((.univ : Set ℝ) ∩ .Ioi 0) := by
  intro ε hε
  use ε
  exact ⟨⟨trivial, hε⟩, by simp [abs_of_pos hε]⟩

private lemma adherentPt_univ_Iio_zero : AdherentPt 0 ((.univ : Set ℝ) ∩ .Iio 0) := by
  intro ε hε
  use -ε
  exact ⟨⟨trivial, neg_lt_zero.mpr hε⟩, by simp [abs_of_pos hε]⟩

private lemma sign_right_limit_zero :
    RightLimitExists .univ Real.sign 0 ∧ right_limit .univ Real.sign 0 = 1 := by
  apply right_limit.eq adherentPt_univ_Ioi_zero
  rw [← Convergesto.iff]
  intro ε hε
  use 1, (by norm_num)
  intro x hx
  have hx_pos : 0 < x := hx.1.2
  have hsign : Real.sign x = 1 := by
    simp [Real.sign_def, not_lt.mpr hx_pos.le, hx_pos]
  rw [hsign]
  simpa using hε

private lemma sign_left_limit_zero :
    LeftLimitExists .univ Real.sign 0 ∧ left_limit .univ Real.sign 0 = -1 := by
  apply left_limit.eq adherentPt_univ_Iio_zero
  rw [← Convergesto.iff]
  intro ε hε
  use 1, (by norm_num)
  intro x hx
  have hx_neg : x < 0 := hx.1.2
  have hsign : Real.sign x = -1 := by
    simp [Real.sign_def, hx_neg]
  rw [hsign]
  simpa using hε

/-- Example 9.5.2.  The second part of this example is no longer operative as we assign "junk" values to our functions instead of leaving them undefined. -/
example : right_limit .univ Real.sign 0 = 1 := by
  -- [Exercise solution]
  exact sign_right_limit_zero.2

example : left_limit .univ Real.sign 0 = -1 := by
  -- [Exercise solution]
  exact sign_left_limit_zero.2

theorem right_limit.conv {X: Set ℝ} {f: ℝ → ℝ} {x₀:ℝ} (had: AdherentPt x₀ (X ∩ .Ioi x₀))
  (h: RightLimitExists X f x₀)
  (a:ℕ → ℝ) (ha: ∀ n, a n ∈ X ∩ .Ioi x₀)
  (hconv: Filter.atTop.Tendsto a (nhds x₀)) :
  Filter.atTop.Tendsto (fun n ↦ f (a n)) (nhds (right_limit X f x₀)) := by
  obtain ⟨L, hL⟩ := h
  apply Convergesto.comp _ ha hconv
  rwa [Convergesto.iff, (eq had hL).2]

theorem left_limit.conv {X: Set ℝ} {f: ℝ → ℝ} {x₀:ℝ} (had: AdherentPt x₀ (X ∩ .Iio x₀))
  (h: LeftLimitExists X f x₀)
  (a:ℕ → ℝ) (ha: ∀ n, a n ∈ X ∩ .Iio x₀)
  (hconv: Filter.atTop.Tendsto a (nhds x₀)) :
  Filter.atTop.Tendsto (fun n ↦ f (a n)) (nhds (left_limit X f x₀)) := by
  obtain ⟨L, hL⟩ := h
  apply Convergesto.comp _ ha hconv
  rwa [Convergesto.iff, (eq had hL).2]

/-- Proposition 9.5.3 -/
theorem ContinuousAt.iff_eq_left_right_limit {X: Set ℝ} {f: ℝ → ℝ} {x₀:ℝ} (h: x₀ ∈ X)
  (had_left: AdherentPt x₀ (X ∩ .Iio x₀)) (had_right: AdherentPt x₀ (X ∩ .Ioi x₀)) :
  ContinuousWithinAt f X x₀ ↔ (RightLimitExists X f x₀ ∧ right_limit X f x₀ = f x₀) ∧ (LeftLimitExists X f x₀ ∧ left_limit X f x₀ = f x₀) := by
  -- This proof is written to follow the structure of the original text.
  constructor
  . -- [Exercise solution]
    intro hc
    rw [ContinuousWithinAt.iff] at hc
    have hright : (nhdsWithin x₀ (X ∩ .Ioi x₀)).Tendsto f (nhds (f x₀)) := by
      rw [← Convergesto.iff]
      exact hc.restrict Set.inter_subset_left
    have hleft : (nhdsWithin x₀ (X ∩ .Iio x₀)).Tendsto f (nhds (f x₀)) := by
      rw [← Convergesto.iff]
      exact hc.restrict Set.inter_subset_left
    exact ⟨right_limit.eq had_right hright, left_limit.eq had_left hleft⟩
  intro ⟨ ⟨ hre, hright⟩, ⟨ hle, lheft ⟩ ⟩
  set L := f x₀
  have := (ContinuousWithinAt.tfae X f x₀).out 1 3
  rw [this]
  intro ε hε
  apply right_limit.eq' at hre
  apply left_limit.eq' at hle
  rw [hright, ←Convergesto.iff] at hre
  rw [lheft, ←Convergesto.iff] at hle
  simp [Convergesto, Real.CloseNear, Real.CloseFn] at hre hle
  obtain ⟨δ_plus, hδ_plus, hre⟩ := hre ε hε
  obtain ⟨δ_minus, hδ_minus, hle⟩ := hle ε hε
  use min δ_plus δ_minus, (by positivity)
  intro x hx hxx₀
  obtain hlt | rfl | hgt := lt_trichotomy x x₀
  . -- [Exercise solution]
    rw [abs_lt] at hxx₀
    have hlt_min : min δ_plus δ_minus ≤ δ_minus := min_le_right _ _
    exact hle x hx hlt (by linarith) (by linarith)
  . -- [Exercise solution]
    simpa using hε
  -- [Exercise solution]
  rw [abs_lt] at hxx₀
  have hlt_min : min δ_plus δ_minus ≤ δ_plus := min_le_left _ _
  exact hre x hx hgt (by linarith) (by linarith)

abbrev HasJumpDiscontinuity (X: Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) : Prop :=
  RightLimitExists X f x₀ ∧ LeftLimitExists X f x₀ ∧ right_limit X f x₀ ≠ left_limit X f x₀

example : HasJumpDiscontinuity .univ Real.sign 0 := by
  -- [Exercise solution]
  have hright := sign_right_limit_zero
  have hleft := sign_left_limit_zero
  refine ⟨hright.1, hleft.1, ?_⟩
  rw [hright.2, hleft.2]
  norm_num

abbrev HasRemovableDiscontinuity (X: Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) : Prop :=
  RightLimitExists X f x₀ ∧ LeftLimitExists X f x₀ ∧ right_limit X f x₀ = left_limit X f x₀
  ∧ right_limit X f x₀ ≠ f x₀

example : HasRemovableDiscontinuity .univ f_9_3_17 0 := by
  -- [Exercise solution]
  have hright : RightLimitExists .univ f_9_3_17 0 ∧ right_limit .univ f_9_3_17 0 = 0 := by
    apply right_limit.eq adherentPt_univ_Ioi_zero
    rw [← Convergesto.iff]
    intro ε hε
    use 1, (by norm_num)
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx.1.2
    simp [f_9_3_17, hx_ne, hε]
  have hleft : LeftLimitExists .univ f_9_3_17 0 ∧ left_limit .univ f_9_3_17 0 = 0 := by
    apply left_limit.eq adherentPt_univ_Iio_zero
    rw [← Convergesto.iff]
    intro ε hε
    use 1, (by norm_num)
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_lt hx.1.2
    simp [f_9_3_17, hx_ne, hε]
  refine ⟨hright.1, hleft.1, ?_, ?_⟩
  · rw [hright.2, hleft.2]
  · rw [hright.2]
    simp [f_9_3_17]

private lemma not_rightLimit_inv_zero : ¬ RightLimitExists .univ (fun x ↦ 1/x) 0 := by
  intro ⟨L, hL⟩
  rw [← Convergesto.iff] at hL
  obtain ⟨δ, hδ, hclose⟩ := hL 1 (by norm_num)
  set x := min (δ / 2) (1 / (|L| + 2))
  have hx_pos : 0 < x := lt_min (by positivity) (by positivity)
  have hx_lt : x < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hx_mem : x ∈ (Set.univ ∩ Set.Ioi (0 : ℝ)) ∩ Set.Ioo (0 - δ) (0 + δ) := by
    refine ⟨⟨trivial, hx_pos⟩, ⟨by linarith, by linarith⟩⟩
  have h1 := hclose x hx_mem
  have hx_le : x ≤ 1 / (|L| + 2) := min_le_right _ _
  have hinv : |L| + 2 ≤ 1 / x := by
    rw [le_div_iff₀ hx_pos]
    rw [le_div_iff₀ (by positivity)] at hx_le
    linarith
  have h_abs1 : L ≤ |L| := le_abs_self L
  have h_abs2 : 1 / x - L ≤ |1 / x - L| := le_abs_self _
  linarith

example : ¬ HasRemovableDiscontinuity .univ (fun x ↦ 1/x) 0 := by
  -- [Exercise solution]
  intro h
  exact not_rightLimit_inv_zero h.1

example : ¬ HasJumpDiscontinuity .univ (fun x ↦ 1/x) 0 := by
  -- [Exercise solution]
  intro h
  exact not_rightLimit_inv_zero h.1

/- Exercise 9.5.1: Write down a definition of what it would mean for a limit of a function to be `+∞` or `-∞`, apply to `fun x ↦ 1/x`, and state and prove a version of Proposition 9.3.9. -/


end Chapter9
