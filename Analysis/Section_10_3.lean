import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Analysis I, Section 10.3: Monotone functions and derivatives

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Relations between monotonicity and differentiability.

-/

namespace Chapter10

/-- Proposition 10.3.1 / Exercise 10.3.1 -/
theorem derivative_of_monotone (X:Set ℝ) {x₀:ℝ} (hx₀: ClusterPt x₀ (.principal (X \ {x₀})))
  {f:ℝ → ℝ} (hmono: Monotone f) (hderiv: DifferentiableWithinAt ℝ f X x₀) :
    derivWithin f X x₀ ≥ 0 := by
  -- [Exercise solution]
  have hL : HasDerivWithinAt f (derivWithin f X x₀) X x₀ := hderiv.hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope, slope_fun_def_field] at hL
  have hne : (nhdsWithin x₀ (X \ {x₀})).NeBot := hx₀.neBot
  have hnonneg : ∀ x ∈ X \ {x₀}, 0 ≤ (f x - f x₀) / (x - x₀) := by
    intro x hx
    rcases lt_or_gt_of_ne hx.2 with hlt | hgt
    · apply div_nonneg_of_nonpos
      · linarith [hmono hlt.le]
      · linarith
    · apply div_nonneg
      · linarith [hmono hgt.le]
      · linarith
  exact ge_of_tendsto hL (eventually_nhdsWithin_of_forall hnonneg)

theorem derivative_of_antitone (X:Set ℝ) {x₀:ℝ} (hx₀: ClusterPt x₀ (.principal (X \ {x₀})))
  {f:ℝ → ℝ} (hmono: Antitone f) (hderiv: DifferentiableWithinAt ℝ f X x₀) :
    derivWithin f X x₀ ≤ 0 := by
  -- [Exercise solution]
  have hL : HasDerivWithinAt f (derivWithin f X x₀) X x₀ := hderiv.hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope, slope_fun_def_field] at hL
  have hne : (nhdsWithin x₀ (X \ {x₀})).NeBot := hx₀.neBot
  have hnonpos : ∀ x ∈ X \ {x₀}, (f x - f x₀) / (x - x₀) ≤ 0 := by
    intro x hx
    rcases lt_or_gt_of_ne hx.2 with hlt | hgt
    · apply div_nonpos_of_nonneg_of_nonpos
      · linarith [hmono hlt.le]
      · linarith
    · apply div_nonpos_of_nonpos_of_nonneg
      · linarith [hmono hgt.le]
      · linarith
  exact le_of_tendsto hL (eventually_nhdsWithin_of_forall hnonpos)

/-- Proposition 10.3.3 / Exercise 10.3.4 -/
theorem strictMono_of_positive_derivative {a b:ℝ} {f:ℝ → ℝ}
  (hderiv: DifferentiableOn ℝ f (.Icc a b)) (hpos: ∀ x ∈ Set.Ioo a b, derivWithin f (.Icc a b) x > 0) :
    StrictMonoOn f (.Icc a b) := by
  -- [Exercise solution]
  intro x hx y hy hxy
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  have hcont : ContinuousOn f (.Icc x y) := hderiv.continuousOn.mono hsub
  have hdiff : DifferentiableOn ℝ f (.Ioo x y) := hderiv.mono (Set.Ioo_subset_Icc_self.trans hsub)
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hxy hcont hdiff
  have hc_ab : c ∈ Set.Ioo a b := Set.Ioo_subset_Ioo hx.1 hy.2 hc
  have hnhds : Set.Icc a b ∈ nhds c := Icc_mem_nhds hc_ab.1 hc_ab.2
  have hderiv_eq : derivWithin f (.Icc a b) c = deriv f c := derivWithin_of_mem_nhds hnhds
  have hc_pos : 0 < (f y - f x) / (y - x) := by
    rw [← hslope, ← hderiv_eq]
    exact hpos c hc_ab
  have hyx : 0 < y - x := sub_pos.mpr hxy
  exact sub_pos.mp ((div_pos_iff_of_pos_right hyx).mp hc_pos)

theorem strictAnti_of_negative_derivative {a b:ℝ} {f:ℝ → ℝ}
  (hderiv: DifferentiableOn ℝ f (.Icc a b)) (hneg: ∀ x ∈ Set.Ioo a b, derivWithin f (.Icc a b) x < 0) :
    StrictAntiOn f (.Icc a b) := by
  -- [Exercise solution]
  intro x hx y hy hxy
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  have hcont : ContinuousOn f (.Icc x y) := hderiv.continuousOn.mono hsub
  have hdiff : DifferentiableOn ℝ f (.Ioo x y) := hderiv.mono (Set.Ioo_subset_Icc_self.trans hsub)
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hxy hcont hdiff
  have hc_ab : c ∈ Set.Ioo a b := Set.Ioo_subset_Ioo hx.1 hy.2 hc
  have hnhds : Set.Icc a b ∈ nhds c := Icc_mem_nhds hc_ab.1 hc_ab.2
  have hderiv_eq : derivWithin f (.Icc a b) c = deriv f c := derivWithin_of_mem_nhds hnhds
  have hc_neg : (f y - f x) / (y - x) < 0 := by
    rw [← hslope, ← hderiv_eq]
    exact hneg c hc_ab
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have h_neg : f y - f x < 0 := by
    by_contra h_ge
    have h_ge' : 0 ≤ f y - f x := not_lt.mp h_ge
    have : 0 ≤ (f y - f x) / (y - x) := div_nonneg h_ge' hyx.le
    linarith
  exact sub_neg.mp h_neg

/-- Example 10.3.2 -/
example : ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧ ¬ DifferentiableAt ℝ f 0 := by
  -- [Exercise solution]
  refine ⟨fun x ↦ 2 * x + |x|, ?_, ?_, ?_⟩
  · fun_prop
  · intro x y hxy
    have h_abs : -(y - x) ≤ |y| - |x| := by
      have := abs_sub_abs_le_abs_sub x y
      rw [abs_of_neg (sub_neg.mpr hxy)] at this
      linarith
    linarith
  · intro hdiff
    have h_abs : DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 := by
      have h_sub : (fun x : ℝ ↦ |x|) = (fun x : ℝ ↦ (2 * x + |x|) - 2 * x) := by
        ext x
        ring
      rw [h_sub]
      exact hdiff.sub (by fun_prop)
    have hL := h_abs.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field] at hL
    have h_pos : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).Tendsto
        (fun x : ℝ ↦ (|x| - |0|) / (x - 0)) (nhds (deriv (fun x : ℝ ↦ |x|) 0)) :=
      hL.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
    have h_neg : (nhdsWithin (0 : ℝ) (Set.Iio 0)).Tendsto
        (fun x : ℝ ↦ (|x| - |0|) / (x - 0)) (nhds (deriv (fun x : ℝ ↦ |x|) 0)) :=
      hL.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_lt hx)
    have h1 : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).Tendsto
        (fun x : ℝ ↦ (|x| - |0|) / (x - 0)) (nhds 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx_pos : 0 < x := hx
      rw [abs_zero, sub_zero, sub_zero, abs_of_pos hx_pos, div_self hx_pos.ne']
    have h2 : (nhdsWithin (0 : ℝ) (Set.Iio 0)).Tendsto
        (fun x : ℝ ↦ (|x| - |0|) / (x - 0)) (nhds (-1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx_neg : x < 0 := hx
      rw [abs_zero, sub_zero, sub_zero, abs_of_neg hx_neg, neg_div, div_self hx_neg.ne]
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have : (nhdsWithin (0 : ℝ) (Set.Iio 0)).NeBot := nhdsWithin_Iio_neBot le_rfl
    have hd1 : deriv (fun x : ℝ ↦ |x|) 0 = 1 := tendsto_nhds_unique h_pos h1
    have hd2 : deriv (fun x : ℝ ↦ |x|) 0 = -1 := tendsto_nhds_unique h_neg h2
    linarith

/-- Exercise 10.3.3 -/
example : ∃ f: ℝ → ℝ, StrictMono f ∧ Differentiable ℝ f ∧ deriv f 0 = 0 := by
  -- [Exercise solution]
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (t * t)) (1 * (x * x) + x * (1 * x + x * 1)) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_id x).mul (hasDerivAt_id x))
    have h_eq : (fun t : ℝ ↦ t ^ 3) = (fun t : ℝ ↦ t * (t * t)) := by
      ext t
      ring
    have h_val : 1 * (x * x) + x * (1 * x + x * 1) = 3 * x ^ 2 := by ring
    rw [h_eq, ← h_val]
    exact h1
  refine ⟨fun x ↦ x ^ 3, ?_, ?_, ?_⟩
  · exact Odd.strictMono_pow (by decide : Odd 3)
  · exact fun x ↦ (hderiv x).differentiableAt
  · rw [(hderiv 0).deriv]
    norm_num

/-- Exercise 10.3.5 -/
example : ∃ (X : Set ℝ) (f : ℝ → ℝ), DifferentiableOn ℝ f X ∧
  (∀ x ∈ X, derivWithin f X x > 0) ∧ ¬ StrictMonoOn f X := by
  -- [Exercise solution]
  let X : Set ℝ := Set.Iio 0 ∪ Set.Ioi 0
  let f : ℝ → ℝ := fun x ↦ if x < 0 then x else x - 10
  have h_diff : ∀ x ∈ X, HasDerivAt f 1 x := by
    intro x hx
    rcases hx with hlt | hgt
    · have h_eq : Set.EqOn f id (Set.Iio 0) := fun y hy ↦ by
        simp [f, Set.mem_Iio.mp hy]
      apply (hasDerivAt_id x).congr_of_eventuallyEq
      exact Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Iio 0, isOpen_Iio.mem_nhds hlt, h_eq⟩
    · have h_eq : Set.EqOn f (fun y ↦ y - 10) (Set.Ioi 0) := fun y hy ↦ by
        simp [f, not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hy))]
      apply ((hasDerivAt_id x).sub_const 10).congr_of_eventuallyEq
      exact Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds hgt, h_eq⟩
  refine ⟨X, f, ?_, ?_, ?_⟩
  · intro x hx
    exact (h_diff x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    have hX_open : IsOpen X := isOpen_Iio.union isOpen_Ioi
    rw [derivWithin_of_mem_nhds (hX_open.mem_nhds hx), (h_diff x hx).deriv]
    norm_num
  · intro hmono
    have h1 : (-1 : ℝ) ∈ X := Or.inl (by norm_num)
    have h2 : (1 : ℝ) ∈ X := Or.inr (by norm_num)
    have hlt : f (-1) < f 1 := hmono h1 h2 (by norm_num)
    simp [f] at hlt
    norm_num at hlt

end Chapter10
