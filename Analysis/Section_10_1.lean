import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
/-!
# Analysis I, Section 10.1: Basic definitions

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- API for Mathlib's {name}`HasDerivWithinAt`, {name}`derivWithin`, and {name}`DifferentiableWithinAt`.

Note that the Mathlib conventions differ slightly from that in the text, in that
differentiability is defined even at points that are not limit points of the domain;
derivatives in such cases may not be unique, but {name}`derivWithin` still selects one such
derivative in such cases (or {lean}`0`, if no derivative exists).

-/

namespace Chapter10

variable (x₀ : ℝ)

/-- Definition 10.1.1 (Differentiability at a point).  For the Mathlib notion {name}`HasDerivWithinAt`, the
hypothesis that {name}`x₀` is a limit point is not needed. -/
theorem _root_.HasDerivWithinAt.iff (X: Set ℝ) (x₀ : ℝ) (f: ℝ → ℝ)
  (L:ℝ) :
  HasDerivWithinAt f L X x₀ ↔ (nhdsWithin x₀ (X \ {x₀})).Tendsto (fun x ↦ (f x - f x₀) / (x - x₀))
   (nhds L) :=  by
  rw [hasDerivWithinAt_iff_tendsto_slope, iff_iff_eq, slope_fun_def_field]

theorem _root_.DifferentiableWithinAt.iff (X: Set ℝ) (x₀ : ℝ) (f: ℝ → ℝ) :
  DifferentiableWithinAt ℝ f X x₀ ↔ ∃ L, HasDerivWithinAt f L X x₀ := by
  constructor
  . intro h; use derivWithin f X x₀; exact h.hasDerivWithinAt
  intro ⟨ L, h ⟩; exact h.differentiableWithinAt

theorem _root_.DifferentiableWithinAt.of_hasDeriv {X: Set ℝ} {x₀ : ℝ} {f: ℝ → ℝ} {L:ℝ}
  (hL: HasDerivWithinAt f L X x₀) : DifferentiableWithinAt ℝ f X x₀ := by
  rw [DifferentiableWithinAt.iff]; use L


theorem derivative_unique {X: Set ℝ} {x₀ : ℝ}
  (hx₀: ClusterPt x₀ (.principal (X \ {x₀}))) {f: ℝ → ℝ} {L L':ℝ}
  (hL: HasDerivWithinAt f L X x₀) (hL': HasDerivWithinAt f L' X x₀) :
  L = L' := by
    rw [_root_.HasDerivWithinAt.iff] at hL hL'
    rw [ClusterPt.eq_1] at hx₀
    solve_by_elim [tendsto_nhds_unique]

#check DifferentiableWithinAt.hasDerivWithinAt

theorem derivative_unique' (X: Set ℝ) {x₀ : ℝ}
  (hx₀: ClusterPt x₀ (.principal (X \ {x₀}))) {f: ℝ → ℝ} {L :ℝ}
  (hL: HasDerivWithinAt f L X x₀)
  (hdiff : DifferentiableWithinAt ℝ f X x₀):
  L = derivWithin f X x₀ := by
  solve_by_elim [derivative_unique, DifferentiableWithinAt.hasDerivWithinAt]


/-- Example 10.1.3 -/
example (x₀:ℝ) : HasDerivWithinAt (fun x ↦ x^2) (2 * x₀) .univ x₀ := by
  -- [Exercise solution]
  rw [HasDerivWithinAt.iff]
  have h_eq : ∀ x ∈ (.univ \ {x₀} : Set ℝ), (x^2 - x₀^2) / (x - x₀) = x + x₀ := by
    intro x hx
    have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx.2
    calc (x^2 - x₀^2) / (x - x₀)
      _ = ((x - x₀) * (x + x₀)) / (x - x₀) := by ring
      _ = x + x₀ := mul_div_cancel_left₀ _ hne
  rw [Filter.tendsto_congr' (eventually_nhdsWithin_of_forall h_eq)]
  have h_lim : Filter.Tendsto (fun x : ℝ ↦ x + x₀) (nhds x₀) (nhds (2 * x₀)) := by
    have : 2 * x₀ = x₀ + x₀ := by ring
    rw [this]
    exact continuousAt_id.add continuousAt_const
  exact h_lim.mono_left nhdsWithin_le_nhds

example (x₀:ℝ) : DifferentiableWithinAt ℝ (fun x ↦ x^2) .univ x₀ := by
  -- [Exercise solution]
  apply DifferentiableWithinAt.of_hasDeriv (L := 2 * x₀)
  rw [HasDerivWithinAt.iff]
  have h_eq : ∀ x ∈ (.univ \ {x₀} : Set ℝ), (x^2 - x₀^2) / (x - x₀) = x + x₀ := by
    intro x hx
    have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx.2
    calc (x^2 - x₀^2) / (x - x₀)
      _ = ((x - x₀) * (x + x₀)) / (x - x₀) := by ring
      _ = x + x₀ := mul_div_cancel_left₀ _ hne
  rw [Filter.tendsto_congr' (eventually_nhdsWithin_of_forall h_eq)]
  have h_lim : Filter.Tendsto (fun x : ℝ ↦ x + x₀) (nhds x₀) (nhds (2 * x₀)) := by
    have : 2 * x₀ = x₀ + x₀ := by ring
    rw [this]
    exact continuousAt_id.add continuousAt_const
  exact h_lim.mono_left nhdsWithin_le_nhds

example (x₀:ℝ) : derivWithin (fun x ↦ x^2) .univ x₀ = 2 * x₀ := by
  -- [Exercise solution]
  have hx₀ : ClusterPt x₀ (.principal (.univ \ {x₀})) := by
    change (nhdsWithin x₀ (.univ \ {x₀})).NeBot
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    refine ⟨x₀ + ε / 2, ⟨Set.mem_univ _, by rw [Set.mem_singleton_iff]; linarith⟩, ?_⟩
    rw [Real.dist_eq]
    have h_abs : |x₀ - (x₀ + ε / 2)| = ε / 2 := by
      have : x₀ - (x₀ + ε / 2) = -(ε / 2) := by ring
      rw [this, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hL : HasDerivWithinAt (fun x ↦ x^2) (2 * x₀) .univ x₀ := by
    rw [HasDerivWithinAt.iff]
    have h_eq : ∀ x ∈ (.univ \ {x₀} : Set ℝ), (x^2 - x₀^2) / (x - x₀) = x + x₀ := by
      intro x hx
      have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx.2
      calc (x^2 - x₀^2) / (x - x₀)
        _ = ((x - x₀) * (x + x₀)) / (x - x₀) := by ring
        _ = x + x₀ := mul_div_cancel_left₀ _ hne
    rw [Filter.tendsto_congr' (eventually_nhdsWithin_of_forall h_eq)]
    have h_lim : Filter.Tendsto (fun x : ℝ ↦ x + x₀) (nhds x₀) (nhds (2 * x₀)) := by
      have : 2 * x₀ = x₀ + x₀ := by ring
      rw [this]
      exact continuousAt_id.add continuousAt_const
    exact h_lim.mono_left nhdsWithin_le_nhds
  exact (derivative_unique' .univ hx₀ hL (DifferentiableWithinAt.of_hasDeriv hL)).symm

/-- Remark 10.1.4 -/
example (X: Set ℝ) (x₀ : ℝ) {f g: ℝ → ℝ} (hfg: f = g):
  DifferentiableWithinAt ℝ f X x₀ ↔ DifferentiableWithinAt ℝ g X x₀ := by rw [hfg]


example (X: Set ℝ) (x₀ : ℝ) {f g: ℝ → ℝ} (L:ℝ) (hfg: f = g):
  HasDerivWithinAt f L X x₀ ↔ HasDerivWithinAt g L X x₀ := by rw [hfg]

example : ∃ (X: Set ℝ) (x₀ :ℝ) (f g: ℝ → ℝ) (L:ℝ) (hfg: f x₀ = g x₀),
  HasDerivWithinAt f L X x₀ ∧ ¬ HasDerivWithinAt g L X x₀ := by
  -- [Exercise solution]
  refine ⟨.univ, 0, (fun _ ↦ 0), (fun x ↦ x), 0, rfl, ?_, ?_⟩
  · rw [HasDerivWithinAt.iff]
    simp only [sub_self, zero_div]
    exact tendsto_const_nhds
  · intro hg
    rw [HasDerivWithinAt.iff] at hg
    have h_eq : ∀ x ∈ (.univ \ {0} : Set ℝ), (x - 0) / (x - 0) = (1 : ℝ) := by
      intro x hx
      exact div_self (sub_ne_zero.mpr hx.2)
    have h_one : (nhdsWithin (0 : ℝ) (.univ \ {0})).Tendsto (fun x ↦ (x - 0) / (x - 0)) (nhds 1) := by
      rw [Filter.tendsto_congr' (eventually_nhdsWithin_of_forall h_eq)]
      exact tendsto_const_nhds
    have h_nebot : (nhdsWithin (0 : ℝ) (.univ \ {0})).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
      intro ε hε
      refine ⟨ε / 2, ⟨Set.mem_univ _, ne_of_gt (half_pos hε)⟩, ?_⟩
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have h_contr : (0 : ℝ) = 1 := tendsto_nhds_unique hg h_one
    norm_num at h_contr

/-- Example 10.1.6 -/

abbrev f_10_1_6 : ℝ → ℝ := abs

example : (nhdsWithin 0 (.Ioi 0)).Tendsto (fun x ↦ (f_10_1_6 x - f_10_1_6 0) / (x - 0)) (nhds 1) := by
  -- [Exercise solution]
  have h_eq : ∀ x ∈ Set.Ioi (0 : ℝ), (f_10_1_6 x - f_10_1_6 0) / (x - 0) = 1 := by
    intro x hx
    have hpos : 0 < x := hx
    simp only [f_10_1_6, abs_zero, sub_zero, abs_of_pos hpos]
    exact div_self (ne_of_gt hpos)
  rw [Filter.tendsto_congr' (eventually_nhdsWithin_of_forall h_eq)]
  exact tendsto_const_nhds

example : (nhdsWithin 0 (.Iio 0)).Tendsto (fun x ↦ (f_10_1_6 x - f_10_1_6 0) / (x - 0)) (nhds (-1)) := by
  -- [Exercise solution]
  have h_eq : ∀ x ∈ Set.Iio (0 : ℝ), (f_10_1_6 x - f_10_1_6 0) / (x - 0) = -1 := by
    intro x hx
    have hneg : x < 0 := hx
    simp only [f_10_1_6, abs_zero, sub_zero, abs_of_neg hneg]
    rw [neg_div, div_self (ne_of_lt hneg)]
  rw [Filter.tendsto_congr' (eventually_nhdsWithin_of_forall h_eq)]
  exact tendsto_const_nhds

example : ¬ ∃ L, (nhdsWithin 0 (.univ \ {0})).Tendsto (fun x ↦ (f_10_1_6 x - f_10_1_6 0) / (x - 0))
   (nhds L) := by
  -- [Exercise solution]
  rintro ⟨L, hL⟩
  have h_pos : (nhdsWithin (0 : ℝ) (.Ioi 0)).Tendsto (fun x ↦ (f_10_1_6 x - f_10_1_6 0) / (x - 0)) (nhds L) := by
    apply hL.mono_left
    apply nhdsWithin_mono 0
    intro x hx
    exact ⟨Set.mem_univ _, ne_of_gt hx⟩
  have h_neg : (nhdsWithin (0 : ℝ) (.Iio 0)).Tendsto (fun x ↦ (f_10_1_6 x - f_10_1_6 0) / (x - 0)) (nhds L) := by
    apply hL.mono_left
    apply nhdsWithin_mono 0
    intro x hx
    exact ⟨Set.mem_univ _, ne_of_lt hx⟩
  have h1 : (nhdsWithin (0 : ℝ) (.Ioi 0)).Tendsto (fun x ↦ (f_10_1_6 x - f_10_1_6 0) / (x - 0)) (nhds 1) := by
    have h_eq : ∀ x ∈ Set.Ioi (0 : ℝ), (f_10_1_6 x - f_10_1_6 0) / (x - 0) = 1 := by
      intro x hx
      have hpos : 0 < x := hx
      simp only [f_10_1_6, abs_zero, sub_zero, abs_of_pos hpos]
      exact div_self (ne_of_gt hpos)
    rw [Filter.tendsto_congr' (eventually_nhdsWithin_of_forall h_eq)]
    exact tendsto_const_nhds
  have h_1 : (nhdsWithin (0 : ℝ) (.Iio 0)).Tendsto (fun x ↦ (f_10_1_6 x - f_10_1_6 0) / (x - 0)) (nhds (-1)) := by
    have h_eq : ∀ x ∈ Set.Iio (0 : ℝ), (f_10_1_6 x - f_10_1_6 0) / (x - 0) = -1 := by
      intro x hx
      have hneg : x < 0 := hx
      simp only [f_10_1_6, abs_zero, sub_zero, abs_of_neg hneg]
      rw [neg_div, div_self (ne_of_lt hneg)]
    rw [Filter.tendsto_congr' (eventually_nhdsWithin_of_forall h_eq)]
    exact tendsto_const_nhds
  have hne_pos : (nhdsWithin (0 : ℝ) (.Ioi 0)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, ?_⟩
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hne_neg : (nhdsWithin (0 : ℝ) (.Iio 0)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    refine ⟨-(ε / 2), neg_lt_zero.mpr (half_pos hε), ?_⟩
    rw [Real.dist_eq, zero_sub, neg_neg, abs_of_pos (half_pos hε)]
    linarith
  have hL1 : L = 1 := tendsto_nhds_unique h_pos h1
  have hL_1 : L = -1 := tendsto_nhds_unique h_neg h_1
  linarith

example : ¬ DifferentiableWithinAt ℝ f_10_1_6 (.univ) 0 := by
  -- [Exercise solution]
  rw [DifferentiableWithinAt.iff]
  rintro ⟨L, hL⟩
  rw [HasDerivWithinAt.iff] at hL
  have h_pos : (nhdsWithin (0 : ℝ) (.Ioi 0)).Tendsto (fun x ↦ (f_10_1_6 x - f_10_1_6 0) / (x - 0)) (nhds L) := by
    apply hL.mono_left
    apply nhdsWithin_mono 0
    intro x hx
    exact ⟨Set.mem_univ _, ne_of_gt hx⟩
  have h_neg : (nhdsWithin (0 : ℝ) (.Iio 0)).Tendsto (fun x ↦ (f_10_1_6 x - f_10_1_6 0) / (x - 0)) (nhds L) := by
    apply hL.mono_left
    apply nhdsWithin_mono 0
    intro x hx
    exact ⟨Set.mem_univ _, ne_of_lt hx⟩
  have h1 : (nhdsWithin (0 : ℝ) (.Ioi 0)).Tendsto (fun x ↦ (f_10_1_6 x - f_10_1_6 0) / (x - 0)) (nhds 1) := by
    have h_eq : ∀ x ∈ Set.Ioi (0 : ℝ), (f_10_1_6 x - f_10_1_6 0) / (x - 0) = 1 := by
      intro x hx
      have hpos : 0 < x := hx
      simp only [f_10_1_6, abs_zero, sub_zero, abs_of_pos hpos]
      exact div_self (ne_of_gt hpos)
    rw [Filter.tendsto_congr' (eventually_nhdsWithin_of_forall h_eq)]
    exact tendsto_const_nhds
  have h_1 : (nhdsWithin (0 : ℝ) (.Iio 0)).Tendsto (fun x ↦ (f_10_1_6 x - f_10_1_6 0) / (x - 0)) (nhds (-1)) := by
    have h_eq : ∀ x ∈ Set.Iio (0 : ℝ), (f_10_1_6 x - f_10_1_6 0) / (x - 0) = -1 := by
      intro x hx
      have hneg : x < 0 := hx
      simp only [f_10_1_6, abs_zero, sub_zero, abs_of_neg hneg]
      rw [neg_div, div_self (ne_of_lt hneg)]
    rw [Filter.tendsto_congr' (eventually_nhdsWithin_of_forall h_eq)]
    exact tendsto_const_nhds
  have hne_pos : (nhdsWithin (0 : ℝ) (.Ioi 0)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, ?_⟩
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hne_neg : (nhdsWithin (0 : ℝ) (.Iio 0)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    refine ⟨-(ε / 2), neg_lt_zero.mpr (half_pos hε), ?_⟩
    rw [Real.dist_eq, zero_sub, neg_neg, abs_of_pos (half_pos hε)]
    linarith
  have hL1 : L = 1 := tendsto_nhds_unique h_pos h1
  have hL_1 : L = -1 := tendsto_nhds_unique h_neg h_1
  linarith

example : DifferentiableWithinAt ℝ f_10_1_6 (.Ioi 0) 0 := by
  -- [Exercise solution]
  apply DifferentiableWithinAt.of_hasDeriv (L := 1)
  rw [HasDerivWithinAt.iff]
  have h_eq : ∀ x ∈ (Set.Ioi (0 : ℝ) \ {0}), (f_10_1_6 x - f_10_1_6 0) / (x - 0) = 1 := by
    intro x hx
    have hpos : 0 < x := hx.1
    simp only [f_10_1_6, abs_zero, sub_zero, abs_of_pos hpos]
    exact div_self (ne_of_gt hpos)
  rw [Filter.tendsto_congr' (eventually_nhdsWithin_of_forall h_eq)]
  exact tendsto_const_nhds

example : derivWithin f_10_1_6 (.Ioi 0) 0 = 1 := by
  -- [Exercise solution]
  have hx₀ : ClusterPt 0 (.principal (Set.Ioi (0 : ℝ) \ {0})) := by
    change (nhdsWithin (0 : ℝ) (Set.Ioi 0 \ {0})).NeBot
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    refine ⟨ε / 2, ⟨half_pos hε, ne_of_gt (half_pos hε)⟩, ?_⟩
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hL : HasDerivWithinAt f_10_1_6 1 (.Ioi 0) 0 := by
    rw [HasDerivWithinAt.iff]
    have h_eq : ∀ x ∈ (Set.Ioi (0 : ℝ) \ {0}), (f_10_1_6 x - f_10_1_6 0) / (x - 0) = 1 := by
      intro x hx
      have hpos : 0 < x := hx.1
      simp only [f_10_1_6, abs_zero, sub_zero, abs_of_pos hpos]
      exact div_self (ne_of_gt hpos)
    rw [Filter.tendsto_congr' (eventually_nhdsWithin_of_forall h_eq)]
    exact tendsto_const_nhds
  exact (derivative_unique' (.Ioi 0) hx₀ hL (DifferentiableWithinAt.of_hasDeriv hL)).symm

example : DifferentiableWithinAt ℝ f_10_1_6 (.Iio 0) 0 := by
  -- [Exercise solution]
  apply DifferentiableWithinAt.of_hasDeriv (L := -1)
  rw [HasDerivWithinAt.iff]
  have h_eq : ∀ x ∈ (Set.Iio (0 : ℝ) \ {0}), (f_10_1_6 x - f_10_1_6 0) / (x - 0) = -1 := by
    intro x hx
    have hneg : x < 0 := hx.1
    simp only [f_10_1_6, abs_zero, sub_zero, abs_of_neg hneg]
    rw [neg_div, div_self (ne_of_lt hneg)]
  rw [Filter.tendsto_congr' (eventually_nhdsWithin_of_forall h_eq)]
  exact tendsto_const_nhds

example : derivWithin f_10_1_6 (.Iio 0) 0 = -1 := by
  -- [Exercise solution]
  have hx₀ : ClusterPt 0 (.principal (Set.Iio (0 : ℝ) \ {0})) := by
    change (nhdsWithin (0 : ℝ) (Set.Iio 0 \ {0})).NeBot
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    refine ⟨-(ε / 2), ⟨neg_lt_zero.mpr (half_pos hε), ne_of_lt (neg_lt_zero.mpr (half_pos hε))⟩, ?_⟩
    rw [Real.dist_eq, zero_sub, neg_neg, abs_of_pos (half_pos hε)]
    linarith
  have hL : HasDerivWithinAt f_10_1_6 (-1) (.Iio 0) 0 := by
    rw [HasDerivWithinAt.iff]
    have h_eq : ∀ x ∈ (Set.Iio (0 : ℝ) \ {0}), (f_10_1_6 x - f_10_1_6 0) / (x - 0) = -1 := by
      intro x hx
      have hneg : x < 0 := hx.1
      simp only [f_10_1_6, abs_zero, sub_zero, abs_of_neg hneg]
      rw [neg_div, div_self (ne_of_lt hneg)]
    rw [Filter.tendsto_congr' (eventually_nhdsWithin_of_forall h_eq)]
    exact tendsto_const_nhds
  exact (derivative_unique' (.Iio 0) hx₀ hL (DifferentiableWithinAt.of_hasDeriv hL)).symm

/-- Proposition 10.1.7 (Newton's approximation) / Exercise 10.1.2 -/
theorem _root_.HasDerivWithinAt.iff_approx_linear (X: Set ℝ) (x₀ :ℝ) (f: ℝ → ℝ) (L:ℝ) :
  HasDerivWithinAt f L X x₀ ↔
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ X, |x - x₀| < δ → |f x - f x₀ - L * (x - x₀)| ≤ ε * |x - x₀| := by
  -- [Exercise solution]
  rw [HasDerivWithinAt.iff, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, h_dist⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hxd
    by_cases hxx₀ : x = x₀
    · subst hxx₀
      simp
    · have hx' : x ∈ X \ {x₀} := ⟨hx, hxx₀⟩
      have hlt : dist ((f x - f x₀) / (x - x₀)) L < ε := h_dist hx' (by rwa [Real.dist_eq])
      rw [Real.dist_eq] at hlt
      have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx₀
      have h_id : f x - f x₀ - L * (x - x₀) = ((f x - f x₀) / (x - x₀) - L) * (x - x₀) := by
        field_simp
      rw [h_id, abs_mul]
      exact mul_le_mul_of_nonneg_right (le_of_lt hlt) (abs_nonneg (x - x₀))
  · intro h ε hε
    obtain ⟨δ, hδ, h_bound⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, ?_⟩
    intro x hx hxd
    rw [Real.dist_eq] at hxd ⊢
    have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx.2
    have hpos : 0 < |x - x₀| := abs_pos.mpr hne
    have hle : |f x - f x₀ - L * (x - x₀)| ≤ (ε / 2) * |x - x₀| := h_bound x hx.1 hxd
    have h_id : (f x - f x₀) / (x - x₀) - L = (f x - f x₀ - L * (x - x₀)) / (x - x₀) := by
      field_simp
    rw [h_id, abs_div]
    calc |f x - f x₀ - L * (x - x₀)| / |x - x₀|
      _ ≤ ((ε / 2) * |x - x₀|) / |x - x₀| := div_le_div_of_nonneg_right hle (le_of_lt hpos)
      _ = ε / 2 := mul_div_cancel_right₀ (ε / 2) (ne_of_gt hpos)
      _ < ε := half_lt_self hε

/-- Proposition 10.1.10 / Exercise 10.1.3 -/
theorem _root_.ContinuousWithinAt.of_differentiableWithinAt {X: Set ℝ} {x₀ : ℝ} {f: ℝ → ℝ}
  (h: DifferentiableWithinAt ℝ f X x₀) :
  ContinuousWithinAt f X x₀ := by
  -- [Exercise solution]
  rw [DifferentiableWithinAt.iff] at h
  obtain ⟨L, hL⟩ := h
  rw [HasDerivWithinAt.iff_approx_linear] at hL
  obtain ⟨δ₁, hδ₁, h_bound⟩ := hL 1 zero_lt_one
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hC : 0 < 1 + |L| := by positivity
  refine ⟨min δ₁ (ε / (1 + |L|)), lt_min hδ₁ (div_pos hε hC), ?_⟩
  intro x hx hxd
  rw [Real.dist_eq] at hxd ⊢
  have h1 : |x - x₀| < δ₁ := lt_of_lt_of_le hxd (min_le_left _ _)
  have h2 : |x - x₀| < ε / (1 + |L|) := lt_of_lt_of_le hxd (min_le_right _ _)
  have h_approx := h_bound x hx h1
  rw [one_mul] at h_approx
  calc |f x - f x₀|
    _ = |(f x - f x₀ - L * (x - x₀)) + L * (x - x₀)| := by ring_nf
    _ ≤ |f x - f x₀ - L * (x - x₀)| + |L * (x - x₀)| := abs_add_le _ _
    _ = |f x - f x₀ - L * (x - x₀)| + |L| * |x - x₀| := by rw [abs_mul]
    _ ≤ |x - x₀| + |L| * |x - x₀| := by linarith
    _ = (1 + |L|) * |x - x₀| := by ring
    _ < (1 + |L|) * (ε / (1 + |L|)) := mul_lt_mul_of_pos_left h2 hC
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hC)

-- Definition 10.1.11 (Differentiability on a domain)
#check DifferentiableOn.eq_1

/-- Corollary 10.1.12 -/
theorem _root_.ContinuousOn.of_differentiableOn {X: Set ℝ} {f: ℝ → ℝ}
  (h: DifferentiableOn ℝ f X) :
  ContinuousOn f X := by
  solve_by_elim [ContinuousWithinAt.of_differentiableWithinAt]

/-- Theorem 10.1.13 (a) (Differential calculus) / Exercise 10.1.4 -/
theorem _root_.HasDerivWithinAt.of_const (X: Set ℝ) (x₀ : ℝ) (c:ℝ) :
  HasDerivWithinAt (fun x ↦ c) 0 X x₀ := by
  -- [Exercise solution]
  rw [HasDerivWithinAt.iff]
  simp only [sub_self, zero_div]
  exact tendsto_const_nhds

/-- Theorem 10.1.13 (b) (Differential calculus) / Exercise 10.1.4 -/
theorem _root_.HasDerivWithinAt.of_id (X: Set ℝ) (x₀ : ℝ) :
  HasDerivWithinAt (fun x ↦ x) 1 X x₀ := by
  -- [Exercise solution]
  rw [HasDerivWithinAt.iff]
  have h_eq : ∀ x ∈ (X \ {x₀} : Set ℝ), (x - x₀) / (x - x₀) = 1 := by
    intro x hx
    exact div_self (sub_ne_zero.mpr hx.2)
  rw [Filter.tendsto_congr' (eventually_nhdsWithin_of_forall h_eq)]
  exact tendsto_const_nhds

/-- Theorem 10.1.13 (c) (Sum rule) / Exercise 10.1.4 -/
theorem _root_.HasDerivWithinAt.of_add {X: Set ℝ} {x₀ f'x₀ g'x₀: ℝ}
  {f g: ℝ → ℝ} (hf: HasDerivWithinAt f f'x₀ X x₀) (hg: HasDerivWithinAt g g'x₀ X x₀) :
  HasDerivWithinAt (f + g) (f'x₀ + g'x₀) X x₀ := by
  -- [Exercise solution]
  rw [HasDerivWithinAt.iff] at hf hg ⊢
  have h_eq : ∀ x, ((f + g) x - (f + g) x₀) / (x - x₀) =
      (f x - f x₀) / (x - x₀) + (g x - g x₀) / (x - x₀) := by
    intro x
    simp only [Pi.add_apply]
    ring
  simp_rw [h_eq]
  exact hf.add hg

/-- Theorem 10.1.13 (d) (Product rule) / Exercise 10.1.4 -/
theorem _root_.HasDerivWithinAt.of_mul {X: Set ℝ} {x₀ f'x₀ g'x₀: ℝ}
  {f g: ℝ → ℝ} (hf: HasDerivWithinAt f f'x₀ X x₀) (hg: HasDerivWithinAt g g'x₀ X x₀) :
  HasDerivWithinAt (f * g) (f'x₀ * (g x₀) + (f x₀) * g'x₀) X x₀ := by
  -- [Exercise solution]
  have hg_cont : Filter.Tendsto g (nhdsWithin x₀ (X \ {x₀})) (nhds (g x₀)) := by
    have hcont : ContinuousWithinAt g X x₀ :=
      ContinuousWithinAt.of_differentiableWithinAt (DifferentiableWithinAt.of_hasDeriv hg)
    exact hcont.tendsto.mono_left (nhdsWithin_mono x₀ Set.sdiff_subset)
  rw [HasDerivWithinAt.iff] at hf hg ⊢
  have h_eq : ∀ x, ((f * g) x - (f * g) x₀) / (x - x₀) =
      ((f x - f x₀) / (x - x₀)) * g x + f x₀ * ((g x - g x₀) / (x - x₀)) := by
    intro x
    simp only [Pi.mul_apply]
    ring
  simp_rw [h_eq]
  exact (hf.mul hg_cont).add (tendsto_const_nhds.mul hg)

/-- Theorem 10.1.13 (e) (Differential calculus) / Exercise 10.1.4 -/
theorem _root_.HasDerivWithinAt.of_smul {X: Set ℝ} {x₀ f'x₀: ℝ} (c:ℝ)
  {f: ℝ → ℝ} (hf: HasDerivWithinAt f f'x₀ X x₀) :
  HasDerivWithinAt (c • f) (c * f'x₀) X x₀ := by
  -- [Exercise solution]
  rw [HasDerivWithinAt.iff] at hf ⊢
  have h_eq : ∀ x, ((c • f) x - (c • f) x₀) / (x - x₀) = c * ((f x - f x₀) / (x - x₀)) := by
    intro x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [h_eq]
  exact tendsto_const_nhds.mul hf

/-- Theorem 10.1.13 (f) (Difference rule) / Exercise 10.1.4 -/
theorem _root_.HasDerivWithinAt.of_sub {X: Set ℝ} {x₀ f'x₀ g'x₀: ℝ}
  {f g: ℝ → ℝ} (hf: HasDerivWithinAt f f'x₀ X x₀) (hg: HasDerivWithinAt g g'x₀ X x₀) :
  HasDerivWithinAt (f - g) (f'x₀ - g'x₀) X x₀ := by
  -- [Exercise solution]
  rw [HasDerivWithinAt.iff] at hf hg ⊢
  have h_eq : ∀ x, ((f - g) x - (f - g) x₀) / (x - x₀) =
      (f x - f x₀) / (x - x₀) - (g x - g x₀) / (x - x₀) := by
    intro x
    simp only [Pi.sub_apply]
    ring
  simp_rw [h_eq]
  exact hf.sub hg

/-- Theorem 10.1.13 (g) (Differential calculus) / Exercise 10.1.4 -/
theorem _root_.HasDerivWithinAt.of_inv {X: Set ℝ} {x₀ g'x₀: ℝ}
  {g: ℝ → ℝ} (hgx₀ : g x₀ ≠ 0) (hg: HasDerivWithinAt g g'x₀ X x₀) :
  HasDerivWithinAt (1/g) (-g'x₀ / (g x₀)^2) X x₀ := by
  -- [Exercise solution]
  have hg_cont : Filter.Tendsto g (nhdsWithin x₀ (X \ {x₀})) (nhds (g x₀)) := by
    have hcont : ContinuousWithinAt g X x₀ :=
      ContinuousWithinAt.of_differentiableWithinAt (DifferentiableWithinAt.of_hasDeriv hg)
    exact hcont.tendsto.mono_left (nhdsWithin_mono x₀ Set.sdiff_subset)
  have h_ne : ∀ᶠ x in nhdsWithin x₀ (X \ {x₀}), g x ≠ 0 := hg_cont.eventually_ne hgx₀
  rw [HasDerivWithinAt.iff] at hg ⊢
  have h_eq : ∀ᶠ x in nhdsWithin x₀ (X \ {x₀}),
      ((1 / g) x - (1 / g) x₀) / (x - x₀) = -((g x - g x₀) / (x - x₀)) / (g x * g x₀) := by
    filter_upwards [h_ne] with x hx
    simp only [Pi.div_apply, Pi.one_apply]
    field_simp
    ring
  rw [Filter.tendsto_congr' h_eq]
  have h_lim : Filter.Tendsto (fun x ↦ -((g x - g x₀) / (x - x₀)) / (g x * g x₀))
      (nhdsWithin x₀ (X \ {x₀})) (nhds (-g'x₀ / (g x₀ * g x₀))) :=
    (hg.neg).div (hg_cont.mul tendsto_const_nhds) (mul_ne_zero hgx₀ hgx₀)
  have h_sq : -g'x₀ / (g x₀ * g x₀) = -g'x₀ / (g x₀)^2 := by ring
  rwa [← h_sq]

/-- Theorem 10.1.13 (h) (Quotient rule) / Exercise 10.1.4 -/
theorem _root_.HasDerivWithinAt.of_div {X: Set ℝ} {x₀ f'x₀ g'x₀: ℝ}
  {f g: ℝ → ℝ} (hgx₀ : g x₀ ≠ 0) (hf: HasDerivWithinAt f f'x₀ X x₀)
  (hg: HasDerivWithinAt g g'x₀ X x₀) :
  HasDerivWithinAt (f / g) ((f'x₀ * (g x₀) - (f x₀) * g'x₀) / (g x₀)^2) X x₀ := by
  -- [Exercise solution]
  have h_inv : HasDerivWithinAt (1 / g) (-g'x₀ / (g x₀)^2) X x₀ := HasDerivWithinAt.of_inv hgx₀ hg
  have h_mul : HasDerivWithinAt (f * (1 / g)) (f'x₀ * ((1 / g) x₀) + f x₀ * (-g'x₀ / (g x₀)^2)) X x₀ :=
    HasDerivWithinAt.of_mul hf h_inv
  have h_fun : f / g = f * (1 / g) := by
    ext x
    rw [Pi.div_apply, Pi.mul_apply, Pi.div_apply, Pi.one_apply, div_eq_mul_one_div]
  have h_val : f'x₀ * ((1 / g) x₀) + f x₀ * (-g'x₀ / (g x₀)^2) =
      (f'x₀ * g x₀ - f x₀ * g'x₀) / (g x₀)^2 := by
    simp only [Pi.div_apply, Pi.one_apply]
    field_simp
    ring
  rwa [h_fun, ← h_val]

example (x₀:ℝ) (hx₀: x₀ ≠ 1): HasDerivWithinAt (fun x ↦ (x-2)/(x-1)) (1 /(x₀-1)^2) (.univ \ {1}) x₀ := by
  -- [Exercise solution]
  have hf : HasDerivWithinAt (fun x ↦ x - 2) (1 - 0) (.univ \ {1}) x₀ :=
    (HasDerivWithinAt.of_id (.univ \ {1}) x₀).of_sub (HasDerivWithinAt.of_const (.univ \ {1}) x₀ 2)
  have hg : HasDerivWithinAt (fun x ↦ x - 1) (1 - 0) (.univ \ {1}) x₀ :=
    (HasDerivWithinAt.of_id (.univ \ {1}) x₀).of_sub (HasDerivWithinAt.of_const (.univ \ {1}) x₀ 1)
  have hgx₀ : x₀ - 1 ≠ 0 := sub_ne_zero.mpr hx₀
  have h_div := HasDerivWithinAt.of_div (f := fun x ↦ x - 2) (g := fun x ↦ x - 1) hgx₀ hf hg
  have h_val : ((1 - 0) * (x₀ - 1) - (x₀ - 2) * (1 - 0)) / (x₀ - 1)^2 = 1 / (x₀ - 1)^2 := by ring
  rw [h_val] at h_div
  exact h_div

/-- Theorem 10.1.15 (Chain rule) / Exercise 10.1.7 -/
theorem _root_.HasDerivWithinAt.of_comp {X Y: Set ℝ} {x₀ y₀ f'x₀ g'y₀: ℝ}
  {f g: ℝ → ℝ} (hfx₀: f x₀ = y₀) (hfX : ∀ x ∈ X, f x ∈ Y)
  (hf: HasDerivWithinAt f f'x₀ X x₀) (hg: HasDerivWithinAt g g'y₀ Y y₀) :
  HasDerivWithinAt (g ∘ f) (g'y₀ * f'x₀) X x₀ := by
  -- [Exercise solution]
  rw [HasDerivWithinAt.iff_approx_linear] at hf hg ⊢
  intro ε hε
  have hC1 : 0 < 1 + |f'x₀| := by positivity
  have hC2 : 0 < 1 + |g'y₀| := by positivity
  obtain ⟨δ₁, hδ₁, h_lip⟩ := hf 1 zero_lt_one
  obtain ⟨δ_g, hδ_g, h_approx_g⟩ := hg (ε / (2 * (1 + |f'x₀|))) (div_pos hε (by positivity))
  obtain ⟨δ_f, hδ_f, h_approx_f⟩ := hf (ε / (2 * (1 + |g'y₀|))) (div_pos hε (by positivity))
  refine ⟨min δ₁ (min δ_f (δ_g / (1 + |f'x₀|))), lt_min hδ₁ (lt_min hδ_f (div_pos hδ_g hC1)), ?_⟩
  intro x hx hxd
  have hx1 : |x - x₀| < δ₁ := lt_of_lt_of_le hxd (min_le_left _ _)
  have hxf : |x - x₀| < δ_f := lt_of_lt_of_le hxd (le_trans (min_le_right _ _) (min_le_left _ _))
  have hxg : |x - x₀| < δ_g / (1 + |f'x₀|) :=
    lt_of_lt_of_le hxd (le_trans (min_le_right _ _) (min_le_right _ _))
  have hf_diff : |f x - y₀| ≤ (1 + |f'x₀|) * |x - x₀| := by
    have h1 := h_lip x hx hx1
    rw [one_mul, hfx₀] at h1
    calc |f x - y₀|
      _ = |(f x - y₀ - f'x₀ * (x - x₀)) + f'x₀ * (x - x₀)| := by ring_nf
      _ ≤ |f x - y₀ - f'x₀ * (x - x₀)| + |f'x₀ * (x - x₀)| := abs_add_le _ _
      _ = |f x - y₀ - f'x₀ * (x - x₀)| + |f'x₀| * |x - x₀| := by rw [abs_mul]
      _ ≤ |x - x₀| + |f'x₀| * |x - x₀| := by linarith
      _ = (1 + |f'x₀|) * |x - x₀| := by ring
  have hfy_lt : |f x - y₀| < δ_g := by
    calc |f x - y₀|
      _ ≤ (1 + |f'x₀|) * |x - x₀| := hf_diff
      _ < (1 + |f'x₀|) * (δ_g / (1 + |f'x₀|)) := mul_lt_mul_of_pos_left hxg hC1
      _ = δ_g := mul_div_cancel₀ δ_g (ne_of_gt hC1)
  have h_term1 : |g (f x) - g y₀ - g'y₀ * (f x - y₀)| ≤ (ε / 2) * |x - x₀| := by
    have h_g := h_approx_g (f x) (hfX x hx) hfy_lt
    calc |g (f x) - g y₀ - g'y₀ * (f x - y₀)|
      _ ≤ (ε / (2 * (1 + |f'x₀|))) * |f x - y₀| := h_g
      _ ≤ (ε / (2 * (1 + |f'x₀|))) * ((1 + |f'x₀|) * |x - x₀|) :=
        mul_le_mul_of_nonneg_left hf_diff (by positivity)
      _ = (ε / 2) * |x - x₀| := by
        field_simp [ne_of_gt hC1]
  have h_term2 : |g'y₀| * |f x - f x₀ - f'x₀ * (x - x₀)| ≤ (ε / 2) * |x - x₀| := by
    have h_f := h_approx_f x hx hxf
    calc |g'y₀| * |f x - f x₀ - f'x₀ * (x - x₀)|
      _ ≤ |g'y₀| * ((ε / (2 * (1 + |g'y₀|))) * |x - x₀|) :=
        mul_le_mul_of_nonneg_left h_f (abs_nonneg g'y₀)
      _ ≤ (1 + |g'y₀|) * ((ε / (2 * (1 + |g'y₀|))) * |x - x₀|) := by
        gcongr
        linarith [abs_nonneg g'y₀]
      _ = (ε / 2) * |x - x₀| := by
        field_simp [ne_of_gt hC2]
  calc |(g ∘ f) x - (g ∘ f) x₀ - g'y₀ * f'x₀ * (x - x₀)|
    _ = |(g (f x) - g y₀ - g'y₀ * (f x - y₀)) + g'y₀ * (f x - f x₀ - f'x₀ * (x - x₀))| := by
      simp only [Function.comp_apply, hfx₀]
      ring_nf
    _ ≤ |g (f x) - g y₀ - g'y₀ * (f x - y₀)| + |g'y₀ * (f x - f x₀ - f'x₀ * (x - x₀))| :=
      abs_add_le _ _
    _ = |g (f x) - g y₀ - g'y₀ * (f x - y₀)| + |g'y₀| * |f x - f x₀ - f'x₀ * (x - x₀)| := by
      rw [abs_mul]
    _ ≤ (ε / 2) * |x - x₀| + (ε / 2) * |x - x₀| := add_le_add h_term1 h_term2
    _ = ε * |x - x₀| := by ring

/-- Exercise 10.1.5 -/
theorem _root_.HasDerivWithinAt.of_pow (n:ℕ) (x₀:ℝ) : HasDerivWithinAt (fun x ↦ x^n)
    (n * x₀^((n:ℤ)-1)) .univ x₀ := by
  -- [Exercise solution]
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact HasDerivWithinAt.of_const .univ x₀ 1
  | succ k ih =>
    have h_mul := HasDerivWithinAt.of_mul ih (HasDerivWithinAt.of_id .univ x₀)
    have h_fun : (fun x : ℝ ↦ x ^ (k + 1)) = (fun x ↦ x ^ k) * (fun x ↦ x) := by
      ext x
      simp [pow_succ]
    rw [h_fun]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, zero_add, Nat.cast_one,
        sub_self, zpow_zero] at h_mul ⊢
      exact h_mul
    | succ m =>
      have h_val : ((m + 1 : ℕ) : ℝ) * x₀ ^ (((m + 1 : ℕ) : ℤ) - 1) * x₀ + x₀ ^ (m + 1) * 1 =
          ((m + 2 : ℕ) : ℝ) * x₀ ^ (((m + 2 : ℕ) : ℤ) - 1) := by
        have he1 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
        have he2 : (((m + 2 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by omega
        rw [he1, he2, zpow_natCast, zpow_natCast]
        push_cast
        ring
      rwa [← h_val]

/-- Exercise 10.1.6 -/
theorem _root_.HasDerivWithinAt.of_zpow (n:ℤ) (x₀:ℝ) (hx₀: x₀ ≠ 0) :
  HasDerivWithinAt (fun x ↦ x^n) (n * x₀^(n-1)) (.univ \ {0}) x₀ := by
  -- [Exercise solution]
  cases n with
  | ofNat k =>
    have h := (HasDerivWithinAt.of_pow k x₀).mono (Set.subset_univ (.univ \ {0}))
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using h
  | negSucc k =>
    have h_pow : HasDerivWithinAt (fun x : ℝ ↦ x ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * x₀ ^ (((k + 1 : ℕ) : ℤ) - 1)) (.univ \ {0}) x₀ :=
      (HasDerivWithinAt.of_pow (k + 1) x₀).mono (Set.subset_univ (.univ \ {0}))
    have h_ne : x₀ ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hx₀
    have h_inv := HasDerivWithinAt.of_inv h_ne h_pow
    have h_fun : (fun x : ℝ ↦ x ^ Int.negSucc k) = 1 / (fun x : ℝ ↦ x ^ (k + 1)) := by
      ext x
      simp [zpow_negSucc, one_div]
    have h_val : -(((k + 1 : ℕ) : ℝ) * x₀ ^ (((k + 1 : ℕ) : ℤ) - 1)) / (x₀ ^ (k + 1)) ^ 2 =
        (Int.negSucc k : ℝ) * x₀ ^ (Int.negSucc k - 1) := by
      have he1 : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
      have he2 : Int.negSucc k - 1 = -((k + 2 : ℕ) : ℤ) := by omega
      rw [he1, he2, zpow_natCast, zpow_neg, zpow_natCast]
      have h_cast : (Int.negSucc k : ℝ) = -((k : ℝ) + 1) := by
        rw [Int.negSucc_eq]
        push_cast
        ring
      rw [h_cast]
      push_cast
      field_simp
      ring
    rw [h_fun, ← h_val]
    exact h_inv



end Chapter10
