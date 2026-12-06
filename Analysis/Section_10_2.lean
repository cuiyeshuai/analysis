import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Analysis.Section_9_6
/-!
# Analysis I, Section 10.2: Local maxima, local minima, and derivatives

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Relation between local extrema and derivatives.
- Rolle's theorem.
- mean value theorem.

-/

open Chapter9
namespace Chapter10

/-- Definition 10.2.1 (Local maxima and minima).  Here we use Mathlib's {name}`IsLocalMaxOn` type. -/
theorem IsLocalMaxOn.iff (X:Set ℝ) (f:ℝ → ℝ) (x₀:ℝ) :
  IsLocalMaxOn f X x₀ ↔
  ∃ δ > 0, IsMaxOn f (X ∩ .Ioo (x₀ - δ) (x₀ + δ)) x₀ := by
  simp [isMaxOn_iff, IsLocalMaxOn, IsMaxFilter, nhdsWithin.eq_1, Filter.eventually_inf_principal,
        Metric.eventually_nhds_iff, Real.dist_eq, abs_sub_lt_iff]
  peel 3; constructor <;> intro h _ _ _ <;> apply h <;> grind

theorem IsLocalMinOn.iff (X:Set ℝ) (f:ℝ → ℝ) (x₀:ℝ) :
  IsLocalMinOn f X x₀ ↔
  ∃ δ > 0, IsMinOn f (X ∩ .Ioo (x₀ - δ) (x₀ + δ)) x₀ := by
  simp [isMinOn_iff, IsLocalMinOn, IsMinFilter, nhdsWithin.eq_1, Filter.eventually_inf_principal,
        Metric.eventually_nhds_iff, Real.dist_eq, abs_sub_lt_iff]
  peel 3; constructor <;> intro h _ _ _ <;> apply h <;> grind

/-- Example 10.2.3 -/
abbrev f_10_2_3 : ℝ → ℝ := fun x ↦ x^2 - x^4

example : ¬ IsMinOn f_10_2_3 .univ 0 := by
  -- [Exercise solution]
  intro h
  rw [isMinOn_iff] at h
  have h2 := h 2 (Set.mem_univ 2)
  norm_num [f_10_2_3] at h2

example : IsMinOn f_10_2_3 (.Ioo (-1) 1) 0 := by
  -- [Exercise solution]
  rw [isMinOn_iff]
  intro x ⟨hx1, hx2⟩
  dsimp [f_10_2_3]
  have hxsq : x^2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg x]

example : IsLocalMinOn f_10_2_3 .univ 0 := by
  -- [Exercise solution]
  rw [IsLocalMinOn.iff]
  use 1, by norm_num
  rw [isMinOn_iff]
  intro x ⟨_, hx1, hx2⟩
  dsimp [f_10_2_3]
  have hxsq : x^2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg x]

/-- Example 10.2.4 -/
example : ¬ ∃ x, IsMaxOn (· : ℝ → ℝ)  ((↑· : ℤ → ℝ) '' .univ) x := by
  -- [Exercise solution]
  rintro ⟨x, hmax⟩
  rw [isMaxOn_iff] at hmax
  obtain ⟨n, hn⟩ := exists_int_gt x
  have hmem : (n : ℝ) ∈ (↑· : ℤ → ℝ) '' .univ := ⟨n, Set.mem_univ n, rfl⟩
  have hle := hmax (n : ℝ) hmem
  linarith

example : ¬ ∃ x, IsMinOn (· : ℝ → ℝ)  ((↑· : ℤ → ℝ) '' .univ) x := by
  -- [Exercise solution]
  rintro ⟨x, hmin⟩
  rw [isMinOn_iff] at hmin
  obtain ⟨n, hn⟩ := exists_int_lt x
  have hmem : (n : ℝ) ∈ (↑· : ℤ → ℝ) '' .univ := ⟨n, Set.mem_univ n, rfl⟩
  have hle := hmin (n : ℝ) hmem
  linarith

example (n:ℤ) : IsLocalMaxOn (· : ℝ → ℝ)  ((↑· : ℤ → ℝ) '' .univ) n := by
  -- [Exercise solution]
  rw [IsLocalMaxOn.iff]
  use 1 / 2, by norm_num
  rw [isMaxOn_iff]
  rintro y ⟨⟨m, _, rfl⟩, hy1, hy2⟩
  have h1 : (m : ℝ) - n < 1 := by linarith
  have h2 : (n : ℝ) - m < 1 := by linarith
  norm_cast at h1 h2
  have hmn : m = n := by omega
  simp [hmn]

example (n:ℤ) : IsLocalMinOn (· : ℝ → ℝ)  ((↑· : ℤ → ℝ) '' .univ) n := by
  -- [Exercise solution]
  rw [IsLocalMinOn.iff]
  use 1 / 2, by norm_num
  rw [isMinOn_iff]
  rintro y ⟨⟨m, _, rfl⟩, hy1, hy2⟩
  have h1 : (m : ℝ) - n < 1 := by linarith
  have h2 : (n : ℝ) - m < 1 := by linarith
  norm_cast at h1 h2
  have hmn : m = n := by omega
  simp [hmn]

/-- Remark 10.2.5 -/
theorem IsLocalMaxOn.of_restrict {X Y:Set ℝ} (hXY: Y ⊆ X) (f:ℝ → ℝ) (x₀:ℝ)
  (h: IsLocalMaxOn f X x₀) : IsLocalMaxOn f Y x₀ := by
  -- [Exercise solution]
  rw [IsLocalMaxOn.iff] at h ⊢
  obtain ⟨δ, hδ, hmax⟩ := h
  use δ, hδ
  rw [isMaxOn_iff] at hmax ⊢
  intro x ⟨hxY, hxIoo⟩
  exact hmax x ⟨hXY hxY, hxIoo⟩

theorem IsLocalMinOn.of_restrict {X Y:Set ℝ} (hXY: Y ⊆ X) (f:ℝ → ℝ) (x₀:ℝ)
  (h: IsLocalMinOn f X x₀) : IsLocalMinOn f Y x₀ := by
  -- [Exercise solution]
  rw [IsLocalMinOn.iff] at h ⊢
  obtain ⟨δ, hδ, hmin⟩ := h
  use δ, hδ
  rw [isMinOn_iff] at hmin ⊢
  intro x ⟨hxY, hxIoo⟩
  exact hmin x ⟨hXY hxY, hxIoo⟩

/-- Proposition 10.2.6 (i) (Local extrema are stationary) / Exercise 10.2.1 -/
theorem IsLocalMaxOn.deriv_eq_zero {a b:ℝ} {f:ℝ → ℝ} {x₀:ℝ}
  (hx₀: x₀ ∈ Set.Ioo a b) (h: IsLocalMaxOn f (.Ioo a b) x₀) {L:ℝ}
  (hderiv: HasDerivWithinAt f L (.Ioo a b) x₀) : L = 0 := by
  -- [Exercise solution]
  rw [IsLocalMaxOn.iff] at h
  obtain ⟨δ₁, hδ₁, hmax⟩ := h
  rw [isMaxOn_iff] at hmax
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds] at hderiv
  apply le_antisymm
  · by_contra! hL
    obtain ⟨δ₂, hδ₂, hlim⟩ := hderiv (L / 2) (by linarith)
    set δ := min δ₁ (min δ₂ (b - x₀))
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (sub_pos.mpr hx₀.2))
    set x := x₀ + δ / 2
    have hx_oo : x ∈ Set.Ioo a b := by
      dsimp [x]
      exact ⟨by linarith [hx₀.1], by linarith [min_le_right δ₂ (b - x₀), min_le_right δ₁ (min δ₂ (b - x₀))]⟩
    have hx_δ₁ : x ∈ Set.Ioo (x₀ - δ₁) (x₀ + δ₁) := by
      dsimp [x]
      exact ⟨by linarith, by linarith [min_le_left δ₁ (min δ₂ (b - x₀))]⟩
    have hx_dist : dist x x₀ < δ₂ := by
      rw [Real.dist_eq]
      have : x - x₀ = δ / 2 := by dsimp [x]; ring
      rw [this, abs_of_pos (by linarith)]
      linarith [min_le_left δ₂ (b - x₀), min_le_right δ₁ (min δ₂ (b - x₀))]
    have hlt := hlim hx_oo hx_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hlt
    have hx_sub : 0 < x - x₀ := by dsimp [x]; linarith
    rw [abs_of_pos hx_sub, inv_mul_lt_iff₀ hx_sub, abs_lt] at hlt
    have hfx : f x₀ < f x := by nlinarith [hlt.1]
    have hle := hmax x ⟨hx_oo, hx_δ₁⟩
    linarith
  · by_contra! hL
    obtain ⟨δ₂, hδ₂, hlim⟩ := hderiv ((-L) / 2) (by linarith)
    set δ := min δ₁ (min δ₂ (x₀ - a))
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (sub_pos.mpr hx₀.1))
    set x := x₀ - δ / 2
    have hx_oo : x ∈ Set.Ioo a b := by
      dsimp [x]
      exact ⟨by linarith [min_le_right δ₂ (x₀ - a), min_le_right δ₁ (min δ₂ (x₀ - a))], by linarith [hx₀.2]⟩
    have hx_δ₁ : x ∈ Set.Ioo (x₀ - δ₁) (x₀ + δ₁) := by
      dsimp [x]
      exact ⟨by linarith [min_le_left δ₁ (min δ₂ (x₀ - a))], by linarith⟩
    have hx_dist : dist x x₀ < δ₂ := by
      rw [Real.dist_eq]
      have : x - x₀ = -(δ / 2) := by dsimp [x]; ring
      rw [this, abs_neg, abs_of_pos (by linarith)]
      linarith [min_le_left δ₂ (x₀ - a), min_le_right δ₁ (min δ₂ (x₀ - a))]
    have hlt := hlim hx_oo hx_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hlt
    have hsub_pos : 0 < x₀ - x := by dsimp [x]; linarith
    have habs : |x - x₀| = x₀ - x := by
      rw [← abs_neg, neg_sub, abs_of_pos hsub_pos]
    rw [habs, inv_mul_lt_iff₀ hsub_pos, abs_lt] at hlt
    have hfx : f x₀ < f x := by
      have hprod : 0 < (x₀ - x) * (-L / 2) := mul_pos hsub_pos (by linarith)
      have h1 : -((x₀ - x) * (-L / 2)) < f x - f x₀ - (x - x₀) * L := hlt.1
      have h2 : (x - x₀) * L = (x₀ - x) * (-L) := by ring
      have h3 : -((x₀ - x) * (-L / 2)) + (x₀ - x) * (-L) = (x₀ - x) * (-L / 2) := by ring
      linarith
    have hle := hmax x ⟨hx_oo, hx_δ₁⟩
    linarith

/-- Proposition 10.2.6 (ii) (Local extrema are stationary) / Exercise 10.2.1 -/
theorem IsLocalMinOn.deriv_eq_zero {a b:ℝ} {f:ℝ → ℝ} {x₀:ℝ}
  (hx₀: x₀ ∈ Set.Ioo a b) (h: IsLocalMinOn f (.Ioo a b) x₀) {L:ℝ}
  (hderiv: HasDerivWithinAt f L (.Ioo a b) x₀) : L = 0 := by
  -- [Exercise solution]
  have hmax : IsLocalMaxOn (-f) (.Ioo a b) x₀ := by
    rw [IsLocalMinOn.iff] at h
    rw [IsLocalMaxOn.iff]
    obtain ⟨δ, hδ, hmin⟩ := h
    use δ, hδ
    rw [isMinOn_iff] at hmin
    rw [isMaxOn_iff]
    intro x hx
    exact neg_le_neg (hmin x hx)
  have hderiv_neg : HasDerivWithinAt (-f) (-L) (.Ioo a b) x₀ := by
    rw [hasDerivWithinAt_iff_tendsto] at hderiv ⊢
    convert hderiv using 3 with x
    simp only [Pi.neg_apply, smul_eq_mul, Real.norm_eq_abs]
    rw [← abs_neg (-f x - -f x₀ - (x - x₀) * -L)]
    congr 2
    ring
  have hneg := IsLocalMaxOn.deriv_eq_zero hx₀ hmax hderiv_neg
  linarith

theorem IsMaxOn.deriv_eq_zero_counter : ∃ (a b:ℝ) (f:ℝ → ℝ)
  (x₀:ℝ) (hx₀: x₀ ∈ Set.Icc a b) (h: IsMaxOn f (.Icc a b) x₀) (L:ℝ)
  (hderiv: HasDerivWithinAt f L (.Icc a b) x₀), L ≠ 0 := by
  -- [Exercise solution]
  use 0, 1, (fun x ↦ x), 1, by norm_num
  refine ⟨?_, 1, ?_, one_ne_zero⟩
  · rw [isMaxOn_iff]
    intro x ⟨_, hx2⟩
    exact hx2
  · exact (hasDerivAt_id 1).hasDerivWithinAt

/-- Theorem 10.2.7 (Rolle's theorem) / Exercise 10.2.4 -/
theorem _root_.HasDerivWithinAt.exist_zero {a b:ℝ} (hab: a < b) {g:ℝ → ℝ}
  (hcont: ContinuousOn g (.Icc a b)) (hderiv: DifferentiableOn ℝ g (.Ioo a b))
  (hgab: g a = g b) : ∃ x ∈ Set.Ioo a b, HasDerivWithinAt g 0 (.Ioo a b) x := by
  -- [Exercise solution]
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := IsMaxOn.of_continuous_on_compact hab hcont
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := IsMinOn.of_continuous_on_compact hab hcont
  by_cases hxmax_oo : xmax ∈ Set.Ioo a b
  · have hloc : IsLocalMaxOn g (.Ioo a b) xmax := by
      rw [IsLocalMaxOn.iff]
      use 1, by norm_num
      rw [isMaxOn_iff]
      intro y ⟨hy, _⟩
      exact hxmax (Set.Ioo_subset_Icc_self hy)
    have hdiff := (hderiv xmax hxmax_oo).hasDerivWithinAt
    have hzero := IsLocalMaxOn.deriv_eq_zero hxmax_oo hloc hdiff
    rw [hzero] at hdiff
    exact ⟨xmax, hxmax_oo, hdiff⟩
  · by_cases hxmin_oo : xmin ∈ Set.Ioo a b
    · have hloc : IsLocalMinOn g (.Ioo a b) xmin := by
        rw [IsLocalMinOn.iff]
        use 1, by norm_num
        rw [isMinOn_iff]
        intro y ⟨hy, _⟩
        exact hxmin (Set.Ioo_subset_Icc_self hy)
      have hdiff := (hderiv xmin hxmin_oo).hasDerivWithinAt
      have hzero := IsLocalMinOn.deriv_eq_zero hxmin_oo hloc hdiff
      rw [hzero] at hdiff
      exact ⟨xmin, hxmin_oo, hdiff⟩
    · have hxmax_eq : g xmax = g a := by
        rcases eq_or_lt_of_le hxmax_mem.1 with hxa | hxa
        · rw [← hxa]
        · rcases eq_or_lt_of_le hxmax_mem.2 with hxb | hxb
          · rw [hxb, hgab]
          · exact False.elim (hxmax_oo ⟨hxa, hxb⟩)
      have hxmin_eq : g xmin = g a := by
        rcases eq_or_lt_of_le hxmin_mem.1 with hxa | hxa
        · rw [← hxa]
        · rcases eq_or_lt_of_le hxmin_mem.2 with hxb | hxb
          · rw [hxb, hgab]
          · exact False.elim (hxmin_oo ⟨hxa, hxb⟩)
      have hg_const : ∀ y ∈ Set.Icc a b, g y = g a := by
        intro y hy
        have h1 : g a ≤ g y := hxmin_eq ▸ hxmin hy
        have h2 : g y ≤ g a := hxmax_eq ▸ hxmax hy
        linarith
      set x := (a + b) / 2
      have hx : x ∈ Set.Ioo a b := by
        dsimp [x]
        exact ⟨by linarith, by linarith⟩
      refine ⟨x, hx, ?_⟩
      apply (hasDerivWithinAt_const x (.Ioo a b) (g a)).congr
      · intro y hy
        exact hg_const y (Set.Ioo_subset_Icc_self hy)
      · exact hg_const x (Set.Ioo_subset_Icc_self hx)

/-- Corollary 10.2.9 (Mean value theorem) / Exercise 10.2.5 -/
theorem _root_.HasDerivWithinAt.mean_value {a b:ℝ} (hab: a < b) {f:ℝ → ℝ}
  (hcont: ContinuousOn f (.Icc a b)) (hderiv: DifferentiableOn ℝ f (.Ioo a b)) :
  ∃ x ∈ Set.Ioo a b, HasDerivWithinAt f ((f b - f a) / (b - a)) (.Ioo a b) x := by
  -- [Exercise solution]
  set c := (f b - f a) / (b - a)
  set g : ℝ → ℝ := fun t ↦ f t - f a - c * (t - a)
  have hg_cont : ContinuousOn g (.Icc a b) :=
    (hcont.sub continuousOn_const).sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hg_deriv : DifferentiableOn ℝ g (.Ioo a b) := by
    intro t ht
    have hft := (hderiv t ht).hasDerivWithinAt
    have hgt : HasDerivWithinAt g (derivWithin f (.Ioo a b) t - c) (.Ioo a b) t := by
      rw [hasDerivWithinAt_iff_tendsto] at hft ⊢
      have heq : (fun y : ℝ ↦ ‖y - t‖⁻¹ * ‖g y - g t - (y - t) • (derivWithin f (.Ioo a b) t - c)‖) =
          (fun y : ℝ ↦ ‖y - t‖⁻¹ * ‖f y - f t - (y - t) • derivWithin f (.Ioo a b) t‖) := by
        ext y
        simp only [g, Real.norm_eq_abs, smul_eq_mul]
        ring_nf
      rw [heq]
      exact hft
    exact hgt.differentiableWithinAt
  have hgab : g a = g b := by
    dsimp [g, c]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    field_simp
    ring
  obtain ⟨x, hx, hgx⟩ := HasDerivWithinAt.exist_zero hab hg_cont hg_deriv hgab
  refine ⟨x, hx, ?_⟩
  rw [hasDerivWithinAt_iff_tendsto] at hgx ⊢
  have heq : (fun y : ℝ ↦ ‖y - x‖⁻¹ * ‖f y - f x - (y - x) • c‖) =
      (fun y : ℝ ↦ ‖y - x‖⁻¹ * ‖g y - g x - (y - x) • (0 : ℝ)‖) := by
    ext y
    simp only [g, Real.norm_eq_abs, smul_eq_mul]
    ring_nf
  rw [heq]
  exact hgx

/-- Exercise 10.2.2 -/
example : ∃ f:ℝ → ℝ, ContinuousOn f (.Icc (-1) 1) ∧
  IsMaxOn f (.Icc (-1) 1) 0 ∧ ¬ DifferentiableWithinAt ℝ f (.Icc (-1) 1) 0 := by
  -- [Exercise solution]
  use fun x ↦ -|x|
  refine ⟨continuous_id.abs.neg.continuousOn, ?_, ?_⟩
  · rw [isMaxOn_iff]
    intro x _
    simp
  · intro hdiff
    have hL := hdiff.hasDerivWithinAt
    set L := derivWithin (fun x : ℝ ↦ -|x|) (.Icc (-1) 1) 0
    rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds] at hL
    obtain ⟨δ, hδ, hlim⟩ := hL (1 / 2) (by norm_num)
    set t := min (δ / 2) (1 / 2)
    have ht : 0 < t := lt_min (by linarith) (by norm_num)
    have htδ : t < δ := by linarith [min_le_left (δ / 2) (1 / 2)]
    have ht1 : t ≤ 1 / 2 := min_le_right (δ / 2) (1 / 2)
    have hpos := hlim (x := t) ⟨by linarith, by linarith⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]
      exact htδ)
    have hneg := hlim (x := -t) ⟨by linarith, by linarith⟩ (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht]
      exact htδ)
    have hpos_val : ‖t - 0‖⁻¹ * ‖-|t| - -|(0 : ℝ)| - (t - 0) • L‖ = |-1 - L| := by
      simp only [Real.norm_eq_abs, sub_zero, abs_zero, neg_zero, smul_eq_mul, abs_of_pos ht]
      have heq : -t - t * L = t * (-1 - L) := by ring
      rw [heq, abs_mul, abs_of_pos ht, inv_mul_cancel_left₀ (ne_of_gt ht)]
    have hneg_val : ‖-t - 0‖⁻¹ * ‖-|-t| - -|(0 : ℝ)| - (-t - 0) • L‖ = |L - 1| := by
      simp only [Real.norm_eq_abs, sub_zero, abs_zero, neg_zero, smul_eq_mul, abs_neg, abs_of_pos ht]
      have heq : -t - -t * L = t * (L - 1) := by ring
      rw [heq, abs_mul, abs_of_pos ht, inv_mul_cancel_left₀ (ne_of_gt ht)]
    rw [Real.dist_eq, sub_zero, hpos_val, abs_abs, abs_lt] at hpos
    rw [Real.dist_eq, sub_zero, hneg_val, abs_abs, abs_lt] at hneg
    linarith

/-- Exercise 10.2.3 -/
example : ∃ f:ℝ → ℝ, DifferentiableOn ℝ f (.Icc (-1) 1) ∧
  HasDerivWithinAt f 0 (.Ioo (-1) 1) 0 ∧
  ¬ IsLocalMaxOn f (.Icc (-1) 1) 0 ∧ ¬ IsLocalMinOn f (.Icc (-1) 1) 0 := by
  -- [Exercise solution]
  have hcube : ∀ (x : ℝ) (s : Set ℝ), HasDerivWithinAt (fun y : ℝ ↦ y^3) (3 * x^2) s x := by
    intro x s
    rw [hasDerivWithinAt_iff_tendsto]
    have heq : (fun y : ℝ ↦ ‖y - x‖⁻¹ * ‖y^3 - x^3 - (y - x) • (3 * x^2)‖) =
        (fun y : ℝ ↦ |y - x| * |y + 2 * x|) := by
      ext y
      by_cases hy : y = x
      · subst hy
        simp
      · have hne : |y - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hy)
        have halg : y^3 - x^3 - (y - x) * (3 * x^2) = (y - x)^2 * (y + 2 * x) := by ring
        rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, halg, abs_mul, abs_pow, sq,
            mul_assoc, inv_mul_cancel_left₀ hne]
    rw [heq]
    have htend : Filter.Tendsto (fun y : ℝ ↦ |y - x| * |y + 2 * x|) (nhds x)
        (nhds (|x - x| * |x + 2 * x|)) :=
      ((continuous_id.sub continuous_const).abs.mul
        (continuous_id.add continuous_const).abs).continuousAt.tendsto
    simp only [sub_self, abs_zero, zero_mul] at htend
    exact htend.mono_left nhdsWithin_le_nhds
  use fun x ↦ x^3
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _
    exact (hcube x (.Icc (-1) 1)).differentiableWithinAt
  · convert hcube 0 (.Ioo (-1) 1)
    norm_num
  · rw [IsLocalMaxOn.iff]
    rintro ⟨δ, hδ, hmax⟩
    rw [isMaxOn_iff] at hmax
    set t := min (δ / 2) (1 / 2)
    have ht : 0 < t := lt_min (by linarith) (by norm_num)
    have hle := hmax t ⟨⟨by linarith [min_le_right (δ / 2) (1 / 2)], by linarith [min_le_right (δ / 2) (1 / 2)]⟩,
      by linarith [min_le_left (δ / 2) (1 / 2)], by linarith [min_le_left (δ / 2) (1 / 2)]⟩
    have hpow : 0 < t^3 := pow_pos ht 3
    linarith
  · rw [IsLocalMinOn.iff]
    rintro ⟨δ, hδ, hmin⟩
    rw [isMinOn_iff] at hmin
    set t := min (δ / 2) (1 / 2)
    have ht : 0 < t := lt_min (by linarith) (by norm_num)
    have hle := hmin (-t) ⟨⟨by linarith [min_le_right (δ / 2) (1 / 2)], by linarith [min_le_right (δ / 2) (1 / 2)]⟩,
      by linarith [min_le_left (δ / 2) (1 / 2)], by linarith [min_le_left (δ / 2) (1 / 2)]⟩
    have hpow : (-t)^3 = -t^3 := by ring
    have ht3 : 0 < t^3 := pow_pos ht 3
    rw [hpow] at hle
    linarith

/-- Exercise 10.2.6 -/
theorem lipschitz_bound {M a b:ℝ} (hM: M > 0) (hab: a < b) {f:ℝ → ℝ}
  (hcont: ContinuousOn f (.Icc a b))
  (hderiv: DifferentiableOn ℝ f (.Ioo a b))
  (hlip: ∀ x ∈ Set.Ioo a b, |derivWithin f (.Ioo a b) x| ≤ M)
  {x y:ℝ} (hx: x ∈ Set.Icc a b) (hy: y ∈ Set.Icc a b) :
  |f x - f y| ≤ M * |x - y| := by
  -- [Exercise solution]
  have hle : ∀ u v, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u < v → |f u - f v| ≤ M * |u - v| := by
    intro u v hu hv huv
    have hcont_uv : ContinuousOn f (.Icc u v) := hcont.mono (Set.Icc_subset_Icc hu.1 hv.2)
    have hderiv_uv : DifferentiableOn ℝ f (.Ioo u v) := hderiv.mono (Set.Ioo_subset_Ioo hu.1 hv.2)
    obtain ⟨c, hc, hcd⟩ := HasDerivWithinAt.mean_value huv hcont_uv hderiv_uv
    have hc_ab : c ∈ Set.Ioo a b := Set.Ioo_subset_Ioo hu.1 hv.2 hc
    have hcd_ab : HasDerivWithinAt f ((f v - f u) / (v - u)) (.Ioo a b) c :=
      (hcd.hasDerivAt (Ioo_mem_nhds hc.1 hc.2)).hasDerivWithinAt
    have hderiv_eq : derivWithin f (.Ioo a b) c = (f v - f u) / (v - u) :=
      hcd_ab.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hc_ab)
    have hbound := hlip c hc_ab
    rw [hderiv_eq, abs_div] at hbound
    have huv_pos : 0 < v - u := sub_pos.mpr huv
    rw [abs_of_pos huv_pos, div_le_iff₀ huv_pos] at hbound
    rw [abs_sub_comm (f u) (f v), abs_sub_comm u v, abs_of_pos huv_pos]
    exact hbound
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hle x y hx hy hxy
  · simp
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y]
    exact hle y x hy hx hyx

/-- Exercise 10.2.7 -/
theorem _root_.UniformContinuousOn.of_lipschitz {f:ℝ → ℝ}
  (hcont: ContinuousOn f .univ)
  (hderiv: DifferentiableOn ℝ f .univ)
  (hlip: BddOn (deriv f) .univ) :
  UniformContinuousOn f (.univ) := by
  -- [Exercise solution]
  obtain ⟨M₀, hM₀⟩ := hlip
  set M := max M₀ 1
  have hM : M > 0 := by positivity
  have hbound : ∀ x y : ℝ, |f x - f y| ≤ M * |x - y| := by
    intro x y
    set a := min x y - 1
    set b := max x y + 1
    have hab : a < b := by
      dsimp [a, b]
      linarith [min_le_left x y, le_max_left x y]
    have hx : x ∈ Set.Icc a b := ⟨by linarith [min_le_left x y], by linarith [le_max_left x y]⟩
    have hy : y ∈ Set.Icc a b := ⟨by linarith [min_le_right x y], by linarith [le_max_right x y]⟩
    apply lipschitz_bound hM hab (hcont.mono (Set.subset_univ _)) (hderiv.mono (Set.subset_univ _)) _ hx hy
    intro c hc
    have hc_diff : DifferentiableAt ℝ f c := (hderiv c (Set.mem_univ c)).differentiableAt Filter.univ_mem
    have hc_eq : derivWithin f (.Ioo a b) c = deriv f c :=
      hc_diff.hasDerivAt.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hc)
    rw [hc_eq]
    exact le_trans (hM₀ c (Set.mem_univ c)) (le_max_left M₀ 1)
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  use ε / M, div_pos hε hM
  intro x _ y _ hxy
  rw [Real.dist_eq] at hxy ⊢
  calc |f x - f y| ≤ M * |x - y| := hbound x y
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hxy hM
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hM)


end Chapter10
