import Mathlib.Tactic
import Mathlib.Basic.Real.Sign
import Mathlib.Topology.ContinuousOn
import Analysis.Section_9_3
/-!
# Analysis I, Section 9.4: Continuous functions

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Continuity of functions, using the Mathlib notions

-/

namespace Chapter9

/--
Definition 9.4.1.  Here we use the Mathlib definition of continuity.  The hypothesis {lean}`x₀ ∈ X` is not needed!
-/
theorem ContinuousWithinAt.iff (X:Set ℝ) (f: ℝ → ℝ)  (x₀:ℝ) :
  ContinuousWithinAt f X x₀ ↔ Convergesto X f (f x₀) x₀ := by
  rw [ContinuousWithinAt.eq_1, Convergesto.iff, nhdsWithin.eq_1]

#check ContinuousOn.eq_1
#check continuousOn_univ
#check continuousWithinAt_univ

/-- Example 9.4.2. -/
example (c x₀:ℝ) : ContinuousWithinAt (fun x ↦ c) .univ x₀ := by
  -- [Exercise solution]
  rw [ContinuousWithinAt.iff]
  intro ε hε
  use 1, by positivity
  intro x _
  simpa using hε

example (c x₀:ℝ) : ContinuousAt (fun x ↦ c) x₀ := by
  -- [Exercise solution]
  rw [← continuousWithinAt_univ, ContinuousWithinAt.iff]
  intro ε hε
  use 1, by positivity
  intro x _
  simpa using hε

example (c:ℝ) : ContinuousOn (fun x:ℝ ↦ c) .univ := by
  -- [Exercise solution]
  rw [ContinuousOn.eq_1]
  intro x₀ _
  exact continuousWithinAt_const

example (c:ℝ) : Continuous (fun x:ℝ ↦ c) := by
  -- [Exercise solution]
  rw [← continuousOn_univ, ContinuousOn.eq_1]
  intro x₀ _
  exact continuousWithinAt_const

/-- Example 9.4.3. -/
example : Continuous (fun x:ℝ ↦ x) := by
  -- [Exercise solution]
  rw [← continuousOn_univ, ContinuousOn.eq_1]
  intro x₀ _
  rw [ContinuousWithinAt.iff]
  intro ε hε
  use ε, hε
  intro x hx
  simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_Ioo, true_and] at hx
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Example 9.4.4. -/
example {x₀:ℝ} (h: x₀ ≠ 0) : ContinuousAt Real.sign x₀ := by
  -- [Exercise solution]
  rw [← continuousWithinAt_univ, ContinuousWithinAt.iff]
  intro ε hε
  rcases lt_or_gt_of_ne h with hneg | hpos
  · use -x₀, by linarith
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_Ioo, true_and] at hx
    have hxneg : x < 0 := by linarith
    simp [Real.sign_def, hneg, hxneg, hε]
  · use x₀, hpos
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_Ioo, true_and] at hx
    have hxpos : x > 0 := by linarith
    have hnot : ¬ x < 0 := by linarith
    have h0not : ¬ x₀ < 0 := by linarith
    simp [Real.sign_def, hnot, h0not, hxpos, hpos, hε]

example  :¬ ContinuousAt Real.sign 0 := by
  -- [Exercise solution]
  intro hcont
  rw [← continuousWithinAt_univ, ContinuousWithinAt.iff] at hcont
  obtain ⟨δ, hδ, hclose⟩ := hcont 1 (by norm_num)
  have hx : δ / 2 ∈ Set.univ ∩ Set.Ioo (0 - δ) (0 + δ) := by
    simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_Ioo, true_and]
    constructor <;> linarith
  have hlt := hclose (δ / 2) hx
  have hpos : 0 < δ / 2 := by linarith
  have hnot : ¬ δ / 2 < 0 := by linarith
  simp [Real.sign_def, hpos, hnot] at hlt

/-- Example 9.4.5. -/
example (x₀:ℝ) : ¬ ContinuousAt f_9_3_21 x₀ := by
  -- [Exercise solution]
  intro hcont
  rw [← continuousWithinAt_univ, ContinuousWithinAt.iff] at hcont
  obtain ⟨δ, hδ, hclose⟩ := hcont (1 / 2) (by norm_num)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : x₀ - δ < x₀ + δ)
  obtain ⟨y, hy_irr, hy1, hy2⟩ := exists_irrational_btwn (by linarith : x₀ - δ < x₀ + δ)
  have hq_mem : (q : ℝ) ∈ Set.univ ∩ Set.Ioo (x₀ - δ) (x₀ + δ) := ⟨trivial, hq1, hq2⟩
  have hy_mem : y ∈ Set.univ ∩ Set.Ioo (x₀ - δ) (x₀ + δ) := ⟨trivial, hy1, hy2⟩
  have hq_lt := hclose (q : ℝ) hq_mem
  have hy_lt := hclose y hy_mem
  have hfq : f_9_3_21 (q : ℝ) = 1 := by
    simp [f_9_3_21]
  have hfy : f_9_3_21 y = 0 := by
    simp only [f_9_3_21, Set.image_univ, Set.mem_range, ite_eq_right_iff, one_ne_zero,
      imp_false, not_exists]
    intro r hr
    exact hy_irr ⟨r, hr⟩
  rw [hfq] at hq_lt
  rw [hfy] at hy_lt
  have htri : |(1 : ℝ) - 0| ≤ |1 - f_9_3_21 x₀| + |f_9_3_21 x₀ - 0| :=
    abs_sub_le (1 : ℝ) (f_9_3_21 x₀) 0
  have h1 : |(1 : ℝ) - 0| = 1 := by norm_num
  have h0 : |0 - f_9_3_21 x₀| = |f_9_3_21 x₀ - 0| := abs_sub_comm _ _
  linarith

/-- Example 9.4.6. -/
noncomputable abbrev f_9_4_6 (x:ℝ) : ℝ := if x ≥ 0 then 1 else 0

example {x₀:ℝ} (h: x₀ ≠ 0) : ContinuousAt f_9_4_6 x₀ := by
  -- [Exercise solution]
  rw [← continuousWithinAt_univ, ContinuousWithinAt.iff]
  intro ε hε
  rcases lt_or_gt_of_ne h with hneg | hpos
  · use -x₀, by linarith
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_Ioo, true_and] at hx
    have hxneg : ¬ x ≥ 0 := by linarith
    have hx0neg : ¬ x₀ ≥ 0 := by linarith
    simp [f_9_4_6, hxneg, hx0neg, hε]
  · use x₀, hpos
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_Ioo, true_and] at hx
    have hxpos : x ≥ 0 := by linarith
    have hx0pos : x₀ ≥ 0 := by linarith
    simp [f_9_4_6, hxpos, hx0pos, hε]

example : ¬ ContinuousAt f_9_4_6 0 := by
  -- [Exercise solution]
  intro hcont
  rw [← continuousWithinAt_univ, ContinuousWithinAt.iff] at hcont
  obtain ⟨δ, hδ, hclose⟩ := hcont (1 / 2) (by norm_num)
  have hx : -(δ / 2) ∈ Set.univ ∩ Set.Ioo (0 - δ) (0 + δ) := by
    simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_Ioo, true_and]
    constructor <;> linarith
  have hlt := hclose (-(δ / 2)) hx
  have hneg : ¬ (-(δ / 2) ≥ 0) := by linarith
  simp [f_9_4_6, hneg] at hlt
  norm_num at hlt

example : ContinuousWithinAt f_9_4_6 (.Ici 0) 0 := by
  -- [Exercise solution]
  rw [ContinuousWithinAt.iff]
  intro ε hε
  use 1, by positivity
  intro x hx
  simp only [Set.mem_inter_iff, Set.mem_Ici] at hx
  simp [f_9_4_6, hx.1, hε]

/-- Proposition 9.4.7 / Exercise 9.4.1. -/
theorem ContinuousWithinAt.tfae (X:Set ℝ) (f: ℝ → ℝ) (x₀:ℝ) :
  [
    ContinuousWithinAt f X x₀,
    ∀ a:ℕ → ℝ, (∀ n, a n ∈ X) → Filter.atTop.Tendsto a (nhds x₀) → Filter.atTop.Tendsto (fun n ↦ f (a n)) (nhds (f x₀)),
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ X, |x-x₀| < δ → |f x - f x₀| < ε,
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ X, |x-x₀| ≤ δ → |f x - f x₀| ≤ ε
  ].TFAE := by
  -- [Exercise solution]
  tfae_have 1 → 3 := by
    intro hcont ε hε
    rw [ContinuousWithinAt.iff] at hcont
    obtain ⟨δ, hδ, hclose⟩ := hcont ε hε
    use δ, hδ
    intro x hxX hxdist
    apply hclose
    refine ⟨hxX, ?_⟩
    have hlt := abs_sub_lt_iff.mp hxdist
    exact ⟨by linarith, by linarith⟩
  tfae_have 3 → 4 := by
    intro h ε hε
    obtain ⟨δ, hδ, hclose⟩ := h ε hε
    use δ / 2, by positivity
    intro x hxX hxdist
    have hxlt : |x - x₀| < δ := by linarith
    exact le_of_lt (hclose x hxX hxlt)
  tfae_have 4 → 2 := by
    intro h a ha hconv
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := h (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv δ hδ
    use N
    intro n hn
    have hdist : |a n - x₀| ≤ δ := le_of_lt (by simpa [Real.dist_eq] using hN n hn)
    have hfdist : |f (a n) - f x₀| ≤ ε / 2 := hclose (a n) (ha n) hdist
    simpa [Real.dist_eq] using lt_of_le_of_lt hfdist (by linarith)
  tfae_have 2 → 3 := by
    intro h
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    choose a haX ha_dist ha_f using fun n : ℕ ↦ hbad (1 / ((n : ℝ) + 1)) (by positivity)
    have hconv : Filter.atTop.Tendsto a (nhds x₀) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      use N
      intro n hn
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        gcongr
      have h2 : |a n - x₀| < 1 / ((n : ℝ) + 1) := ha_dist n
      simpa [Real.dist_eq] using lt_of_lt_of_le h2 (le_trans h1 (le_of_lt hN))
    have hfconv := h a haX hconv
    rw [Metric.tendsto_atTop] at hfconv
    obtain ⟨N, hN⟩ := hfconv ε hε
    have hgood : |f (a N) - f x₀| < ε := by
      simpa [Real.dist_eq] using hN N le_rfl
    have hbadN := ha_f N
    linarith
  tfae_have 3 → 1 := by
    intro h
    rw [ContinuousWithinAt.iff]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := h ε hε
    use δ, hδ
    intro x hx
    apply hclose x hx.1
    simp only [Set.mem_inter_iff, Set.mem_Ioo] at hx
    exact abs_sub_lt_iff.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  tfae_finish

/-- Remark 9.4.8. -/
theorem _root_.Filter.Tendsto.comp_of_continuous {X:Set ℝ} {f: ℝ → ℝ} {x₀:ℝ}
  (h_cont: ContinuousWithinAt f X x₀) {a: ℕ → ℝ} (ha: ∀ n, a n ∈ X)
  (hconv: Filter.atTop.Tendsto a (nhds x₀)):
  Filter.atTop.Tendsto (fun n ↦ f (a n)) (nhds (f x₀)) := by
  have := (ContinuousWithinAt.tfae X f x₀).out 1 2
  grind

/-- Proposition 9.4.9 -/
theorem ContinuousWithinAt.add {X:Set ℝ} (f g: ℝ → ℝ) {x₀:ℝ}
  (hf: ContinuousWithinAt f X x₀) (hg: ContinuousWithinAt g X x₀) :
  ContinuousWithinAt (f + g) X x₀ := by
  rw [iff] at hf hg ⊢; convert hf.add hg using 1


theorem ContinuousWithinAt.sub {X:Set ℝ} (f g: ℝ → ℝ) {x₀:ℝ}
  (hf: ContinuousWithinAt f X x₀) (hg: ContinuousWithinAt g X x₀) :
  ContinuousWithinAt (f - g) X x₀ := by
  rw [iff] at hf hg ⊢; convert hf.sub hg using 1

theorem ContinuousWithinAt.max {X:Set ℝ} (f g: ℝ → ℝ) {x₀:ℝ}
  (hf: ContinuousWithinAt f X x₀) (hg: ContinuousWithinAt g X x₀) :
  ContinuousWithinAt (max f g) X x₀ := by
  rw [iff] at hf hg ⊢; convert hf.max hg using 1


theorem ContinuousWithinAt.min {X:Set ℝ} (f g: ℝ → ℝ) {x₀:ℝ}
  (hf: ContinuousWithinAt f X x₀) (hg: ContinuousWithinAt g X x₀) :
  ContinuousWithinAt (min f g) X x₀ := by
  rw [iff] at hf hg ⊢; convert hf.min hg using 1


theorem ContinuousWithinAt.mul' {X:Set ℝ} (f g: ℝ → ℝ) {x₀:ℝ}
  (hf: ContinuousWithinAt f X x₀) (hg: ContinuousWithinAt g X x₀) :
  ContinuousWithinAt (f * g) X x₀ := by
  rw [iff] at hf hg ⊢; convert hf.mul hg using 1

theorem ContinuousWithinAt.div' {X:Set ℝ} (f g: ℝ → ℝ) {x₀:ℝ} (hM: g x₀ ≠ 0)
  (hf: ContinuousWithinAt f X x₀) (hg: ContinuousWithinAt g X x₀) :
  ContinuousWithinAt (f / g) X x₀ := by
  rw [iff] at hf hg ⊢; convert hf.div hM hg using 1

/-- Proposition 9.4.10 / Exercise 9.4.3  -/
theorem Continuous.exp {a:ℝ} (ha: a>0) : Continuous (fun x:ℝ ↦ a ^ x) := by
  -- [Exercise solution]
  have heq : (fun x : ℝ ↦ a ^ x) = (fun x : ℝ ↦ Real.exp (Real.log a * x)) := by
    ext x
    exact Real.rpow_def_of_pos ha x
  rw [heq]
  exact Real.continuous_exp.comp (continuous_const.mul continuous_id)

/-- Proposition 9.4.11 / Exercise 9.4.4 -/
theorem Continuous.exp' (p:ℝ) : ContinuousOn (fun x:ℝ ↦ x ^ p) (.Ioi 0) := by
  -- [Exercise solution]
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (Real.log x * p)) (.Ioi 0) := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_gt hx
    exact (Real.continuous_exp.continuousAt.comp
      ((Real.continuousAt_log hxne).mul continuousAt_const)).continuousWithinAt
  apply hcont.congr
  intro x hx
  exact Real.rpow_def_of_pos hx p

/-- Proposition 9.4.12 -/
theorem Continuous.abs : Continuous (fun x:ℝ ↦ |x|) := by
  -- [Exercise solution]
  rw [← continuousOn_univ, ContinuousOn.eq_1]
  intro x₀ _
  rw [ContinuousWithinAt.iff]
  intro ε hε
  use ε, hε
  intro x hx
  simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_Ioo, true_and] at hx
  have hlt : |x - x₀| < ε := abs_sub_lt_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub x x₀) hlt

/-- Proposition 9.4.13 / Exercise 9.4.5 -/
theorem ContinuousWithinAt.comp {X Y: Set ℝ} {f g:ℝ → ℝ} (hf: ∀ x ∈ X, f x ∈ Y) (x₀:ℝ)
  (hf_cont: ContinuousWithinAt f X x₀) (hg_cont: ContinuousWithinAt g Y (f x₀)):
  ContinuousWithinAt (g ∘ f) X x₀ := by
  -- [Exercise solution]
  have hf_eps := (ContinuousWithinAt.tfae X f x₀).out 1 3 |>.mp hf_cont
  have hg_eps := (ContinuousWithinAt.tfae Y g (f x₀)).out 1 3 |>.mp hg_cont
  refine (ContinuousWithinAt.tfae X (g ∘ f) x₀).out 3 1 |>.mp ?_
  intro ε hε
  obtain ⟨δ₁, hδ₁, hg_close⟩ := hg_eps ε hε
  obtain ⟨δ, hδ, hf_close⟩ := hf_eps δ₁ hδ₁
  use δ, hδ
  intro x hxX hxdist
  exact hg_close (f x) (hf x hxX) (hf_close x hxX hxdist)

/-- Example 9.4.14 -/
example : Continuous (fun x:ℝ ↦ 3*x + 1) := by
  -- [Exercise solution]
  apply Continuous.add
  · exact continuous_const.mul continuous_id
  · exact continuous_const

example : Continuous (fun x:ℝ ↦ (5:ℝ)^x) := by
  -- [Exercise solution]
  exact Continuous.exp (by norm_num)

example : Continuous (fun x:ℝ ↦ (5:ℝ)^(3*x+1)) := by
  -- [Exercise solution]
  have h1 : Continuous (fun x:ℝ ↦ (5:ℝ)^x) := Continuous.exp (by norm_num)
  have h2 : Continuous (fun x:ℝ ↦ 3*x + 1) := (continuous_const.mul continuous_id).add continuous_const
  exact h1.comp h2

example : Continuous (fun x:ℝ ↦ |x^2-8*x+8|^(Real.sqrt 2) / (x^2 + 1)) := by
  -- [Exercise solution]
  have hnum : Continuous (fun x:ℝ ↦ |x^2 - 8*x + 8|^(Real.sqrt 2)) := by
    have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hrpow_abs : Continuous (fun y : ℝ ↦ |y| ^ Real.sqrt 2) := by
      rw [continuous_iff_continuousAt]
      intro y₀
      by_cases hy₀ : y₀ = 0
      · subst hy₀
        rw [← continuousWithinAt_univ, ContinuousWithinAt.iff]
        intro ε hε
        use ε ^ (1 / Real.sqrt 2), Real.rpow_pos_of_pos hε _
        intro y hy
        simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_Ioo, true_and] at hy
        have hylt : |y| < ε ^ (1 / Real.sqrt 2) :=
          abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hrpow_lt : |y| ^ Real.sqrt 2 < (ε ^ (1 / Real.sqrt 2)) ^ Real.sqrt 2 :=
          Real.rpow_lt_rpow (abs_nonneg y) hylt hp
        have heq : (ε ^ (1 / Real.sqrt 2)) ^ Real.sqrt 2 = ε := by
          rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp.ne', Real.rpow_one]
        rw [heq] at hrpow_lt
        simpa [Real.zero_rpow hp.ne', abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)] using hrpow_lt
      · have hcont : ContinuousOn (fun y : ℝ ↦ Real.exp (Real.log |y| * Real.sqrt 2)) ({0}ᶜ) := by
          intro y hy
          have hyne : |y| ≠ 0 := abs_ne_zero.mpr hy
          exact (Real.continuous_exp.continuousAt.comp
            ((Real.continuousAt_log hyne).comp Continuous.abs.continuousAt |>.mul continuousAt_const)).continuousWithinAt
        have hcongr : ContinuousOn (fun y : ℝ ↦ |y| ^ Real.sqrt 2) ({0}ᶜ) := by
          apply hcont.congr
          intro y hy
          exact Real.rpow_def_of_pos (abs_pos.mpr hy) _
        exact hcongr.continuousAt (isOpen_compl_singleton.mem_nhds hy₀)
    have hpoly : Continuous (fun x:ℝ ↦ x^2 - 8*x + 8) :=
      ((continuous_pow 2).sub (continuous_const.mul continuous_id)).add continuous_const
    exact hrpow_abs.comp hpoly
  have hden : Continuous (fun x:ℝ ↦ x^2 + 1) := (continuous_pow 2).add continuous_const
  apply Continuous.div hnum hden
  intro x
  positivity

/-- Exercise 9.4.6 -/
theorem ContinuousOn.restrict {X Y:Set ℝ} {f: ℝ → ℝ} (hY: Y ⊆ X) (hf: ContinuousOn f X) : ContinuousOn f Y := by
  -- [Exercise solution]
  rw [ContinuousOn.eq_1] at hf ⊢
  intro x₀ hx₀
  have hfx₀ := hf x₀ (hY hx₀)
  rw [ContinuousWithinAt.iff] at hfx₀ ⊢
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := hfx₀ ε hε
  use δ, hδ
  intro x hx
  exact hclose x ⟨hY hx.1, hx.2⟩

/-- Exercise 9.4.7 -/
theorem Continuous.polynomial {n:ℕ} (c: Fin n → ℝ) : Continuous (fun x:ℝ ↦ ∑ i, c i * x ^ (i:ℕ)) := by
  -- [Exercise solution]
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact continuous_const
  | succ n ih =>
    have hcont : Continuous (fun x : ℝ ↦ c 0 * x ^ 0 + x * ∑ i : Fin n, c i.succ * x ^ (i : ℕ)) := by
      apply Continuous.add
      · exact continuous_const.mul (continuous_pow 0)
      · exact continuous_id.mul (ih (fun i ↦ c i.succ))
    convert hcont using 1
    ext x
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ, pow_succ']
    ring
