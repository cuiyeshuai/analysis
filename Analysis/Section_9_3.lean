import Mathlib.Tactic
import Mathlib.Basic.Real.Sign
import Analysis.Section_9_1

set_option doc.verso.suggestions false

/-!
# Analysis I, Section 9.3: Limiting values of functions

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Limits of continuous functions
- Connection with Mathlib's filter convergence concepts
- Limit laws for functions

Technical point: in the text, the functions `f` studied are defined only on subsets `X` of {lean}`ℝ`, and
left undefined elsewhere.  However, in Lean, this then creates some fiddly conversions when trying
to restrict `f` to various subsets of `X` (which, technically, are not precisely subsets of {lean}`ℝ`,
though they can be coerced to such).  To avoid this issue we will deviate from the text by having
our functions defined on all of {lean}`ℝ` (with the understanding that they are assigned "junk" values
outside of the domain `X` of interest).
-/

/-- Definition 9.3.1
Note the books uses ≤ instead of <, but < matches mathlib's definition of neighborhood.
-/
abbrev Real.CloseFn (ε:ℝ) (X:Set ℝ) (f: ℝ → ℝ) (L:ℝ) : Prop :=
  ∀ x ∈ X, |f x - L| < ε

/-- Definition 9.3.3 -/
abbrev Real.CloseNear (ε:ℝ) (X:Set ℝ) (f: ℝ → ℝ) (L:ℝ) (x₀:ℝ) : Prop :=
  ∃ δ > 0, ε.CloseFn (X ∩ .Ioo (x₀-δ) (x₀+δ)) f L

namespace Chapter9

/-- Example 9.3.2
Slight change from the book to accomodate the change to {lean}`Real.CloseFn`
-/
example : (5.1:ℝ).CloseFn (.Icc 1 3) (fun x ↦ x^2) 4 := by
  -- [Exercise solution]
  intro x ⟨ _, _ ⟩
  rw [abs_lt]
  constructor <;> nlinarith

/-- Example 9.3.2
Slight change from the book to accomodate the change to {lean}`Real.CloseFn`
-/
example : (0.42:ℝ).CloseFn (.Icc 1.9 2.1) (fun x ↦ x^2) 4 := by
  -- [Exercise solution]
  intro x ⟨ _, _ ⟩
  rw [abs_lt]
  constructor <;> nlinarith

/-- Example 9.3.4 -/
example: ¬(0.1:ℝ).CloseFn (.Icc 1 3) (fun x ↦ x^2) 4 := by
  -- [Exercise solution]
  intro h
  have h3 := h 3 (by norm_num)
  norm_num at h3

/-- Example 9.3.4 -/
example: (0.1:ℝ).CloseNear (.Icc 1 3) (fun x ↦ x^2) 4 2 := by
  -- [Exercise solution]
  use 0.02, (by norm_num)
  intro x ⟨ _, _, _ ⟩
  rw [abs_lt]
  constructor <;> nlinarith

/-- Example 9.3.5 -/
example: ¬(0.1:ℝ).CloseFn (.Icc 1 3) (fun x ↦ x^2) 9 := by
  -- [Exercise solution]
  intro h
  have h1 := h 1 (by norm_num)
  norm_num at h1

/-- Example 9.3.5 -/
example: (0.1:ℝ).CloseNear (.Icc 1 3) (fun x ↦ x^2) 9 3 := by
  -- [Exercise solution]
  use 0.01, (by norm_num)
  intro x ⟨ _, _, _ ⟩
  rw [abs_lt]
  constructor <;> nlinarith

/-- Definition 9.3.6 (Convergence of functions at a point). -/
abbrev Convergesto (X:Set ℝ) (f: ℝ → ℝ) (L:ℝ) (x₀:ℝ) : Prop := ∀ ε > (0:ℝ), ε.CloseNear X f L x₀

/-- Connection with Mathlib filter convergence concepts -/
theorem Convergesto.iff (X:Set ℝ) (f: ℝ → ℝ) (L:ℝ) (x₀:ℝ) :
  Convergesto X f L x₀ ↔ (nhdsWithin x₀ X).Tendsto f (nhds L) := by
  unfold Convergesto Real.CloseNear Real.CloseFn nhdsWithin
  rw [LinearOrderedAddCommGroup.tendsto_nhds]
  peel with ε hε
  rw [Filter.eventually_inf_principal]
  simp [Filter.Eventually, mem_nhds_iff_exists_Ioo_subset]
  constructor
  . intro ⟨ δ, _, _ ⟩; use x₀-δ, x₀+δ, by grind
    intro _; simp; grind
  intro ⟨ l, u, ⟨ _, _ ⟩, h ⟩
  have h1 : 0 < x₀ - l := by linarith
  have h2 : 0 < u - x₀ := by linarith
  set δ := min (x₀ - l) (u - x₀)
  observe hδ1 : δ ≤ x₀ - l
  observe hδ2 : δ ≤ u - x₀
  use δ, (by positivity); intro x hxX _ _
  specialize h (show x ∈ .Ioo l u by simp; grind)
  simpa [hxX] using h

/-- Example 9.3.8 -/
example: Convergesto (.Icc 1 3) (fun x ↦ x^2) 4 2 := by
  -- [Exercise solution]
  intro ε hε
  set δ := min (1:ℝ) (ε / 5)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / 5 := min_le_right _ _
  use δ, hδ
  intro x ⟨ _, hx1, hx2 ⟩
  rw [abs_lt]
  constructor <;> nlinarith

/-- Proposition 9.3.9 / Exercise 9.3.1 -/
theorem Convergesto.iff_conv {E:Set ℝ} (f: ℝ → ℝ) (L:ℝ) {x₀:ℝ} :
  Convergesto E f L x₀ ↔ ∀ a:ℕ → ℝ, (∀ n:ℕ, a n ∈ E) →
  Filter.atTop.Tendsto a (nhds x₀) →
  Filter.atTop.Tendsto (fun n ↦ f (a n)) (nhds L) := by
  -- [Exercise solution]
  constructor
  . intro hf a ha hconv
    rw [Metric.tendsto_atTop] at hconv ⊢
    intro ε hε
    obtain ⟨ δ, hδ, hclose ⟩ := hf ε hε
    obtain ⟨ N, hN ⟩ := hconv δ hδ
    use N
    intro n hn
    specialize hN n hn
    rw [Real.dist_eq, abs_lt] at hN
    have hmem : a n ∈ E ∩ .Ioo (x₀ - δ) (x₀ + δ) :=
      ⟨ ha n, by constructor <;> linarith ⟩
    simpa [Real.dist_eq] using hclose (a n) hmem
  . intro h
    unfold Convergesto Real.CloseNear Real.CloseFn
    by_contra! hnot
    obtain ⟨ ε, hε, hfail ⟩ := hnot
    have hseq : ∀ n : ℕ, ∃ x ∈ E ∩ .Ioo (x₀ - 1 / ((n:ℝ) + 1)) (x₀ + 1 / ((n:ℝ) + 1)), ε ≤ |f x - L| := by
      intro n
      exact hfail (1 / ((n:ℝ) + 1)) (by positivity)
    choose a ha_mem ha_far using hseq
    have hconv : Filter.atTop.Tendsto a (nhds x₀) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨ N, hN ⟩ := exists_nat_one_div_lt hδ
      use N
      intro n hn
      have h1 : (1:ℝ) / ((n:ℝ) + 1) ≤ 1 / ((N:ℝ) + 1) := by
        gcongr
      obtain ⟨ h2l, h2r ⟩ := (ha_mem n).2
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hfconv := h a (fun n ↦ (ha_mem n).1) hconv
    rw [Metric.tendsto_atTop] at hfconv
    obtain ⟨ N, hN ⟩ := hfconv ε hε
    specialize hN N le_rfl
    rw [Real.dist_eq] at hN
    linarith [ha_far N]

theorem Convergesto.comp {E:Set ℝ} {f: ℝ → ℝ} {L:ℝ} {x₀:ℝ} (hf: Convergesto E f L x₀) {a:ℕ → ℝ}
  (ha: ∀ n:ℕ, a n ∈ E) (hconv: Filter.atTop.Tendsto a (nhds x₀)) :
  Filter.atTop.Tendsto (fun n ↦ f (a n)) (nhds L) := by
  rw [iff_conv f L] at hf; solve_by_elim

-- Remark 9.3.11 is not quite true in Lean: the hypothesis `AdherentPt x₀ E` is safely removed
-- from most theorems (with the exception of Convergesto.uniq).

/-- Corollary 9.3.13 -/
theorem Convergesto.uniq {E:Set ℝ} {f: ℝ → ℝ} {L L':ℝ} {x₀:ℝ} (h: AdherentPt x₀ E)
  (hf: Convergesto E f L x₀) (hf': Convergesto E f L' x₀) : L = L' := by
  -- This proof is written to follow the structure of the original text.
  let ⟨ a, ha, hconv ⟩ := (limit_of_AdherentPt _ _).mp h
  exact tendsto_nhds_unique (hf.comp ha hconv) (hf'.comp ha hconv)

/-- Proposition 9.3.14 (Limit laws for functions, add) -/
theorem Convergesto.add {E:Set ℝ} {f g: ℝ → ℝ} {L M:ℝ} {x₀:ℝ}
  (hf: Convergesto E f L x₀) (hg: Convergesto E g M x₀) :
  Convergesto E (f + g) (L + M) x₀ := by
    -- This proof is written to follow the structure of the original text.
    rw [iff_conv _ _] at hf hg ⊢
    intro a ha hconv; specialize hf a ha hconv; specialize hg a ha hconv
    convert hf.add hg using 1

/-- Proposition 9.3.14 (Limit laws for functions, sub) / Exercise 9.3.2 -/
theorem Convergesto.sub {E:Set ℝ} {f g: ℝ → ℝ} {L M:ℝ} {x₀:ℝ}
  (hf: Convergesto E f L x₀) (hg: Convergesto E g M x₀) :
  Convergesto E (f - g) (L - M) x₀ := by
    -- [Exercise solution]
    rw [iff_conv _ _] at hf hg ⊢
    intro a ha hconv; specialize hf a ha hconv; specialize hg a ha hconv
    convert hf.sub hg using 1

/-- Proposition 9.3.14 (Limit laws for functions, max) / Exercise 9.3.2 -/
theorem Convergesto.max {E:Set ℝ} {f g: ℝ → ℝ} {L M:ℝ} {x₀:ℝ}
  (hf: Convergesto E f L x₀) (hg: Convergesto E g M x₀) :
  Convergesto E (max f g) (max L M) x₀ := by
    -- [Exercise solution]
    rw [iff_conv _ _] at hf hg ⊢
    intro a ha hconv; specialize hf a ha hconv; specialize hg a ha hconv
    convert hf.max hg using 1

/-- Proposition 9.3.14 (Limit laws for functions, min) / Exercise 9.3.2 -/
theorem Convergesto.min {E:Set ℝ} {f g: ℝ → ℝ} {L M:ℝ} {x₀:ℝ}
  (hf: Convergesto E f L x₀) (hg: Convergesto E g M x₀) :
  Convergesto E (min f g) (min L M) x₀ := by
    -- [Exercise solution]
    rw [iff_conv _ _] at hf hg ⊢
    intro a ha hconv; specialize hf a ha hconv; specialize hg a ha hconv
    convert hf.min hg using 1

/-- Proposition 9.3.14 (Limit laws for functions, smul) / Exercise 9.3.2 -/
theorem Convergesto.smul {E:Set ℝ} {f: ℝ → ℝ} {L:ℝ} {x₀:ℝ}
  (hf: Convergesto E f L x₀) (c:ℝ) :
  Convergesto E (c • f) (c * L) x₀ := by
    -- [Exercise solution]
    rw [iff_conv _ _] at hf ⊢
    intro a ha hconv; specialize hf a ha hconv
    convert hf.const_smul c using 1

/-- Proposition 9.3.14 (Limit laws for functions, mul) / Exercise 9.3.2 -/
theorem Convergesto.mul {E:Set ℝ} {f g: ℝ → ℝ} {L M:ℝ} {x₀:ℝ}
  (hf: Convergesto E f L x₀) (hg: Convergesto E g M x₀) :
  Convergesto E (f * g) (L * M) x₀ := by
    -- [Exercise solution]
    rw [iff_conv _ _] at hf hg ⊢
    intro a ha hconv; specialize hf a ha hconv; specialize hg a ha hconv
    convert hf.mul hg using 1

/-- Proposition 9.3.14 (Limit laws for functions, div) / Exercise 9.3.2.  The hypothesis in the book that g is non-vanishing on E can be dropped. -/
theorem Convergesto.div {E:Set ℝ} {f g: ℝ → ℝ} {L M:ℝ} {x₀:ℝ} (hM: M ≠ 0)
  (hf: Convergesto E f L x₀) (hg: Convergesto E g M x₀) :
  Convergesto E (f / g) (L / M) x₀ := by
    -- [Exercise solution]
    rw [iff_conv _ _] at hf hg ⊢
    intro a ha hconv; specialize hf a ha hconv; specialize hg a ha hconv
    convert hf.div hg hM using 1

theorem Convergesto.const (E:Set ℝ) (x₀:ℝ) (c:ℝ)
  : Convergesto E (fun _ ↦ c) c x₀ := by
  -- [Exercise solution]
  intro ε hε
  use 1, (by norm_num)
  intro x _
  simp [hε]

theorem Convergesto.id (E:Set ℝ) (x₀:ℝ)
  : Convergesto E (fun x ↦ x) x₀ x₀ := by
  -- [Exercise solution]
  intro ε hε
  use ε, hε
  intro x ⟨ _, hx1, hx2 ⟩
  rw [abs_lt]
  constructor <;> linarith

theorem Convergesto.sq (E:Set ℝ) (x₀:ℝ)
  : Convergesto E (fun x ↦ x^2) (x₀^2) x₀ := by
  -- [Exercise solution]
  have h := (Convergesto.id E x₀).mul (Convergesto.id E x₀)
  convert h using 1
  . ext x; dsimp; ring
  . ring

theorem Convergesto.linear (E:Set ℝ) (x₀:ℝ) (c:ℝ)
  : Convergesto E (fun x ↦ c * x) (c * x₀) x₀ := by
  -- [Exercise solution]
  exact (Convergesto.id E x₀).smul c

theorem Convergesto.quadratic (E:Set ℝ) (x₀:ℝ) (c d:ℝ)
  : Convergesto E (fun x ↦ x^2 + c * x + d) (x₀^2 + c * x₀ + d) x₀ := by
  -- [Exercise solution]
  have h1 := (Convergesto.sq E x₀).add (Convergesto.linear E x₀ c)
  exact h1.add (Convergesto.const E x₀ d)

theorem Convergesto.restrict {X Y:Set ℝ} {f: ℝ → ℝ} {L:ℝ} {x₀:ℝ} (hf: Convergesto X f L x₀) (hY: Y ⊆ X) : Convergesto Y f L x₀ := by
  -- [Exercise solution]
  intro ε hε
  obtain ⟨ δ, hδ, hclose ⟩ := hf ε hε
  use δ, hδ
  intro x ⟨ hxY, hx1, hx2 ⟩
  exact hclose x ⟨ hY hxY, hx1, hx2 ⟩

theorem Real.sign_def (x:ℝ) : Real.sign x = if x < 0 then -1 else if x > 0 then 1 else 0 := rfl

/-- Example 9.3.16 (a) -/
theorem Convergesto.sign_right : Convergesto (.Ioi 0) Real.sign 1 0 := by
  -- [Exercise solution]
  intro ε hε
  use 1, (by norm_num)
  intro x ⟨ hx, _ ⟩
  have hpos : x > 0 := Set.mem_Ioi.mp hx
  have hnotneg : ¬ (x < 0) := by linarith
  simp [Real.sign_def, hpos, hnotneg, hε]

/-- Example 9.3.16 (b) -/
theorem Convergesto.sign_left : Convergesto (.Iio 0) Real.sign (-1) 0 := by
  -- [Exercise solution]
  intro ε hε
  use 1, (by norm_num)
  intro x ⟨ hx, _ ⟩
  have hneg : x < 0 := Set.mem_Iio.mp hx
  simp [Real.sign_def, hneg, hε]

/-- Example 9.3.16 (c) -/
theorem Convergesto.sign_all : ¬ ∃ L, Convergesto (.univ) Real.sign L 0 := by
  -- [Exercise solution]
  rintro ⟨ L, hL ⟩
  have hadhR : AdherentPt 0 (.Ioi 0) := by
    intro ε hε
    refine ⟨ ε / 2, Set.mem_Ioi.mpr (by positivity), ?_ ⟩
    rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
    linarith
  have hadhL : AdherentPt 0 (.Iio 0) := by
    intro ε hε
    refine ⟨ -(ε / 2), Set.mem_Iio.mpr (by linarith), ?_ ⟩
    rw [zero_sub, neg_neg, abs_of_pos (by positivity)]
    linarith
  have h1 : L = 1 :=
    Convergesto.uniq hadhR (hL.restrict (Set.subset_univ _)) Convergesto.sign_right
  have h2 : L = -1 :=
    Convergesto.uniq hadhL (hL.restrict (Set.subset_univ _)) Convergesto.sign_left
  linarith

noncomputable abbrev f_9_3_17 : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0

theorem Convergesto.f_9_3_17_remove : Convergesto (.univ \ {0}) f_9_3_17 0 0 := by
  -- [Exercise solution]
  intro ε hε
  use 1, (by norm_num)
  intro x ⟨ hx, _ ⟩
  have hne : x ≠ 0 := by simpa using hx
  simp [f_9_3_17, hne, hε]

theorem Convergesto.f_9_3_17_all : ¬ ∃ L, Convergesto .univ f_9_3_17 L 0 := by
  -- [Exercise solution]
  rintro ⟨ L, hL ⟩
  obtain ⟨ δ, hδ, hclose ⟩ := hL (1 / 2) (by norm_num)
  have h0 := hclose 0 ⟨ trivial, by constructor <;> linarith ⟩
  have hpos := hclose (δ / 2) ⟨ trivial, by constructor <;> linarith ⟩
  have hne : δ / 2 ≠ 0 := by linarith
  simp [f_9_3_17, hne] at h0 hpos
  rw [abs_lt] at h0 hpos
  linarith

/-- Proposition 9.3.18 / Exercise 9.3.3 -/
theorem Convergesto.local {E:Set ℝ} {f: ℝ → ℝ} {L:ℝ} {x₀:ℝ} {δ:ℝ} (hδ: δ > 0) :
  Convergesto E f L x₀ ↔ Convergesto (E ∩ .Ioo (x₀-δ) (x₀+δ)) f L x₀ := by
    -- [Exercise solution]
    constructor
    . intro h
      exact h.restrict Set.inter_subset_left
    . intro h ε hε
      obtain ⟨ δ', hδ', hclose ⟩ := h ε hε
      use Min.min δ δ', lt_min hδ hδ'
      intro x ⟨ hxE, hx1, hx2 ⟩
      apply hclose x
      refine ⟨ ⟨ hxE, ?_ ⟩, ?_ ⟩
      . constructor <;> linarith [min_le_left δ δ']
      . constructor <;> linarith [min_le_right δ δ']

/-- Example 9.3.19.  The point of this example is somewhat blunted by the ability to remove the hypothesis that {lit}`g` is non-zero from the relevant part of Proposition 9.3.14 -/
example : Convergesto .univ (fun x ↦ (x+2)/(x+1)) (4/3:ℝ) 2 := by
  -- [Exercise solution]
  have hnum : Convergesto .univ (fun x ↦ x + 2) (2 + 2) 2 :=
    (Convergesto.id .univ 2).add (Convergesto.const .univ 2 2)
  have hden : Convergesto .univ (fun x ↦ x + 1) (2 + 1) 2 :=
    (Convergesto.id .univ 2).add (Convergesto.const .univ 2 1)
  convert hnum.div (by norm_num) hden using 1
  norm_num

/-- Example 9.3.20 -/
example : Convergesto (.univ \ {1}) (fun x ↦ (x^2-1)/(x-1)) 2 1 := by
  -- [Exercise solution]
  have h : Convergesto (.univ \ {1}) (fun x ↦ x + 1) (1 + 1) 1 :=
    (Convergesto.id _ 1).add (Convergesto.const _ 1 1)
  intro ε hε
  obtain ⟨ δ, hδ, hclose ⟩ := h ε hε
  use δ, hδ
  intro x ⟨ hxE, hx1, hx2 ⟩
  have hxne : x ≠ 1 := by simpa using hxE
  have heq : (x^2 - 1) / (x - 1) = x + 1 := by
    have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hxne
    field_simp
    ring
  dsimp only
  rw [heq]
  convert hclose x ⟨ hxE, hx1, hx2 ⟩ using 2
  ring

open Classical in
/-- Example 9.3.21 -/
noncomputable abbrev f_9_3_21 : ℝ → ℝ := fun x ↦ if x ∈ (fun q:ℚ ↦ (q:ℝ)) '' .univ then 1 else 0

example : Filter.atTop.Tendsto (fun (n:ℕ) ↦ f_9_3_21 (1/(n:ℝ))) (nhds 1) := by
  -- [Exercise solution]
  have hval : ∀ n : ℕ, f_9_3_21 (1 / (n:ℝ)) = 1 := by
    intro n
    have hrat : (1 / (n:ℝ)) ∈ (fun q:ℚ ↦ (q:ℝ)) '' .univ :=
      ⟨ (1 / (n:ℚ)), trivial, by push_cast; rfl ⟩
    dsimp only [f_9_3_21]
    split_ifs
    rfl
  simp only [hval]
  exact tendsto_const_nhds

example : Filter.atTop.Tendsto (fun (n:ℕ) ↦ f_9_3_21 ((Real.sqrt 2)/n:ℝ)) (nhds 0) := by
  -- [Exercise solution]
  have hval : ∀ᶠ n : ℕ in Filter.atTop, f_9_3_21 ((Real.sqrt 2)/n:ℝ) = 0 := by
    rw [Filter.eventually_atTop]
    use 1
    intro n hn
    have hirrat : ((Real.sqrt 2)/n:ℝ) ∉ (fun q:ℚ ↦ (q:ℝ)) '' .univ := by
      rintro ⟨ q, _, hq ⟩
      have hn0 : (n:ℝ) ≠ 0 := by positivity
      dsimp only at hq
      have hsqrt : Real.sqrt 2 = ((q * n : ℚ) : ℝ) := by
        push_cast; rw [hq]; field_simp
      exact irrational_sqrt_two ⟨ q * n, hsqrt.symm ⟩
    dsimp only [f_9_3_21]
    split_ifs
    rfl
  exact tendsto_const_nhds.congr' (hval.mono fun _ h ↦ h.symm)

example : ¬ ∃ L, Convergesto .univ f_9_3_21 L 0 := by
  -- [Exercise solution]
  rintro ⟨ L, hL ⟩
  have h1_conv : Filter.atTop.Tendsto (fun (n:ℕ) ↦ 1/(n:ℝ)) (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h1_val : ∀ n : ℕ, f_9_3_21 (1/(n:ℝ)) = 1 := by
    intro n
    have hrat : (1/(n:ℝ)) ∈ (fun q:ℚ ↦ (q:ℝ)) '' .univ :=
      ⟨ (1/(n:ℚ)), trivial, by push_cast; rfl ⟩
    dsimp only [f_9_3_21]
    split_ifs
    rfl
  have hL1 : Filter.atTop.Tendsto (fun (n:ℕ) ↦ f_9_3_21 (1/(n:ℝ))) (nhds L) :=
    hL.comp (fun _ ↦ trivial) h1_conv
  have h1 : Filter.atTop.Tendsto (fun (n:ℕ) ↦ f_9_3_21 (1/(n:ℝ))) (nhds 1) := by
    simp only [h1_val]
    exact tendsto_const_nhds
  have heq1 : L = 1 := tendsto_nhds_unique hL1 h1
  have h2_conv : Filter.atTop.Tendsto (fun (n:ℕ) ↦ (Real.sqrt 2 / (n:ℝ))) (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h1_conv
  have h2_val : ∀ᶠ n : ℕ in Filter.atTop, f_9_3_21 ((Real.sqrt 2)/n:ℝ) = 0 := by
    rw [Filter.eventually_atTop]
    use 1
    intro n hn
    have hirrat : ((Real.sqrt 2)/n:ℝ) ∉ (fun q:ℚ ↦ (q:ℝ)) '' .univ := by
      rintro ⟨ q, _, hq ⟩
      have hn0 : (n:ℝ) ≠ 0 := by positivity
      dsimp only at hq
      have hsqrt : Real.sqrt 2 = ((q * n : ℚ) : ℝ) := by
        push_cast; rw [hq]; field_simp
      exact irrational_sqrt_two ⟨ q * n, hsqrt.symm ⟩
    dsimp only [f_9_3_21]
    split_ifs
    rfl
  have hL2 : Filter.atTop.Tendsto (fun (n:ℕ) ↦ f_9_3_21 ((Real.sqrt 2)/n:ℝ)) (nhds L) :=
    hL.comp (fun _ ↦ trivial) h2_conv
  have h2 : Filter.atTop.Tendsto (fun (n:ℕ) ↦ f_9_3_21 ((Real.sqrt 2)/n:ℝ)) (nhds 0) :=
    tendsto_const_nhds.congr' (h2_val.mono fun _ h ↦ h.symm)
  have heq0 : L = 0 := tendsto_nhds_unique hL2 h2
  linarith

/- Exercise 9.3.4: State a definition of limit superior and limit inferior for functions, and prove an analogue of Proposition 9.3.9 for those definitions. -/

/-- Exercise 9.3.5 (Continuous version of squeeze test) -/
theorem Convergesto.squeeze {E:Set ℝ} {f g h: ℝ → ℝ} {L:ℝ} {x₀:ℝ}
  (hfg: ∀ x ∈ E, f x ≤ g x) (hgh: ∀ x ∈ E, g x ≤ h x)
  (hf: Convergesto E f L x₀) (hh: Convergesto E h L x₀) :
  Convergesto E g L x₀ := by
    -- [Exercise solution]
    intro ε hε
    obtain ⟨ δ₁, hδ₁, hfclose ⟩ := hf ε hε
    obtain ⟨ δ₂, hδ₂, hhclose ⟩ := hh ε hε
    use Min.min δ₁ δ₂, lt_min hδ₁ hδ₂
    intro x ⟨ hxE, hx1, hx2 ⟩
    have hfx := hfclose x ⟨ hxE, by constructor <;> linarith [min_le_left δ₁ δ₂] ⟩
    have hhx := hhclose x ⟨ hxE, by constructor <;> linarith [min_le_right δ₁ δ₂] ⟩
    rw [abs_lt] at hfx hhx ⊢
    have hfgx := hfg x hxE
    have hghx := hgh x hxE
    constructor <;> linarith


end Chapter9
