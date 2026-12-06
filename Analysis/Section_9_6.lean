import Mathlib.Tactic
import Mathlib.Basic.Real.Sign
import Analysis.Section_9_3
import Analysis.Section_9_4

/-!
# Analysis I, Section 9.6: The maximum principle

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Continuous functions on closed and bounded intervals are bounded.
- Continuous functions on closed and bounded intervals attain their maximum and minimum.
-/

namespace Chapter9

/-- Definition 9.6.1 -/
abbrev BddAboveOn (f:ℝ → ℝ) (X:Set ℝ) : Prop := ∃ M, ∀ x ∈ X, f x ≤ M

abbrev BddBelowOn (f:ℝ → ℝ) (X:Set ℝ) : Prop := ∃ M, ∀ x ∈ X, -M ≤ f x

abbrev BddOn (f:ℝ → ℝ) (X:Set ℝ) : Prop := ∃ M, ∀ x ∈ X, |f x| ≤ M

/-- Remark 9.6.2 -/
theorem BddOn.iff (f:ℝ → ℝ) (X:Set ℝ) : BddOn f X ↔ BddAboveOn f X ∧ BddBelowOn f X := by
  -- [Exercise solution]
  constructor
  · intro ⟨M, hM⟩
    constructor
    · use M
      intro x hx
      exact (abs_le.mp (hM x hx)).2
    · use M
      intro x hx
      exact (abs_le.mp (hM x hx)).1
  · rintro ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩
    use max M₁ M₂
    intro x hx
    rw [abs_le]
    constructor
    · linarith [hM₂ x hx, le_max_right M₁ M₂]
    · linarith [hM₁ x hx, le_max_left M₁ M₂]

theorem BddOn.iff' (f:ℝ → ℝ) (X:Set ℝ) :  BddOn f X ↔ Bornology.IsBounded (f '' X) := by
  -- [Exercise solution]
  rw [isBounded_def]
  constructor
  · intro ⟨M, hM⟩
    use max M 1, by positivity
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_Icc, ← abs_le]
    exact le_trans (hM x hx) (le_max_left M 1)
  · intro ⟨M, _, hM⟩
    use M
    intro x hx
    have hmem : f x ∈ Set.Icc (-M) M := hM ⟨x, hx, rfl⟩
    simpa [Set.mem_Icc, ← abs_le] using hmem

theorem BddOn.of_bounded {f :ℝ → ℝ} {X: Set ℝ} {M:ℝ} (h: ∀ x ∈ X, |f x| ≤ M) : BddOn f X := by use M

example : Continuous (fun x:ℝ ↦ x) := by
  -- [Exercise solution]
  exact continuous_id

example : ¬ BddOn (fun x:ℝ ↦ x) .univ  := by
  -- [Exercise solution]
  intro ⟨M, hM⟩
  have h := hM (|M| + 1) (Set.mem_univ _)
  have hpos : 0 < |M| + 1 := by positivity
  rw [abs_of_pos hpos] at h
  linarith [le_abs_self M]

example : BddOn (fun x:ℝ ↦ x) (.Icc 1 2) := by
  -- [Exercise solution]
  use 2
  intro x ⟨hx1, hx2⟩
  rw [abs_le]
  constructor <;> linarith

example : ContinuousOn (fun x:ℝ ↦ 1/x) (.Ioo 0 1) := by
  -- [Exercise solution]
  apply ContinuousOn.div continuousOn_const continuousOn_id
  intro x ⟨hx, _⟩
  exact ne_of_gt hx

example : ¬ BddOn (fun x:ℝ ↦ 1/x) (.Ioo 0 1) := by
  -- [Exercise solution]
  intro ⟨M, hM⟩
  set N := max M 1 + 1
  have hN1 : 1 < N := by linarith [le_max_right M 1]
  have hx0 : 0 < 1 / N := by positivity
  have hx1 : 1 / N < 1 := by
    rw [div_lt_one (by positivity)]
    exact hN1
  have hbound := hM (1 / N) ⟨hx0, hx1⟩
  have hval : |1 / (1 / N)| = N := by
    rw [one_div_one_div, abs_of_pos (by positivity)]
  rw [hval] at hbound
  linarith [le_max_left M 1]

theorem why_7_6_3 {n: ℕ → ℕ} (hn: StrictMono n) (j:ℕ) : n j ≥ j := by
  -- [Exercise solution]
  induction j with
  | zero => omega
  | succ k ih =>
    have hlt : n k < n (k + 1) := hn (Nat.lt_succ_self k)
    omega

/-- Lemma 9.6.3 -/
theorem BddOn.of_continuous_on_compact {a b:ℝ} (_h:a < b) {f:ℝ → ℝ} (hf: ContinuousOn f (.Icc a b) ) :
  BddOn f (.Icc a b) := by
  -- This proof is written to follow the structure of the original text.
  by_contra! hunbound; simp at hunbound
  set x := fun (n:ℕ) ↦ (hunbound n).choose
  have hx (n:ℕ) : a ≤ x n ∧ x n ≤ b ∧ n < |f (x n)| := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := (hunbound n).choose_spec; exact ⟨h1, h2, h3⟩
  set X := Set.Icc a b
  observe hXclosed : IsClosed X
  observe hXbounded : Bornology.IsBounded X
  have haX (n:ℕ): x n ∈ X := by simp [X]; specialize hx n; grind
  have ⟨ n, hn, ⟨ L, hLX, hconv ⟩ ⟩ := ((Heine_Borel X).mp ⟨ hXclosed, hXbounded ⟩) x haX
  have why (j:ℕ) : n j ≥ j := why_7_6_3 hn j
  replace hf := hf.continuousWithinAt hLX
  rw [ContinuousWithinAt.iff] at hf
  replace hf := hf.comp (fun j ↦ haX (n j)) hconv
  apply Metric.isBounded_range_of_tendsto at hf
  rw [isBounded_def] at hf; obtain ⟨M, hpos, hM⟩ := hf
  obtain ⟨j, hj⟩ := exists_nat_gt M
  replace hx := (hx (n j)).2.2
  replace hM : f (x (n j)) ∈ Set.Icc (-M) M := by grind
  simp [←abs_le] at hM
  have : n j ≥ (j:ℝ) := by simp [why j]
  linarith

/- Definition 9.6.5.  Use the Mathlib `IsMaxOn` type. -/
#check isMaxOn_iff
#check isMinOn_iff

/-- Remark 9.6.6 -/
theorem BddAboveOn.isMaxOn {f:ℝ → ℝ} {X:Set ℝ} {x₀:ℝ} (h: IsMaxOn f X x₀): BddAboveOn f X := by
  -- [Exercise solution]
  use f x₀
  intro x hx
  exact h hx

theorem BddBelowOn.isMinOn {f:ℝ → ℝ} {X:Set ℝ} {x₀:ℝ} (h: IsMinOn f X x₀): BddBelowOn f X := by
  -- [Exercise solution]
  use -f x₀
  intro x hx
  rw [neg_neg]
  exact h hx

/-- Proposition 9.6.7 (Maximum principle) -/
theorem IsMaxOn.of_continuous_on_compact {a b:ℝ} (h:a < b) {f:ℝ → ℝ} (hf: ContinuousOn f (.Icc a b)) :
  ∃ xmax ∈ Set.Icc a b, IsMaxOn f (.Icc a b) xmax := by
  -- This proof is written to follow the structure of the original text.
  obtain ⟨M, hM⟩ := BddOn.of_continuous_on_compact h hf
  set E := f '' (.Icc a b)
  have hE : E ⊆ .Icc (-M) M := by rintro _ ⟨ x, hx, rfl ⟩; simp [hM x hx, ←abs_le]
  have hnon : E ≠ ∅ := by simp [E]; contrapose! h; grind [Set.Icc_eq_empty_iff]
  set m := sSup E
  have claim1 {y:ℝ} (hy: y ∈ E) : y ≤ m := le_csSup (BddAbove.mono hE bddAbove_Icc) hy
  suffices h : ∃ xmax, xmax ∈ Set.Icc a b ∧ f xmax = m
  . -- [Exercise solution]
    obtain ⟨xmax, hmax, hfxmax⟩ := h
    refine ⟨xmax, hmax, ?_⟩
    rw [isMaxOn_iff]
    intro y hy
    rw [hfxmax]
    exact claim1 ⟨y, hy, rfl⟩
  have claim2 (n:ℕ) : ∃ x ∈ Set.Icc a b, m - 1/(n+1:ℝ) < f x := by
    have : 1/(n+1:ℝ) > 0 := by positivity
    replace : m - 1/(n+1:ℝ) < sSup E := by linarith
    rw [←Set.nonempty_iff_ne_empty] at hnon
    apply exists_lt_of_lt_csSup hnon at this
    grind
  set x : ℕ → ℝ := fun n ↦ (claim2 n).choose
  have hx (n:ℕ) : x n ∈ Set.Icc a b := (claim2 n).choose_spec.1
  have hfx (n:ℕ) : m - 1/(n+1:ℝ) < f (x n) := (claim2 n).choose_spec.2
  observe hclosed : IsClosed (.Icc a b)
  observe hbounded : Bornology.IsBounded (.Icc a b)
  have ⟨ n, hn, ⟨ xmax, hmax, hconv⟩ ⟩ := (Heine_Borel (.Icc a b)).mp ⟨hclosed, hbounded⟩ x hx
  use xmax, hmax
  have hn_lower (j:ℕ) : n j ≥ j := why_7_6_3 hn j
  have hconv' : Filter.atTop.Tendsto (fun j ↦ f (x (n j))) (nhds (f xmax)) :=
    hconv.comp_of_continuous (hf.continuousWithinAt hmax) (fun j ↦ hx (n j))
  have hlower (j:ℕ) : m - 1/(j+1:ℝ) < f (x (n j)) := by
    apply lt_of_le_of_lt _ (hfx (n j)); gcongr; grind
  have hupper (j:ℕ) : f (x (n j)) ≤ m := by apply claim1; simp [Set.mem_image, E]; use x (n j), hx (n j)
  have hconvm : Filter.atTop.Tendsto (fun j ↦ f (x (n j))) (nhds m) := by
    apply Filter.Tendsto.squeeze (g := fun j ↦ m - 1/(j+1:ℝ)) (h := fun _ ↦ m) (f := fun j ↦ f (x (n j)))
    . convert tendsto_one_div_add_atTop_nhds_zero_nat.const_sub m (c:=0); simp
    . exact tendsto_const_nhds
    . intro _; grind
    exact hupper
  exact tendsto_nhds_unique hconv' hconvm






theorem IsMinOn.of_continuous_on_compact {a b:ℝ} (h:a < b) {f:ℝ → ℝ} (hf: ContinuousOn f (.Icc a b)) :
  ∃ xmin ∈ Set.Icc a b, IsMinOn f (.Icc a b) xmin := by
  -- [Exercise solution]
  obtain ⟨xmin, hxmin, hmax⟩ := IsMaxOn.of_continuous_on_compact h hf.neg
  refine ⟨xmin, hxmin, ?_⟩
  rw [isMinOn_iff]
  rw [isMaxOn_iff] at hmax
  intro x hx
  have hneg := hmax x hx
  dsimp at hneg
  linarith

example : IsMaxOn (fun x ↦ x^2) (.Icc (-2) 2) 2 := by
  -- [Exercise solution]
  rw [isMaxOn_iff]
  intro x ⟨hx1, hx2⟩
  nlinarith

example : IsMaxOn (fun x ↦ x^2) (.Icc (-2) 2) (-2) := by
  -- [Exercise solution]
  rw [isMaxOn_iff]
  intro x ⟨hx1, hx2⟩
  nlinarith

theorem sSup.of_isMaxOn {f:ℝ → ℝ} {X:Set ℝ} {x₀:ℝ} (hx₀: x₀ ∈ X) (h: IsMaxOn f X x₀) :
  sSup (f '' X) = f x₀ := by
  apply IsGreatest.csSup_eq
  simp [IsGreatest, mem_upperBounds]
  refine ⟨ ⟨x₀, hx₀, rfl ⟩, h ⟩

theorem sInf.of_isMinOn {f:ℝ → ℝ} {X:Set ℝ} {x₀:ℝ} (hx₀: x₀ ∈ X) (h: IsMinOn f X x₀) :
  sInf (f '' X) = f x₀ := by
  apply IsLeast.csInf_eq
  simp [IsLeast, mem_lowerBounds]
  refine ⟨ ⟨x₀, hx₀, rfl ⟩, h ⟩

theorem sSup.of_continuous_on_compact {a b:ℝ} (h:a < b) (f:ℝ → ℝ) (hf: ContinuousOn f (.Icc a b)) : ∃ xmax ∈ Set.Icc a b, sSup (f '' .Icc a b) = f xmax := by
  obtain ⟨x, hx, h'⟩ := IsMaxOn.of_continuous_on_compact h hf
  grind [sSup.of_isMaxOn]

theorem sInf.of_continuous_on_compact {a b:ℝ} (h:a < b) (f:ℝ → ℝ) (hf: ContinuousOn f (.Icc a b)) : ∃ xmin ∈ Set.Icc a b, sInf (f '' .Icc a b) = f xmin := by
  obtain ⟨x, hx, h'⟩ := IsMinOn.of_continuous_on_compact h hf
  grind [sInf.of_isMinOn]

/-- Exercise 9.6.1 a) -/
example : ∃ f: ℝ → ℝ, ContinuousOn f (.Ioo 1 2) ∧ BddOn f (.Ioo 1 2) ∧
  ∃ x₀ ∈ Set.Ioo 1 2, IsMinOn f (.Ioo 1 2) x₀ ∧
  ¬ ∃ x₀ ∈ Set.Ioo 1 2, IsMaxOn f (.Ioo 1 2) x₀
  := by
  -- [Exercise solution]
  use fun x ↦ |x - 3 / 2|
  refine ⟨?_, ?_, 3 / 2, by norm_num, ?_, ?_⟩
  · exact (continuous_id.sub continuous_const).abs.continuousOn
  · use 1
    intro x ⟨hx1, hx2⟩
    rw [abs_abs, abs_le]
    constructor <;> linarith
  · rw [isMinOn_iff]
    intro x _
    norm_num
  · rintro ⟨x₀, ⟨hx1, hx2⟩, hmax⟩
    rw [isMaxOn_iff] at hmax
    by_cases hle : x₀ ≤ 3 / 2
    · have hle_max := hmax ((1 + x₀) / 2) ⟨by linarith, by linarith⟩
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hle_max
      linarith
    · have hle_max := hmax ((x₀ + 2) / 2) ⟨by linarith, by linarith⟩
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hle_max
      linarith

/-- Exercise 9.6.1 b) -/
example : ∃ f: ℝ → ℝ, ContinuousOn f (.Ici 0) ∧ BddOn f (.Ici 0) ∧
  ∃ x₀ ∈ Set.Ici 0, IsMaxOn f (.Ici 0) x₀ ∧
  ¬ ∃ x₀ ∈ Set.Ici 0, IsMinOn f (.Ici 0) x₀
  := by
  -- [Exercise solution]
  use fun x ↦ 1 / (x + 1)
  refine ⟨?_, ?_, 0, by norm_num, ?_, ?_⟩
  · apply ContinuousOn.div continuousOn_const (ContinuousOn.add continuousOn_id continuousOn_const)
    intro x hx
    simp only [Set.mem_Ici] at hx
    change x + 1 ≠ 0
    linarith
  · use 1
    intro x hx
    simp only [Set.mem_Ici] at hx
    rw [abs_of_pos (by positivity), div_le_one (by positivity)]
    linarith
  · rw [isMaxOn_iff]
    intro x hx
    simp only [Set.mem_Ici] at hx
    rw [zero_add, div_one, div_le_one (by positivity)]
    linarith
  · rintro ⟨x₀, hx₀, hmin⟩
    simp only [Set.mem_Ici] at hx₀
    rw [isMinOn_iff] at hmin
    have hy : x₀ + 1 ∈ Set.Ici 0 := by
      simp only [Set.mem_Ici]
      linarith
    have hle := hmin (x₀ + 1) hy
    have hlt : 1 / (x₀ + 1 + 1) < 1 / (x₀ + 1) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      linarith
    linarith

/-- Exercise 9.6.1 c) -/
example : ∃ f: ℝ → ℝ, BddOn f (.Icc (-1) 1) ∧
  (¬ ∃ x₀ ∈ Set.Icc (-1) 1, IsMinOn f (.Icc (-1) 1) x₀) ∧
  (¬ ∃ x₀ ∈ Set.Icc (-1) 1, IsMaxOn f (.Icc (-1) 1) x₀)
  := by
  -- [Exercise solution]
  use fun x ↦ if x = -1 ∨ x = 1 then 0 else x
  refine ⟨?_, ?_, ?_⟩
  · use 1
    intro x ⟨hx1, hx2⟩
    dsimp only
    split_ifs
    · norm_num
    · rw [abs_le]
      exact ⟨hx1, hx2⟩
  · rintro ⟨x₀, ⟨hx1, hx2⟩, hmin⟩
    rw [isMinOn_iff] at hmin
    by_cases hbd : x₀ = -1 ∨ x₀ = 1
    · have hhalf := hmin (-1 / 2) (by norm_num)
      simp only [hbd, ↓reduceIte] at hhalf
      norm_num at hhalf
    · push Not at hbd
      have hx1_lt : -1 < x₀ := lt_of_le_of_ne hx1 hbd.1.symm
      have hle := hmin ((-1 + x₀) / 2) ⟨by linarith, by linarith⟩
      have hy_not : ¬((-1 + x₀) / 2 = -1 ∨ (-1 + x₀) / 2 = 1) := by
        intro h
        rcases h with h1 | h2 <;> linarith
      simp only [hy_not, ↓reduceIte, hbd.1, hbd.2, or_self] at hle
      linarith
  · rintro ⟨x₀, ⟨hx1, hx2⟩, hmax⟩
    rw [isMaxOn_iff] at hmax
    by_cases hbd : x₀ = -1 ∨ x₀ = 1
    · have hhalf := hmax (1 / 2) (by norm_num)
      simp only [hbd, ↓reduceIte] at hhalf
      norm_num at hhalf
    · push Not at hbd
      have hx2_lt : x₀ < 1 := lt_of_le_of_ne hx2 hbd.2
      have hle := hmax ((x₀ + 1) / 2) ⟨by linarith, by linarith⟩
      have hy_not : ¬((x₀ + 1) / 2 = -1 ∨ (x₀ + 1) / 2 = 1) := by
        intro h
        rcases h with h1 | h2 <;> linarith
      simp only [hy_not, ↓reduceIte, hbd.1, hbd.2, or_self] at hle
      linarith

/-- Exercise 9.6.1 d) -/
example : ∃ f: ℝ → ℝ, ¬ BddAboveOn f (.Icc (-1) 1) ∧ ¬ BddBelowOn f (.Icc (-1) 1) := by
  -- [Exercise solution]
  use fun x ↦ 1 / x
  constructor
  · intro ⟨M, hM⟩
    set N := max M 1 + 1
    have hN1 : 1 < N := by linarith [le_max_right M 1]
    have hx : 1 / N ∈ Set.Icc (-1) 1 := by
      constructor
      · have : 0 < 1 / N := by positivity
        linarith
      · rw [div_le_one (by positivity)]
        linarith
    have hle := hM (1 / N) hx
    dsimp only at hle
    rw [one_div_one_div] at hle
    linarith [le_max_left M 1]
  · intro ⟨M, hM⟩
    set N := max M 1 + 1
    have hN1 : 1 < N := by linarith [le_max_right M 1]
    have hx : -(1 / N) ∈ Set.Icc (-1) 1 := by
      have hle1 : 1 / N ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hpos : 0 < 1 / N := by positivity
      exact ⟨by linarith, by linarith⟩
    have hle := hM (-(1 / N)) hx
    dsimp only at hle
    rw [div_neg, one_div_one_div] at hle
    linarith [le_max_left M 1]

/-- Exercise 9.6.2 -/
theorem BddOn.add (f g : ℝ → ℝ) (X : Set ℝ) (hf : BddOn f X) (hg : BddOn g X) :
    BddOn (f + g) X := by
  -- [Exercise solution]
  obtain ⟨M₁, hM₁⟩ := hf
  obtain ⟨M₂, hM₂⟩ := hg
  use M₁ + M₂
  intro x hx
  calc |(f + g) x| = |f x + g x| := rfl
    _ ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ M₁ + M₂ := add_le_add (hM₁ x hx) (hM₂ x hx)

theorem BddOn.sub (f g : ℝ → ℝ) (X : Set ℝ) (hf : BddOn f X) (hg : BddOn g X) :
    BddOn (f - g) X := by
  -- [Exercise solution]
  obtain ⟨M₁, hM₁⟩ := hf
  obtain ⟨M₂, hM₂⟩ := hg
  use M₁ + M₂
  intro x hx
  calc |(f - g) x| = |f x - g x| := rfl
    _ ≤ |f x| + |g x| := abs_sub _ _
    _ ≤ M₁ + M₂ := add_le_add (hM₁ x hx) (hM₂ x hx)

theorem BddOn.mul (f g : ℝ → ℝ) (X : Set ℝ) (hf : BddOn f X) (hg : BddOn g X) :
    BddOn (f * g) X := by
  -- [Exercise solution]
  obtain ⟨M₁, hM₁⟩ := hf
  obtain ⟨M₂, hM₂⟩ := hg
  use M₁ * M₂
  intro x hx
  have hM₁_nonneg : 0 ≤ M₁ := le_trans (abs_nonneg _) (hM₁ x hx)
  calc |(f * g) x| = |f x| * |g x| := abs_mul _ _
    _ ≤ M₁ * M₂ := mul_le_mul (hM₁ x hx) (hM₂ x hx) (abs_nonneg _) hM₁_nonneg

def BddOn.div : Decidable (∀ (f g : ℝ → ℝ) (X : Set ℝ) (_ : ∀ x ∈ X, g x ≠ 0) (_ : BddOn f X)
    (_: BddOn g X), (BddOn (f / g) X)) := by
  -- [Exercise solution]
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`, depending on whether you believe the given statement to be true or false.
  apply isFalse
  intro h
  have hbdd : BddOn ((fun _ : ℝ ↦ (1 : ℝ)) / (fun x : ℝ ↦ x)) (Set.Ioo 0 1) := by
    apply h (fun _ ↦ 1) (fun x ↦ x) (Set.Ioo 0 1)
    · intro x ⟨hx, _⟩
      exact ne_of_gt hx
    · use 1
      intro x _
      norm_num
    · use 1
      intro x ⟨hx1, hx2⟩
      rw [abs_of_pos hx1]
      exact le_of_lt hx2
  obtain ⟨M, hM⟩ := hbdd
  set N := max M 1 + 1
  have hN1 : 1 < N := by linarith [le_max_right M 1]
  have hx0 : 0 < 1 / N := by positivity
  have hx1 : 1 / N < 1 := by
    rw [div_lt_one (by positivity)]
    exact hN1
  have hbound := hM (1 / N) ⟨hx0, hx1⟩
  have hval : |((fun _ : ℝ ↦ (1 : ℝ)) / (fun x : ℝ ↦ x)) (1 / N)| = N := by
    change |1 / (1 / N)| = N
    rw [one_div_one_div, abs_of_pos (by positivity)]
  rw [hval] at hbound
  linarith [le_max_left M 1]

end Chapter9
