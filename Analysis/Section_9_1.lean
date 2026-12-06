import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Analysis.Section_6_4
/-!
# Analysis I, Section 9.1: Subsets of the real line

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Review of Mathlib intervals.
- Adherent points, limit points, isolated points.
- Closed sets and closure.
- The Heine-Borel theorem for the real line.

-/

variable (I : Type*)

/- Definition 9.1.1 (Intervals) -/
#check Set.Icc_def
#check Set.Ico_def
#check Set.Ioc_def
#check Set.Ioo_def
#check Set.Ici_def
#check Set.Ioi_def
#check Set.Iic_def
#check Set.Iio_def

#check EReal.image_coe_Icc
#check EReal.image_coe_Ico
#check EReal.image_coe_Ioc
#check EReal.image_coe_Ioo
#check EReal.image_coe_Ici
#check EReal.image_coe_Ioi
#check EReal.image_coe_Iic
#check EReal.image_coe_Iio

/-- Example 9.1.4 -/
example {a b: EReal} (h: a > b) : Set.Icc a b = ∅ := by
  -- [Exercise solution]
  ext x
  simp only [Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
  intro hax hxb
  exact not_le_of_gt h (hax.trans hxb)

example {a b: EReal} (h: a ≥ b) : Set.Ico a b = ∅ := by
  -- [Exercise solution]
  ext x
  simp only [Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and]
  intro hax hxb
  exact not_lt_of_ge h (lt_of_le_of_lt hax hxb)

example {a b: EReal} (h: a ≥ b) : Set.Ioc a b = ∅ := by
  -- [Exercise solution]
  ext x
  simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_and]
  intro hax hxb
  exact not_lt_of_ge h (lt_of_lt_of_le hax hxb)

example {a b: EReal} (h: a ≥ b) : Set.Ioo a b = ∅ := by
  -- [Exercise solution]
  ext x
  simp only [Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
  intro hax hxb
  exact not_lt_of_ge h (lt_trans hax hxb)

example {a b: EReal} (h: a = b) : Set.Icc a b = {a} := by
  -- [Exercise solution]
  rw [h]
  ext x
  simp only [Set.mem_Icc, Set.mem_singleton_iff]
  constructor
  · intro ⟨h1, h2⟩
    exact le_antisymm h2 h1
  · intro hx
    rw [hx]
    exact ⟨le_rfl, le_rfl⟩

/--
Definition 9.1.5.  Note that a slightly different {name}`Real.Adherent` was defined in
Chapter 6.4
-/
abbrev Real.adherent' (ε:ℝ) (x:ℝ) (X: Set ℝ) := ∃ y ∈ X, |x - y| ≤ ε

/-- Example 9.1.7 -/
example : (0.5:ℝ).adherent' 1.1 (.Ioo 0 1) := by
  -- [Exercise solution]
  use 0.8
  constructor <;> norm_num

example : ¬ (0.1:ℝ).adherent' 1.1 (.Ioo 0 1) := by
  -- [Exercise solution]
  intro ⟨y, hy, hxy⟩
  simp only [Set.mem_Ioo] at hy
  have h1 : 1.1 - y ≤ |1.1 - y| := le_abs_self _
  linarith

example : (0.5:ℝ).adherent' 1.1 {1,2,3} := by
  -- [Exercise solution]
  use 1
  constructor
  · simp
  · norm_num


namespace Chapter9

/-- Definition 9.1.8 (Adherent points). -/
abbrev AdherentPt (x:ℝ) (X:Set ℝ) := ∀ ε > (0:ℝ), ε.adherent' x X

example : AdherentPt 1 (.Ioo 0 1) := by
  -- [Exercise solution]
  intro ε hε
  use max (1/2) (1 - ε/2)
  constructor
  · constructor
    · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    · exact max_lt (by norm_num) (by linarith)
  · rw [abs_le]
    have h1 : 1 - ε / 2 ≤ max (1 / 2) (1 - ε / 2) := le_max_right _ _
    have h2 : max (1 / 2) (1 - ε / 2) ≤ 1 := max_le (by norm_num) (by linarith)
    constructor <;> linarith

example : ¬ AdherentPt 2 (.Ioo 0 1) := by
  -- [Exercise solution]
  intro h
  obtain ⟨y, hy, hxy⟩ := h (1/2) (by norm_num)
  simp only [Set.mem_Ioo] at hy
  have h1 : 2 - y ≤ |2 - y| := le_abs_self _
  linarith

/-- Definition 9.1.10 (Closure).  Here we identify this definition with the Mathlib version. -/
theorem closure_def (X:Set ℝ) : closure X = { x | AdherentPt x X } := by
  ext; simp [Real.mem_closure_iff, AdherentPt, Real.adherent']
  constructor <;> intro h ε hε
  all_goals obtain ⟨y, hy, hxy⟩ := h _ (half_pos hε); exact ⟨ _, hy, by rw [abs_sub_comm]; linarith ⟩

theorem closure_def' (X:Set ℝ) (x :ℝ) : x ∈ closure X ↔ AdherentPt x X := by
  simp [closure_def]

/-- identification of {name}`AdherentPt` with Mathlib's {name}`ClusterPt` -/
theorem AdherentPt_def (x:ℝ) (X:Set ℝ) : AdherentPt x X = ClusterPt x (.principal X) := by
  rw [←closure_def', mem_closure_iff_clusterPt]

/-- Lemma 9.1.11 / Exercise 9.1.1 (subset) -/
theorem subset_closure (X:Set ℝ): X ⊆ closure X := by
  -- [Exercise solution]
  intro x hx
  rw [closure_def']
  intro ε hε
  use x, hx
  simp [le_of_lt hε]

/-- Lemma 9.1.11 / Exercise 9.1.1 (union) -/
theorem closure_union (X Y:Set ℝ): closure (X ∪ Y) = closure X ∪ closure Y := by
  -- [Exercise solution]
  ext x
  simp only [Set.mem_union, closure_def']
  constructor
  · intro hx
    by_contra! h
    obtain ⟨hxX, hxY⟩ := h
    simp only [AdherentPt, Real.adherent', not_forall, not_exists, not_and, not_le] at hxX hxY
    obtain ⟨ε₁, hε₁, h1⟩ := hxX
    obtain ⟨ε₂, hε₂, h2⟩ := hxY
    obtain ⟨y, hy, hxy⟩ := hx (min ε₁ ε₂) (lt_min hε₁ hε₂)
    obtain hyX | hyY := hy
    · have := h1 y hyX
      have := min_le_left ε₁ ε₂
      linarith
    · have := h2 y hyY
      have := min_le_right ε₁ ε₂
      linarith
  · intro hx ε hε
    obtain hxX | hxY := hx
    · obtain ⟨y, hy, hxy⟩ := hxX ε hε
      exact ⟨y, Or.inl hy, hxy⟩
    · obtain ⟨y, hy, hxy⟩ := hxY ε hε
      exact ⟨y, Or.inr hy, hxy⟩

/-- Lemma 9.1.11 / Exercise 9.1.1 (inter) -/
theorem closure_inter (X Y:Set ℝ): closure (X ∩ Y) ⊆ closure X ∩ closure Y := by
  -- [Exercise solution]
  intro x hx
  rw [closure_def'] at hx
  simp only [Set.mem_inter_iff, closure_def']
  constructor
  · intro ε hε
    obtain ⟨y, hy, hxy⟩ := hx ε hε
    exact ⟨y, hy.1, hxy⟩
  · intro ε hε
    obtain ⟨y, hy, hxy⟩ := hx ε hε
    exact ⟨y, hy.2, hxy⟩

/-- Lemma 9.1.11 / Exercise 9.1.1 (monotonicity) -/
theorem closure_subset {X Y:Set ℝ} (h: X ⊆ Y): closure X ⊆ closure Y := by
  -- [Exercise solution]
  intro x hx
  rw [closure_def'] at hx ⊢
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hx ε hε
  exact ⟨y, h hy, hxy⟩

/-- Lemma 9.1.11 / Exercise 9.1.1 (sandwich) -/
theorem closure_of_subset_closure {X Y:Set ℝ} (h: X ⊆ Y) (h' : Y ⊆ closure X): closure Y = closure X := by
  -- [Exercise solution]
  apply Set.Subset.antisymm
  · have h1 : closure Y ⊆ closure (closure X) := closure_subset h'
    rw [closure_closure] at h1
    exact h1
  · exact closure_subset h

/-- Lemma 9.1.12 -/
theorem closure_of_Ioo {a b:ℝ} (h:a < b) : closure (.Ioo a b) = .Icc a b := by
  -- This proof is written to follow the structure of the original text.
  ext x; simp [closure_def, AdherentPt, Real.adherent']
  constructor
  . intro h; contrapose! h
    obtain h' | h' := le_or_gt a x
    . specialize h h'
      use x-b, by linarith
      intro y ⟨ _, _ ⟩; observe : x-y ≤ |x-y|; linarith
    use a-x, by linarith
    intro y ⟨ _, _ ⟩; observe : -(x-y) ≤ |x-y|; linarith
  intro ⟨ h1, h2 ⟩
  by_cases ha : x = a
  . -- [Exercise solution]
    intro ε hε
    use a + min ((b - a) / 2) ε
    have hmin_pos : 0 < min ((b - a) / 2) ε := lt_min (by linarith) hε
    have hmin_lt : min ((b - a) / 2) ε < b - a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [ha, abs_le]
    have hmin_le : min ((b - a) / 2) ε ≤ ε := min_le_right _ _
    constructor <;> linarith
  by_cases hb : x = b
  . -- [Exercise solution]
    intro ε hε
    use b - min ((b - a) / 2) ε
    have hmin_pos : 0 < min ((b - a) / 2) ε := lt_min (by linarith) hε
    have hmin_lt : min ((b - a) / 2) ε < b - a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [hb, abs_le]
    have hmin_le : min ((b - a) / 2) ε ≤ ε := min_le_right _ _
    constructor <;> linarith
  intro ε _; use x, (by exact ⟨lt_of_le_of_ne h1 (Ne.symm ha), lt_of_le_of_ne h2 hb⟩); simp; order

theorem closure_of_Ioc {a b:ℝ} (h:a < b) : closure (.Ioc a b) = .Icc a b := by
  -- [Exercise solution]
  have h1 : Set.Ioo a b ⊆ Set.Ioc a b := Set.Ioo_subset_Ioc_self
  have h2 : Set.Ioc a b ⊆ closure (Set.Ioo a b) := by
    rw [closure_of_Ioo h]
    exact Set.Ioc_subset_Icc_self
  rw [closure_of_subset_closure h1 h2, closure_of_Ioo h]

theorem closure_of_Ico {a b:ℝ} (h:a < b) : closure (.Ico a b) = .Icc a b := by
  -- [Exercise solution]
  have h1 : Set.Ioo a b ⊆ Set.Ico a b := Set.Ioo_subset_Ico_self
  have h2 : Set.Ico a b ⊆ closure (Set.Ioo a b) := by
    rw [closure_of_Ioo h]
    exact Set.Ico_subset_Icc_self
  rw [closure_of_subset_closure h1 h2, closure_of_Ioo h]

theorem closure_of_Icc {a b:ℝ} (h:a ≤ b) : closure (.Icc a b) = .Icc a b := by
  -- [Exercise solution]
  obtain hab | hab := lt_or_eq_of_le h
  · have h1 : Set.Ioo a b ⊆ Set.Icc a b := Set.Ioo_subset_Icc_self
    have h2 : Set.Icc a b ⊆ closure (Set.Ioo a b) := by
      rw [closure_of_Ioo hab]
    rw [closure_of_subset_closure h1 h2, closure_of_Ioo hab]
  · subst hab
    ext x
    simp only [closure_def', AdherentPt, Real.adherent', Set.mem_Icc]
    constructor
    · intro hx
      obtain hlt | rfl | hgt := lt_trichotomy x a
      · obtain ⟨y, ⟨hy1, hy2⟩, hxy⟩ := hx ((a - x) / 2) (by linarith)
        have : a - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
        linarith
      · exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨y, ⟨hy1, hy2⟩, hxy⟩ := hx ((x - a) / 2) (by linarith)
        have : x - a ≤ |x - y| := le_trans (by linarith) (le_abs_self _)
        linarith
    · intro ⟨h1, h2⟩ ε hε
      use x, ⟨h1, h2⟩
      simp [le_of_lt hε]

theorem closure_of_Ioi {a:ℝ} : closure (.Ioi a) = .Ici a := by
  -- [Exercise solution]
  ext x
  simp only [closure_def', AdherentPt, Real.adherent', Set.mem_Ioi, Set.mem_Ici]
  constructor
  · intro hx
    by_contra! h
    obtain ⟨y, hy, hxy⟩ := hx ((a - x) / 2) (by linarith)
    have : a - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    linarith
  · intro hx ε hε
    use x + ε / 2, by linarith
    rw [abs_le]
    constructor <;> linarith

theorem closure_of_Ici {a:ℝ} : closure (.Ici a) = .Ici a := by
  -- [Exercise solution]
  have h1 : Set.Ioi a ⊆ Set.Ici a := Set.Ioi_subset_Ici_self
  have h2 : Set.Ici a ⊆ closure (Set.Ioi a) := by rw [closure_of_Ioi]
  rw [closure_of_subset_closure h1 h2, closure_of_Ioi]

theorem closure_of_Iio {a:ℝ} : closure (.Iio a) = .Iic a := by
  -- [Exercise solution]
  ext x
  simp only [closure_def', AdherentPt, Real.adherent', Set.mem_Iio, Set.mem_Iic]
  constructor
  · intro hx
    by_contra! h
    obtain ⟨y, hy, hxy⟩ := hx ((x - a) / 2) (by linarith)
    have : x - a ≤ |x - y| := le_trans (by linarith) (le_abs_self _)
    linarith
  · intro hx ε hε
    use x - ε / 2, by linarith
    rw [abs_le]
    constructor <;> linarith

theorem closure_of_Iic {a:ℝ} : closure (.Iic a) = .Iic a := by
  -- [Exercise solution]
  have h1 : Set.Iio a ⊆ Set.Iic a := Set.Iio_subset_Iic_self
  have h2 : Set.Iic a ⊆ closure (Set.Iio a) := by rw [closure_of_Iio]
  rw [closure_of_subset_closure h1 h2, closure_of_Iio]

theorem closure_of_R : closure (.univ: Set ℝ) = .univ := by
  -- [Exercise solution]
  exact Set.eq_univ_of_univ_subset (subset_closure .univ)

/-- Lemma 9.1.13 / Exercise 9.1.2 (N) -/
theorem closure_of_N :
  closure ((fun n:ℕ ↦ (n:ℝ)) '' .univ) = ((fun n:ℕ ↦ (n:ℝ)) '' .univ) := by
    -- [Exercise solution]
    apply Set.Subset.antisymm _ (subset_closure _)
    intro x hx
    rw [closure_def'] at hx
    by_contra hnot
    obtain hx0 | hx0 := lt_or_ge x 0
    · obtain ⟨y, ⟨n, -, rfl⟩, hxy⟩ := hx (-x / 2) (by linarith)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have : -x ≤ |x - (n : ℝ)| := by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
      linarith
    · set k := ⌊x⌋₊
      have hk1 : (k : ℝ) ≤ x := Nat.floor_le hx0
      have hk2 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
      have hne : x ≠ (k : ℝ) := fun h ↦ hnot ⟨k, Set.mem_univ k, h.symm⟩
      have hk1' : (k : ℝ) < x := lt_of_le_of_ne hk1 hne.symm
      set ε := min (x - (k : ℝ)) ((k : ℝ) + 1 - x) / 2
      have hε : 0 < ε := by positivity
      obtain ⟨y, ⟨n, -, rfl⟩, hxy⟩ := hx ε hε
      obtain hnk | hkn := le_or_gt n k
      · have hnr : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
        have : x - (k : ℝ) ≤ |x - (n : ℝ)| := le_trans (by linarith) (le_abs_self _)
        have : ε ≤ (x - (k : ℝ)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        linarith
      · have hkn' : k + 1 ≤ n := hkn
        have hnr : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn'
        have : (k : ℝ) + 1 - x ≤ |x - (n : ℝ)| := by
          rw [abs_sub_comm]
          exact le_trans (by linarith) (le_abs_self _)
        have : ε ≤ ((k : ℝ) + 1 - x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        linarith

/-- Lemma 9.1.13 / Exercise 9.1.2 (Z) -/
theorem closure_of_Z :
  closure ((fun n:ℤ ↦ (n:ℝ)) '' .univ) = ((fun n:ℤ ↦ (n:ℝ)) '' .univ) := by
    -- [Exercise solution]
    apply Set.Subset.antisymm _ (subset_closure _)
    intro x hx
    rw [closure_def'] at hx
    by_contra hnot
    set k := ⌊x⌋
    have hk1 : (k : ℝ) ≤ x := Int.floor_le x
    have hk2 : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
    have hne : x ≠ (k : ℝ) := fun h ↦ hnot ⟨k, Set.mem_univ k, h.symm⟩
    have hk1' : (k : ℝ) < x := lt_of_le_of_ne hk1 hne.symm
    set ε := min (x - (k : ℝ)) ((k : ℝ) + 1 - x) / 2
    have hε : 0 < ε := by positivity
    obtain ⟨y, ⟨n, -, rfl⟩, hxy⟩ := hx ε hε
    obtain hnk | hkn := le_or_gt n k
    · have hnr : (n : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hnk
      have : x - (k : ℝ) ≤ |x - (n : ℝ)| := le_trans (by linarith) (le_abs_self _)
      have : ε ≤ (x - (k : ℝ)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      linarith
    · have hkn' : k + 1 ≤ n := hkn
      have hnr : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn'
      have : (k : ℝ) + 1 - x ≤ |x - (n : ℝ)| := by
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      have : ε ≤ ((k : ℝ) + 1 - x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith

/-- Lemma 9.1.13 / Exercise 9.1.2 (Q) -/
theorem closure_of_Q :
  closure ((fun n:ℚ ↦ (n:ℝ)) '' .univ) = .univ := by
    -- [Exercise solution]
    ext x
    simp only [closure_def', AdherentPt, Real.adherent', Set.mem_image, Set.mem_univ, true_and,
      iff_true]
    intro ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - ε < x + ε by linarith)
    refine ⟨(q : ℝ), ⟨q, rfl⟩, ?_⟩
    rw [abs_le]
    constructor <;> linarith

/-- Lemma 9.1.14 / Exercise 9.1.4 -/
theorem limit_of_AdherentPt (X: Set ℝ) (x:ℝ) :
  AdherentPt x X ↔ ∃ a : ℕ → ℝ, (∀ n, a n ∈ X) ∧ Filter.atTop.Tendsto a (nhds x) := by
    -- [Exercise solution]
    constructor
    · intro hx
      choose a ha hax using fun n : ℕ ↦ hx (1 / ((n : ℝ) + 1)) (by positivity)
      refine ⟨a, ha, ?_⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      use N
      intro n hn
      rw [Real.dist_eq, abs_sub_comm]
      have h1 : |x - a n| ≤ 1 / ((n : ℝ) + 1) := hax n
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hn 1
      linarith
    · intro ⟨a, ha, hlim⟩ ε hε
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨N, hN⟩ := hlim ε hε
      refine ⟨a N, ha N, ?_⟩
      have h1 := hN N le_rfl
      rw [Real.dist_eq, abs_sub_comm] at h1
      exact le_of_lt h1

theorem AdherentPt.of_mem {X: Set ℝ} {x: ℝ} (h: x ∈ X) : AdherentPt x X := by
  rw [limit_of_AdherentPt]; use fun _ ↦ x; simp [h]

/-- Definition 9.1.15.  Here we use the Mathlib definition. -/
theorem isClosed_def (X:Set ℝ): IsClosed X ↔ closure X = X :=
  closure_eq_iff_isClosed.symm

theorem isClosed_def' (X:Set ℝ): IsClosed X ↔ ∀ x, AdherentPt x X → x ∈ X := by
  simp [isClosed_def, subset_antisymm_iff, subset_closure]; simp [closure_def]; rfl

/-- Examples 9.1.16 (Icc) -/
theorem Icc_closed {a b:ℝ} : IsClosed (.Icc a b) := by
  -- [Exercise solution]
  rw [isClosed_def]
  obtain hab | hab := le_or_gt a b
  · exact closure_of_Icc hab
  · rw [Set.Icc_eq_empty (not_le_of_gt hab), closure_empty]

/-- Examples 9.1.16 (Ici) -/
theorem Ici_closed (a:ℝ) : IsClosed (.Ici a) := by
  -- [Exercise solution]
  rw [isClosed_def]
  exact closure_of_Ici

/-- Examples 9.1.16 (Iic) -/
theorem Iic_closed (a:ℝ) : IsClosed (.Iic a) := by
  -- [Exercise solution]
  rw [isClosed_def]
  exact closure_of_Iic

/-- Examples 9.1.16 (R) -/
theorem R_closed : IsClosed (.univ : Set ℝ) := by
  -- [Exercise solution]
  rw [isClosed_def]
  exact closure_of_R

/-- Examples 9.1.16 (Ico) -/
theorem Ico_not_closed {a b:ℝ} (h: a < b) : ¬ IsClosed (.Ico a b) := by
  -- [Exercise solution]
  rw [isClosed_def, closure_of_Ico h]
  intro heq
  have hb : b ∈ Set.Icc a b := ⟨le_of_lt h, le_rfl⟩
  rw [heq] at hb
  exact lt_irrefl b hb.2

/-- Examples 9.1.16 (Ioc) -/
theorem Ioc_not_closed {a b:ℝ} (h: a < b) : ¬ IsClosed (.Ioc a b) := by
  -- [Exercise solution]
  rw [isClosed_def, closure_of_Ioc h]
  intro heq
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, le_of_lt h⟩
  rw [heq] at ha
  exact lt_irrefl a ha.1

/-- Examples 9.1.16 (Ioo) -/
theorem Ioo_not_closed {a b:ℝ} (h: a < b) : ¬ IsClosed (.Ioo a b) := by
  -- [Exercise solution]
  rw [isClosed_def, closure_of_Ioo h]
  intro heq
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, le_of_lt h⟩
  rw [heq] at ha
  exact lt_irrefl a ha.1

/-- Examples 9.1.16 (Ioi) -/
theorem Ioi_not_closed (a:ℝ) : ¬ IsClosed (.Ioi a) := by
  -- [Exercise solution]
  rw [isClosed_def, closure_of_Ioi]
  intro heq
  have ha : a ∈ Set.Ici a := by simp
  rw [heq] at ha
  exact lt_irrefl a ha

/-- Examples 9.1.16 (Iio) -/
theorem Iio_not_closed (a:ℝ) : ¬ IsClosed (.Iio a) := by
  -- [Exercise solution]
  rw [isClosed_def, closure_of_Iio]
  intro heq
  have ha : a ∈ Set.Iic a := by simp
  rw [heq] at ha
  exact lt_irrefl a ha

/-- Examples 9.1.16 (N) -/
theorem N_closed : IsClosed ((fun n:ℕ ↦ (n:ℝ)) '' .univ) := by
  -- [Exercise solution]
  rw [isClosed_def]
  exact closure_of_N

/-- Examples 9.1.16 (Z) -/
theorem Z_closed : IsClosed ((fun n:ℤ ↦ (n:ℝ)) '' .univ) := by
  -- [Exercise solution]
  rw [isClosed_def]
  exact closure_of_Z

/-- Examples 9.1.16 (Q) -/
theorem Q_not_closed : ¬ IsClosed ((fun n:ℚ ↦ (n:ℝ)) '' .univ) := by
  -- [Exercise solution]
  rw [isClosed_def, closure_of_Q]
  intro heq
  have hmem : Real.sqrt 2 ∈ (Set.univ : Set ℝ) := Set.mem_univ _
  rw [heq] at hmem
  obtain ⟨q, -, hq⟩ := hmem
  exact irrational_sqrt_two ⟨q, hq⟩

/-- Corollary 9.1.17 -/
theorem isClosed_iff_limits_mem (X: Set ℝ) :
  IsClosed X ↔ ∀ (a:ℕ → ℝ) (L:ℝ), (∀ n, a n ∈ X) → Filter.atTop.Tendsto a (nhds L) → L ∈ X := by
  rw [isClosed_def']
  constructor
  . intro h _ L _ _; apply h L; rw [limit_of_AdherentPt]; solve_by_elim
  intro _ _ hx; rw [limit_of_AdherentPt] at hx; grind

/-- Definition 9.1.18 (Limit points) -/
abbrev LimitPt (x:ℝ) (X: Set ℝ) := AdherentPt x (X \ {x})

/-- Identification with Mathlib's {name}`AccPt` -/
theorem LimitPt.iff_AccPt (x:ℝ) (X: Set ℝ) : LimitPt x X ↔ AccPt x (.principal X) := by
  rw [accPt_principal_iff_clusterPt,←AdherentPt_def]

/-- Definition 9.1.19 (Isolated points). -/
abbrev IsolatedPt (x:ℝ) (X: Set ℝ) := x ∈ X ∧ ∃ ε>0, ∀ y ∈ X \ {x}, |x-y| > ε

/-- Example 9.1.19 -/
example : AdherentPt 3 ((.Ioo 1 2) ∪ {3}) := by
  -- [Exercise solution]
  apply AdherentPt.of_mem
  right
  rfl

example : ¬ LimitPt 3 ((.Ioo 1 2) ∪ {3}) := by
  -- [Exercise solution]
  intro h
  obtain ⟨y, hy, hxy⟩ := h (1 / 2) (by norm_num)
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff] at hy
  obtain ⟨hy1 | rfl, hne⟩ := hy
  · have : 3 - y ≤ |3 - y| := le_abs_self _
    linarith
  · exact hne rfl

example : IsolatedPt 3 ((.Ioo 1 2) ∪ {3}) := by
  -- [Exercise solution]
  constructor
  · right
    rfl
  · use 1 / 2, by norm_num
    intro y hy
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff] at hy
    obtain ⟨hy1 | rfl, hne⟩ := hy
    · have : 3 - y ≤ |3 - y| := le_abs_self _
      linarith
    · exact absurd rfl hne

/-- Remark 9.1.20 -/
theorem LimitPt.iff_limit (x:ℝ) (X: Set ℝ) :
  LimitPt x X ↔ ∃ a : ℕ → ℝ, (∀ n, a n ∈ X \ {x}) ∧ Filter.atTop.Tendsto a (nhds x) := by
  simp [limit_of_AdherentPt]

/-- Lemma 9.1.21 -/
theorem mem_Icc_isLimit {a b x:ℝ} (h: a < b) (hx: x ∈ Set.Icc a b) : LimitPt x (.Icc a b) := by
  -- This proof is written to follow the structure of the original text, with some slight simplifications.
  simp at hx
  rw [LimitPt.iff_limit]
  obtain hxb | hxb := le_iff_lt_or_eq.1 hx.2
  . use (fun n:ℕ ↦ (x + 1/(n+(b-x)⁻¹)))
    constructor
    . intro n; simp
      have : b - x > 0 := by linarith
      have : (b - x)⁻¹ > 0 := by positivity
      have : n + (b - x)⁻¹ > 0 := by linarith
      have : (n+(b - x)⁻¹)⁻¹ > 0 := by positivity
      have : (b-x)⁻¹ ≤ n + (b - x)⁻¹ := by linarith
      have : (n + (b - x)⁻¹)⁻¹ ≤ b-x := by rwa [inv_le_comm₀ ?_ ?_] <;> positivity
      grind
    convert (Filter.Tendsto.const_add x (a := 0) ?_) using 1; · simp
    have h1 : Filter.atTop.Tendsto (fun k:ℝ ↦ 1/(k+(b-x)⁻¹)) (nhds 0) := by
      convert tendsto_mul_add_inv_atTop_nhds_zero 1 (b - x)⁻¹ (by norm_num) using 2 with n; simp
    exact h1.comp tendsto_natCast_atTop_atTop
  -- [Exercise solution]
  subst hxb
  use (fun n:ℕ ↦ (x - 1/(n+(x-a)⁻¹)))
  constructor
  · intro n
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
    have hxa : 0 < x - a := by linarith
    have hinv : 0 < (x - a)⁻¹ := by positivity
    have hden : 0 < (n : ℝ) + (x - a)⁻¹ := by positivity
    have hpos : 0 < ((n : ℝ) + (x - a)⁻¹)⁻¹ := by positivity
    have hle1 : (x - a)⁻¹ ≤ (n : ℝ) + (x - a)⁻¹ := by linarith
    have hle2 : ((n : ℝ) + (x - a)⁻¹)⁻¹ ≤ x - a := by rwa [inv_le_comm₀ hden hxa]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [one_div]; linarith
    · simp only [one_div]; linarith
    · simp only [one_div, sub_eq_self]; linarith
  · have h1 : Filter.atTop.Tendsto (fun k:ℝ ↦ 1/(k+(x-a)⁻¹)) (nhds 0) := by
      convert tendsto_mul_add_inv_atTop_nhds_zero 1 (x - a)⁻¹ (by norm_num) using 2 with n
      simp
    have h2 : Filter.atTop.Tendsto (fun n:ℕ ↦ 1/((n:ℝ)+(x-a)⁻¹)) (nhds 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := x)).sub h2

theorem mem_Ico_isLimit {a b x:ℝ} (hx: x ∈ Set.Ico a b) : LimitPt x (.Ico a b) := by
  -- [Exercise solution]
  intro ε hε
  obtain ⟨hax, hxb⟩ := hx
  set δ := min ((b - x) / 2) ε
  have hδ_pos : 0 < δ := lt_min (by linarith) hε
  have hδ_lt : δ < b - x := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le : δ ≤ ε := min_le_right _ _
  refine ⟨x + δ, ?_, ?_⟩
  · simp only [Set.mem_sdiff, Set.mem_Ico, Set.mem_singleton_iff]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rw [abs_le]
    constructor <;> linarith

theorem mem_Ioc_isLimit {a b x:ℝ} (hx: x ∈ Set.Ioc a b) : LimitPt x (.Ioc a b) := by
  -- [Exercise solution]
  intro ε hε
  obtain ⟨hax, hxb⟩ := hx
  set δ := min ((x - a) / 2) ε
  have hδ_pos : 0 < δ := lt_min (by linarith) hε
  have hδ_lt : δ < x - a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le : δ ≤ ε := min_le_right _ _
  refine ⟨x - δ, ?_, ?_⟩
  · simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_singleton_iff]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rw [abs_le]
    constructor <;> linarith

theorem mem_Ioo_isLimit {a b x:ℝ} (hx: x ∈ Set.Ioo a b) : LimitPt x (.Ioo a b) := by
  -- [Exercise solution]
  intro ε hε
  obtain ⟨hax, hxb⟩ := hx
  set δ := min ((b - x) / 2) ε
  have hδ_pos : 0 < δ := lt_min (by linarith) hε
  have hδ_lt : δ < b - x := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le : δ ≤ ε := min_le_right _ _
  refine ⟨x + δ, ?_, ?_⟩
  · simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rw [abs_le]
    constructor <;> linarith

theorem mem_Ici_isLimit {a x:ℝ} (hx: x ∈ Set.Ici a) : LimitPt x (.Ici a) := by
  -- [Exercise solution]
  intro ε hε
  have hax : a ≤ x := hx
  refine ⟨x + ε, ?_, ?_⟩
  · simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff]
    exact ⟨by linarith, by linarith⟩
  · rw [abs_le]
    constructor <;> linarith

theorem mem_Ioi_isLimit {a x:ℝ} (hx: x ∈ Set.Ioi a) : LimitPt x (.Ioi a) := by
  -- [Exercise solution]
  intro ε hε
  have hax : a < x := hx
  refine ⟨x + ε, ?_, ?_⟩
  · simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff]
    exact ⟨by linarith, by linarith⟩
  · rw [abs_le]
    constructor <;> linarith

theorem mem_Iic_isLimit {a x:ℝ} (hx: x ∈ Set.Iic a) : LimitPt x (.Iic a) := by
  -- [Exercise solution]
  intro ε hε
  have hxa : x ≤ a := hx
  refine ⟨x - ε, ?_, ?_⟩
  · simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_singleton_iff]
    exact ⟨by linarith, by linarith⟩
  · rw [abs_le]
    constructor <;> linarith

theorem mem_Iio_isLimit {a x:ℝ} (hx: x ∈ Set.Iio a) : LimitPt x (.Iio a) := by
  -- [Exercise solution]
  intro ε hε
  have hxa : x < a := hx
  refine ⟨x - ε, ?_, ?_⟩
  · simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff]
    exact ⟨by linarith, by linarith⟩
  · rw [abs_le]
    constructor <;> linarith

theorem mem_R_isLimit {x:ℝ} : LimitPt x (.univ) := by
  -- [Exercise solution]
  intro ε hε
  refine ⟨x + ε, ?_, ?_⟩
  · simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    linarith
  · rw [abs_le]
    constructor <;> linarith

/-- Definition 9.1.22.  We use here Mathlib's {name}`Bornology.IsBounded` -/

theorem isBounded_def (X: Set ℝ) : Bornology.IsBounded X ↔ ∃ M > 0, X ⊆ .Icc (-M) M := by
  simp [isBounded_iff_forall_norm_le]
  constructor
  . intro ⟨ C, hC ⟩; use (max C 1)
    refine ⟨ lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_ ⟩
    peel hC with x hx hC; rw [abs_le'] at hC; simp [hC.1]; linarith [le_max_left C 1]
  intro ⟨ M, hM, hXM ⟩; use M; intro x hx; specialize hXM hx; simp_all [abs_le']; linarith [hXM.1]

/-- Example 9.1.23 (Icc) -/
theorem Icc_bounded (a b:ℝ) : Bornology.IsBounded (.Icc a b) := by
  -- [Exercise solution]
  rw [isBounded_def]
  use max (max |a| |b|) 1
  refine ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro x ⟨hax, hxb⟩
  have ha : |a| ≤ max (max |a| |b|) 1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb : |b| ≤ max (max |a| |b|) 1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  exact ⟨by linarith, by linarith⟩

/-- Example 9.1.23 (Ici) -/
theorem Ici_unbounded (a: ℝ) : ¬ Bornology.IsBounded (.Ici a) := by
  -- [Exercise solution]
  rw [isBounded_def]
  rintro ⟨M, _, hsub⟩
  have hmem : max a (M + 1) ∈ Set.Ici a := by simp
  have hle := (hsub hmem).2
  have : M + 1 ≤ max a (M + 1) := le_max_right _ _
  linarith

/-- Example 9.1.23 (N) -/
theorem N_unbounded : ¬ Bornology.IsBounded ((fun n:ℕ ↦ (n:ℝ)) '' .univ) := by
  -- [Exercise solution]
  rw [isBounded_def]
  rintro ⟨M, _, hsub⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hmem : (n : ℝ) ∈ (fun n:ℕ ↦ (n:ℝ)) '' .univ := ⟨n, Set.mem_univ n, rfl⟩
  have hle := (hsub hmem).2
  linarith

/-- Example 9.1.23 (Z) -/
theorem Z_unbounded : ¬ Bornology.IsBounded ((fun n:ℤ ↦ (n:ℝ)) '' .univ) := by
  -- [Exercise solution]
  rw [isBounded_def]
  rintro ⟨M, _, hsub⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hmem : ((n : ℤ) : ℝ) ∈ (fun n:ℤ ↦ (n:ℝ)) '' .univ := ⟨(n : ℤ), Set.mem_univ _, rfl⟩
  have hle := (hsub hmem).2
  have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := by norm_cast
  linarith

/-- Example 9.1.23 (Q) -/
theorem Q_unbounded : ¬ Bornology.IsBounded ((fun n:ℚ ↦ (n:ℝ)) '' .univ) := by
  -- [Exercise solution]
  rw [isBounded_def]
  rintro ⟨M, _, hsub⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hmem : ((n : ℚ) : ℝ) ∈ (fun n:ℚ ↦ (n:ℝ)) '' .univ := ⟨(n : ℚ), Set.mem_univ _, rfl⟩
  have hle := (hsub hmem).2
  have hcast : ((n : ℚ) : ℝ) = (n : ℝ) := by norm_cast
  linarith

/-- Example 9.1.23 (R) -/
theorem R_unbounded : ¬ Bornology.IsBounded (.univ: Set ℝ) := by
  -- [Exercise solution]
  rw [isBounded_def]
  rintro ⟨M, _, hsub⟩
  have hle := (hsub (Set.mem_univ (M + 1))).2
  linarith

/-- Theorem 9.1.24 / Exercise 9.1.13 (Heine-Borel theorem for the line). -/
theorem Heine_Borel (X: Set ℝ) :
  IsClosed X ∧ Bornology.IsBounded X ↔ ∀ a : ℕ → ℝ, (∀ n, a n ∈ X) →
  (∃ n : ℕ → ℕ, StrictMono n
    ∧ ∃ L ∈ X, Filter.atTop.Tendsto (fun j ↦ a (n j)) (nhds L)) := by
  -- [Exercise solution]
  constructor
  · intro ⟨hclosed, hbdd⟩ a ha
    rw [isBounded_def] at hbdd
    obtain ⟨M, _, hsub⟩ := hbdd
    have hIcc : ∀ n, a n ∈ Set.Icc (-M) M := fun n ↦ hsub (ha n)
    obtain ⟨L, _, n, hn_mono, hlim⟩ := isCompact_Icc.tendsto_subseq hIcc
    have hLX : L ∈ X := by
      rw [isClosed_iff_limits_mem] at hclosed
      exact hclosed (fun j ↦ a (n j)) L (fun j ↦ ha (n j)) hlim
    exact ⟨n, hn_mono, L, hLX, hlim⟩
  · intro hseq
    constructor
    · rw [isClosed_iff_limits_mem]
      intro a L ha hlim
      obtain ⟨n, hn_mono, L', hL', hlim'⟩ := hseq a ha
      have hlim_sub : Filter.atTop.Tendsto (fun j ↦ a (n j)) (nhds L) :=
        hlim.comp hn_mono.tendsto_atTop
      have hLL' : L = L' := tendsto_nhds_unique hlim_sub hlim'
      rwa [hLL']
    · by_contra hnot
      rw [isBounded_def] at hnot
      push Not at hnot
      have hchoose : ∀ k : ℕ, ∃ x ∈ X, ¬ x ∈ Set.Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1) := by
        intro k
        obtain ⟨x, hx, hnot_mem⟩ := Set.not_subset.mp (hnot ((k : ℝ) + 1) (by positivity))
        exact ⟨x, hx, hnot_mem⟩
      choose a ha hnot_mem using hchoose
      obtain ⟨n, hn_mono, L, _, hlim⟩ := hseq a ha
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨J, hJ⟩ := hlim 1 (by norm_num)
      set j := max J (Nat.ceil |L| + 1)
      have hjJ : J ≤ j := le_max_left _ _
      have hjL : |L| + 1 ≤ (j : ℝ) + 1 := by
        have h1 : |L| ≤ (Nat.ceil |L| : ℝ) := Nat.le_ceil _
        have h2 : Nat.ceil |L| + 1 ≤ j := le_max_right _ _
        have h3 : ((Nat.ceil |L| : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast h2
        linarith
      have hdist := hJ j hjJ
      rw [Real.dist_eq] at hdist
      have h_ub : |a (n j)| < |L| + 1 := by
        have := abs_sub_abs_le_abs_sub (a (n j)) L
        linarith
      have hnj_mem := hnot_mem (n j)
      simp only [Set.mem_Icc, not_and, not_le] at hnj_mem
      have hjn : (j : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hn_mono.id_le j
      by_cases hleft : -((n j : ℝ) + 1) ≤ a (n j)
      · have hright := hnj_mem hleft
        have : a (n j) ≤ |a (n j)| := le_abs_self _
        linarith
      · push Not at hleft
        have : -a (n j) ≤ |a (n j)| := neg_le_abs _
        linarith

/-- Exercise 9.1.3 -/
example : ∃ (X Y:Set ℝ), closure (X ∩ Y) ≠ closure X ∩ closure Y := by
  -- [Exercise solution]
  use Set.Ioo 0 1, Set.Ioo 1 2
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo 1 2 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
    intro ⟨_, h1⟩ h2 _
    linarith
  rw [hinter, closure_empty, closure_of_Ioo (by norm_num), closure_of_Ioo (by norm_num)]
  intro heq
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ Set.Icc 1 2 := ⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩
  rw [← heq] at h1
  exact h1

/-- Exercise 9.1.5 -/
example (X:Set ℝ) : IsClosed (closure X) := by
  -- [Exercise solution]
  rw [isClosed_def']
  intro x hx
  rw [closure_def']
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hx (ε / 2) (by linarith)
  rw [closure_def'] at hy
  obtain ⟨z, hz, hyz⟩ := hy (ε / 2) (by linarith)
  refine ⟨z, hz, ?_⟩
  calc |x - z| = |(x - y) + (y - z)| := by ring_nf
    _ ≤ |x - y| + |y - z| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hxy hyz
    _ = ε := by ring

/-- Exercise 9.1.6 -/
example {X Y:Set ℝ} (hY: IsClosed Y) (hXY: X ⊆ Y) : closure X ⊆ Y := by
  -- [Exercise solution]
  have hsub : closure X ⊆ closure Y := closure_subset hXY
  rw [isClosed_def] at hY
  rwa [hY] at hsub

/-- Exercise 9.1.7 -/
example {n:ℕ} (X: Fin n → Set ℝ) (hX: ∀ i, IsClosed (X i)) :
  IsClosed (⋃ i, X i) := by
  -- [Exercise solution]
  induction n with
  | zero =>
    have hempty : (⋃ i : Fin 0, X i) = ∅ := by ext x; simp
    rw [hempty]
    exact isClosed_empty
  | succ k ih =>
    have hunion : (⋃ i : Fin (k + 1), X i) = X 0 ∪ ⋃ i : Fin k, X i.succ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        obtain h0 | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
        · left; rwa [← h0]
        · right; exact ⟨j, hi⟩
      · rintro (h0 | ⟨j, hj⟩)
        · exact ⟨0, h0⟩
        · exact ⟨j.succ, hj⟩
    rw [hunion, isClosed_def, closure_union]
    have h0 := (isClosed_def (X 0)).mp (hX 0)
    have hrest := (isClosed_def (⋃ i : Fin k, X i.succ)).mp (ih (fun i ↦ X i.succ) (fun i ↦ hX i.succ))
    rw [h0, hrest]

/-- Exercise 9.1.8 -/
example {I:Type} (X: I → Set ℝ) (hX: ∀ i, IsClosed (X i)) :
  IsClosed (⋂ i, X i) := by
  -- [Exercise solution]
  rw [isClosed_def']
  intro x hx
  rw [Set.mem_iInter]
  intro i
  have hi := hX i
  rw [isClosed_def'] at hi
  apply hi
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hx ε hε
  rw [Set.mem_iInter] at hy
  exact ⟨y, hy i, hxy⟩

/-- Exercise 9.1.9 (i) -/
example {X:Set ℝ} {x:ℝ} (hx: AdherentPt x X) : LimitPt x X ∨ IsolatedPt x X := by
  -- [Exercise solution]
  by_cases hlim : LimitPt x X
  · exact Or.inl hlim
  · right
    simp only [LimitPt, AdherentPt, Real.adherent', not_forall, not_exists, not_and, not_le] at hlim
    obtain ⟨ε, hε, hgt⟩ := hlim
    have hxX : x ∈ X := by
      obtain ⟨y, hy, hxy⟩ := hx ε hε
      by_cases hyx : y = x
      · rwa [← hyx]
      · have := hgt y ⟨hy, hyx⟩
        linarith
    exact ⟨hxX, ε, hε, hgt⟩

/-- Exercise 9.1.9 (ii) -/
example {X:Set ℝ} {x:ℝ} : ¬ (LimitPt x X ∧ IsolatedPt x X) := by
  -- [Exercise solution]
  intro ⟨hlim, _, ε, hε, hiso⟩
  obtain ⟨y, hy, hxy⟩ := hlim ε hε
  have hgt := hiso y hy
  linarith

/-- Exercise 9.1.10 -/
example {X:Set ℝ} (hX: X ≠ ∅) : Bornology.IsBounded X ↔
  sSup ((fun x:ℝ ↦ (x:EReal)) '' X) < ⊤ ∧
  sInf ((fun x:ℝ ↦ (x:EReal)) '' X) > ⊥ := by
  -- [Exercise solution]
  set S := (fun x : ℝ ↦ (x : EReal)) '' X
  constructor
  · intro hbdd
    rw [isBounded_def] at hbdd
    obtain ⟨M, _, hsub⟩ := hbdd
    constructor
    · have hle : sSup S ≤ (M : EReal) := by
        apply sSup_le
        rintro z ⟨x, hx, rfl⟩
        exact EReal.coe_le_coe_iff.mpr (hsub hx).2
      exact lt_of_le_of_lt hle (EReal.coe_lt_top M)
    · have hge : (-M : EReal) ≤ sInf S := by
        apply le_sInf
        rintro z ⟨x, hx, rfl⟩
        exact EReal.coe_le_coe_iff.mpr (hsub hx).1
      exact lt_of_lt_of_le (EReal.bot_lt_coe (-M)) hge
  · intro ⟨hsup, hinf⟩
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hX
    have hx₀S : (x₀ : EReal) ∈ S := ⟨x₀, hx₀, rfl⟩
    have hsup_ne_top : sSup S ≠ ⊤ := ne_of_lt hsup
    have hsup_ne_bot : sSup S ≠ ⊥ := by
      apply ne_of_gt
      exact lt_of_lt_of_le (EReal.bot_lt_coe x₀) (le_sSup hx₀S)
    have hinf_ne_bot : sInf S ≠ ⊥ := ne_of_gt hinf
    have hinf_ne_top : sInf S ≠ ⊤ := by
      apply ne_of_lt
      exact lt_of_le_of_lt (sInf_le hx₀S) (EReal.coe_lt_top x₀)
    set u := (sSup S).toReal
    set l := (sInf S).toReal
    have hu : (u : EReal) = sSup S := EReal.coe_toReal hsup_ne_top hsup_ne_bot
    have hl : (l : EReal) = sInf S := EReal.coe_toReal hinf_ne_top hinf_ne_bot
    rw [isBounded_def]
    set M := max |u| |l| + 1
    refine ⟨M, by positivity, ?_⟩
    intro x hx
    have hxS : (x : EReal) ∈ S := ⟨x, hx, rfl⟩
    have h1 : l ≤ x := EReal.coe_le_coe_iff.mp (by rw [hl]; exact sInf_le hxS)
    have h2 : x ≤ u := EReal.coe_le_coe_iff.mp (by rw [hu]; exact le_sSup hxS)
    have hu_le : |u| ≤ max |u| |l| := le_max_left _ _
    have hl_le : |l| ≤ max |u| |l| := le_max_right _ _
    have hu' := abs_le.mp hu_le
    have hl' := abs_le.mp hl_le
    exact ⟨by linarith, by linarith⟩

/-- Exercise 9.1.11 -/
example {X:Set ℝ} (hX: Bornology.IsBounded X) : Bornology.IsBounded (closure X) := by
  -- [Exercise solution]
  rw [isBounded_def] at hX ⊢
  obtain ⟨M, hM, hsub⟩ := hX
  refine ⟨M, hM, ?_⟩
  have h1 : closure X ⊆ closure (Set.Icc (-M) M) := closure_subset hsub
  rwa [closure_of_Icc (by linarith)] at h1

/-- Exercise 9.1.12.  As a followup: prove or disprove this exercise with {lean}`[Fintype I]` removed. -/
example {I:Type} [Fintype I] (X: I → Set ℝ) (hX: ∀ i, Bornology.IsBounded (X i)) :
  Bornology.IsBounded (⋃ i, X i) := by
  -- [Exercise solution]
  choose M hM_pos hM_sub using fun i ↦ (isBounded_def (X i)).mp (hX i)
  rw [isBounded_def]
  set M_total := 1 + ∑ i : I, M i
  have hsum_nonneg : 0 ≤ ∑ i : I, M i := Finset.sum_nonneg (fun i _ ↦ le_of_lt (hM_pos i))
  refine ⟨M_total, by linarith, ?_⟩
  intro x hx
  rw [Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  have hxi := hM_sub i hi
  have hi_le : M i ≤ ∑ j : I, M j :=
    Finset.single_le_sum (fun j _ ↦ le_of_lt (hM_pos j)) (Finset.mem_univ i)
  exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

/-- Exercise 9.1.14 -/
example (I: Finset ℝ) : IsClosed (I:Set ℝ) ∧ Bornology.IsBounded (I:Set ℝ) := by
  -- [Exercise solution]
  constructor
  · rw [isClosed_def']
    intro x hx
    by_contra hxI
    obtain hI | hI := I.eq_empty_or_nonempty
    · rw [hI, Finset.coe_empty] at hx
      obtain ⟨y, hy, _⟩ := hx 1 (by norm_num)
      exact hy
    · set D := I.image (fun y ↦ |x - y|)
      have hD_non : D.Nonempty := hI.image _
      set m := D.min' hD_non
      have hm_mem : m ∈ D := Finset.min'_mem D hD_non
      rw [Finset.mem_image] at hm_mem
      obtain ⟨y₀, hy₀, hy₀_eq⟩ := hm_mem
      have hm_pos : 0 < m := by
        rw [← hy₀_eq, abs_pos, sub_ne_zero]
        intro heq
        apply hxI
        rwa [heq]
      obtain ⟨y, hy, hxy⟩ := hx (m / 2) (by linarith)
      have hyD : |x - y| ∈ D := Finset.mem_image_of_mem _ hy
      have hm_le : m ≤ |x - y| := Finset.min'_le D _ hyD
      linarith
  · rw [isBounded_def]
    set M := 1 + ∑ y ∈ I, |y|
    have hsum_nonneg : 0 ≤ ∑ y ∈ I, |y| := Finset.sum_nonneg (fun y _ ↦ abs_nonneg y)
    refine ⟨M, by linarith, ?_⟩
    intro x hx
    have hx_le : |x| ≤ ∑ y ∈ I, |y| :=
      Finset.single_le_sum (fun y _ ↦ abs_nonneg y) hx
    have hx' := abs_le.mp hx_le
    exact ⟨by linarith, by linarith⟩

/-- Exercise 9.1.15 -/
example {E:Set ℝ} (hE: Bornology.IsBounded E) (hnon: E.Nonempty): AdherentPt (sSup E) E ∧ AdherentPt (sSup E) Eᶜ := by
  -- [Exercise solution]
  have hbdd : BddAbove E := hE.bddAbove
  constructor
  · intro ε hε
    obtain ⟨y, hy, hlt⟩ := exists_lt_of_lt_csSup hnon (show sSup E - ε < sSup E by linarith)
    have hle : y ≤ sSup E := le_csSup hbdd hy
    refine ⟨y, hy, ?_⟩
    rw [abs_le]
    constructor <;> linarith
  · intro ε hε
    refine ⟨sSup E + ε, ?_, ?_⟩
    · intro hmem
      have hle : sSup E + ε ≤ sSup E := le_csSup hbdd hmem
      linarith
    · rw [abs_le]
      constructor <;> linarith

end Chapter9
