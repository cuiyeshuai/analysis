import Analysis.MeasureTheory.Notation
import Analysis.Section_9_1

/-!
# Introduction to Measure Theory, Section 1.1.1: Elementary measure

A companion to Section 1.1.1 of the book "An introduction to Measure Theory".

-/

/- Definition 1.1.1.  (Intervals) We use the same formalization of intervals used in
Chapter 11 of "Analysis I".  Following the usual Lean preference to admit `junk` values,
we allow for the possibility that `b < a`. -/
inductive BoundedInterval where
  | Ioo (a b:ℝ) : BoundedInterval
  | Icc (a b:ℝ) : BoundedInterval
  | Ioc (a b:ℝ) : BoundedInterval
  | Ico (a b:ℝ) : BoundedInterval

open BoundedInterval

/-- Coerces a {name}`BoundedInterval` to its underlying set of real numbers. -/
@[coe]
def BoundedInterval.toSet (I: BoundedInterval) : Set ℝ := match I with
  | Ioo a b => .Ioo a b
  | Icc a b => .Icc a b
  | Ioc a b => .Ioc a b
  | Ico a b => .Ico a b

/-- Enables coercion from {name}`BoundedInterval` to {lean}`Set ℝ`. -/
instance BoundedInterval.inst_coeSet : Coe BoundedInterval (Set ℝ) where
  coe := toSet

/-- The empty {name}`BoundedInterval` is represented as the degenerate open interval (0,0). -/
instance BoundedInterval.instEmpty : EmptyCollection BoundedInterval where
  emptyCollection := Ioo 0 0

/-- The empty {name}`BoundedInterval` coerces to the empty set. -/
@[simp]
theorem BoundedInterval.coe_empty : ((∅ : BoundedInterval):Set ℝ) = ∅ := by
  show toSet (Ioo 0 0) = ∅; simp [toSet]

open Classical in
/-- This is to make {name}`Finset`s of {name}`BoundedInterval`s work properly -/
noncomputable instance BoundedInterval.decidableEq : DecidableEq BoundedInterval := instDecidableEqOfLawfulBEq

/-- Simp lemmas for coercing each {name}`BoundedInterval` constructor to {lean}`Set ℝ`. -/
@[simp]
theorem BoundedInterval.set_Ioo (a b:ℝ) : (Ioo a b : Set ℝ) = .Ioo a b := by rfl

@[simp]
theorem BoundedInterval.set_Icc (a b:ℝ) : (Icc a b : Set ℝ) = .Icc a b := by rfl

@[simp]
theorem BoundedInterval.set_Ioc (a b:ℝ) : (Ioc a b : Set ℝ) = .Ioc a b := by rfl

@[simp]
theorem BoundedInterval.set_Ico (a b:ℝ) : (Ico a b : Set ℝ) = .Ico a b := by rfl

/-- Some helpful general lemmas about {name}`BoundedInterval` -/
theorem Bornology.IsBounded.of_boundedInterval (I: BoundedInterval) : Bornology.IsBounded (I:Set ℝ) := by
  cases I with
  | Ioo a b =>
    simp [set_Ioo]
    exact Metric.isBounded_Ioo a b
  | Icc a b =>
    simp [set_Icc]
    exact Metric.isBounded_Icc a b
  | Ioc a b =>
    simp [set_Ioc]
    exact Metric.isBounded_Ioc a b
  | Ico a b =>
    simp [set_Ico]
    exact Metric.isBounded_Ico a b

namespace BoundedInterval

/-- Extract endpoints from {name}`BoundedInterval.Icc` equality -/
lemma Icc_eq_endpoints {a₁ b₁ a₂ b₂ : ℝ}
    (h : Set.Icc a₁ b₁ = Set.Icc a₂ b₂) (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · have h₁ : a₁ ∈ Set.Icc a₁ b₁ := by simp [Set.mem_Icc, ha₁b₁]
    rw [h] at h₁; simp [Set.mem_Icc] at h₁
    have h₂ : a₂ ∈ Set.Icc a₂ b₂ := by simp [Set.mem_Icc, ha₂b₂]
    rw [← h] at h₂; simp [Set.mem_Icc] at h₂
    linarith
  · have h₁ : b₁ ∈ Set.Icc a₁ b₁ := by simp [Set.mem_Icc, ha₁b₁]
    rw [h] at h₁; simp [Set.mem_Icc] at h₁
    have h₂ : b₂ ∈ Set.Icc a₂ b₂ := by simp [Set.mem_Icc, ha₂b₂]
    rw [← h] at h₂; simp [Set.mem_Icc] at h₂
    linarith

/-- {name}`BoundedInterval.Ioo` cannot equal {name}`BoundedInterval.Icc` -/
lemma Ioo_ne_Icc {a₁ b₁ a₂ b₂ : ℝ} (ha₁b₁ : a₁ < b₁) (ha₂b₂ : a₂ ≤ b₂) :
    Set.Ioo a₁ b₁ ≠ Set.Icc a₂ b₂ := by
  intro h
  have h_cl := congr_arg closure h
  rw [closure_Ioo ha₁b₁.ne, isClosed_Icc.closure_eq] at h_cl
  obtain ⟨ha, hb⟩ := Icc_eq_endpoints h_cl (le_of_lt ha₁b₁) ha₂b₂
  have : a₂ ∉ Set.Ioo a₁ b₁ := by simp [Set.mem_Ioo]; intro; linarith
  have : a₂ ∈ Set.Icc a₂ b₂ := by simp [Set.mem_Icc, ha₂b₂]
  rw [← h] at this
  contradiction

/-- {name}`BoundedInterval.Ioo` cannot equal {name}`BoundedInterval.Ioc` -/
lemma Ioo_ne_Ioc {a₁ b₁ a₂ b₂ : ℝ} (ha₁b₁ : a₁ < b₁) (ha₂b₂ : a₂ < b₂) :
    Set.Ioo a₁ b₁ ≠ Set.Ioc a₂ b₂ := by
  intro h
  have h_cl := congr_arg closure h
  rw [closure_Ioo ha₁b₁.ne, closure_Ioc ha₂b₂.ne] at h_cl
  obtain ⟨_, hb⟩ := Icc_eq_endpoints h_cl (le_of_lt ha₁b₁) (le_of_lt ha₂b₂)
  have : b₂ ∈ Set.Ioc a₂ b₂ := ⟨ha₂b₂, le_refl b₂⟩
  rw [← h] at this
  simp [Set.mem_Ioo] at this
  linarith

/-- {name}`BoundedInterval.Ioo` cannot equal {name}`BoundedInterval.Ico` -/
lemma Ioo_ne_Ico {a₁ b₁ a₂ b₂ : ℝ} (ha₁b₁ : a₁ < b₁) (ha₂b₂ : a₂ < b₂) :
    Set.Ioo a₁ b₁ ≠ Set.Ico a₂ b₂ := by
  intro h
  have h_cl := congr_arg closure h
  rw [closure_Ioo ha₁b₁.ne, closure_Ico ha₂b₂.ne] at h_cl
  obtain ⟨ha, _⟩ := Icc_eq_endpoints h_cl (le_of_lt ha₁b₁) (le_of_lt ha₂b₂)
  have : a₂ ∈ Set.Ico a₂ b₂ := ⟨le_refl a₂, ha₂b₂⟩
  rw [← h] at this
  simp [Set.mem_Ioo] at this
  linarith

/-- {name}`BoundedInterval.Ioc` cannot equal {name}`BoundedInterval.Ico` -/
lemma Ioc_ne_Ico {a₁ b₁ a₂ b₂ : ℝ} (ha₁b₁ : a₁ < b₁) (ha₂b₂ : a₂ < b₂) :
    Set.Ioc a₁ b₁ ≠ Set.Ico a₂ b₂ := by
  intro h
  have h_cl := congr_arg closure h
  rw [closure_Ioc ha₁b₁.ne, closure_Ico ha₂b₂.ne] at h_cl
  obtain ⟨_, hb⟩ := Icc_eq_endpoints h_cl (le_of_lt ha₁b₁) (le_of_lt ha₂b₂)
  have : b₁ ∈ Set.Ioc a₁ b₁ := ⟨ha₁b₁, le_refl b₁⟩
  rw [h] at this
  simp [Set.mem_Ico] at this
  linarith

/-- {name}`BoundedInterval.Icc` cannot equal {name}`BoundedInterval.Ioc` -/
lemma Icc_ne_Ioc {a₁ b₁ a₂ b₂ : ℝ} (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ < b₂) :
    Set.Icc a₁ b₁ ≠ Set.Ioc a₂ b₂ := by
  intro h
  have h_cl := congr_arg closure h
  rw [isClosed_Icc.closure_eq, closure_Ioc ha₂b₂.ne] at h_cl
  obtain ⟨ha, _⟩ := Icc_eq_endpoints h_cl ha₁b₁ (le_of_lt ha₂b₂)
  have : a₁ ∈ Set.Icc a₁ b₁ := by simp [Set.mem_Icc, ha₁b₁]
  rw [h] at this
  simp [Set.mem_Ioc] at this
  linarith

/-- {name}`BoundedInterval.Icc` cannot equal {name}`BoundedInterval.Ico` -/
lemma Icc_ne_Ico {a₁ b₁ a₂ b₂ : ℝ} (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ < b₂) :
    Set.Icc a₁ b₁ ≠ Set.Ico a₂ b₂ := by
  intro h
  have h_cl := congr_arg closure h
  rw [isClosed_Icc.closure_eq, closure_Ico ha₂b₂.ne] at h_cl
  obtain ⟨_, hb⟩ := Icc_eq_endpoints h_cl ha₁b₁ (le_of_lt ha₂b₂)
  have : b₁ ∈ Set.Icc a₁ b₁ := by simp [Set.mem_Icc, ha₁b₁]
  rw [h] at this
  simp [Set.mem_Ico] at this
  linarith

/-- Extract that a < b from nonempty {name}`BoundedInterval.Ioo` -/
private lemma nonempty_Ioo_strictness {a b : ℝ} (h : (Ioo a b).toSet.Nonempty) : a < b := by
  obtain ⟨x, hx⟩ := h
  simp [toSet] at hx
  exact hx.1.trans hx.2

/-- Extract that a < b from nonempty {name}`BoundedInterval.Ioc` -/
private lemma nonempty_Ioc_strictness {a b : ℝ} (h : (Ioc a b).toSet.Nonempty) : a < b := by
  obtain ⟨x, hx⟩ := h
  simp [toSet] at hx
  exact hx.1.trans_le hx.2

/-- Extract that a < b from nonempty {name}`BoundedInterval.Ico` -/
private lemma nonempty_Ico_strictness {a b : ℝ} (h : (Ico a b).toSet.Nonempty) : a < b := by
  obtain ⟨x, hx⟩ := h
  simp [toSet] at hx
  exact hx.1.trans_lt hx.2

/-- Extract that a ≤ b from nonempty {name}`BoundedInterval.Icc` -/
private lemma nonempty_Icc_order {a b : ℝ} (h : (Icc a b).toSet.Nonempty) : a ≤ b := by
  obtain ⟨x, hx⟩ := h
  simp [toSet] at hx
  exact hx.1.trans hx.2

/-- Extract equal endpoints from equal {name}`BoundedInterval.Icc` sets -/
private lemma endpoints_of_Icc_eq {a₁ b₁ a₂ b₂ : ℝ}
    (h_closure : Set.Icc a₁ b₁ = Set.Icc a₂ b₂) (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · have h₁ : a₁ ∈ Set.Icc a₁ b₁ := by simp [Set.mem_Icc, ha₁b₁]
    rw [h_closure] at h₁; simp [Set.mem_Icc] at h₁
    have h₂ : a₂ ∈ Set.Icc a₂ b₂ := by simp [Set.mem_Icc, ha₂b₂]
    rw [← h_closure] at h₂; simp [Set.mem_Icc] at h₂
    linarith
  · have h₁ : b₁ ∈ Set.Icc a₁ b₁ := by simp [Set.mem_Icc, ha₁b₁]
    rw [h_closure] at h₁; simp [Set.mem_Icc] at h₁
    have h₂ : b₂ ∈ Set.Icc a₂ b₂ := by simp [Set.mem_Icc, ha₂b₂]
    rw [← h_closure] at h₂; simp [Set.mem_Icc] at h₂
    linarith

/-- {name}`BoundedInterval.toSet` is injective for non-empty intervals -/
lemma toSet_injective_of_nonempty {I J : BoundedInterval}
    (hI : I.toSet.Nonempty) (hJ : J.toSet.Nonempty) (h_eq : I.toSet = J.toSet) :
    I = J := by
  -- Case analysis on both intervals (16 cases total)
  cases I with
  | Ioo a₁ b₁ =>
    cases J with
    | Ioo a₂ b₂ =>
      -- Ioo a₁ b₁ = Ioo a₂ b₂: use closure to extract endpoints
      have ha₁b₁ := nonempty_Ioo_strictness hI
      have ha₂b₂ := nonempty_Ioo_strictness hJ
      have h_set_eq : Set.Ioo a₁ b₁ = Set.Ioo a₂ b₂ := h_eq
      have h_closure : closure (Set.Ioo a₁ b₁) = closure (Set.Ioo a₂ b₂) := by rw [h_set_eq]
      rw [closure_Ioo ha₁b₁.ne, closure_Ioo ha₂b₂.ne] at h_closure
      obtain ⟨ha, hb⟩ := endpoints_of_Icc_eq h_closure ha₁b₁.le ha₂b₂.le
      rw [ha, hb]
    | Icc a₂ b₂ =>
      exact absurd h_eq (Ioo_ne_Icc (nonempty_Ioo_strictness hI) (nonempty_Icc_order hJ))
    | Ioc a₂ b₂ =>
      exact absurd h_eq (Ioo_ne_Ioc (nonempty_Ioo_strictness hI) (nonempty_Ioc_strictness hJ))
    | Ico a₂ b₂ =>
      exact absurd h_eq (Ioo_ne_Ico (nonempty_Ioo_strictness hI) (nonempty_Ico_strictness hJ))
  | Icc a₁ b₁ =>
    cases J with
    | Ioo a₂ b₂ =>
      exact absurd h_eq.symm (Ioo_ne_Icc (nonempty_Ioo_strictness hJ) (nonempty_Icc_order hI))
    | Icc a₂ b₂ =>
      -- Icc a₁ b₁ = Icc a₂ b₂: directly extract endpoints
      have ha₁b₁ := nonempty_Icc_order hI
      have ha₂b₂ := nonempty_Icc_order hJ
      obtain ⟨ha, hb⟩ := endpoints_of_Icc_eq h_eq ha₁b₁ ha₂b₂
      rw [ha, hb]
    | Ioc a₂ b₂ =>
      exact absurd h_eq (Icc_ne_Ioc (nonempty_Icc_order hI) (nonempty_Ioc_strictness hJ))
    | Ico a₂ b₂ =>
      exact absurd h_eq (Icc_ne_Ico (nonempty_Icc_order hI) (nonempty_Ico_strictness hJ))
  | Ioc a₁ b₁ =>
    cases J with
    | Ioo a₂ b₂ =>
      exact absurd h_eq.symm (Ioo_ne_Ioc (nonempty_Ioo_strictness hJ) (nonempty_Ioc_strictness hI))
    | Icc a₂ b₂ =>
      exact absurd h_eq.symm (Icc_ne_Ioc (nonempty_Icc_order hJ) (nonempty_Ioc_strictness hI))
    | Ioc a₂ b₂ =>
      -- Ioc a₁ b₁ = Ioc a₂ b₂: use closure like Ioo
      have ha₁b₁ := nonempty_Ioc_strictness hI
      have ha₂b₂ := nonempty_Ioc_strictness hJ
      have h_set_eq : Set.Ioc a₁ b₁ = Set.Ioc a₂ b₂ := h_eq
      have h_closure : closure (Set.Ioc a₁ b₁) = closure (Set.Ioc a₂ b₂) := by rw [h_set_eq]
      rw [closure_Ioc ha₁b₁.ne, closure_Ioc ha₂b₂.ne] at h_closure
      obtain ⟨ha, hb⟩ := endpoints_of_Icc_eq h_closure ha₁b₁.le ha₂b₂.le
      rw [ha, hb]
    | Ico a₂ b₂ =>
      exact absurd h_eq (Ioc_ne_Ico (nonempty_Ioc_strictness hI) (nonempty_Ico_strictness hJ))
  | Ico a₁ b₁ =>
    cases J with
    | Ioo a₂ b₂ =>
      exact absurd h_eq.symm (Ioo_ne_Ico (nonempty_Ioo_strictness hJ) (nonempty_Ico_strictness hI))
    | Icc a₂ b₂ =>
      exact absurd h_eq.symm (Icc_ne_Ico (nonempty_Icc_order hJ) (nonempty_Ico_strictness hI))
    | Ioc a₂ b₂ =>
      exact absurd h_eq.symm (Ioc_ne_Ico (nonempty_Ioc_strictness hJ) (nonempty_Ico_strictness hI))
    | Ico a₂ b₂ =>
      -- Ico a₁ b₁ = Ico a₂ b₂: use closure like Ioo
      have ha₁b₁ := nonempty_Ico_strictness hI
      have ha₂b₂ := nonempty_Ico_strictness hJ
      have h_set_eq : Set.Ico a₁ b₁ = Set.Ico a₂ b₂ := h_eq
      have h_closure : closure (Set.Ico a₁ b₁) = closure (Set.Ico a₂ b₂) := by rw [h_set_eq]
      rw [closure_Ico ha₁b₁.ne, closure_Ico ha₂b₂.ne] at h_closure
      obtain ⟨ha, hb⟩ := endpoints_of_Icc_eq h_closure ha₁b₁.le ha₂b₂.le
      rw [ha, hb]

end BoundedInterval

/-- A witness for lowerBound of upperBounds -/
lemma witness_lowerBound_upperBounds {X : Set ℝ} (y : ℝ) (hy : y ∈ X)
    : y ∈ lowerBounds (upperBounds X) := by
  intro u hu; simp [upperBounds] at hu; exact hu hy

/-- A witness for upperBound of lowerBounds -/
lemma witness_upperBound_lowerBounds {X : Set ℝ} (y : ℝ) (hy : y ∈ X)
    : y ∈ upperBounds (lowerBounds X) := by
  intro u hu; simp [lowerBounds] at hu; exact hu hy

/- If x < sSup X and X is not empty, then there exists z ∈ X with x < z -/
/- We don't need to assume that X is BddAbove
-(if X is not BddAbove, we get that sSup X = 0 (the junk value) and the result still follows -/
#check exists_lt_of_lt_csSup

/- If sInf X < x and X is not empty, then there exists w ∈ X with w ≤ x -/
/- We don't need to assume that X is BddBelow.
-(if X is not BddBelow, we get that sInf X = 0 (the junk value) and the result still follows -/
#check exists_lt_of_csInf_lt

/-- Show x < b when b = sSup X and b ∉ X -/
theorem lt_sSup_of_ne_sSup {X : Set ℝ} {x b : ℝ} (_hBddAbove : BddAbove X) (_hb : b = sSup X)
    (hb_notin : b ∉ X) (hx : x ∈ X) (hx_le_b : x ≤ b) : x < b := by
  by_contra! h;  exact hb_notin (hx_le_b.antisymm h ▸ hx)

/-- Show a < x when a = sInf X and a ∉ X -/
theorem sInf_lt_of_ne_sInf {X : Set ℝ} {a x : ℝ} (_hBddBelow : BddBelow X) (_ha : a = sInf X)
    (ha_notin : a ∉ X) (hx : x ∈ X) (ha_le_x : a ≤ x) : a < x := by
  by_contra! h; exact ha_notin (h.antisymm ha_le_x ▸ hx)

/-- Use order-connectedness to show x ∈ X when x ∈ \[w, z\] and w, z ∈ X -/
theorem mem_of_mem_Icc_ordConnected {X : Set ℝ}
    (hOrdConn : ∀ ⦃x : ℝ⦄, x ∈ X → ∀ ⦃y : ℝ⦄, y ∈ X → Set.Icc x y ⊆ X)
    {x w z : ℝ} (hw : w ∈ X) (hz : z ∈ X) (hx : x ∈ Set.Icc w z) : x ∈ X :=
  hOrdConn hw hz hx

/-- A set of reals is bounded and order-connected if and only if it equals some bounded interval. -/
theorem BoundedInterval.ordConnected_iff (X:Set ℝ) :
    Bornology.IsBounded X ∧ X.OrdConnected ↔ ∃ I: BoundedInterval, X = I := by
  constructor
  · -- Non-trivial direction: if X is bounded and order-connected,
    -- then X = I for some BoundedInterval I
    -- Strategy:
    -- 1. Handle the empty case: If X = ∅, use Ioo 0 0 (the empty interval representation)
    -- 2. For non-empty X:
    --    a. Use boundedness to show X has infimum and supremum (bounded sets in ℝ are bounded above and below)
    --    b. Extract endpoints: a = sInf X, b = sSup X
    --    c. Determine interval type based on endpoint membership:
    --       - If a ∈ X ∧ b ∈ X → use Icc a b
    --       - If a ∈ X ∧ b ∉ X → use Ico a b
    --       - If a ∉ X ∧ b ∈ X → use Ioc a b
    --       - If a ∉ X ∧ b ∉ X → use Ioo a b
    --    d. Show X equals the constructed interval:
    --       - X ⊆ interval: Use that a = sInf X and b = sSup X
    --       - interval ⊆ X: Use order-connectedness (if x, y ∈ X, then [x, y] ⊆ X)
    intro ⟨hBounded, hOrdConn⟩
    by_cases hEmpty : X = ∅
    · -- Step 1: Empty case
      use Ioo 0 0
      simp [set_Ioo]
      exact hEmpty
    · -- Step 2: Non-empty case
      have hNonempty : X.Nonempty := Set.nonempty_iff_ne_empty.mpr hEmpty
      rw [Set.ordConnected_def] at hOrdConn
      -- Step 2a: Get boundedness above and below
      -- Use that bounded sets in ℝ are contained in some Icc, which gives bounds directly
      rw [Chapter9.isBounded_def] at hBounded
      obtain ⟨M, hM_pos, hX_subset⟩ := hBounded
      have hBddBelow : BddBelow X := ⟨-M, fun x hx => (hX_subset hx).1⟩
      have hBddAbove : BddAbove X := ⟨M, fun x hx => (hX_subset hx).2⟩
      -- Step 2b: Extract endpoints
      set a := sInf X
      set b := sSup X
      -- Step 2c: Determine interval type based on endpoint membership
      by_cases ha : a ∈ X
      · by_cases hb : b ∈ X
        · -- Case: a ∈ X ∧ b ∈ X → use Icc a b
          use Icc a b; simp [set_Icc]; ext x; constructor
          · intro hx; simp [Set.mem_Icc]
            exact ⟨csInf_le hBddBelow hx, le_csSup hBddAbove hx⟩
          · intro hx; simp [Set.mem_Icc] at hx; exact (hOrdConn ha hb) hx
        · -- Case: a ∈ X ∧ b ∉ X → use Ico a b
          use Ico a b; simp [set_Ico]; ext x; constructor
          · intro hx; simp [Set.mem_Ico]
            exact ⟨csInf_le hBddBelow hx, lt_sSup_of_ne_sSup hBddAbove rfl hb hx (le_csSup hBddAbove hx)⟩
          · intro hx; simp [Set.mem_Ico] at hx
            have hb_eq : b = sSup X := rfl
            obtain ⟨z, hz, hxz⟩ := exists_lt_of_lt_csSup hNonempty
              (by rw [←hb_eq]; exact hx.2)
            exact mem_of_mem_Icc_ordConnected hOrdConn ha hz ⟨hx.1, le_of_lt hxz⟩
      · by_cases hb : b ∈ X
        · -- Case: a ∉ X ∧ b ∈ X → use Ioc a b
          use Ioc a b; simp [set_Ioc]; ext x; constructor
          · intro hx; simp [Set.mem_Ioc]
            exact ⟨sInf_lt_of_ne_sInf hBddBelow rfl ha hx (csInf_le hBddBelow hx), le_csSup hBddAbove hx⟩
          · intro hx; simp [Set.mem_Ioc] at hx
            by_cases hx_eq_b : x = b
            · rw [hx_eq_b]; exact hb
            · have ha_eq : a = sInf X := rfl
              obtain ⟨w, hw, hwx⟩ := exists_lt_of_csInf_lt  hNonempty
                (by rw [←ha_eq]; exact hx.1)
              exact mem_of_mem_Icc_ordConnected hOrdConn hw hb ⟨le_of_lt hwx, hx.2⟩
        · -- Case: a ∉ X ∧ b ∉ X → use Ioo a b
          use Ioo a b; simp [set_Ioo]; ext x; constructor
          · intro hx; simp [Set.mem_Ioo]
            exact ⟨sInf_lt_of_ne_sInf hBddBelow rfl ha hx (csInf_le hBddBelow hx),
              lt_sSup_of_ne_sSup hBddAbove rfl hb hx (le_csSup hBddAbove hx)⟩
          · intro hx; simp [Set.mem_Ioo] at hx
            have ha_eq : a = sInf X := rfl; have hb_eq : b = sSup X := rfl
            obtain ⟨z, hz, hxz⟩ := exists_lt_of_lt_csSup hNonempty
              (by rw [←hb_eq]; exact hx.2)
            obtain ⟨w, hw, hwx⟩ := exists_lt_of_csInf_lt hNonempty
              (by rw [←ha_eq]; exact hx.1)
            exact mem_of_mem_Icc_ordConnected hOrdConn hw hz ⟨le_of_lt hwx, le_of_lt hxz⟩
  · -- Trivial direction: if X = I for some BoundedInterval I, then X is bounded and order-connected
    intro ⟨I, hX⟩
    have hX' : X = (I : Set ℝ) := hX
    constructor
    · -- Show X is bounded
      rw [hX']
      exact Bornology.IsBounded.of_boundedInterval I
    · -- Show X is order-connected: by case analysis on the four interval types,
      -- using `Set.ordConnected_def` and proving that for any `x, y` in the interval
      -- and `z` in `[x, y]`, we have `z` in the interval
      rw [hX']
      rw [Set.ordConnected_def]
      intro x hx y hy z hz
      cases I with
      | Ioo a b =>
        simp [set_Ioo, Set.mem_Ioo] at hx hy hz; simp [Set.mem_Ioo]
        exact ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩
      | Icc a b =>
        simp [set_Icc, Set.mem_Icc] at hx hy hz; simp [Set.mem_Icc]
        exact ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩
      | Ioc a b =>
        simp [set_Ioc, Set.mem_Ioc] at hx hy hz; simp [Set.mem_Ioc]
        exact ⟨lt_of_lt_of_le hx.1 hz.1, le_trans hz.2 hy.2⟩
      | Ico a b =>
        simp [set_Ico, Set.mem_Ico] at hx hy hz; simp [Set.mem_Ico]
        exact ⟨le_trans hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩

/-- The intersection of two bounded intervals is again a bounded interval. -/
theorem BoundedInterval.inter (I J: BoundedInterval) : ∃ K : BoundedInterval, (I:Set ℝ) ∩ (J:Set ℝ) = (K:Set ℝ) := by
  -- Strategy: Use the characterization theorem `BoundedInterval.ordConnected_iff`
  -- Step 1: Show that (I:Set ℝ) ∩ (J:Set ℝ) is bounded
  -- Step 2: Show that (I:Set ℝ) ∩ (J:Set ℝ) is order-connected
  -- Step 3: Apply the characterization theorem
  have hBounded : Bornology.IsBounded ((I:Set ℝ) ∩ (J:Set ℝ)) := by
    -- The intersection is a subset of I, which is bounded
    exact (Bornology.IsBounded.of_boundedInterval I).subset Set.inter_subset_left
  have hOrdConn : ((I:Set ℝ) ∩ (J:Set ℝ)).OrdConnected := by
    -- Both I and J are order-connected (from ordConnected_iff)
    have hI_ordConn : (I:Set ℝ).OrdConnected := by
      exact (BoundedInterval.ordConnected_iff (I:Set ℝ)).mpr ⟨I, rfl⟩ |>.2
    have hJ_ordConn : (J:Set ℝ).OrdConnected := by
      exact (BoundedInterval.ordConnected_iff (J:Set ℝ)).mpr ⟨J, rfl⟩ |>.2
    -- Intersection of order-connected sets is order-connected
    exact Set.OrdConnected.inter hI_ordConn hJ_ordConn
  exact (BoundedInterval.ordConnected_iff ((I:Set ℝ) ∩ (J:Set ℝ))).mp ⟨hBounded, hOrdConn⟩

/-- Instance enabling ∩ notation for {name}`BoundedInterval`s. -/
noncomputable instance BoundedInterval.instInter : Inter BoundedInterval where
  inter I J := (inter I J).choose

/-- The intersection of {name}`BoundedInterval`s equals the set-theoretic intersection. -/
@[simp]
theorem BoundedInterval.inter_eq (I J: BoundedInterval) : (I ∩ J : BoundedInterval) = (I:Set ℝ) ∩ (J:Set ℝ)  :=
  (inter I J).choose_spec.symm

/-- Instance enabling ∈ notation for membership in {name}`BoundedInterval`. -/
instance BoundedInterval.instMembership : Membership ℝ BoundedInterval where
  mem I x := x ∈ (I:Set ℝ)

/-- Membership in {name}`BoundedInterval` is equivalent to membership in its underlying set. -/
@[simp]
theorem BoundedInterval.mem_iff (I: BoundedInterval) (x:ℝ) :
  x ∈ I ↔ x ∈ (I:Set ℝ) := by rfl

/-- Instance enabling ⊆ notation for {name}`BoundedInterval`s. -/
instance BoundedInterval.instSubset : HasSubset BoundedInterval where
  Subset I J := ∀ x, x ∈ I → x ∈ J

/-- Subset of {name}`BoundedInterval`s is equivalent to subset of their underlying sets. -/
@[simp]
theorem BoundedInterval.subset_iff (I J: BoundedInterval) :
  I ⊆ J ↔ (I:Set ℝ) ⊆ (J:Set ℝ) := by rfl

/-- Extracts the left endpoint of a bounded interval. -/
abbrev BoundedInterval.a (I: BoundedInterval) : ℝ := match I with
  | Ioo a _ => a
  | Icc a _ => a
  | Ioc a _ => a
  | Ico a _ => a

/-- Extracts the right endpoint of a bounded interval. -/
abbrev BoundedInterval.b (I: BoundedInterval) : ℝ := match I with
  | Ioo _ b => b
  | Icc _ b => b
  | Ioc _ b => b
  | Ico _ b => b

/-- Any nonempty {name}`BoundedInterval` has a ≤ b -/
lemma BoundedInterval.nonempty_implies_le (I : BoundedInterval) (h : I.toSet.Nonempty) : I.a ≤ I.b := by
  cases I with
  | Ioo a b => exact le_of_lt (nonempty_Ioo_strictness h)
  | Icc a b => exact nonempty_Icc_order h
  | Ioc a b => exact le_of_lt (nonempty_Ioc_strictness h)
  | Ico a b => exact le_of_lt (nonempty_Ico_strictness h)

/-- Any bounded interval is contained in the closed interval with the same endpoints. -/
theorem BoundedInterval.subset_Icc (I: BoundedInterval) : I ⊆ Icc I.a I.b := match I with
  | Ioo _ _ => by simp [subset_iff, Set.Ioo_subset_Icc_self]
  | Icc _ _ => by simp [subset_iff]
  | Ioc _ _ => by simp [subset_iff, Set.Ioc_subset_Icc_self]
  | Ico _ _ => by simp [subset_iff, Set.Ico_subset_Icc_self]

/-- The open interval with the same endpoints is contained in any bounded interval. -/
theorem BoundedInterval.Ioo_subset (I: BoundedInterval) : Ioo I.a I.b ⊆ I := match I with
  | Ioo _ _ => by simp [subset_iff]
  | Icc _ _ => by simp [subset_iff, Set.Ioo_subset_Icc_self]
  | Ioc _ _ => by simp [subset_iff, Set.Ioo_subset_Ioc_self]
  | Ico _ _ => by simp [subset_iff, Set.Ioo_subset_Ico_self]

/-- Definition 1.1.1 (boxes): The length of an interval is max(b - a, 0). -/
abbrev BoundedInterval.length (I: BoundedInterval) : ℝ := max (I.b - I.a) 0

/-- Length is always non-negative -/
lemma BoundedInterval.length_nonneg (I: BoundedInterval) : 0 ≤ I.length := le_max_right _ _

/-- Using ||ₗ subscript here to not override || -/
macro:max atomic("|" noWs) a:term noWs "|ₗ" : term => `(BoundedInterval.length $a)

/-- A d-dimensional box is a Cartesian product of d bounded intervals. -/
@[ext]
structure Box (d:ℕ) where
  side : Fin d → BoundedInterval

/-- Coerces a {name}`Box` to its underlying set in d-dimensional Euclidean space. -/
@[coe]
def Box.toSet {d:ℕ} (B: Box d) : Set (EuclideanSpace' d) :=
  {x | ∀ i, x i ∈ (B.side i : Set ℝ)}

@[simp]
theorem Box.mem_toSet {d:ℕ} {B: Box d} {x : EuclideanSpace' d} :
    x ∈ B.toSet ↔ ∀ i, x i ∈ (B.side i : Set ℝ) := Iff.rfl

/-- Enables coercion from {lean}`Box d` to {lean}`Set (EuclideanSpace' d)`. -/
instance Box.inst_coeSet {d:ℕ} : Coe (Box d) (Set (EuclideanSpace' d)) where
  coe := toSet

open Classical in
/-- This is to make {name}`Finset`s of {name}`Box`es work properly. -/
noncomputable instance Box.decidableEq {d:ℕ} : DecidableEq (Box d) :=
  fun a b => decidable_of_iff (a.side = b.side) ⟨Box.ext, fun h => h ▸ rfl⟩

/-- Lifts a 1-dimensional interval to a 1-dimensional box. -/
@[coe]
abbrev BoundedInterval.toBox (I: BoundedInterval) : Box 1 where
  side := fun _ ↦ I

/-- Enables coercion from {name}`BoundedInterval` to {lean}`Box 1`. -/
instance BoundedInterval.inst_coeBox : Coe (BoundedInterval) (Box 1) where
  coe := toBox

/-- Coercing to {lean}`Box 1` is injective: equal boxes implies equal intervals. -/
@[simp]
theorem BoundedInterval.toBox_inj {I J: BoundedInterval} : (I:Box 1) = (J:Box 1) ↔ I = J := by
  refine' ⟨fun h => _, fun h => h ▸ rfl⟩
  have : (I:Box 1).side 0 = (J:Box 1).side 0 := by rw [h]
  exact this

/-- A 1D box's set equals the image of the interval under the {lean}`Real ≃ EuclideanSpace' 1` equivalence. -/
@[simp]
theorem BoundedInterval.coe_of_box (I:BoundedInterval) : (I:Box 1).toSet = Real.equiv_EuclideanSpace' '' I.toSet := by
  ext x; simp only [Box.mem_toSet, Set.mem_image]; constructor
  . intro h; use x 0; refine ⟨h 0, ?_⟩
    apply PiLp.ext; intro ⟨ i, hi ⟩; have : i=0 := by omega
    subst this; rfl
  rintro ⟨ y, hy, rfl ⟩ i
  have : i = 0 := Fin.ext_iff.mpr (by omega)
  subst this; exact hy

/-- Definition 1.1.1 (boxes): The volume of a box is the product of its side lengths. -/
abbrev Box.volume {d:ℕ} (B: Box d) : ℝ := ∏ i, |B.side i|ₗ

/-- Using ||ᵥ subscript here to not override || -/
macro:max atomic("|" noWs) a:term noWs "|ᵥ" : term => `(Box.volume $a)

/-- Helper lemma: If a box is empty, its volume is zero -/
lemma Box.volume_eq_zero_of_empty {d:ℕ} (B: Box d) (h: B.toSet = ∅) : |B|ᵥ = 0 := by
  -- If B.toSet = ∅, then the box has at least one empty side interval
  have : ∃ i, (B.side i).toSet = ∅ := by
    by_contra! h_all_nonempty
    have h_all_nonempty : ∀ i, (B.side i).toSet.Nonempty := h_all_nonempty
    choose x hx using h_all_nonempty
    have h_nonempty : B.toSet.Nonempty := ⟨.toLp 2 (fun i ↦ x i), by simp; exact fun i => hx i⟩
    rw [h] at h_nonempty
    exact Set.not_nonempty_empty h_nonempty
  obtain ⟨i, hi⟩ := this
  -- Show |B.side i|ₗ = 0, which implies |B|ᵥ = 0
  rw [Box.volume]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  -- If (B.side i).toSet = ∅, then the interval is degenerate (b ≤ a), so length = 0
  have h_le : (B.side i).b ≤ (B.side i).a := by
    match B.side i, hi with
    | Ioo a b, hi => simp [BoundedInterval.set_Ioo] at hi; simp; exact le_of_not_gt (Set.Ioo_eq_empty_iff.1 hi)
    | Icc a b, hi => simp [BoundedInterval.set_Icc] at hi; simp; exact le_of_not_ge (Set.Icc_eq_empty_iff.1 hi)
    | Ioc a b, hi => simp [BoundedInterval.set_Ioc] at hi; simp; exact le_of_not_gt (Set.Ioc_eq_empty_iff.1 hi)
    | Ico a b, hi => simp [BoundedInterval.set_Ico] at hi; simp; exact le_of_not_gt (Set.Ico_eq_empty_iff.1 hi)
  simp [BoundedInterval.length, max_eq_right (sub_nonpos.2 h_le)]

/-- A box with all degenerate sides \[x, x\] has volume 0 when d > 0 -/
lemma Box.volume_singleton {d:ℕ} (hd : 0 < d) (x : EuclideanSpace' d) :
    |⟨fun i => BoundedInterval.Icc (x i) (x i)⟩|ᵥ = 0 := by
  unfold Box.volume BoundedInterval.length
  -- All sides have length 0
  have h_sides : ∀ i : Fin d, max ((x i) - (x i)) 0 = 0 := by
    intro i
    simp [sub_self]
  -- Product contains at least one 0 (at index 0), so the product is 0
  let i₀ : Fin d := ⟨0, hd⟩
  calc ∏ i : Fin d, max ((x i) - (x i)) 0
      = ∏ i : Fin d, (0 : ℝ) := by simp only [h_sides]
    _ = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) rfl

/-- A nonempty box has nonempty sides at each dimension -/
lemma Box.side_nonempty_of_nonempty {d:ℕ} (B : Box d) (hB : B.toSet.Nonempty) (i : Fin d) :
    (B.side i).toSet.Nonempty := by
  obtain ⟨f, hf⟩ := hB
  simp at hf
  exact ⟨f i, hf i⟩

/-- The volume of a 1D box equals the length of the underlying interval. -/
@[simp]
theorem Box.volume_of_interval (I:BoundedInterval) : |(I:Box 1)|ᵥ = |I|ₗ := by
  simp [Box.volume]

/-- {name}`Box.toSet` is injective on non-empty boxes -/
lemma Box.toSet_injective_of_nonempty {d:ℕ} {B₁ B₂ : Box d}
    (h₁ : B₁.toSet.Nonempty) (h₂ : B₂.toSet.Nonempty) (h_eq : B₁.toSet = B₂.toSet) :
    B₁ = B₂ := by
  -- Use Box extensionality: boxes are equal if their sides are equal
  ext i
  -- From B₁.toSet = B₂.toSet, extract that B₁.side i = B₂.side i
  -- B.toSet = Set.univ.pi (fun i => (B.side i).toSet)
  -- So if the pi sets are equal, each coordinate set must be equal
  have h_side : (B₁.side i).toSet = (B₂.side i).toSet := by
    -- Use Set extensionality: show x ∈ B₁.side i ↔ x ∈ B₂.side i for all x
    ext x
    -- Get a witness function from the nonempty hypothesis
    obtain ⟨f, hf⟩ := h₁
    simp at hf
    -- Construct a test function that equals x at coordinate i, and equals f elsewhere
    let g : EuclideanSpace' d := .toLp 2 (fun j => if j = i then x else f j)
    -- Show: x ∈ B₁.side i ↔ x ∈ B₂.side i
    constructor
    · intro hx
      have hg₁ : g ∈ B₁.toSet := by
        simp [g]
        intro j
        by_cases h : j = i
        · simp [h, hx]
        · simp [h, hf j]
      rw [h_eq] at hg₁
      simp at hg₁
      have := hg₁ i
      simp [g] at this
      exact this
    · intro hx
      obtain ⟨f₂, hf₂⟩ := h₂
      simp at hf₂
      let g₂ : EuclideanSpace' d := .toLp 2 (fun j => if j = i then x else f₂ j)
      have hg₂ : g₂ ∈ B₂.toSet := by
        simp [g₂]
        intro j
        by_cases h : j = i
        · simp [h, hx]
        · simp [h, hf₂ j]
      rw [← h_eq] at hg₂
      simp at hg₂
      have := hg₂ i
      simp [g₂] at this
      exact this
  -- Now use BoundedInterval injectivity
  have h_sides_nonempty : (B₁.side i).toSet.Nonempty ∧ (B₂.side i).toSet.Nonempty := by
    constructor
    · obtain ⟨f, hf⟩ := h₁
      simp at hf
      exact ⟨f i, hf i⟩
    · obtain ⟨f, hf⟩ := h₂
      simp at hf
      exact ⟨f i, hf i⟩
  exact BoundedInterval.toSet_injective_of_nonempty h_sides_nonempty.1 h_sides_nonempty.2 h_side

/-- A set is elementary if it can be expressed as a finite union of boxes. -/
abbrev IsElementary {d:ℕ} (E: Set (EuclideanSpace' d)) : Prop := ∃ S : Finset (Box d), E = ⋃ B ∈ S, ↑B

/-- Every box is an elementary set (witnessed by the singleton finset). -/
theorem IsElementary.box {d:ℕ} (B: Box d) : IsElementary B.toSet := by
  use {B}
  simp

/-- Exercise 1.1.1 (Boolean closure): The union of two elementary sets is elementary. -/
theorem IsElementary.union {d:ℕ} {E F: Set (EuclideanSpace' d)}
  (hE: IsElementary E) (hF: IsElementary F) : IsElementary (E ∪ F) := by
  classical
  obtain ⟨S, rfl⟩ := hE
  obtain ⟨T, rfl⟩ := hF
  exact ⟨S ∪ T, (Finset.set_biUnion_union S T _).symm⟩

/-- The empty set is elementary. -/
theorem IsElementary.empty (d:ℕ) : IsElementary (∅: Set (EuclideanSpace' d)) := by
  exact ⟨∅, by simp⟩

/-- The union of a finset of elementary sets is elementary. -/
lemma IsElementary.union' {d:ℕ} {S: Finset (Set (EuclideanSpace' d))}
(hE: ∀ E ∈ S, IsElementary E) : IsElementary (⋃ E ∈ S, E) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsElementary.empty d
  | insert a S' ha ih =>
    have hrest : IsElementary (⋃ E ∈ S', E) :=
      ih (fun E hE' ↦ hE E (Finset.mem_insert_of_mem hE'))
    have ha' : IsElementary a := hE a (Finset.mem_insert_self a S')
    simpa using ha'.union hrest

/-- The intersection of two boxes is a box: intersect the sides coordinatewise. -/
lemma Box.inter {d:ℕ} (B₁ B₂ : Box d) :
    ∃ B : Box d, B.toSet = B₁.toSet ∩ B₂.toSet := by
  refine ⟨⟨fun i ↦ B₁.side i ∩ B₂.side i⟩, ?_⟩
  ext x
  simp only [Box.mem_toSet, Set.mem_inter_iff]
  constructor
  · intro hx
    exact ⟨fun i ↦ ((BoundedInterval.inter_eq _ _ ▸ hx i : x i ∈ (B₁.side i:Set ℝ) ∩ _)).1,
           fun i ↦ ((BoundedInterval.inter_eq _ _ ▸ hx i : x i ∈ (B₁.side i:Set ℝ) ∩ _)).2⟩
  · intro ⟨h₁, h₂⟩ i
    have : x i ∈ (B₁.side i:Set ℝ) ∩ (B₂.side i:Set ℝ) := ⟨h₁ i, h₂ i⟩
    rwa [← BoundedInterval.inter_eq] at this

/-- Exercise 1.1.1 (Boolean closure): The intersection of two elementary sets is elementary. -/
theorem IsElementary.inter {d:ℕ} {E F: Set (EuclideanSpace' d)}
  (hE: IsElementary E) (hF: IsElementary F) : IsElementary (E ∩ F) := by
  classical
  obtain ⟨S, rfl⟩ := hE
  obtain ⟨T, rfl⟩ := hF
  choose f hf using fun p : Box d × Box d ↦ Box.inter p.1 p.2
  refine ⟨(S ×ˢ T).image f, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨B, hB, hxB⟩, ⟨C, hC, hxC⟩⟩
    refine ⟨f (B, C), ⟨⟨(B, C), ⟨hB, hC⟩, rfl⟩, ?_⟩⟩
    rw [hf (B, C)]
    exact ⟨hxB, hxC⟩
  · rintro ⟨D, ⟨⟨⟨B, C⟩, ⟨hB, hC⟩, rfl⟩, hxD⟩⟩
    rw [hf (B, C)] at hxD
    exact ⟨⟨B, hB, hxD.1⟩, ⟨C, hC, hxD.2⟩⟩

/-- The bounded interval with the given endpoints, open or closed at each end as specified. -/
def BoundedInterval.mk' (a b : ℝ) (lclosed uclosed : Bool) : BoundedInterval :=
  match lclosed, uclosed with
  | true, true => Icc a b
  | true, false => Ico a b
  | false, true => Ioc a b
  | false, false => Ioo a b

/-- Whether a bounded interval contains its left endpoint. -/
def BoundedInterval.lclosed : BoundedInterval → Bool
  | Icc _ _ => true
  | Ico _ _ => true
  | Ioo _ _ => false
  | Ioc _ _ => false

/-- Whether a bounded interval contains its right endpoint. -/
def BoundedInterval.uclosed : BoundedInterval → Bool
  | Icc _ _ => true
  | Ioc _ _ => true
  | Ioo _ _ => false
  | Ico _ _ => false

@[simp]
theorem BoundedInterval.mk'_a (a b : ℝ) (lclosed uclosed : Bool) :
    (mk' a b lclosed uclosed).a = a := by cases lclosed <;> cases uclosed <;> rfl

@[simp]
theorem BoundedInterval.mk'_b (a b : ℝ) (lclosed uclosed : Bool) :
    (mk' a b lclosed uclosed).b = b := by cases lclosed <;> cases uclosed <;> rfl

@[simp]
theorem BoundedInterval.mk'_lclosed (a b : ℝ) (lclosed uclosed : Bool) :
    (mk' a b lclosed uclosed).lclosed = lclosed := by cases lclosed <;> cases uclosed <;> rfl

@[simp]
theorem BoundedInterval.mk'_uclosed (a b : ℝ) (lclosed uclosed : Bool) :
    (mk' a b lclosed uclosed).uclosed = uclosed := by cases lclosed <;> cases uclosed <;> rfl

theorem BoundedInterval.mem_iff' (I: BoundedInterval) (x:ℝ) :
    x ∈ (I:Set ℝ) ↔
      ((if I.lclosed then I.a ≤ x else I.a < x) ∧ (if I.uclosed then x ≤ I.b else x < I.b)) := by
  cases I <;> simp [toSet, lclosed, uclosed]

/-- The set difference of two bounded intervals is the union of two bounded intervals: the
part of the first below the second, and the part above it. -/
theorem BoundedInterval.sdiff (I J: BoundedInterval) :
    ∃ K₁ K₂ : BoundedInterval, (I:Set ℝ) \ (J:Set ℝ) = (K₁:Set ℝ) ∪ (K₂:Set ℝ) := by
  obtain ⟨K₁, hK₁⟩ := BoundedInterval.inter I (mk' I.a J.a I.lclosed (!J.lclosed))
  obtain ⟨K₂, hK₂⟩ := BoundedInterval.inter I (mk' J.b I.b (!J.uclosed) I.uclosed)
  refine ⟨K₁, K₂, ?_⟩
  rw [← hK₁, ← hK₂]
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, mem_iff', mk'_a, mk'_b,
    mk'_lclosed, mk'_uclosed]
  cases hIl : I.lclosed <;> cases hIu : I.uclosed <;> cases hJl : J.lclosed <;> cases hJu : J.uclosed <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, reduceIte] <;>
    push Not <;>
    constructor <;>
    intro h <;>
    grind

/-- The difference of two boxes is elementary: a point of the difference leaves the second box
in some coordinate, and in that coordinate the difference of the two sides is a union of two
intervals. -/
theorem Box.sdiff {d:ℕ} (B C: Box d) : IsElementary (B.toSet \ C.toSet) := by
  classical
  choose K₁ K₂ hK using fun i ↦ BoundedInterval.sdiff (B.side i) (C.side i)
  -- the box obtained from `B` by shrinking side `i` to one of the two pieces
  let piece : Fin d → Bool → Box d := fun i k ↦
    ⟨fun j ↦ if j = i then (if k then K₁ i else K₂ i) else B.side j⟩
  have hpiece_side (i : Fin d) (k : Bool) :
      (piece i k).side i = (if k then K₁ i else K₂ i) := by simp [piece]
  have hsub (i : Fin d) (k : Bool) :
      ((if k then K₁ i else K₂ i : BoundedInterval) : Set ℝ) ⊆
        (B.side i : Set ℝ) \ (C.side i : Set ℝ) := by
    rw [hK i]
    cases k <;> simp
  refine ⟨Finset.univ.image (fun p : Fin d × Bool ↦ piece p.1 p.2), ?_⟩
  ext x
  simp only [Set.mem_sdiff, Box.mem_toSet, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ,
    true_and, exists_prop]
  constructor
  · rintro ⟨hxB, hxC⟩
    obtain ⟨i, hi⟩ : ∃ i, x i ∉ (C.side i : Set ℝ) := by
      by_contra hc
      push Not at hc
      exact hxC (fun i ↦ hc i)
    have : x i ∈ ((K₁ i : Set ℝ)) ∪ ((K₂ i : Set ℝ)) := by
      rw [← hK i]; exact ⟨hxB i, hi⟩
    rcases this with h | h
    · refine ⟨piece i true, ⟨⟨(i, true), rfl⟩, ?_⟩⟩
      intro j
      by_cases hj : j = i
      · subst hj; simpa [piece] using h
      · simpa [piece, hj] using hxB j
    · refine ⟨piece i false, ⟨⟨(i, false), rfl⟩, ?_⟩⟩
      intro j
      by_cases hj : j = i
      · subst hj; simpa [piece] using h
      · simpa [piece, hj] using hxB j
  · rintro ⟨P, ⟨⟨⟨i, k⟩, rfl⟩, hxP⟩⟩
    have hxi : x i ∈ (B.side i : Set ℝ) \ (C.side i : Set ℝ) := by
      have := hxP i
      rw [hpiece_side] at this
      exact hsub i k this
    refine ⟨fun j ↦ ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; exact hxi.1
      · simpa [piece, hj] using hxP j
    · intro hxC
      exact hxi.2 (hxC i)

/-- Exercise 1.1.1 (Boolean closure): The set difference of two elementary sets is elementary. -/
theorem IsElementary.sdiff {d:ℕ} {E F: Set (EuclideanSpace' d)}
  (hE: IsElementary E) (hF: IsElementary F) : IsElementary (E \ F) := by
  classical
  obtain ⟨T, rfl⟩ := hF
  induction T using Finset.induction_on with
  | empty => simpa using hE
  | insert C T' hC ih =>
    have hrw : E \ (⋃ B ∈ insert C T', (B:Set (EuclideanSpace' d)))
        = (E \ ⋃ B ∈ T', (B:Set (EuclideanSpace' d))) \ C.toSet := by
      rw [Finset.set_biUnion_insert, Set.sdiff_sdiff, Set.union_comm]
    rw [hrw]
    obtain ⟨S, hS⟩ := ih
    rw [hS]
    have hdiff : (⋃ B ∈ S, (B:Set (EuclideanSpace' d))) \ C.toSet
        = ⋃ B ∈ S, ((B:Set (EuclideanSpace' d)) \ C.toSet) := by
      ext y; simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop]; tauto
    rw [hdiff]
    have : (⋃ B ∈ S, ((B:Set (EuclideanSpace' d)) \ C.toSet))
        = ⋃ X ∈ S.image (fun B : Box d ↦ (B:Set (EuclideanSpace' d)) \ C.toSet), X := by
      ext y
      simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
      constructor
      · rintro ⟨B, hB, hy⟩; exact ⟨_, ⟨B, hB, rfl⟩, hy⟩
      · rintro ⟨X, ⟨B, hB, rfl⟩, hy⟩; exact ⟨B, hB, hy⟩
    rw [this]
    refine IsElementary.union' ?_
    intro X hX
    simp only [Finset.mem_image] at hX
    obtain ⟨B, -, rfl⟩ := hX
    exact Box.sdiff B C

/-- Exercise 1.1.1 (Boolean closure): The symmetric difference of two elementary sets is elementary. -/
theorem IsElementary.symmDiff {d:ℕ} {E F: Set (EuclideanSpace' d)}
  (hE: IsElementary E) (hF: IsElementary F) : IsElementary (symmDiff E F) := by
  have := (hE.sdiff hF).union (hF.sdiff hE)
  simpa [Set.symmDiff_def] using this

open Pointwise

/-- Translating a bounded interval gives a bounded interval with the same open/closed ends. -/
theorem BoundedInterval.translate (I: BoundedInterval) (c:ℝ) :
    ((mk' (I.a + c) (I.b + c) I.lclosed I.uclosed : BoundedInterval) : Set ℝ)
      = (I:Set ℝ) + {c} := by
  ext y
  simp only [mem_iff', mk'_a, mk'_b, mk'_lclosed, mk'_uclosed, Set.add_singleton,
    Set.mem_image]
  constructor
  · intro hy
    refine ⟨y - c, ?_, by ring⟩
    revert hy
    cases I.lclosed <;> cases I.uclosed <;> simp only [ite_true, ite_false,
      Bool.false_eq_true] <;> grind
  · rintro ⟨z, hz, rfl⟩
    revert hz
    cases I.lclosed <;> cases I.uclosed <;> simp only [ite_true, ite_false,
      Bool.false_eq_true] <;> grind

/-- Translating a box gives a box. -/
theorem Box.translate {d:ℕ} (B: Box d) (x: EuclideanSpace' d) :
    ∃ B' : Box d, (B':Set (EuclideanSpace' d)) = (B:Set (EuclideanSpace' d)) + {x} := by
  let I' : Fin d → BoundedInterval := fun i ↦
    BoundedInterval.mk' ((B.side i).a + x i) ((B.side i).b + x i)
      (B.side i).lclosed (B.side i).uclosed
  have hI' (i : Fin d) : (I' i : Set ℝ) = ((B.side i : Set ℝ)) + {x i} :=
    BoundedInterval.translate (B.side i) (x i)
  refine ⟨⟨I'⟩, ?_⟩
  ext y
  simp only [Box.mem_toSet]
  constructor
  · intro hy
    apply Set.mem_add.mpr
    refine ⟨.toLp 2 (fun i ↦ y i - x i), ?_, x, rfl, by apply PiLp.ext; intro i; simp⟩
    simp only [Box.mem_toSet]; intro i
    have : y i ∈ (I' i : Set ℝ) := hy i
    rw [hI' i] at this
    obtain ⟨a, ha, b, rfl, hab⟩ := this
    convert ha using 1; linarith
  · intro hy
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hy
    rw [Set.mem_singleton_iff.mp hb] at hab
    simp only [Box.mem_toSet] at ha
    intro i
    rw [hI' i]
    exact Set.mem_add.mpr ⟨a i, ha i, x i, rfl,
      by have := congr_fun (congrArg WithLp.ofLp hab) i; simpa using this⟩

/-- Exercise 1.1.1 (Boolean closure): Translation of an elementary set is elementary. -/
theorem IsElementary.translate {d:ℕ} {E: Set (EuclideanSpace' d)}
  (hE: IsElementary E) (x: EuclideanSpace' d) : IsElementary (E + {x}) := by
  classical
  obtain ⟨S, rfl⟩ := hE
  choose f hf using fun B : Box d ↦ Box.translate B x
  refine ⟨S.image f, ?_⟩
  ext y
  simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
  constructor
  · intro hy
    obtain ⟨z, hz, w, hw, hzw⟩ := Set.mem_add.mp hy
    rw [Set.mem_singleton_iff.mp hw] at hzw
    obtain ⟨B, hB, hzB⟩ : ∃ B ∈ S, z ∈ (B:Set (EuclideanSpace' d)) := by simpa using hz
    refine ⟨f B, ⟨B, hB, rfl⟩, ?_⟩
    rw [hf B, ← hzw]
    exact Set.mem_add.mpr ⟨z, hzB, x, rfl, rfl⟩
  · rintro ⟨D, ⟨B, hB, rfl⟩, hyD⟩
    rw [hf B] at hyD
    obtain ⟨z, hzB, w, hw, hzw⟩ := Set.mem_add.mp hyD
    rw [Set.mem_singleton_iff.mp hw] at hzw
    exact Set.mem_add.mpr ⟨z, by simpa using Set.mem_biUnion hB hzB, x, rfl, hzw⟩

/-- A sublemma for proving Lemma 1.1.2(i): Any finset of intervals admits a common
refinement into pairwise disjoint sub-intervals. -/
theorem BoundedInterval.partition (S: Finset BoundedInterval) : ∃ T: Finset BoundedInterval, (T : Set _).PairwiseDisjoint BoundedInterval.toSet ∧ ∀ I ∈ S, ∃ U : Set T, I = ⋃ J ∈ U, J.val.toSet := by
  let endpoints : Finset ℝ := S.image BoundedInterval.a ∪ S.image BoundedInterval.b
  have ha_mem {I:BoundedInterval} (hI: I ∈ S) : I.a ∈ endpoints := by grind
  have hb_mem {I:BoundedInterval} (hI: I ∈ S) : I.b ∈ endpoints := by grind
  let k := endpoints.card
  let sorted : Fin k ≃o endpoints := endpoints.orderIsoOfFin (by rfl)
  let a : ℕ → ℝ := fun n ↦ if h:n < k then sorted ⟨n,h⟩ else 0  -- 0 is a junk value
  let T := Finset.univ.image (fun x:endpoints ↦ Icc x x)
    ∪ (Finset.range (k-1)).image (fun n ↦ Ioo (a n) (a (n+1)))
  refine' ⟨T,_,_⟩
  . rw [Set.pairwiseDisjoint_iff]
    intro I hI J hJ hIJ
    have := hIJ.some_mem
    simp_all [T]
    obtain ⟨ x, hx, rfl ⟩ | ⟨ n, hn, rfl ⟩ := hI
      <;> obtain ⟨ y, hy, rfl ⟩ | ⟨ m, hm, rfl ⟩ := hJ
      <;> simp at this
    . rw [show x=y by grind]
    . rw [this.1] at this
      set n := sorted.symm ⟨ x, hx ⟩
      have hax : x = sorted n := by simp [n]
      obtain ⟨ n, hn ⟩ := n
      simp [a, show m < k by omega, show m+1 < k by omega, hax] at this
      omega
    . rw [this.2] at this
      set m := sorted.symm ⟨ y, hy ⟩
      have hay : y = sorted m := by simp [m]
      obtain ⟨ m, hm ⟩ := m
      simp [a, show n < k by omega, show n+1 < k by omega, hay] at this
      omega
    have h1 : a n < a (m+1) := this.1.1.trans this.2.2
    have h2 : a m < a (n+1) := this.2.1.trans this.1.2
    simp [a, show n < k by omega, show n+1 < k by omega,
          show m < k by omega, show m+1 < k by omega] at h1 h2
    rw [show n=m by omega]
  intro I hI
  use {J | J.val ⊆ I }
  ext x; simp; constructor
  . intro hx
    by_cases hend : x ∈ endpoints
    . use Icc x x; simp [T, hx, hend]
    let n := sorted.symm ⟨ I.a, ha_mem hI ⟩
    let m := sorted.symm ⟨ I.b, hb_mem hI ⟩
    have hnI : I.a = sorted n := by simp [n]
    have hmI : I.b = sorted m := by simp [m]
    obtain ⟨ m, hm ⟩ := m; obtain ⟨ n, hn ⟩ := n
    apply I.subset_Icc at hx
    simp [hnI, hmI] at hx
    obtain ⟨ hx1, hx2 ⟩ := hx
    have H : ∃ m, x ≤ a m := by use m; grind
    let r := Nat.find H
    have hrm : r ≤ m := by convert Nat.find_min' H _; grind
    have hr : r < k := by linarith
    have hxr : x ≤ sorted ⟨ r, hr ⟩ := by convert Nat.find_spec H; grind
    have hnr : n < r := by
      by_contra!
      replace : (sorted ⟨r, hr⟩).val ≤ (sorted ⟨n, hn⟩).val := by
        simp only [Subtype.coe_le_coe]
        apply sorted.monotone; simpa
      simp [show x = sorted ⟨ n, hn ⟩ by order] at hend
    refine' ⟨ Ioo (sorted ⟨ r-1, by omega ⟩) (sorted ⟨ r, hr ⟩), _ , _, _ ⟩
    . apply Set.Subset.trans _ I.Ioo_subset
      simp [hnI, hmI]
      apply Set.Ioo_subset_Ioo <;> simp [Subtype.coe_le_coe] <;> omega
    . simp [T]; refine' ⟨ r-1, by omega, _ ⟩
      simp [a, show r-1 < k by omega, show r < k by omega, show r-1+1=r by omega]
    simp
    have h1 : x ≠ sorted ⟨ r, hr ⟩ := by by_contra!; simp [this] at hend
    have h3 : sorted ⟨ r-1, by omega ⟩ < x := by
      by_contra!
      convert Nat.find_min H (show r-1 < r by omega) _
      simp [a, show r-1 < k by omega, this]
    exact ⟨h3, by order⟩
  rintro ⟨a, ha_sub, _, ha_mem⟩; exact ha_sub ha_mem

/-- Lemma 1.1.2(i): Any finset of boxes admits a common refinement into pairwise disjoint sub-boxes. -/
theorem Box.partition {d:ℕ} (S: Finset (Box d)) : ∃ T: Finset (Box d), (T : Set (Box d)).PairwiseDisjoint Box.toSet ∧ ∀ I ∈ S, ∃ U : Set T, I = ⋃ J ∈ U, J.val.toSet := by
  choose T hTdisj hT using BoundedInterval.partition
  let J : Fin d → Finset BoundedInterval := fun i ↦ T (S.image (fun B ↦ B.side i))
  have hJdisj (i:Fin d) : (J i : Set _).PairwiseDisjoint BoundedInterval.toSet :=
    hTdisj (S.image (fun B ↦ B.side i))
  have hJ (i:Fin d) {B: Box d} (hB: B ∈ S) : ∃ U : Set (J i), B.side i = ⋃ K ∈ U, K.val.toSet := by
    apply hT (S.image (fun B ↦ B.side i)) (B.side i); simp; use B
  classical
  refine' ⟨ (Finset.univ.pi J).image (fun I ↦ ⟨ fun i ↦ I i (by simp) ⟩ ) , _, _ ⟩
  . rw [Set.pairwiseDisjoint_iff]
    intro B₁ hB₁ B₂ hB₂ hB₁B₂; simp at hB₁ hB₂
    obtain ⟨ J₁, hJ₁, rfl ⟩ := hB₁
    obtain ⟨ J₂, hJ₂, rfl ⟩ := hB₂
    ext i; simp
    have := hB₁B₂.some_mem
    simp at this
    obtain ⟨ h₁, h₂ ⟩ := this
    specialize hJdisj i; rw [Set.pairwiseDisjoint_iff] at hJdisj
    apply_rules [hJdisj, Set.nonempty_of_mem (x := (hB₁B₂.some i))]
    grind
  intro B hB
  choose U hU using hJ
  use {B' | ∀ i, ∃ hi : B'.val.side i ∈ J i, ⟨ _, hi ⟩ ∈ U i hB}
  ext x; simp only [Box.mem_toSet, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]
  constructor
  . intro h
    have h' : ∀ i, x i ∈ ⋃ K ∈ U i hB, (K:BoundedInterval).toSet := by
      intro i; rw [← hU i hB]; exact h i
    simp only [Set.mem_iUnion] at h'
    choose I hI₁ hI₂ using h'
    refine' ⟨ ⟨ fun i ↦ (I i).1 ⟩, ?_, fun i ↦ ⟨(I i).2, hI₁ i⟩, fun i ↦ hI₂ i ⟩
    · exact Finset.mem_image.mpr ⟨fun i _ ↦ I i, Finset.mem_pi.mpr (fun i _ ↦ by simp), by ext i; simp⟩
  rintro ⟨ B', h1, h2, h3 ⟩ i
  rw [hU i hB]; simp only [Set.mem_iUnion]
  obtain ⟨hi, hU'⟩ := h2 i
  exact ⟨⟨B'.side i, hi⟩, hU', h3 i⟩

/-- Every elementary set can be partitioned into pairwise disjoint boxes. -/
theorem IsElementary.partition {d:ℕ} {E: Set (EuclideanSpace' d)}
(hE: IsElementary E) : ∃ T: Finset (Box d), (T : Set (Box d)).PairwiseDisjoint Box.toSet ∧ E = ⋃ J ∈ T, J.toSet := by
  obtain ⟨ S, rfl ⟩ := hE
  have ⟨ T', hT', hST' ⟩ := Box.partition S
  choose U hU using hST'
  conv => rhs; ext T; rhs; lhs; rhs; ext B; rhs; ext h; rw [hU B h]
  classical
  use T'.filter (fun J ↦ ∃ B, ∃ h:B ∈ S, J ∈ Subtype.val '' (U B h))
  simp; constructor
  . apply hT'.subset; intro _; simp; tauto
  ext; simp; grind

/-- Helper lemma for Lemma 1.1.2(ii): The set of lattice points (multiples of 1/N) in an interval is finite. -/
theorem BoundedInterval.sample_finite (I : BoundedInterval) {N:ℕ} (hN: N ≠ 0):
  Finite ↥(I.toSet ∩ (Set.range (fun n:ℤ ↦ (N:ℝ)⁻¹*n))) := by
  rw [Set.finite_coe_iff]
  apply Set.Finite.subset _ (Set.inter_subset_inter_left _ (BoundedInterval.subset_Icc I))
  suffices Set.Finite (Set.Icc I.a I.b ∩ Set.range (fun n:ℤ ↦ (N:ℝ)⁻¹*n)) by exact this
  have : Set.Icc I.a I.b ∩ Set.range (fun n:ℤ ↦ (N:ℝ)⁻¹*n) ⊆
         (fun n:ℤ ↦ (N:ℝ)⁻¹*n) '' (Finset.Icc ⌈(N:ℝ) * I.a⌉ ⌊(N:ℝ) * I.b⌋:Set ℤ) := by
    intro x ⟨hx_in_Icc, n, hn⟩
    simp at hn; subst hn
    refine ⟨n, ?_, rfl⟩
    simp only [Finset.mem_coe]
    rw [Finset.mem_Icc]
    constructor
    · have : I.a ≤ (N:ℝ)⁻¹ * n := hx_in_Icc.1
      have hN_pos : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have : (N:ℝ) * I.a ≤ n := by
        calc (N:ℝ) * I.a ≤ (N:ℝ) * ((N:ℝ)⁻¹ * n) := by nlinarith
             _ = n := by field_simp
      exact Int.ceil_le.mpr this
    · have : (N:ℝ)⁻¹ * n ≤ I.b := hx_in_Icc.2
      have hN_pos : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have : n ≤ (N:ℝ) * I.b := by
        calc n = (N:ℝ) * ((N:ℝ)⁻¹ * n) := by field_simp
             _ ≤ (N:ℝ) * I.b := by nlinarith
      exact Int.le_floor.mpr this
  exact Set.Finite.subset ((Finset.finite_toSet _).image _) this

/-- Exercise for Lemma 1.1.2(ii): Interval length equals the limit of lattice point counts scaled by 1/N. -/
theorem BoundedInterval.length_eq (I : BoundedInterval) :
  Filter.atTop.Tendsto (fun N:ℕ ↦ (N:ℝ)⁻¹ * Nat.card ↥(I.toSet ∩ (Set.range (fun n:ℤ ↦ (N:ℝ)⁻¹*n))))
  (nhds |I|ₗ) := by
  -- [Exercise solution]
  have h_upper : ∀ N : ℕ, 1 ≤ N →
      (N:ℝ)⁻¹ * Nat.card ↥(I.toSet ∩ (Set.range (fun n:ℤ ↦ (N:ℝ)⁻¹*n))) ≤ |I|ₗ + (N:ℝ)⁻¹ := by
    intro N hN
    have hN_ne : N ≠ 0 := by omega
    have hN_pos : (0:ℝ) < N := Nat.cast_pos.mpr hN
    let f : ℤ → ℝ := fun n ↦ (N:ℝ)⁻¹ * n
    let A := Finset.Icc ⌈(N:ℝ) * I.a⌉ ⌊(N:ℝ) * I.b⌋
    have h_sub : I.toSet ∩ Set.range f ⊆ f '' (A : Set ℤ) := by
      intro x ⟨hxI, n, hn⟩
      have hx_Icc : x ∈ Set.Icc I.a I.b := by
        have hx' : x ∈ (Icc I.a I.b : Set ℝ) :=
          (BoundedInterval.subset_iff I (Icc I.a I.b)).mp (BoundedInterval.subset_Icc I) hxI
        simpa [BoundedInterval.set_Icc] using hx'
      simp only [f] at hn
      subst hn
      refine ⟨n, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_Icc]
      constructor
      · refine Int.ceil_le.mpr ?_
        calc (N:ℝ) * I.a ≤ (N:ℝ) * ((N:ℝ)⁻¹ * n) := by nlinarith [hx_Icc.1]
          _ = n := by field_simp
      · refine Int.le_floor.mpr ?_
        calc (n:ℝ) = (N:ℝ) * ((N:ℝ)⁻¹ * n) := by field_simp
          _ ≤ (N:ℝ) * I.b := by nlinarith [hx_Icc.2]
    have h_card_le : Nat.card ↥(I.toSet ∩ Set.range f) ≤ A.card := by
      have hfin : (f '' (A : Set ℤ)).Finite := (Finset.finite_toSet A).image f
      calc Nat.card ↥(I.toSet ∩ Set.range f)
          ≤ Nat.card ↥(f '' (A : Set ℤ)) := Nat.card_mono hfin h_sub
        _ ≤ Nat.card ↥(A : Set ℤ) := Nat.card_image_le (Finset.finite_toSet A)
        _ = A.card := by simp
    have hA_bound : (A.card : ℝ) ≤ (N:ℝ) * |I|ₗ + 1 := by
      by_cases hle : ⌈(N:ℝ) * I.a⌉ ≤ ⌊(N:ℝ) * I.b⌋
      · have hA_eq : A.card = (⌊(N:ℝ) * I.b⌋ + 1 - ⌈(N:ℝ) * I.a⌉).toNat := Int.card_Icc _ _
        have hA_nonneg : 0 ≤ ⌊(N:ℝ) * I.b⌋ + 1 - ⌈(N:ℝ) * I.a⌉ := by omega
        have hA_cast : (A.card : ℝ) = ((⌊(N:ℝ) * I.b⌋ + 1 - ⌈(N:ℝ) * I.a⌉ : ℤ) : ℝ) := by
          rw [hA_eq]
          exact_mod_cast Int.toNat_of_nonneg hA_nonneg
        rw [hA_cast]
        push_cast
        have h1 : (⌊(N:ℝ) * I.b⌋ : ℝ) ≤ (N:ℝ) * I.b := Int.floor_le _
        have h2 : (N:ℝ) * I.a ≤ (⌈(N:ℝ) * I.a⌉ : ℝ) := Int.le_ceil _
        have h3 : I.b - I.a ≤ |I|ₗ := le_max_left _ _
        nlinarith
      · have hA_empty : A = ∅ := Finset.Icc_eq_empty hle
        rw [hA_empty, Finset.card_empty, Nat.cast_zero]
        have hlen := BoundedInterval.length_nonneg I
        nlinarith
    have h_card_real : (Nat.card ↥(I.toSet ∩ Set.range f) : ℝ) ≤ (N:ℝ) * |I|ₗ + 1 :=
      le_trans (Nat.cast_le.mpr h_card_le) hA_bound
    calc (N:ℝ)⁻¹ * (Nat.card ↥(I.toSet ∩ Set.range f) : ℝ)
        ≤ (N:ℝ)⁻¹ * ((N:ℝ) * |I|ₗ + 1) := by gcongr
      _ = |I|ₗ + (N:ℝ)⁻¹ := by field_simp
  have h_lower : ∀ N : ℕ, 1 ≤ N →
      |I|ₗ - (N:ℝ)⁻¹ ≤ (N:ℝ)⁻¹ * Nat.card ↥(I.toSet ∩ (Set.range (fun n:ℤ ↦ (N:ℝ)⁻¹*n))) := by
    intro N hN
    have hN_ne : N ≠ 0 := by omega
    have hN_pos : (0:ℝ) < N := Nat.cast_pos.mpr hN
    by_cases h_le : I.b ≤ I.a
    · have hlen : |I|ₗ = 0 := max_eq_right (sub_nonpos.mpr h_le)
      rw [hlen]
      have h_nonneg : 0 ≤ (N:ℝ)⁻¹ * Nat.card ↥(I.toSet ∩ Set.range (fun n:ℤ ↦ (N:ℝ)⁻¹*n)) := by
        positivity
      linarith [inv_nonneg.mpr hN_pos.le]
    · push Not at h_le
      have hlen : |I|ₗ = I.b - I.a := max_eq_left (sub_nonneg.mpr h_le.le)
      let f : ℤ → ℝ := fun n ↦ (N:ℝ)⁻¹ * n
      have hf_inj : Function.Injective f := by
        intro m n hmn
        have hmn' : (N:ℝ)⁻¹ * (m : ℝ) = (N:ℝ)⁻¹ * (n : ℝ) := hmn
        have hinv_ne : (N:ℝ)⁻¹ ≠ 0 := inv_ne_zero hN_pos.ne'
        exact Int.cast_injective (mul_left_cancel₀ hinv_ne hmn')
      let B := Finset.Icc (⌊(N:ℝ) * I.a⌋ + 1) (⌈(N:ℝ) * I.b⌉ - 1)
      have h_sub : f '' (B : Set ℤ) ⊆ I.toSet ∩ Set.range f := by
        rintro x ⟨n, hn, rfl⟩
        rw [Finset.mem_coe, Finset.mem_Icc] at hn
        refine ⟨?_, ⟨n, rfl⟩⟩
        apply (BoundedInterval.subset_iff (Ioo I.a I.b) I).mp (BoundedInterval.Ioo_subset I)
        rw [BoundedInterval.set_Ioo, Set.mem_Ioo]
        have ha1 : (N:ℝ) * I.a < (⌊(N:ℝ) * I.a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have ha2 : (⌊(N:ℝ) * I.a⌋ : ℝ) + 1 ≤ n := by exact_mod_cast hn.1
        have hb1 : (n : ℝ) ≤ (⌈(N:ℝ) * I.b⌉ : ℝ) - 1 := by exact_mod_cast hn.2
        have hb2 : (⌈(N:ℝ) * I.b⌉ : ℝ) - 1 < (N:ℝ) * I.b := by
          linarith [Int.ceil_lt_add_one ((N:ℝ) * I.b)]
        constructor
        · calc I.a = (N:ℝ)⁻¹ * ((N:ℝ) * I.a) := by field_simp
            _ < (N:ℝ)⁻¹ * n := by gcongr; linarith
        · calc (N:ℝ)⁻¹ * n < (N:ℝ)⁻¹ * ((N:ℝ) * I.b) := by gcongr; linarith
            _ = I.b := by field_simp
      have h_le_card : B.card ≤ Nat.card ↥(I.toSet ∩ Set.range f) := by
        have hfin : (I.toSet ∩ Set.range f).Finite :=
          Set.finite_coe_iff.mp (I.sample_finite hN_ne)
        calc B.card
            = Nat.card ↥(B : Set ℤ) := by simp
          _ = Nat.card ↥(f '' (B : Set ℤ)) := (Nat.card_image_of_injective hf_inj _).symm
          _ ≤ Nat.card ↥(I.toSet ∩ Set.range f) := Nat.card_mono hfin h_sub
      have hB_bound : (N:ℝ) * |I|ₗ - 1 ≤ (B.card : ℝ) := by
        rw [hlen]
        by_cases hle' : ⌊(N:ℝ) * I.a⌋ + 1 ≤ ⌈(N:ℝ) * I.b⌉ - 1
        · have hB_eq : B.card = ((⌈(N:ℝ) * I.b⌉ - 1) + 1 - (⌊(N:ℝ) * I.a⌋ + 1)).toNat :=
            Int.card_Icc _ _
          have hB_nonneg : 0 ≤ (⌈(N:ℝ) * I.b⌉ - 1) + 1 - (⌊(N:ℝ) * I.a⌋ + 1) := by omega
          have hB_cast : (B.card : ℝ) =
              (((⌈(N:ℝ) * I.b⌉ - 1) + 1 - (⌊(N:ℝ) * I.a⌋ + 1) : ℤ) : ℝ) := by
            rw [hB_eq]
            exact_mod_cast Int.toNat_of_nonneg hB_nonneg
          rw [hB_cast]
          push_cast
          have h1 : (N:ℝ) * I.b ≤ (⌈(N:ℝ) * I.b⌉ : ℝ) := Int.le_ceil _
          have h2 : (⌊(N:ℝ) * I.a⌋ : ℝ) ≤ (N:ℝ) * I.a := Int.floor_le _
          nlinarith
        · have h_lt : (⌈(N:ℝ) * I.b⌉ - 1) < ⌊(N:ℝ) * I.a⌋ + 1 := not_le.mp hle'
          have h_int : (⌈(N:ℝ) * I.b⌉ : ℝ) - (⌊(N:ℝ) * I.a⌋ : ℝ) - 1 ≤ 0 := by
            have : ⌈(N:ℝ) * I.b⌉ - ⌊(N:ℝ) * I.a⌋ - 1 ≤ 0 := by omega
            exact_mod_cast this
          have h1 : (N:ℝ) * I.b ≤ (⌈(N:ℝ) * I.b⌉ : ℝ) := Int.le_ceil _
          have h2 : (⌊(N:ℝ) * I.a⌋ : ℝ) ≤ (N:ℝ) * I.a := Int.floor_le _
          have h_nonpos : (N:ℝ) * (I.b - I.a) - 1 ≤ 0 := by linarith
          have h_zero : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
          linarith
      have h_card_real : (N:ℝ) * |I|ₗ - 1 ≤ (Nat.card ↥(I.toSet ∩ Set.range f) : ℝ) :=
        le_trans hB_bound (Nat.cast_le.mpr h_le_card)
      calc |I|ₗ - (N:ℝ)⁻¹
          = (N:ℝ)⁻¹ * ((N:ℝ) * |I|ₗ - 1) := by field_simp
        _ ≤ (N:ℝ)⁻¹ * (Nat.card ↥(I.toSet ∩ Set.range f) : ℝ) := by gcongr
  have h_inv : Filter.atTop.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h_tend_low : Filter.atTop.Tendsto (fun N : ℕ ↦ |I|ₗ - (N : ℝ)⁻¹) (nhds |I|ₗ) := by
    simpa using tendsto_const_nhds.sub h_inv
  have h_tend_high : Filter.atTop.Tendsto (fun N : ℕ ↦ |I|ₗ + (N : ℝ)⁻¹) (nhds |I|ₗ) := by
    simpa using tendsto_const_nhds.add h_inv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_tend_low h_tend_high
    (Filter.eventually_atTop.mpr ⟨1, h_lower⟩)
    (Filter.eventually_atTop.mpr ⟨1, h_upper⟩)

/-- Lattice points in a box decompose as a product of lattice points in each interval side. -/
def Box.sample_congr {d:ℕ} (B:Box d) (N:ℕ) :
↥(B.toSet ∩ (Set.range (fun (n:Fin d → ℤ) ↦ .toLp 2 (fun i ↦ (N:ℝ)⁻¹*(n i))))) ≃ ((i : Fin d) → ↑(↑(B.side i) ∩ Set.range fun n:ℤ ↦ (N:ℝ)⁻¹ * ↑n)) := {
    toFun x i := by
      obtain ⟨ x, hx ⟩ := x; refine ⟨ x i, ?_ ⟩
      simp at hx; obtain ⟨hx1, n, hn⟩ := hx
      exact ⟨hx1 i, ⟨n i, by rw [← hn]⟩⟩
    invFun x := by
      refine ⟨ .toLp 2 (fun i ↦ (x i).1), ?_ ⟩
      simp; constructor
      . intro i; exact (x i).2.1
      have h (i:Fin d) : ∃ y:ℤ, (N:ℝ)⁻¹ * y = (x i).1 := by
        obtain ⟨ w, hx ⟩ := (x i).2.2; exact ⟨w, by simpa using hx⟩
      choose y hy using h; use y; ext i; simp [hy i]
    left_inv x := by ext; simp
    right_inv x := by ext; simp
  }

/-- Helper lemma for Lemma 1.1.2(ii): The set of lattice points in a box is finite. -/
theorem Box.sample_finite {d:ℕ} (B: Box d) {N:ℕ} (hN: N ≠ 0):
  Finite ↥(B.toSet ∩ (Set.range (fun (n:Fin d → ℤ) ↦ .toLp 2 (fun i ↦ (N:ℝ)⁻¹*(n i))))) := by
    rw [Equiv.finite_iff (B.sample_congr N)]
    apply @Pi.finite _ _ _ (fun i ↦ (B.side i).sample_finite hN)

/-- Helper lemma for Lemma 1.1.2(ii): Box volume equals the limit of lattice point counts scaled by N^(-d). -/
theorem Box.vol_eq {d:ℕ} (B: Box d):
  Filter.atTop.Tendsto (fun N:ℕ ↦ (N:ℝ)^(-d:ℝ) * Nat.card ↥(B.toSet ∩ (Set.range (fun (n:Fin d → ℤ) ↦ .toLp 2 (fun i ↦ (N:ℝ)⁻¹*(n i))))))
  (nhds |B|ᵥ) := by
  simp [Box.volume]
  have : ∀ i ∈ Finset.univ, Filter.atTop.Tendsto (fun N:ℕ ↦ (N:ℝ)⁻¹ * Nat.card ↥((B.side i).toSet ∩ Set.range ((fun n:ℤ ↦ (N:ℝ)⁻¹*n)))) (nhds |B.side i|ₗ) := fun i _ ↦ (B.side i).length_eq
  convert tendsto_finsetProd Finset.univ this with N
  simp [Finset.prod_mul_distrib]; left
  norm_cast; simp_rw [←Nat.card_coe_set_eq, ←Nat.card_pi]
  apply Nat.card_congr (B.sample_congr N)


/-- Lemma 1.1.2(ii), helper lemma: Sum of volumes equals limit of lattice counts over a disjoint union. -/
theorem Box.sum_vol_eq {d:ℕ} {T: Finset (Box d)}
 (hT: (T : Set (Box d)).PairwiseDisjoint Box.toSet) :
  Filter.atTop.Tendsto (fun N:ℕ ↦ (N:ℝ)^(-d:ℝ) * Nat.card ↥((⋃ B ∈ T, B.toSet) ∩ (Set.range (fun (n:Fin d → ℤ) ↦ .toLp 2 (fun i ↦ (N:ℝ)⁻¹*(n i))))))
  (nhds (∑ B ∈ T, |B|ᵥ)) := by
  apply (tendsto_finsetSum T (fun B _ ↦ B.vol_eq)).congr'
  rw [Filter.EventuallyEq, Filter.eventually_atTop]; use 1; intro N hN
  symm; convert Finset.mul_sum _ _ _
  convert Nat.cast_sum _ _
  rw [←Finset.sum_coe_sort, ←@Nat.card_sigma _ _ _ ?_]
  . exact Nat.card_congr {
      toFun x := by
        obtain ⟨ x, hx ⟩ := x
        simp at hx
        have hB := hx.1.choose_spec
        refine ⟨ ⟨ hx.1.choose, hB.1 ⟩, ⟨ x, ?_⟩ ⟩
        simp_all
      invFun x := by
        obtain ⟨ ⟨ B, hB ⟩, ⟨ x, hx ⟩ ⟩ := x
        refine ⟨ x, ?_ ⟩
        simp_all; aesop
      left_inv x := by grind
      right_inv x := by
        obtain ⟨ ⟨ B, hB ⟩, ⟨ x, hxB⟩ ⟩ := x
        simp at hxB
        have : ∃ B ∈ T, x ∈ B.toSet := by use B; tauto
        have h : this.choose = B := by
          have h := this.choose_spec
          apply hT.elim h.1 hB
          rw [Set.not_disjoint_iff]; grind
        subst h; rfl
    }
  intro ⟨ B, _ ⟩; convert B.sample_finite ?_
  omega

/-- Lemma 1.1.2(ii): Two disjoint partitions of the same set have equal sums of volumes. -/
theorem Box.measure_uniq {d:ℕ} {T₁ T₂: Finset (Box d)}
 (hT₁: (T₁ : Set (Box d)).PairwiseDisjoint Box.toSet)
 (hT₂: (T₂ : Set (Box d)).PairwiseDisjoint Box.toSet)
 (heq: ⋃ B ∈ T₁, B.toSet = ⋃ B ∈ T₂, B.toSet) :
 ∑ B ∈ T₁, |B|ᵥ = ∑ B ∈ T₂, |B|ᵥ := by
  apply tendsto_nhds_unique _ (Box.sum_vol_eq hT₂)
  rw [←heq]
  exact Box.sum_vol_eq hT₁

/-- The elementary measure of a set, defined as the sum of volumes over a disjoint partition. -/
noncomputable abbrev IsElementary.measure {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: IsElementary E) : ℝ
  := ∑ B ∈ hE.partition.choose, |B|ᵥ

/-- The measure equals the sum of volumes for any disjoint box partition of the set. -/
theorem IsElementary.measure_eq {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: IsElementary E)
  {T: Finset (Box d)} (hT: (T : Set (Box d)).PairwiseDisjoint Box.toSet)
  (heq : E = ⋃ B ∈ T, B.toSet):
  hE.measure = ∑ B ∈ T, |B|ᵥ := by
  apply Box.measure_uniq hE.partition.choose_spec.1 hT _
  rw [←heq, ←hE.partition.choose_spec.2]

/-- Helper: An empty bounded interval has length 0. -/
private lemma BoundedInterval.length_eq_zero_of_empty (I : BoundedInterval) (hI : I.toSet = ∅) :
    |I|ₗ = 0 := by
  rw [← Box.volume_of_interval I]
  apply Box.volume_eq_zero_of_empty
  simp [hI]

/-- Helper: If a nonempty interval is contained in another, its endpoints lie within the outer endpoints. -/
private lemma BoundedInterval.endpoints_subset {K I : BoundedInterval}
    (hK : K.toSet.Nonempty) (hsub : K.toSet ⊆ I.toSet) :
    I.a ≤ K.a ∧ K.b ≤ I.b := by
  have hKab : K.a ≤ K.b := K.nonempty_implies_le hK
  constructor
  · by_contra! hlt
    rcases eq_or_lt_of_le hKab with heq | hltK
    · obtain ⟨x, hx⟩ := hK
      have hxK : x ∈ Set.Icc K.a K.b := by
        simpa [BoundedInterval.set_Icc] using
          (BoundedInterval.subset_iff K (Icc K.a K.b)).mp (BoundedInterval.subset_Icc K) hx
      have hxI : x ∈ Set.Icc I.a I.b := by
        simpa [BoundedInterval.set_Icc] using
          (BoundedInterval.subset_iff I (Icc I.a I.b)).mp (BoundedInterval.subset_Icc I) (hsub hx)
      linarith [hxK.1, hxK.2, hxI.1]
    · set x := (K.a + min K.b I.a) / 2 with hx_def
      have h_min : K.a < min K.b I.a := lt_min hltK hlt
      have hxK : x ∈ K.toSet := by
        apply (BoundedInterval.subset_iff (Ioo K.a K.b) K).mp (BoundedInterval.Ioo_subset K)
        rw [BoundedInterval.set_Ioo, Set.mem_Ioo]
        have h1 : K.a < x := by linarith [hx_def, h_min]
        have h2 : x < K.b := by linarith [hx_def, min_le_left K.b I.a, h_min]
        exact ⟨h1, h2⟩
      have hxI : x ∈ Set.Icc I.a I.b := by
        simpa [BoundedInterval.set_Icc] using
          (BoundedInterval.subset_iff I (Icc I.a I.b)).mp (BoundedInterval.subset_Icc I) (hsub hxK)
      linarith [hx_def, min_le_right K.b I.a, hxI.1, hlt]
  · by_contra! hlt
    rcases eq_or_lt_of_le hKab with heq | hltK
    · obtain ⟨x, hx⟩ := hK
      have hxK : x ∈ Set.Icc K.a K.b := by
        simpa [BoundedInterval.set_Icc] using
          (BoundedInterval.subset_iff K (Icc K.a K.b)).mp (BoundedInterval.subset_Icc K) hx
      have hxI : x ∈ Set.Icc I.a I.b := by
        simpa [BoundedInterval.set_Icc] using
          (BoundedInterval.subset_iff I (Icc I.a I.b)).mp (BoundedInterval.subset_Icc I) (hsub hx)
      linarith [hxK.1, hxK.2, hxI.2]
    · set x := (max K.a I.b + K.b) / 2 with hx_def
      have h_max : max K.a I.b < K.b := max_lt hltK hlt
      have hxK : x ∈ K.toSet := by
        apply (BoundedInterval.subset_iff (Ioo K.a K.b) K).mp (BoundedInterval.Ioo_subset K)
        rw [BoundedInterval.set_Ioo, Set.mem_Ioo]
        have h1 : K.a < x := by linarith [hx_def, le_max_left K.a I.b, h_max]
        have h2 : x < K.b := by linarith [hx_def, h_max]
        exact ⟨h1, h2⟩
      have hxI : x ∈ Set.Icc I.a I.b := by
        simpa [BoundedInterval.set_Icc] using
          (BoundedInterval.subset_iff I (Icc I.a I.b)).mp (BoundedInterval.subset_Icc I) (hsub hxK)
      linarith [hx_def, le_max_right K.a I.b, hxI.2, hlt]

/-- Helper: Strong induction step for interval length additivity over nonempty pairwise disjoint partitions. -/
private lemma BoundedInterval.length_eq_sum_of_nonempty_partition :
    ∀ (n : ℕ) (I : BoundedInterval) (U : Finset BoundedInterval),
      U.card = n →
      (∀ K ∈ U, K.toSet.Nonempty) →
      (U : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet →
      (I : Set ℝ) = ⋃ K ∈ U, (K : Set ℝ) →
      |I|ₗ = ∑ K ∈ U, |K|ₗ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I U hcard hne hdisj heq
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · have hI_empty : I.toSet = ∅ := by simpa using heq
      rw [BoundedInterval.length_eq_zero_of_empty I hI_empty, Finset.sum_empty]
    · obtain ⟨K₁, hK₁⟩ := hUne
      obtain ⟨x₁, hx₁⟩ := hne K₁ hK₁
      have hI_ne : I.toSet.Nonempty := ⟨x₁, by rw [heq]; exact Set.mem_biUnion hK₁ hx₁⟩
      have hI_le : I.a ≤ I.b := I.nonempty_implies_le hI_ne
      rcases eq_or_lt_of_le hI_le with hI_eq | hI_lt
      · have hI_len : |I|ₗ = 0 := by simp [BoundedInterval.length, hI_eq]
        have hU_len : ∀ K ∈ U, |K|ₗ = 0 := by
          intro K hK
          have hsub : K.toSet ⊆ I.toSet := by
            rw [heq]; exact Set.subset_biUnion_of_mem hK
          have hK_eq_Icc : K.toSet = (Icc I.a I.a).toSet := by
            ext x
            constructor
            · intro hx
              have hxI : x ∈ Set.Icc I.a I.b := by
                simpa [BoundedInterval.set_Icc] using
                  (BoundedInterval.subset_iff I (Icc I.a I.b)).mp (BoundedInterval.subset_Icc I) (hsub hx)
              rw [BoundedInterval.set_Icc, Set.mem_Icc]
              exact ⟨hxI.1, by linarith [hxI.2, hI_eq]⟩
            · intro hx
              rw [BoundedInterval.set_Icc, Set.mem_Icc] at hx
              have hx_eq : x = I.a := le_antisymm hx.2 hx.1
              obtain ⟨y, hy⟩ := hne K hK
              have hyI : y ∈ Set.Icc I.a I.b := by
                simpa [BoundedInterval.set_Icc] using
                  (BoundedInterval.subset_iff I (Icc I.a I.b)).mp (BoundedInterval.subset_Icc I) (hsub hy)
              have hy_eq : y = I.a := by linarith [hyI.1, hyI.2, hI_eq]
              rwa [hx_eq, ← hy_eq]
          have hIcc_ne : (Icc I.a I.a).toSet.Nonempty := ⟨I.a, by simp [BoundedInterval.set_Icc]⟩
          have hK_eq : K = Icc I.a I.a :=
            BoundedInterval.toSet_injective_of_nonempty (hne K hK) hIcc_ne hK_eq_Icc
          simp [hK_eq, BoundedInterval.length]
        rw [hI_len, Finset.sum_eq_zero hU_len]
      · have h_end : ∀ K ∈ U, I.a ≤ K.a ∧ K.b ≤ I.b := by
          intro K hK
          refine BoundedInterval.endpoints_subset (hne K hK) ?_
          rw [heq]; exact Set.subset_biUnion_of_mem hK
        have hexists : ∃ K₀ ∈ U, K₀.b = I.b ∧ K₀.uclosed = I.uclosed := by
          by_cases hIu : I.uclosed = true
          · have hIb_mem : I.b ∈ I.toSet := by
              rw [BoundedInterval.mem_iff', hIu]
              cases hIl : I.lclosed <;> simp [hI_lt.le, hI_lt]
            rw [heq] at hIb_mem
            simp only [Set.mem_iUnion, exists_prop] at hIb_mem
            obtain ⟨K₀, hK₀, hIb_K₀⟩ := hIb_mem
            have hK₀_end := h_end K₀ hK₀
            have hIb_le : I.b ≤ K₀.b := by
              have hK₀_sub := (BoundedInterval.subset_iff K₀ (Icc K₀.a K₀.b)).mp
                (BoundedInterval.subset_Icc K₀) hIb_K₀
              simpa [BoundedInterval.set_Icc] using hK₀_sub.2
            have hK₀_b : K₀.b = I.b := le_antisymm hK₀_end.2 hIb_le
            have hK₀_u : K₀.uclosed = true := by
              rw [BoundedInterval.mem_iff'] at hIb_K₀
              by_contra hfalse
              simp [hfalse, hK₀_b] at hIb_K₀
            exact ⟨K₀, hK₀, hK₀_b, by rw [hIu, hK₀_u]⟩
          · have hIu_false : I.uclosed = false := Bool.eq_false_iff.mpr hIu
            have hex_b : ∃ K₀ ∈ U, K₀.b = I.b := by
              by_contra! hlt
              have hUne' : U.Nonempty := ⟨K₁, hK₁⟩
              let M := U.sup' hUne' BoundedInterval.b
              have hM_lt : M < I.b :=
                (Finset.sup'_lt_iff hUne').mpr (fun K hK ↦ lt_of_le_of_ne (h_end K hK).2 (hlt K hK))
              set x := (max I.a M + I.b) / 2 with hx_def
              have hmax_lt : max I.a M < I.b := max_lt hI_lt hM_lt
              have hxI : x ∈ I.toSet := by
                apply (BoundedInterval.subset_iff (Ioo I.a I.b) I).mp (BoundedInterval.Ioo_subset I)
                rw [BoundedInterval.set_Ioo, Set.mem_Ioo]
                exact ⟨by linarith [hx_def, le_max_left I.a M, hmax_lt], by linarith [hx_def, hmax_lt]⟩
              rw [heq] at hxI
              simp only [Set.mem_iUnion, exists_prop] at hxI
              obtain ⟨K, hK, hxK⟩ := hxI
              have hx_le : x ≤ K.b := by
                have hxK' := (BoundedInterval.subset_iff K (Icc K.a K.b)).mp
                  (BoundedInterval.subset_Icc K) hxK
                simpa [BoundedInterval.set_Icc] using hxK'.2
              have hK_le_M : K.b ≤ M := Finset.le_sup' BoundedInterval.b hK
              linarith [hx_def, le_max_right I.a M, hmax_lt, hx_le, hK_le_M]
            obtain ⟨K₀, hK₀, hK₀_b⟩ := hex_b
            have hK₀_u : K₀.uclosed = false := by
              by_contra htrue
              have hK₀_utrue : K₀.uclosed = true := Bool.eq_true_of_not_eq_false htrue
              have hK₀_ab : K₀.a ≤ K₀.b := K₀.nonempty_implies_le (hne K₀ hK₀)
              have hIb_K₀ : I.b ∈ K₀.toSet := by
                rw [BoundedInterval.mem_iff', hK₀_utrue, hK₀_b]
                cases hKl : K₀.lclosed
                · simp
                  by_contra hge
                  have hK₀_eq : K₀.a = K₀.b := by linarith
                  obtain ⟨y, hy⟩ := hne K₀ hK₀
                  rw [BoundedInterval.mem_iff', hKl, hK₀_utrue, hK₀_eq] at hy
                  simp at hy
                  linarith [hy.1, hy.2]
                · simp; linarith
              have hIb_I : I.b ∈ I.toSet := by
                rw [heq]; exact Set.mem_biUnion hK₀ hIb_K₀
              rw [BoundedInterval.mem_iff', hIu_false] at hIb_I
              simp at hIb_I
            exact ⟨K₀, hK₀, hK₀_b, by rw [hIu_false, hK₀_u]⟩
        obtain ⟨K₀, hK₀, hK₀_b, hK₀_u⟩ := hexists
        have hK₀_end := h_end K₀ hK₀
        have hIa_le : I.a ≤ K₀.a := hK₀_end.1
        have hK₀_ab : K₀.a ≤ K₀.b := K₀.nonempty_implies_le (hne K₀ hK₀)
        have hKa_le : K₀.a ≤ I.b := hK₀_b ▸ hK₀_ab
        have h_strict_r : K₀.lclosed = false → K₀.a < I.b := by
          intro hKl
          refine lt_of_le_of_ne hKa_le (fun h_eq ↦ ?_)
          obtain ⟨y, hy⟩ := hne K₀ hK₀
          rw [BoundedInterval.mem_iff', hKl, hK₀_b, h_eq] at hy
          simp only [Bool.false_eq_true, reduceIte] at hy
          cases hKu : K₀.uclosed <;> simp [hKu] at hy <;> linarith [hy.1, hy.2]
        let I' := BoundedInterval.mk' I.a K₀.a I.lclosed (!K₀.lclosed)
        have hI'_eq_sdiff : I'.toSet = I.toSet \ K₀.toSet := by
          ext x
          simp only [Set.mem_sdiff, BoundedInterval.mem_iff', I', BoundedInterval.mk'_a,
            BoundedInterval.mk'_b, BoundedInterval.mk'_lclosed, BoundedInterval.mk'_uclosed,
            hK₀_b, hK₀_u]
          have h_ucond : (if !K₀.lclosed = true then x ≤ K₀.a else x < K₀.a) →
              (if I.uclosed = true then x ≤ I.b else x < I.b) := by
            intro hx
            have hx_lt_Ib : x < I.b := by
              cases hKl : K₀.lclosed
              · simp [hKl] at hx
                exact lt_of_le_of_lt hx (h_strict_r hKl)
              · simp [hKl] at hx
                exact lt_of_lt_of_le hx hKa_le
            cases I.uclosed <;> simp [hx_lt_Ib, hx_lt_Ib.le]
          have h_not_k : (if !K₀.lclosed = true then x ≤ K₀.a else x < K₀.a) ↔
              ¬ (if K₀.lclosed = true then K₀.a ≤ x else K₀.a < x) := by
            cases K₀.lclosed <;> simp [not_lt, not_le]
          constructor
          · rintro ⟨hxL, hxR⟩
            refine ⟨⟨hxL, h_ucond hxR⟩, ?_⟩
            intro ⟨hxKL, _⟩
            exact (h_not_k.mp hxR) hxKL
          · rintro ⟨⟨hxL, hxU⟩, hx_notK⟩
            refine ⟨hxL, h_not_k.mpr ?_⟩
            intro hxKL
            exact hx_notK ⟨hxKL, hxU⟩
        have hI'_union : (I' : Set ℝ) = ⋃ K ∈ U.erase K₀, (K : Set ℝ) := by
          rw [hI'_eq_sdiff, heq]
          ext x
          simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_erase, exists_prop]
          constructor
          · rintro ⟨⟨K, hK, hxK⟩, hxK₀⟩
            refine ⟨K, ⟨?_, hK⟩, hxK⟩
            intro h_eq
            subst h_eq
            exact hxK₀ hxK
          · rintro ⟨K, ⟨hne_K, hK⟩, hxK⟩
            refine ⟨⟨K, hK, hxK⟩, ?_⟩
            intro hxK₀
            exact Set.disjoint_left.mp (hdisj hK hK₀ hne_K) hxK hxK₀
        have hcard_lt : (U.erase K₀).card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hK₀
        have hI'_len : |I'|ₗ = ∑ K ∈ U.erase K₀, |K|ₗ :=
          ih (U.erase K₀).card hcard_lt I' (U.erase K₀) rfl
            (fun K hK ↦ hne K (Finset.mem_of_mem_erase hK))
            (hdisj.subset (Finset.erase_subset K₀ U))
            hI'_union
        have hI_len : |I|ₗ = I.b - I.a := max_eq_left (sub_nonneg.mpr hI_lt.le)
        have hI'_len_val : |I'|ₗ = K₀.a - I.a := by
          simp [I', BoundedInterval.length, max_eq_left (sub_nonneg.mpr hIa_le)]
        have hK₀_len_val : |K₀|ₗ = I.b - K₀.a := by
          simp [BoundedInterval.length, hK₀_b, max_eq_left (sub_nonneg.mpr hKa_le)]
        calc |I|ₗ = I.b - I.a := hI_len
          _ = (K₀.a - I.a) + (I.b - K₀.a) := by ring
          _ = |I'|ₗ + |K₀|ₗ := by rw [hI'_len_val, hK₀_len_val]
          _ = |K₀|ₗ + ∑ K ∈ U.erase K₀, |K|ₗ := by rw [hI'_len]; ring
          _ = ∑ K ∈ U, |K|ₗ := Finset.add_sum_erase U (fun K ↦ |K|ₗ) hK₀

/-- The length of a bounded interval equals the sum of lengths of any finite pairwise disjoint partition. -/
private lemma BoundedInterval.length_eq_sum_of_partition (I : BoundedInterval) (U : Finset BoundedInterval)
    (hU : (U : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet)
    (heq : (I : Set ℝ) = ⋃ K ∈ U, (K : Set ℝ)) :
    |I|ₗ = ∑ K ∈ U, |K|ₗ := by
  classical
  let U' := U.filter (fun K ↦ K.toSet.Nonempty)
  have hU'_union : (I : Set ℝ) = ⋃ K ∈ U', (K : Set ℝ) := by
    rw [heq]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, U', exists_prop]
    constructor
    · rintro ⟨K, hK, hx⟩
      exact ⟨K, ⟨hK, ⟨x, hx⟩⟩, hx⟩
    · rintro ⟨K, ⟨hK, _⟩, hx⟩
      exact ⟨K, hK, hx⟩
  have hU'_sum : ∑ K ∈ U, |K|ₗ = ∑ K ∈ U', |K|ₗ := by
    rw [← Finset.sum_filter_add_sum_filter_not U (fun K ↦ K.toSet.Nonempty)]
    have hzero : ∑ K ∈ U.filter (fun K ↦ ¬ K.toSet.Nonempty), |K|ₗ = 0 := by
      apply Finset.sum_eq_zero
      intro K hK
      simp only [Finset.mem_filter] at hK
      exact BoundedInterval.length_eq_zero_of_empty K (Set.not_nonempty_iff_eq_empty.mp hK.2)
    rw [hzero, add_zero]
  rw [hU'_sum]
  exact BoundedInterval.length_eq_sum_of_nonempty_partition U'.card I U' rfl
    (fun K hK ↦ (Finset.mem_filter.mp hK).2)
    (hU.subset (Finset.filter_subset _ U))
    hU'_union

/-- Exercise 1.1.2: give an alternate proof of this proposition by showing that
the two partitions {lean}`T₁`, {lean}`T₂` admit a mutual refinement into boxes arising from
taking Cartesian products of elements from finite collections of disjoint intervals. -/
theorem Box.measure_uniq' {d:ℕ} {T₁ T₂: Finset (Box d)}
 (hT₁: (T₁ : Set (Box d)).PairwiseDisjoint Box.toSet)
 (hT₂: (T₂ : Set (Box d)).PairwiseDisjoint Box.toSet)
 (heq: ⋃ B ∈ T₁, B.toSet = ⋃ B ∈ T₂, B.toSet) :
 ∑ B ∈ T₁, |B|ᵥ = ∑ B ∈ T₂, |B|ᵥ := by
  -- [Exercise solution]
  classical
  let S : Finset (Box d) := T₁ ∪ T₂
  choose T_part hT_disj hT_part using BoundedInterval.partition
  let J : Fin d → Finset BoundedInterval :=
    fun i ↦ T_part (S.image (fun B ↦ B.side i))
  have hJdisj (i : Fin d) : (J i : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet :=
    hT_disj (S.image (fun B ↦ B.side i))
  have hJpart (i : Fin d) {B : Box d} (hB : B ∈ S) :
      ∃ U : Set (J i), (B.side i : Set ℝ) = ⋃ K ∈ U, (K.val : Set ℝ) := by
    apply hT_part (S.image (fun B ↦ B.side i)) (B.side i)
    exact Finset.mem_image.mpr ⟨B, hB, rfl⟩
  let V : Fin d → Box d → Finset BoundedInterval :=
    fun i B ↦ (J i).filter (fun K ↦ (K : Set ℝ) ⊆ (B.side i : Set ℝ))
  have hV_eq {B : Box d} (hB : B ∈ S) (i : Fin d) :
      (B.side i : Set ℝ) = ⋃ K ∈ V i B, (K : Set ℝ) := by
    obtain ⟨U, hU⟩ := hJpart i hB
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, V, exists_prop]
    constructor
    · intro hx
      rw [hU, Set.mem_iUnion₂] at hx
      obtain ⟨K, hKU, hxK⟩ := hx
      refine ⟨K.val, ⟨K.property, ?_⟩, hxK⟩
      rw [hU]
      exact Set.subset_biUnion_of_mem (u := fun K' : J i ↦ (K'.val : Set ℝ)) hKU
    · rintro ⟨K, ⟨_, hsub⟩, hxK⟩
      exact hsub hxK
  let R : Finset (Box d) := (Fintype.piFinset J).image (fun f ↦ ⟨f⟩)
  let R_pos : Finset (Box d) := R.filter (fun C ↦ C.toSet.Nonempty)
  let R_B : Box d → Finset (Box d) := fun B ↦ R_pos.filter (fun C ↦ C.toSet ⊆ B.toSet)
  have hBox_vol {B : Box d} (hB : B ∈ S) : |B|ᵥ = ∑ C ∈ R_B B, |C|ᵥ := by
    have hside_len (i : Fin d) : |B.side i|ₗ = ∑ K ∈ V i B, |K|ₗ :=
      BoundedInterval.length_eq_sum_of_partition (B.side i) (V i B)
        ((hJdisj i).subset (Finset.filter_subset _ (J i))) (hV_eq hB i)
    let R_B_all : Finset (Box d) := (Fintype.piFinset (fun i ↦ V i B)).image (fun f ↦ ⟨f⟩)
    have h_inj : Function.Injective (fun f : (i : Fin d) → BoundedInterval ↦ (⟨f⟩ : Box d)) := by
      intro f₁ f₂ hf
      exact congrArg Box.side hf
    have h_prod_sum : |B|ᵥ = ∑ C ∈ R_B_all, |C|ᵥ := by
      have h_pi_sum :
          ∏ i : Fin d, ∑ K ∈ V i B, |K|ₗ =
            ∑ f ∈ Fintype.piFinset (fun i ↦ V i B), ∏ i : Fin d, |f i|ₗ := by
        rw [Finset.prod_sum Finset.univ (fun i ↦ V i B) (fun _ K ↦ |K|ₗ)]
        refine Finset.sum_bij (fun p _ i ↦ p i (Finset.mem_univ i)) ?_ ?_ ?_ ?_
        · intro p hp
          rw [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_pi.mp hp i (Finset.mem_univ i)
        · intro p₁ _ p₂ _ h
          ext i hi
          exact congrFun h i
        · intro f hf
          refine ⟨fun i _ ↦ f i, Finset.mem_pi.mpr (fun i _ ↦ Fintype.mem_piFinset.mp hf i), rfl⟩
        · intro p _
          exact Finset.prod_attach (Finset.univ : Finset (Fin d)) (fun i ↦ |p i (Finset.mem_univ i)|ₗ)
      calc |B|ᵥ = ∏ i : Fin d, |B.side i|ₗ := rfl
        _ = ∏ i : Fin d, ∑ K ∈ V i B, |K|ₗ := Finset.prod_congr rfl (fun i _ ↦ hside_len i)
        _ = ∑ f ∈ Fintype.piFinset (fun i ↦ V i B), ∏ i : Fin d, |f i|ₗ := h_pi_sum
        _ = ∑ C ∈ R_B_all, |C|ᵥ := by
            rw [Finset.sum_image (fun f _ g _ hfg ↦ h_inj hfg)]
    have hR_B_eq : R_B B = R_B_all.filter (fun C ↦ C.toSet.Nonempty) := by
      ext C
      simp only [Finset.mem_filter, R_B, R_pos, R, R_B_all, Finset.mem_image, Fintype.mem_piFinset, V]
      constructor
      · rintro ⟨⟨⟨f, hfJ, rfl⟩, hCne⟩, hCsub⟩
        refine ⟨⟨f, fun i ↦ ⟨hfJ i, ?_⟩, rfl⟩, hCne⟩
        intro y hy
        obtain ⟨x₀, hx₀⟩ := hCne
        let g : EuclideanSpace' d := .toLp 2 (fun j ↦ if j = i then y else x₀ j)
        have hgC : g ∈ (⟨f⟩ : Box d).toSet := by
          intro j
          by_cases hj : j = i
          · subst hj; simpa [g] using hy
          · simpa [g, hj] using hx₀ j
        have hgB := hCsub hgC i
        simpa [g] using hgB
      · rintro ⟨⟨f, hfV, rfl⟩, hCne⟩
        refine ⟨⟨⟨f, fun i ↦ (hfV i).1, rfl⟩, hCne⟩, ?_⟩
        intro x hx i
        exact (hfV i).2 (hx i)
    rw [h_prod_sum, hR_B_eq, ← Finset.sum_filter_add_sum_filter_not R_B_all (fun C ↦ C.toSet.Nonempty)]
    have hzero : ∑ C ∈ R_B_all.filter (fun C ↦ ¬ C.toSet.Nonempty), |C|ᵥ = 0 := by
      apply Finset.sum_eq_zero
      intro C hC
      simp only [Finset.mem_filter] at hC
      exact Box.volume_eq_zero_of_empty C (Set.not_nonempty_iff_eq_empty.mp hC.2)
    rw [hzero, add_zero]
  have hsum_eq (T : Finset (Box d)) (hT_sub : T ⊆ S)
      (hT_disj : (T : Set (Box d)).PairwiseDisjoint Box.toSet) :
      ∑ B ∈ T, |B|ᵥ = ∑ C ∈ T.biUnion R_B, |C|ᵥ := by
    have hdisj_RB : (T : Set (Box d)).PairwiseDisjoint R_B := by
      intro B₁ hB₁ B₂ hB₂ hne
      change Disjoint (R_B B₁) (R_B B₂)
      rw [Finset.disjoint_left]
      intro C hC₁ hC₂
      have hC_ne : C.toSet.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hC₁).1).2
      have hsub₁ : C.toSet ⊆ B₁.toSet := (Finset.mem_filter.mp hC₁).2
      have hsub₂ : C.toSet ⊆ B₂.toSet := (Finset.mem_filter.mp hC₂).2
      obtain ⟨x, hx⟩ := hC_ne
      exact Set.disjoint_left.mp (hT_disj hB₁ hB₂ hne) (hsub₁ hx) (hsub₂ hx)
    calc ∑ B ∈ T, |B|ᵥ
        = ∑ B ∈ T, ∑ C ∈ R_B B, |C|ᵥ := Finset.sum_congr rfl (fun B hB ↦ hBox_vol (hT_sub hB))
      _ = ∑ C ∈ T.biUnion R_B, |C|ᵥ := (Finset.sum_biUnion hdisj_RB).symm
  have h_biUnion_eq : T₁.biUnion R_B = T₂.biUnion R_B := by
    have h_one_way : ∀ (U₁ U₂ : Finset (Box d)), U₁ ⊆ S → U₂ ⊆ S →
        (⋃ B ∈ U₁, B.toSet = ⋃ B ∈ U₂, B.toSet) →
        U₁.biUnion R_B ⊆ U₂.biUnion R_B := by
      intro U₁ U₂ _ hU₂ hUeq C hC
      rw [Finset.mem_biUnion] at hC ⊢
      obtain ⟨B₁, hB₁, hC₁⟩ := hC
      have hC_pos : C ∈ R_pos := (Finset.mem_filter.mp hC₁).1
      have hC_sub₁ : C.toSet ⊆ B₁.toSet := (Finset.mem_filter.mp hC₁).2
      have hC_ne : C.toSet.Nonempty := (Finset.mem_filter.mp hC_pos).2
      obtain ⟨x, hx⟩ := hC_ne
      have hx_U₂ : x ∈ ⋃ B ∈ U₂, B.toSet := by
        rw [← hUeq]
        exact Set.mem_biUnion hB₁ (hC_sub₁ hx)
      rw [Set.mem_iUnion₂] at hx_U₂
      obtain ⟨B₂, hB₂, hxB₂⟩ := hx_U₂
      refine ⟨B₂, hB₂, Finset.mem_filter.mpr ⟨hC_pos, ?_⟩⟩
      obtain ⟨f, hfJ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC_pos).1
      intro y hy i
      have hx_V : x i ∈ ⋃ K ∈ V i B₂, (K : Set ℝ) := by
        rw [← hV_eq (hU₂ hB₂) i]
        exact hxB₂ i
      rw [Set.mem_iUnion₂] at hx_V
      obtain ⟨K, hKV, hxK⟩ := hx_V
      have hKJ : K ∈ J i := (Finset.mem_filter.mp hKV).1
      have hfK : f i = K := by
        by_contra hne_fK
        exact Set.disjoint_left.mp (hJdisj i ((Fintype.mem_piFinset.mp hfJ) i) hKJ hne_fK) (hx i) hxK
      have hyi : y i ∈ (f i : Set ℝ) := hy i
      rw [hfK] at hyi
      exact (Finset.mem_filter.mp hKV).2 hyi
    exact Finset.Subset.antisymm
      (h_one_way T₁ T₂ Finset.subset_union_left Finset.subset_union_right heq)
      (h_one_way T₂ T₁ Finset.subset_union_right Finset.subset_union_left heq.symm)
  rw [hsum_eq T₁ Finset.subset_union_left hT₁,
      hsum_eq T₂ Finset.subset_union_right hT₂,
      h_biUnion_eq]

/-- Example: the measure of (1,2) ∪ \[3,6\] is 1 + 3 = 4. -/
example :
  let E : Set (EuclideanSpace' 1) := Real.equiv_EuclideanSpace' '' ((Set.Ioo 1 2) ∪ (Set.Icc 3 6))
  ∃ hE : IsElementary E, hE.measure = 4 := by
  extract_lets E
  classical
  let T : Finset (Box 1) := {(BoundedInterval.Ioo 1 2:Box 1), (BoundedInterval.Icc 3 6:Box 1)}
  have hET : E = ⋃ B ∈ T, B.toSet := by
    simp [E, T, Set.image_union]
  let hE : IsElementary E := ⟨ T, hET⟩
  use hE
  rw [hE.measure_eq _ hET]
  . rw [Finset.sum_pair]
    . norm_num
    by_contra!; simp [-Box.mk.injEq] at this
  rw [Set.pairwiseDisjoint_iff]
  simp [T]; constructor <;> intro ⟨ x, hx ⟩ <;> grind

/-- Elementary measure is always non-negative. -/
lemma IsElementary.measure_nonneg {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: IsElementary E) :
  0 ≤ hE.measure := by
  -- Strategy:
  -- 1. Unfold measure: hE.measure = ∑ B ∈ partition, |B|ᵥ
  -- 2. Show each |B|ᵥ ≥ 0: volume is product of lengths, each length = max(...) ≥ 0
  -- 3. Apply Finset.sum_nonneg: sum of non-negative terms is non-negative
  -- Step 1: Unfold measure definition
  rw [IsElementary.measure]
  -- Step 2: Show each |B|ᵥ ≥ 0 for B in the partition
  have hvol_nonneg : ∀ B ∈ hE.partition.choose, 0 ≤ |B|ᵥ := by
    intro B hB
    -- Volume is product of lengths
    rw [Box.volume]
    apply Finset.prod_nonneg
    intro i _
    -- Each length = max(...) ≥ 0
    rw [BoundedInterval.length]
    exact le_max_right _ _
  -- Step 3: Apply Finset.sum_nonneg with the fact from step 2
  exact Finset.sum_nonneg hvol_nonneg

/-- Measure is additive on disjoint elementary sets: μ(E ∪ F) = μ(E) + μ(F). -/
lemma IsElementary.measure_of_disjUnion {d:ℕ} {E F: Set (EuclideanSpace' d)}
(hE: IsElementary E) (hF: IsElementary F) (hdisj: Disjoint E F):
  (hE.union hF).measure = hE.measure + hF.measure := by
  -- Strategy:
  -- 1. Get partitions: T_E = hE.partition.choose, T_F = hF.partition.choose
  -- 2. Show T_E ∪ T_F is pairwise disjoint
  -- 3. Show E ∪ F = ⋃ B ∈ T_E ∪ T_F, B.toSet using partition properties
  -- 4. Use IsElementary.measure_eq to show (hE.union hF).measure = ∑ B ∈ T_E ∪ T_F, |B|ᵥ
  -- 5. Use Finset.sum_union to split: ∑ B ∈ T_E ∪ T_F, |B|ᵥ = ∑ B ∈ T_E, |B|ᵥ + ∑ B ∈ T_F, |B|ᵥ
  -- 6. Apply IsElementary.measure_eq to show hE.measure = ∑ B ∈ T_E, |B|ᵥ and hF.measure = ∑ B ∈ T_F, |B|ᵥ
  classical -- for axiom of choice
  -- Step 1: Get partitions
  set T_E := hE.partition.choose
  set T_F := hF.partition.choose
  have hT_E_disj : (T_E : Set (Box d)).PairwiseDisjoint Box.toSet := hE.partition.choose_spec.1
  have hT_F_disj : (T_F : Set (Box d)).PairwiseDisjoint Box.toSet := hF.partition.choose_spec.1
  have hE_eq : E = ⋃ B ∈ T_E, B.toSet := hE.partition.choose_spec.2
  have hF_eq : F = ⋃ B ∈ T_F, B.toSet := hF.partition.choose_spec.2
  -- Step 2: Show T_E ∪ T_F is pairwise disjoint
  have hT_union_disj : ((T_E ∪ T_F : Finset (Box d)) : Set (Box d)).PairwiseDisjoint Box.toSet := by
    rw [Set.pairwiseDisjoint_iff]
    intro B₁ hB₁ B₂ hB₂ hB₁B₂
    simp at hB₁ hB₂
    -- Helper: boxes from different partitions can't intersect (E and F are disjoint)
    have h_cross_disj : ∀ B_E ∈ T_E, ∀ B_F ∈ T_F, (B_E.toSet ∩ B_F.toSet).Nonempty → False := by
      intro B_E hB_E B_F hB_F h_intersect
      obtain ⟨x, hx₁, hx₂⟩ := h_intersect
      have : x ∈ E ∩ F := by
        constructor
        · rw [hE_eq]
          exact Set.mem_biUnion hB_E hx₁
        · rw [hF_eq]
          exact Set.mem_biUnion hB_F hx₂
      rw [Set.disjoint_iff] at hdisj
      exact Set.notMem_empty x (hdisj this)
    -- Case analysis on which partitions the boxes belong to
    obtain (hB₁_E | hB₁_F) := hB₁ <;> obtain (hB₂_E | hB₂_F) := hB₂
    · -- Both in T_E: use hT_E_disj
      rw [Set.pairwiseDisjoint_iff] at hT_E_disj
      exact hT_E_disj hB₁_E hB₂_E hB₁B₂
    · -- B₁ in T_E, B₂ in T_F: contradiction via h_cross_disj
      exact False.elim (h_cross_disj B₁ hB₁_E B₂ hB₂_F hB₁B₂)
    · -- B₁ in T_F, B₂ in T_E: contradiction via h_cross_disj (symmetric case)
      exact False.elim (h_cross_disj B₂ hB₂_E B₁ hB₁_F (Set.inter_comm B₁.toSet B₂.toSet ▸ hB₁B₂))
    · -- Both in T_F: use hT_F_disj
      rw [Set.pairwiseDisjoint_iff] at hT_F_disj
      exact hT_F_disj hB₁_F hB₂_F hB₁B₂
  -- Step 3: Show E ∪ F = ⋃ B ∈ T_E ∪ T_F, B.toSet
  have h_union_eq : E ∪ F = ⋃ B ∈ T_E ∪ T_F, B.toSet := by
    rw [hE_eq, hF_eq]
    ext x
    simp [Set.mem_union, Finset.mem_union]
    constructor
    · rintro (⟨B, hB, hx⟩ | ⟨B, hB, hx⟩)
      · exact ⟨B, Or.inl hB, hx⟩
      · exact ⟨B, Or.inr hB, hx⟩
    · rintro ⟨B, hB | hB, hx⟩
      · left; exact ⟨B, hB, hx⟩
      · right; exact ⟨B, hB, hx⟩
  -- Step 4: Use IsElementary.measure_eq
  have h_union_measure : (hE.union hF).measure = ∑ B ∈ T_E ∪ T_F, |B|ᵥ :=
    (hE.union hF).measure_eq hT_union_disj h_union_eq
  -- Step 5: Use Finset.sum_union_inter to split the sum
  have h_sum_split : ∑ B ∈ T_E ∪ T_F, |B|ᵥ = ∑ B ∈ T_E, |B|ᵥ + ∑ B ∈ T_F, |B|ᵥ := by
    rw [←Finset.sum_union_inter]
    suffices ∑ B ∈ T_E ∩ T_F, |B|ᵥ = 0 by
      simp [this]
    apply Finset.sum_eq_zero
    intro B hB
    simp [Finset.mem_inter] at hB
    obtain ⟨hB_E, hB_F⟩ := hB
    -- B is in both partitions, so B.toSet ⊆ E ∩ F = ∅
    have hB_subset_empty : B.toSet ⊆ ∅ := by
      have hB_E_subset : B.toSet ⊆ E := by
        rw [hE_eq]
        intro x hx
        exact Set.mem_biUnion hB_E hx
      have hB_F_subset : B.toSet ⊆ F := by
        rw [hF_eq]
        intro x hx
        exact Set.mem_biUnion hB_F hx
      have : B.toSet ⊆ E ∩ F := Set.subset_inter hB_E_subset hB_F_subset
      exact this.trans (Set.disjoint_iff_inter_eq_empty.1 hdisj).subset
    -- Since B.toSet ⊆ ∅, we have B.toSet = ∅, so volume is 0
    have hB_empty : B.toSet = ∅ := Set.subset_empty_iff.1 hB_subset_empty
    exact Box.volume_eq_zero_of_empty B hB_empty
  -- Step 6: Apply IsElementary.measure_eq to individual measures
  have hE_measure : hE.measure = ∑ B ∈ T_E, |B|ᵥ := hE.measure_eq hT_E_disj hE_eq
  have hF_measure : hF.measure = ∑ B ∈ T_F, |B|ᵥ := hF.measure_eq hT_F_disj hF_eq
  -- Combine everything
  rw [h_union_measure, h_sum_split, hE_measure, hF_measure]

-- Helper lemmas for measure_of_disjUnion'

/-- Two different proofs that a set is elementary yield the same measure. -/
lemma IsElementary.measure_irrelevant {d:ℕ} {E: Set (EuclideanSpace' d)}
    (h₁ h₂ : IsElementary E) : h₁.measure = h₂.measure := by
  classical
  -- Use the partition data packaged inside h₂
  obtain ⟨h_pair, h_union⟩ := h₂.partition.choose_spec
  -- Evaluate both measures via the same partition
  have h₁_exp := h₁.measure_eq h_pair h_union
  have h₂_exp := h₂.measure_eq h_pair h_union
  simp [h₂_exp] at h₁_exp
  assumption

/-- If two elementary sets are equal, their measures are equal. -/
lemma IsElementary.measure_eq_of_set_eq {d:ℕ} {E F: Set (EuclideanSpace' d)}
    (hE: IsElementary E) (hF: IsElementary F) (h: E = F) :
    hE.measure = hF.measure := by
  subst h  -- Now both proofs describe the same set
  exact IsElementary.measure_irrelevant hE hF

/-- The union over an empty finset of elementary sets is the empty set. -/
lemma IsElementary.union'_empty_eq {d:ℕ} :
    (⋃ E ∈ (∅ : Finset (Set (EuclideanSpace' d))), E) = ∅ := by
  simp

open Classical in
/-- Measure of a sum over {lean}`insert a S'` equals the measure of {lean}`a` plus the measure of the sum over {lean}`S'`. -/
lemma IsElementary.sum_insert_split {d:ℕ} {a: Set (EuclideanSpace' d)} {S': Finset (Set (EuclideanSpace' d))}
    (ha : a ∉ S')
    (hE: ∀ E ∈ insert a S', IsElementary E) :
    ∑ E:(insert a S' : Finset (Set (EuclideanSpace' d))), (hE E.val E.property).measure =
    (hE a (Finset.mem_insert_self _ _)).measure +
    ∑ E:S', (hE E.val (Finset.mem_insert_of_mem E.property)).measure := by
  induction S' using Finset.induction_on with
  | empty =>
    -- Base case: S' = ∅
    -- LHS: ∑ E:(insert a ∅), ... = sum over {a}
    -- RHS: measure of a + ∑ E:∅, ... = measure of a + 0
    simp [Finset.sum_empty]; exact Fintype.sum_unique _
  | @insert b S'' hb_notin ih =>
    -- Inductive case: S' = insert b S''
    -- Goal: ∑ E:(insert a (insert b S'')), ... = measure(a) + ∑ E:(insert b S''), ...
    -- Use simp to expand both sides
    simp [hb_notin]
    -- Now split the sum on the LHS using Finset.sum_insert
    -- First split out a
    have ha_ne_b : a ≠ b := by simp_all
    have ha_notin_S'' : a ∉ S'' := by simp_all
    rw [Finset.sum_insert (by simp [ha_ne_b, ha_notin_S''])]
    -- Now split out b from the remaining sum
    rw [Finset.sum_insert (by simp [hb_notin])]
    -- Both sides should now match
    simp

/-- Measure is additive on pairwise disjoint finsets of elementary sets. -/
lemma IsElementary.measure_of_disjUnion' {d:ℕ} {S: Finset (Set (EuclideanSpace' d))}
(hE: ∀ E ∈ S, IsElementary E) (hdisj: (S : Set (Set (EuclideanSpace' d))).PairwiseDisjoint id):
  (IsElementary.union' hE).measure = ∑ E:S, (hE E.val E.property).measure := by
  -- Strategy: Induction on S. Base: empty set gives 0 = 0. Step: split S = insert a S',
  -- show union = a ∪ (union S'), prove a disjoint from union S' via pairwise disjointness,
  -- apply two-set additivity, use IH for S', combine.
  classical
  -- Induction on S using Finset.induction_on to reduce to two-set case
  induction S using Finset.induction_on with
  | empty =>
    -- Base case: S = ∅, both sides are 0
    have h_set_eq := IsElementary.union'_empty_eq (d := d)
    have h_measure_eq : (IsElementary.union' hE).measure = (IsElementary.empty d).measure :=
      IsElementary.measure_eq_of_set_eq (IsElementary.union' hE) (IsElementary.empty d) h_set_eq
    rw [h_measure_eq]
    -- Show (IsElementary.empty d).measure = 0
    have h_empty_measure : (IsElementary.empty d).measure = 0 := by
      have h_empty_eq : (∅ : Set (EuclideanSpace' d)) = ⋃ B ∈ (∅ : Finset (Box d)), B.toSet := by simp
      have h_empty_disj : ((∅ : Finset (Box d)) : Set (Box d)).PairwiseDisjoint Box.toSet := by simp
      rw [(IsElementary.empty d).measure_eq h_empty_disj h_empty_eq]
      simp [Finset.sum_empty]
    rw [h_empty_measure]
    simp [Finset.sum_empty]
  | @insert a S' ha_notin ih =>
    -- Extract hypotheses for S' and element a
    have hE_S' : ∀ E ∈ S', IsElementary E := by
      intro E hE_mem
      exact hE E (Finset.mem_insert_of_mem hE_mem)
    have hdisj_S' : Set.PairwiseDisjoint (S' : Set (Set (EuclideanSpace' d))) id := by
      intro E₁ hE₁ E₂ hE₂ hne
      apply hdisj
      · simp [hE₁]
      · simp [hE₂]
      · exact hne
    have hE_a : IsElementary a := hE a (Finset.mem_insert_self _ _)

    -- Show the union over insert a S' equals a ∪ (union over S')
    have h_union_split : ⋃ E ∈ insert a S', E = a ∪ (⋃ E ∈ S', E) := by
      ext x
      simp [Set.mem_iUnion, Set.mem_union, Finset.mem_insert]

    -- Prove a is disjoint from the union over S'
    have h_disj : Disjoint a (⋃ E ∈ S', E) := by
      rw [Set.disjoint_iff]
      intro x ⟨hx_a, hx_rest⟩
      simp [Set.mem_iUnion] at hx_rest
      obtain ⟨E, hE_mem, hx_E⟩ := hx_rest
      -- Use hdisj to show a and E are disjoint
      have h_disj_a_E : Disjoint a E := by
        have ha_mem : a ∈ ((insert a S' : Finset _) : Set _) := by simp
        have hE_mem' : E ∈ ((insert a S' : Finset _) : Set _) := by simp [hE_mem]
        have hne : a ≠ E := by
          intro h; subst h
          exact ha_notin hE_mem
        -- hdisj: (insert a S').toSet.PairwiseDisjoint id means distinct sets are disjoint
        -- Rewrite to extract the disjointness property
        rw [Set.pairwiseDisjoint_iff] at hdisj
        -- After rewriting, hdisj says: for distinct i, j in the set, (id i ∩ id j).Nonempty → i = j
        -- We have x ∈ a and x ∈ E, so (id a ∩ id E).Nonempty, which would give a = E
        -- But we also have hne : a ≠ E, so this is a contradiction
        have h_inter_nonempty : (id a ∩ id E).Nonempty := by
          simp [id]
          exact ⟨x, hx_a, hx_E⟩
        have h_eq := hdisj ha_mem hE_mem' h_inter_nonempty
        -- h_eq says a = E, but we have hne : a ≠ E, contradiction
        exact (hne h_eq).elim
      rw [Set.disjoint_iff] at h_disj_a_E
      exact h_disj_a_E ⟨hx_a, hx_E⟩

    -- Apply the two-set additivity lemma
    let hE_rest : IsElementary (⋃ E ∈ S', E) := IsElementary.union' hE_S'
    have h_two_set : (hE_a.union hE_rest).measure = hE_a.measure + hE_rest.measure :=
      IsElementary.measure_of_disjUnion hE_a hE_rest h_disj

    -- Equate the union witness measure with the two-set union measure
    have h_measure_eq : (IsElementary.union' hE).measure = (hE_a.union hE_rest).measure :=
      IsElementary.measure_eq_of_set_eq (IsElementary.union' hE) (hE_a.union hE_rest) h_union_split

    -- Split the sum into measure of a plus sum over S'
    have h_sum_split := IsElementary.sum_insert_split ha_notin hE
    -- Apply inductive hypothesis to the union over S', reconciling proof differences
    have h_ih_applied : hE_rest.measure = ∑ E : S', (hE_S' E.val E.property).measure := ih hE_S' hdisj_S'
    -- hE_S' is defined as hE_S' E hE_mem = hE E (Finset.mem_insert_of_mem hE_mem),
    -- so the sums are definitionally equal and we can use h_ih_applied directly
    have h_ih_adjusted : hE_rest.measure = ∑ E : S', (hE E.val (Finset.mem_insert_of_mem E.property)).measure :=
      h_ih_applied

    -- Combine all equalities to finish
    rw [h_measure_eq, h_two_set, h_sum_split]
    congr 1

/-- The empty set has measure zero. -/
@[simp]
lemma IsElementary.measure_of_empty (d:ℕ) : (IsElementary.empty d).measure = 0 := by
  -- Strategy: Use empty partition T = ∅, apply measure_eq, simplify with Finset.sum_empty
  classical
  have h_empty_eq : (∅ : Set (EuclideanSpace' d)) = ⋃ B ∈ (∅ : Finset (Box d)), B.toSet := by
    simp
  have h_empty_disj : ((∅ : Finset (Box d)) : Set (Box d)).PairwiseDisjoint Box.toSet := by
    simp
  rw [(IsElementary.empty d).measure_eq h_empty_disj h_empty_eq]
  simp [Finset.sum_empty]

/-- The measure of a single box equals its volume. -/
@[simp]
lemma IsElementary.measure_of_box {d:ℕ} (B: Box d) : (IsElementary.box B).measure = |B|ᵥ := by
  -- Strategy: Use singleton partition T = {B}, apply measure_eq, simplify with Finset.sum_singleton
  classical
  have h_box_eq : B.toSet = ⋃ B' ∈ ({B} : Finset (Box d)), B'.toSet := by
    simp
  have h_box_disj : (({B} : Finset (Box d)) : Set (Box d)).PairwiseDisjoint Box.toSet := by
    rw [Set.pairwiseDisjoint_iff]
    intro B₁ hB₁ B₂ hB₂ hB₁B₂
    simp at hB₁ hB₂
    -- For a singleton, B₁ = B₂ = B, so the condition is vacuously satisfied
    rw [hB₁, hB₂]
  rw [(IsElementary.box B).measure_eq h_box_disj h_box_eq]
  simp [Finset.sum_singleton]

/-- Elementary measure is monotone: if E ⊆ F then μ(E) ≤ μ(F). -/
lemma IsElementary.measure_mono  {d:ℕ} {E F: Set (EuclideanSpace' d)}
(hE: IsElementary E) (hF: IsElementary F) (hcont: E ⊆ F):
  hE.measure ≤ hF.measure := by
  -- Strategy using set difference:
  -- 1. Decompose F = E ∪ (F \ E) (disjoint since E ⊆ F)
  -- 2. Show F \ E is elementary via IsElementary.sdiff
  -- 3. Apply measure_of_disjUnion: hF.measure = hE.measure + (F \ E).measure
  -- 4. Use measure_nonneg: (F \ E).measure ≥ 0, so hE.measure ≤ hF.measure
  -- Step 1: Decompose F = E ∪ (F \ E)
  have hF_decomp : F = E ∪ (F \ E) := by
    ext x
    constructor
    · intro hx; by_cases hx_E : x ∈ E
      · left; exact hx_E
      · right; exact ⟨hx, hx_E⟩
    · intro h; obtain (hx_E | ⟨hx, _⟩) := h
      · exact hcont hx_E
      · exact hx
  -- Step 2: Show F \ E is elementary and disjoint from E
  have hF_sdiff_E : IsElementary (F \ E) := IsElementary.sdiff hF hE
  have h_disj : Disjoint E (F \ E) := by
    rw [Set.disjoint_iff]; intro x ⟨hx_E, _, hx_not_E⟩; exact hx_not_E hx_E
  -- Step 3: Apply measure_of_disjUnion
  have h_union_measure : (hE.union hF_sdiff_E).measure = hE.measure + hF_sdiff_E.measure :=
    IsElementary.measure_of_disjUnion hE hF_sdiff_E h_disj
  -- Step 4: Show that (hE.union hF_sdiff_E) and hF represent the same set F
  classical
  set T_F := hF.partition.choose
  have hT_F_disj : (T_F : Set (Box d)).PairwiseDisjoint Box.toSet := hF.partition.choose_spec.1
  have hF_eq : F = ⋃ B ∈ T_F, B.toSet := hF.partition.choose_spec.2
  have h_union_eq_partition : E ∪ (F \ E) = ⋃ B ∈ T_F, B.toSet := by rw [← hF_decomp, hF_eq]
  -- Step 5: Use measure_eq to show (hE.union hF_sdiff_E).measure = hF.measure
  have h_union_measure_eq : (hE.union hF_sdiff_E).measure = hF.measure := by
    rw [(hE.union hF_sdiff_E).measure_eq hT_F_disj h_union_eq_partition, hF.measure_eq hT_F_disj hF_eq]
  -- Step 6: Combine with measure_nonneg
  rw [← h_union_measure_eq, h_union_measure]
  linarith [IsElementary.measure_nonneg hF_sdiff_E]

/-- Subadditivity of measure on unions: μ(E ∪ F) ≤ μ(E) + μ(F). -/
lemma IsElementary.measure_of_union {d:ℕ} {E F: Set (EuclideanSpace' d)}
(hE: IsElementary E) (hF: IsElementary F):
  (hE.union hF).measure ≤ hE.measure + hF.measure := by
  -- Strategy (using Exercise 1.1.1):
  -- 1. Decompose E ∪ F = E ∪ (F \ E) (disjoint union)
  -- 2. Use IsElementary.sdiff (Exercise 1.1.1) to show F \ E is elementary
  -- 3. Apply measure_of_disjUnion: (hE.union hF_sdiff_E).measure = hE.measure + (F \ E).measure
  -- 4. Show (hE.union hF) and (hE.union hF_sdiff_E) represent the same set E ∪ F
  -- 5. Apply measure_mono: (F \ E).measure ≤ hF.measure since F \ E ⊆ F
  -- 6. Combine: (hE.union hF).measure = hE.measure + (F \ E).measure ≤ hE.measure + hF.measure
  -- Step 1: Decompose E ∪ F = E ∪ (F \ E)
  have h_union_decomp : E ∪ F = E ∪ (F \ E) := by
    ext x
    constructor
    · rintro (hx_E | hx_F); exact Or.inl hx_E
      by_cases hx_E : x ∈ E; exact Or.inl hx_E; exact Or.inr ⟨hx_F, hx_E⟩
    · rintro (hx_E | ⟨hx_F, _⟩); exact Or.inl hx_E; exact Or.inr hx_F
  -- Step 2-3: Use IsElementary.sdiff and apply measure_of_disjUnion
  have hF_sdiff_E : IsElementary (F \ E) := IsElementary.sdiff hF hE
  have h_disj : Disjoint E (F \ E) := by
    rw [Set.disjoint_iff]; intro x ⟨hx_E, _, hx_not_E⟩; exact hx_not_E hx_E
  have h_union_measure : (hE.union hF_sdiff_E).measure = hE.measure + hF_sdiff_E.measure :=
    IsElementary.measure_of_disjUnion hE hF_sdiff_E h_disj
  -- Step 4: Show both unions represent the same set E ∪ F
  classical
  set T := (hE.union hF).partition.choose
  have hT_disj : (T : Set (Box d)).PairwiseDisjoint Box.toSet := (hE.union hF).partition.choose_spec.1
  have h_eq : E ∪ F = ⋃ B ∈ T, B.toSet := (hE.union hF).partition.choose_spec.2
  have h_union_measure_eq : (hE.union hF_sdiff_E).measure = (hE.union hF).measure := by
    rw [(hE.union hF_sdiff_E).measure_eq hT_disj (by rw [← h_union_decomp, h_eq]),
        (hE.union hF).measure_eq hT_disj h_eq]
  -- Step 5-6: Apply measure_mono and combine
  have h_mono : hF_sdiff_E.measure ≤ hF.measure :=
    IsElementary.measure_mono hF_sdiff_E hF (fun _ hx => hx.1)
  rw [← h_union_measure_eq, h_union_measure]
  linarith


/-- Subadditivity of measure on finset unions: μ(⋃ S) ≤ ∑ μ(E) for E ∈ S. -/
lemma IsElementary.measure_of_union' {d:ℕ} {S: Finset (Set (EuclideanSpace' d))}
(hE: ∀ E ∈ S, IsElementary E) :
  (IsElementary.union' hE).measure ≤ ∑ E:S, (hE E.val E.property).measure := by
  -- Strategy: Induction on S mirroring measure_of_disjUnion' but with inequality
  classical
  induction S using Finset.induction_on with
  | empty =>
    -- Base case: S = ∅, both sides are 0
    have h_set_eq := IsElementary.union'_empty_eq (d := d)
    have h_measure_eq : (IsElementary.union' hE).measure = (IsElementary.empty d).measure :=
      IsElementary.measure_eq_of_set_eq (IsElementary.union' hE) (IsElementary.empty d) h_set_eq
    simp [IsElementary.measure_of_empty]
  | @insert a S' ha_notin ih =>
    -- Extract hypotheses for S' and element a
    have hE_S' : ∀ E ∈ S', IsElementary E := fun E hE_mem => hE E (Finset.mem_insert_of_mem hE_mem)
    have hE_a : IsElementary a := hE a (Finset.mem_insert_self _ _)
    -- Show the union over insert a S' equals a ∪ (union over S')
    have h_union_split : ⋃ E ∈ insert a S', E = a ∪ (⋃ E ∈ S', E) := by
      ext x; simp [Set.mem_iUnion, Set.mem_union, Finset.mem_insert]
    -- Apply the two-set subadditivity lemma
    let hE_rest : IsElementary (⋃ E ∈ S', E) := IsElementary.union' hE_S'
    have h_two_set : (hE_a.union hE_rest).measure ≤ hE_a.measure + hE_rest.measure :=
      IsElementary.measure_of_union hE_a hE_rest
    -- Equate the union witness measure with the two-set union measure
    have h_measure_eq : (IsElementary.union' hE).measure = (hE_a.union hE_rest).measure :=
      IsElementary.measure_eq_of_set_eq (IsElementary.union' hE) (hE_a.union hE_rest) h_union_split
    -- Split the sum into measure of a plus sum over S'
    have h_sum_split := IsElementary.sum_insert_split ha_notin hE
    -- Apply inductive hypothesis
    have h_ih : hE_rest.measure ≤ ∑ E : S', (hE_S' E.val E.property).measure := ih hE_S'
    have h_ih_adjusted : hE_rest.measure ≤ ∑ E : S', (hE E.val (Finset.mem_insert_of_mem E.property)).measure :=
      h_ih
    -- Combine: (union' hE).measure = (hE_a.union hE_rest).measure ≤ hE_a.measure + hE_rest.measure
    --          ≤ hE_a.measure + ∑ E:S', ... = ∑ E:(insert a S'), ...
    rw [h_measure_eq, h_sum_split]
    linarith [h_two_set, h_ih_adjusted]

/-- Helper: Translation preserves interval length -/
lemma BoundedInterval.length_of_translate (I: BoundedInterval) (c: ℝ) :
  ∃ I' : BoundedInterval, I'.toSet = I.toSet + {c} ∧ |I'|ₗ = |I|ₗ := by
  cases I with
  | Ioo a b => use Ioo (a + c) (b + c); constructor <;> simp [toSet, BoundedInterval.length]
  | Icc a b => use Icc (a + c) (b + c); constructor <;> simp [toSet, BoundedInterval.length]
  | Ioc a b => use Ioc (a + c) (b + c); constructor <;> simp [toSet, BoundedInterval.length]
  | Ico a b => use Ico (a + c) (b + c); constructor <;> simp [toSet, BoundedInterval.length]

/-- Helper: Translation preserves box volume -/
lemma Box.volume_of_translate {d:ℕ} (B: Box d) (x: EuclideanSpace' d) :
  ∃ B' : Box d, B'.toSet = B.toSet + {x} ∧ |B'|ᵥ = |B|ᵥ := by
  -- Strategy:
  -- 1. For each coordinate i, translate B.side i by x i using length_of_translate
  -- 2. Construct B' with translated intervals: B'.side i = translated interval
  -- 3. Show B'.toSet = B.toSet + {x}: y ∈ B'.toSet ↔ y - x ∈ B.toSet (coordinate-wise)
  -- 4. Show |B'|ᵥ = |B|ᵥ: product of lengths, each length preserved by translation
  -- Step 1: For each coordinate i, get translated interval
  choose I' hI' using fun i ↦ BoundedInterval.length_of_translate (B.side i) (x i)
  -- Step 2: Construct B' with translated intervals
  use ⟨fun i ↦ I' i⟩
  constructor
  -- Step 3: Show B'.toSet = B.toSet + {x}
  · ext y
    simp only [Box.mem_toSet]
    constructor
    · intro hy
      apply Set.mem_add.mpr
      refine ⟨.toLp 2 (fun i ↦ y i - x i), ?_, x, rfl, by apply PiLp.ext; intro i; simp⟩
      simp only [Box.mem_toSet]; intro i
      have : y i ∈ (I' i).toSet := hy i
      rw [(hI' i).1] at this
      obtain ⟨a, ha, b, rfl, hab⟩ := this
      convert ha using 1; linarith
    · intro hy
      obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hy
      rw [Set.mem_singleton_iff.mp hb] at hab
      simp only [Box.mem_toSet] at ha
      intro i
      rw [(hI' i).1]
      exact Set.mem_add.mpr ⟨a i, ha i, x i, rfl, by have := congr_fun (congrArg WithLp.ofLp hab) i; simpa using this⟩
  -- Step 4: Show |B'|ᵥ = |B|ᵥ
  · simp [Box.volume]
    congr 1
    ext i
    exact (hI' i).2

/-- Translation is injective on sets: if S₁ + \{x\} = S₂ + \{x\}, then S₁ = S₂ -/
lemma Set.translate_inj {d:ℕ} (x: EuclideanSpace' d) (S₁ S₂ : Set (EuclideanSpace' d))
  (h_eq : S₁ + {x} = S₂ + {x}) : S₁ = S₂ := by
  ext y
  constructor
  · intro hy
    have : y + x ∈ S₁ + {x} := Set.mem_add.mpr ⟨y, hy, x, Set.mem_singleton x, rfl⟩
    rw [h_eq] at this
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp this
    rw [Set.mem_singleton_iff.mp hb] at hab
    exact (add_right_cancel hab) ▸ ha
  · intro hy
    have : y + x ∈ S₂ + {x} := Set.mem_add.mpr ⟨y, hy, x, Set.mem_singleton x, rfl⟩
    rw [← h_eq] at this
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp this
    rw [Set.mem_singleton_iff.mp hb] at hab
    exact (add_right_cancel hab) ▸ ha

/-- Elementary measure is translation-invariant: μ(E + \{x\}) = μ(E). -/
lemma IsElementary.measure_of_translate {d:ℕ} {E: Set (EuclideanSpace' d)}
(hE: IsElementary E) (x: EuclideanSpace' d):
  (hE.translate x).measure = hE.measure := by
  -- Strategy:
  -- 0. Case split: E = ∅ or E ≠ ∅
  --    a. Empty case: E = ∅ → E + {x} = ∅, both measures are 0
  --    b. Nonempty case: E ≠ ∅, proceed with partition translation
  -- 1. Get partition T of E: E = ⋃ B ∈ T, B.toSet (from hE.partition)
  -- 2. For each B ∈ T, use Box.volume_of_translate to get B' with B'.toSet = B.toSet + {x} and |B'|ᵥ = |B|ᵥ
  -- 3. Construct T' = {B' | B ∈ T} (using choose to get the translated boxes)
  -- 4. Show T' is pairwise disjoint (translation preserves disjointness)
  -- 5. Show E + {x} = ⋃ B' ∈ T', B'.toSet (translation distributes over union)
  -- 6. Apply measure_eq: (hE.translate x).measure = ∑ B' ∈ T', |B'|ᵥ = ∑ B ∈ T, |B|ᵥ = hE.measure
  classical
  by_cases h_empty : E = ∅
  · -- Empty case: E = ∅ → E + {x} = ∅, both measures are 0
    subst h_empty
    simp [IsElementary.measure_of_empty]
  · -- Nonempty case: E ≠ ∅
    -- Step 1: Get partition T of E, then filter to nonempty boxes
    set T := hE.partition.choose
    have hT_disj : (T : Set (Box d)).PairwiseDisjoint Box.toSet := hE.partition.choose_spec.1
    have hE_eq : E = ⋃ B ∈ T, B.toSet := hE.partition.choose_spec.2
    -- Filter to nonempty boxes only (empty boxes contribute 0 to measure anyway)
    set T := T.filter (fun B => B.toSet.Nonempty) with hT_def
    have hT_disj : (T : Set (Box d)).PairwiseDisjoint Box.toSet := by
      intro B₁ hB₁ B₂ hB₂ hB₁B₂
      simp only [Finset.mem_coe] at hB₁ hB₂
      exact hE.partition.choose_spec.1 (Finset.mem_of_mem_filter B₁ hB₁) (Finset.mem_of_mem_filter B₂ hB₂) hB₁B₂
    have hE_eq : E = ⋃ B ∈ T, B.toSet := by
      rw [hE_eq]
      ext y; simp
      constructor
      · intro ⟨B, hB, hy⟩
        exact ⟨B, Finset.mem_filter.mpr ⟨hB, ⟨y, hy⟩⟩, hy⟩
      · intro ⟨B, hB, hy⟩
        exact ⟨B, Finset.mem_of_mem_filter B hB, hy⟩
    have hT_nonempty : ∀ B ∈ T, B.toSet.Nonempty := by
      intro B hB
      exact (Finset.mem_filter.mp hB).2
    -- Step 2-3: Construct translated partition T'
    choose f hf using fun B : Box d => Box.volume_of_translate B x
    set T' := T.image f
    have hf_spec : ∀ B ∈ T, (f B).toSet = B.toSet + {x} ∧ |f B|ᵥ = |B|ᵥ := fun B hB => hf B
    -- Helper: f is injective on T (all boxes in T are nonempty by construction)
    have hf_inj : ∀ B₁ B₂, B₁ ∈ T → B₂ ∈ T → f B₁ = f B₂ → B₁ = B₂ := by
      intro B₁ B₂ hB₁ hB₂ h_eq
      have h_set_eq' : B₁.toSet = B₂.toSet :=
        Set.translate_inj x _ _ ((hf_spec B₁ hB₁).1.symm.trans ((congr_arg Box.toSet h_eq).trans (hf_spec B₂ hB₂).1))
      -- Since B₁ is in filtered T, it's nonempty, and B₁.toSet = B₂.toSet
      have h_inter_nonempty : (B₁.toSet ∩ B₂.toSet).Nonempty := by
        rw [h_set_eq', Set.inter_self]
        rw [← h_set_eq']
        exact hT_nonempty B₁ hB₁
      rw [Set.pairwiseDisjoint_iff] at hT_disj
      exact hT_disj hB₁ hB₂ h_inter_nonempty
    -- Step 4: Show T' is pairwise disjoint
    have hT'_disj : (T' : Set (Box d)).PairwiseDisjoint Box.toSet := by
      rw [Set.pairwiseDisjoint_iff]
      intro B₁' hB₁' B₂' hB₂' hB₁'B₂'
      simp [T'] at hB₁' hB₂'
      obtain ⟨B₁, hB₁, rfl⟩ := hB₁'
      obtain ⟨B₂, hB₂, rfl⟩ := hB₂'
      by_cases h_eq : f B₁ = f B₂
      · exact h_eq
      · -- If f B₁ ≠ f B₂ but they intersect, then B₁ = B₂ (contradiction)
        have h_translate_inter : (f B₁).toSet ∩ (f B₂).toSet = (B₁.toSet ∩ B₂.toSet) + {x} := by
          rw [(hf_spec B₁ hB₁).1, (hf_spec B₂ hB₂).1]
          ext y; simp only [Set.mem_inter_iff, Set.mem_add]
          constructor
          · rintro ⟨⟨a₁, ha₁, b₁, hb₁, hab₁⟩, ⟨a₂, ha₂, b₂, hb₂, hab₂⟩⟩
            have hb₁_eq : b₁ = x := Set.mem_singleton_iff.mp hb₁
            have hb₂_eq : b₂ = x := Set.mem_singleton_iff.mp hb₂
            rw [hb₁_eq] at hab₁
            rw [hb₂_eq] at hab₂
            exact ⟨a₁, ⟨ha₁, add_right_cancel (hab₁.trans hab₂.symm) ▸ ha₂⟩, x, Set.mem_singleton x, hab₁⟩
          · rintro ⟨a, ⟨ha₁, ha₂⟩, b, hb, hab⟩
            rw [Set.mem_singleton_iff.mp hb] at hab
            exact ⟨⟨a, ha₁, x, Set.mem_singleton x, hab⟩, ⟨a, ha₂, x, Set.mem_singleton x, hab⟩⟩
        have h_B_nonempty : (B₁.toSet ∩ B₂.toSet).Nonempty := by
          rw [h_translate_inter] at hB₁'B₂'
          obtain ⟨y, hy⟩ := hB₁'B₂'
          obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hy
          exact ⟨a, ha.1, ha.2⟩
        rw [Set.pairwiseDisjoint_iff] at hT_disj
        exact (h_eq (congr_arg f (hT_disj hB₁ hB₂ h_B_nonempty))).elim
    -- Step 5: Show E + {x} = ⋃ B' ∈ T', B'.toSet
    have h_union_eq : E + {x} = ⋃ B' ∈ T', B'.toSet := by
      rw [hE_eq]
      ext y; constructor
      · intro hy
        rw [Set.mem_iUnion₂]
        obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hy
        rw [Set.mem_iUnion₂] at ha
        obtain ⟨B, hB, haB⟩ := ha
        rw [Set.mem_singleton_iff.mp hb] at hab
        exact ⟨f B, Finset.mem_image.mpr ⟨B, hB, rfl⟩,
          by rw [(hf_spec B hB).1]; exact Set.mem_add.mpr ⟨a, haB, x, rfl, hab⟩⟩
      · intro hy
        rw [Set.mem_iUnion₂] at hy
        obtain ⟨B', hB', hyB'⟩ := hy
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
        rw [(hf_spec B hB).1] at hyB'
        obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hyB'
        rw [Set.mem_singleton_iff.mp hb] at hab
        exact Set.mem_add.mpr ⟨a, Set.mem_iUnion₂.mpr ⟨B, hB, ha⟩, x, rfl, hab⟩
    -- Step 6: Apply measure_eq and show sum equality
    have h_translate_measure : (hE.translate x).measure = ∑ B' ∈ T', |B'|ᵥ :=
      (hE.translate x).measure_eq hT'_disj h_union_eq
    have h_sum_eq : ∑ B' ∈ T', |B'|ᵥ = ∑ B ∈ T, |B|ᵥ := by
      rw [Finset.sum_image (fun B₁ hB₁ B₂ hB₂ h_eq => hf_inj B₁ B₂ hB₁ hB₂ h_eq)]
      exact Finset.sum_congr rfl fun B hB => (hf_spec B hB).2
    rw [h_translate_measure, h_sum_eq, hE.measure_eq hT_disj hE_eq]

/-- Exercise 1.1.3 (uniqueness of elementary measure): Any non-negative, additive, translation-invariant
function on elementary sets is a scalar multiple of the standard elementary measure. -/
theorem IsElementary.measure_uniq {d:ℕ} {m': (E: Set (EuclideanSpace' d)) → (IsElementary E) → ℝ}
  (hnonneg: ∀ E: Set (EuclideanSpace' d), ∀ hE: IsElementary E, m' E hE ≥ 0)
  (hadd: ∀ E F: Set (EuclideanSpace' d), ∀ (hE: IsElementary E) (hF: IsElementary F),
   Disjoint E F → m' (E ∪ F) (hE.union hF) = m' E hE + m' F hF)
  (htrans: ∀ E: Set (EuclideanSpace' d), ∀ (hE: IsElementary E) (x: EuclideanSpace' d), m' (E + {x}) (hE.translate x) = m' E hE) : ∃ c, c ≥ 0 ∧ ∀ E: Set (EuclideanSpace' d), ∀ hE: IsElementary E, m' E hE = c * hE.measure := by
  -- [Exercise solution]
  classical
  let unit_cube : Box d := { side := fun _ ↦ BoundedInterval.Ioc 0 1 }
  let c : ℝ := m' unit_cube.toSet (IsElementary.box unit_cube)
  refine ⟨c, hnonneg unit_cube.toSet (IsElementary.box unit_cube), ?_⟩
  have hm_congr {E F : Set (EuclideanSpace' d)} (hEF : E = F)
      (hE : IsElementary E) (hF : IsElementary F) : m' E hE = m' F hF := by
    subst hEF
    rfl
  have hm_empty : m' ∅ (IsElementary.empty d) = 0 := by
    have h := hadd ∅ ∅ (IsElementary.empty d) (IsElementary.empty d) disjoint_bot_left
    have h' : m' (∅ ∪ ∅) ((IsElementary.empty d).union (IsElementary.empty d)) =
        m' ∅ (IsElementary.empty d) :=
      hm_congr (Set.union_empty ∅) _ _
    linarith
  have hm_mono {E F : Set (EuclideanSpace' d)} (hsub : E ⊆ F)
      (hE : IsElementary E) (hF : IsElementary F) : m' E hE ≤ m' F hF := by
    have hFE : F = E ∪ (F \ E) := (Set.union_sdiff_cancel hsub).symm
    have h_eq := hm_congr hFE hF (hE.union (hF.sdiff hE))
    rw [h_eq, hadd E (F \ E) hE (hF.sdiff hE) disjoint_sdiff_self_right]
    linarith [hnonneg (F \ E) (hF.sdiff hE)]
  have hm_union {E F : Set (EuclideanSpace' d)}
      (hE : IsElementary E) (hF : IsElementary F) :
      m' (E ∪ F) (hE.union hF) ≤ m' E hE + m' F hF := by
    have h_eq : E ∪ F = E ∪ (F \ E) := by
      ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto
    rw [hm_congr h_eq _ (hE.union (hF.sdiff hE)),
        hadd E (F \ E) hE (hF.sdiff hE) disjoint_sdiff_self_right]
    linarith [hm_mono Set.sdiff_subset (hF.sdiff hE) hF]
  have hElem_biUnion {ι : Type} (S : Finset ι) (f : ι → Set (EuclideanSpace' d))
      (hf : ∀ i, IsElementary (f i)) : IsElementary (⋃ i ∈ S, f i) := by
    induction S using Finset.induction_on with
    | empty =>
      simpa using IsElementary.empty d
    | insert a S' ha ih =>
      simpa [Set.biUnion_insert] using (hf a).union ih
  have hm_finset_disj {ι : Type} (S : Finset ι) (f : ι → Set (EuclideanSpace' d))
      (hf : ∀ i, IsElementary (f i)) (hdisj : (S : Set ι).PairwiseDisjoint f) :
      m' (⋃ i ∈ S, f i) (hElem_biUnion S f hf) = ∑ i ∈ S, m' (f i) (hf i) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact (hm_congr (by simp) _ (IsElementary.empty d)).trans hm_empty
    | insert a S' ha ih =>
      have hdisj' : (S' : Set ι).PairwiseDisjoint f := by
        intro i hi j hj hij
        exact hdisj (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
      have h_split : ⋃ i ∈ insert a S', f i = f a ∪ ⋃ i ∈ S', f i := by
        ext x; simp [Set.mem_iUnion, Set.mem_union, Finset.mem_insert]
      have h_disj_a : Disjoint (f a) (⋃ i ∈ S', f i) := by
        rw [Set.disjoint_iUnion₂_right]
        intro i hi
        have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
        exact hdisj (Finset.mem_insert_self a S') (Finset.mem_insert_of_mem hi) hne
      have h_ih := ih hdisj'
      have h_el_all : IsElementary (⋃ i ∈ insert a S', f i) := hElem_biUnion (insert a S') f hf
      have h_el_rest : IsElementary (⋃ i ∈ S', f i) := hElem_biUnion S' f hf
      rw [hm_congr h_split h_el_all ((hf a).union h_el_rest),
          hadd (f a) (⋃ i ∈ S', f i) (hf a) h_el_rest h_disj_a, h_ih, Finset.sum_insert ha]
  have hm_finset_subadd {ι : Type} (S : Finset ι) (f : ι → Set (EuclideanSpace' d))
      (hf : ∀ i, IsElementary (f i)) :
      m' (⋃ i ∈ S, f i) (hElem_biUnion S f hf) ≤ ∑ i ∈ S, m' (f i) (hf i) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact le_of_eq ((hm_congr (by simp) _ (IsElementary.empty d)).trans hm_empty)
    | insert a S' ha ih =>
      have h_split : ⋃ i ∈ insert a S', f i = f a ∪ ⋃ i ∈ S', f i := by
        ext x; simp [Set.mem_iUnion, Set.mem_union, Finset.mem_insert]
      rw [hm_congr h_split _ ((hf a).union (hElem_biUnion S' f hf))]
      calc m' (f a ∪ ⋃ i ∈ S', f i) _
          ≤ m' (f a) (hf a) + m' (⋃ i ∈ S', f i) (hElem_biUnion S' f hf) :=
            hm_union _ _
        _ ≤ m' (f a) (hf a) + ∑ i ∈ S', m' (f i) (hf i) := by gcongr
        _ = ∑ i ∈ insert a S', m' (f i) (hf i) := (Finset.sum_insert ha).symm
  have hm_singleton {B : Box d} {i₀ : Fin d} {x₀ : ℝ}
      (hside : B.side i₀ = BoundedInterval.Icc x₀ x₀) :
      m' B.toSet (IsElementary.box B) = 0 := by
    have hbound : ∀ N : ℕ, 1 ≤ N →
        (N : ℝ) * m' B.toSet (IsElementary.box B) ≤
          m' (Box.toSet ⟨fun i ↦ if i = i₀ then BoundedInterval.Icc x₀ (x₀ + 1) else B.side i⟩)
             (IsElementary.box _) := by
      intro N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      let t : ℕ → EuclideanSpace' d := fun k ↦ .toLp 2 (fun i ↦ if i = i₀ then (k : ℝ) / N else 0)
      let f : ℕ → Set (EuclideanSpace' d) := fun k ↦ B.toSet + {t k}
      have hf_el : ∀ k, IsElementary (f k) :=
        fun k ↦ (IsElementary.box B).translate (t k)
      have hf_disj : (Finset.range N : Set ℕ).PairwiseDisjoint f := by
        intro k₁ hk₁ k₂ hk₂ hne
        change Disjoint (f k₁) (f k₂)
        rw [Set.disjoint_left]
        intro y hy₁ hy₂
        obtain ⟨z₁, hz₁, w₁, hw₁, rfl⟩ := Set.mem_add.mp hy₁
        obtain ⟨z₂, hz₂, w₂, hw₂, h_eq⟩ := Set.mem_add.mp hy₂
        rw [Set.mem_singleton_iff.mp hw₁] at h_eq
        rw [Set.mem_singleton_iff.mp hw₂] at h_eq
        have hz₁_i₀ : z₁ i₀ = x₀ := by
          have hmem := hz₁ i₀
          rw [hside, BoundedInterval.set_Icc, Set.mem_Icc] at hmem
          linarith [hmem.1, hmem.2]
        have hz₂_i₀ : z₂ i₀ = x₀ := by
          have hmem := hz₂ i₀
          rw [hside, BoundedInterval.set_Icc, Set.mem_Icc] at hmem
          linarith [hmem.1, hmem.2]
        have hcoord : (z₂ + t k₂) i₀ = (z₁ + t k₁) i₀ := congrArg (fun v : EuclideanSpace' d ↦ v i₀) h_eq
        simp only [PiLp.add_apply, t, ite_true, hz₁_i₀, hz₂_i₀] at hcoord
        have h_div : (k₂ : ℝ) / N = (k₁ : ℝ) / N := by linarith
        have h_cast : (k₂ : ℝ) = (k₁ : ℝ) := by
          calc (k₂ : ℝ) = ((k₂ : ℝ) / N) * N := by field_simp
            _ = ((k₁ : ℝ) / N) * N := by rw [h_div]
            _ = (k₁ : ℝ) := by field_simp
        exact hne (Nat.cast_injective h_cast).symm
      let B' : Box d := ⟨fun i ↦ if i = i₀ then BoundedInterval.Icc x₀ (x₀ + 1) else B.side i⟩
      have h_sub : (⋃ k ∈ Finset.range N, f k) ⊆ B'.toSet := by
        intro y hy
        rw [Set.mem_iUnion₂] at hy
        obtain ⟨k, hk, hyk⟩ := hy
        rw [Finset.mem_range] at hk
        obtain ⟨z, hz, w, hw, rfl⟩ := Set.mem_add.mp hyk
        rw [Set.mem_singleton_iff.mp hw]
        intro i
        by_cases hi : i = i₀
        · subst hi
          have hz_i₀ : z i = x₀ := by
            have hmem := hz i
            rw [hside, BoundedInterval.set_Icc, Set.mem_Icc] at hmem
            linarith [hmem.1, hmem.2]
          simp only [B', ite_true, BoundedInterval.set_Icc, Set.mem_Icc, PiLp.add_apply, t, hz_i₀]
          have hk_le : (k : ℝ) ≤ N := by exact_mod_cast hk.le
          constructor
          · have : 0 ≤ (k : ℝ) / N := by positivity
            linarith
          · have : (k : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr hk_le
            linarith
        · simp only [B', hi, ite_false, PiLp.add_apply, t, add_zero]
          exact hz i
      have h_sum_eq : ∑ k ∈ Finset.range N, m' (f k) (hf_el k) =
          (N : ℝ) * m' B.toSet (IsElementary.box B) := by
        have h_const : ∀ k ∈ Finset.range N, m' (f k) (hf_el k) =
            m' B.toSet (IsElementary.box B) := by
          intro k _
          exact htrans B.toSet (IsElementary.box B) (t k)
        rw [Finset.sum_congr rfl h_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (N : ℝ) * m' B.toSet (IsElementary.box B)
          = ∑ k ∈ Finset.range N, m' (f k) (hf_el k) := h_sum_eq.symm
        _ = m' (⋃ k ∈ Finset.range N, f k) (hElem_biUnion _ _ hf_el) :=
            (hm_finset_disj (Finset.range N) f hf_el hf_disj).symm
        _ ≤ m' B'.toSet (IsElementary.box B') := hm_mono h_sub _ _
    let B' : Box d := ⟨fun i ↦ if i = i₀ then BoundedInterval.Icc x₀ (x₀ + 1) else B.side i⟩
    by_contra hne
    have hpos : 0 < m' B.toSet (IsElementary.box B) :=
      lt_of_le_of_ne (hnonneg B.toSet (IsElementary.box B)) (Ne.symm hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (max (m' B'.toSet (IsElementary.box B')) 0 / m' B.toSet (IsElementary.box B))
    have hN1 : 1 ≤ max N 1 := le_max_right N 1
    have hN_lt : m' B'.toSet (IsElementary.box B') / m' B.toSet (IsElementary.box B) < (max N 1 : ℕ) := by
      have : max (m' B'.toSet (IsElementary.box B')) 0 / m' B.toSet (IsElementary.box B) < (max N 1 : ℕ) :=
        lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
      have hdiv : m' B'.toSet (IsElementary.box B') / m' B.toSet (IsElementary.box B) ≤
          max (m' B'.toSet (IsElementary.box B')) 0 / m' B.toSet (IsElementary.box B) :=
        div_le_div_of_nonneg_right (le_max_left _ _) hpos.le
      exact lt_of_le_of_lt hdiv this
    have hmul : m' B'.toSet (IsElementary.box B') < ((max N 1 : ℕ) : ℝ) * m' B.toSet (IsElementary.box B) :=
      (div_lt_iff₀ hpos).mp hN_lt
    linarith [hbound (max N 1) hN1]
  have hm_Q : ∀ N : ℕ, 1 ≤ N →
      m' (Box.toSet ⟨fun _ ↦ BoundedInterval.Ioc 0 ((N : ℝ)⁻¹)⟩) (IsElementary.box _) =
        c * (N : ℝ)⁻¹ ^ d := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let Q : Box d := ⟨fun _ ↦ BoundedInterval.Ioc 0 ((N : ℝ)⁻¹)⟩
    let t : ((i : Fin d) → Fin N) → EuclideanSpace' d :=
      fun k ↦ .toLp 2 (fun i ↦ (k i : ℝ) / N)
    let f : ((i : Fin d) → Fin N) → Set (EuclideanSpace' d) := fun k ↦ Q.toSet + {t k}
    have hf_el : ∀ k : (i : Fin d) → Fin N, IsElementary (f k) :=
      fun k ↦ (IsElementary.box Q).translate (t k)
    have hf_mem_iff (k : (i : Fin d) → Fin N) (y : EuclideanSpace' d) :
        y ∈ f k ↔ ∀ i, (k i : ℝ) / N < y i ∧ y i ≤ ((k i : ℕ) + 1 : ℝ) / N := by
      constructor
      · intro hy i
        obtain ⟨z, hz, w, hw, rfl⟩ := Set.mem_add.mp hy
        rw [Set.mem_singleton_iff.mp hw]
        have hzi := hz i
        simp only [Q, BoundedInterval.set_Ioc, Set.mem_Ioc] at hzi
        simp only [PiLp.add_apply, t]
        constructor
        · linarith
        · have : ((k i : ℕ) + 1 : ℝ) / N = (N : ℝ)⁻¹ + (k i : ℝ) / N := by ring
          linarith
      · intro hy
        refine Set.mem_add.mpr ⟨.toLp 2 (fun i ↦ y i - (k i : ℝ) / N), ?_, t k, rfl, ?_⟩
        · intro i
          have hyi := hy i
          simp only [Q, BoundedInterval.set_Ioc, Set.mem_Ioc]
          have : ((k i : ℕ) + 1 : ℝ) / N = (N : ℝ)⁻¹ + (k i : ℝ) / N := by ring
          constructor <;> linarith
        · apply PiLp.ext; intro i; simp [t]
    have hf_disj : ((Finset.univ : Finset ((i : Fin d) → Fin N)) : Set _).PairwiseDisjoint f := by
      intro k₁ _ k₂ _ hne
      change Disjoint (f k₁) (f k₂)
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      have hk_eq : k₁ = k₂ := by
        ext i
        have h₁ := (hf_mem_iff k₁ y).mp hy₁ i
        have h₂ := (hf_mem_iff k₂ y).mp hy₂ i
        have hlt₁ : (k₁ i : ℝ) / N < ((k₂ i : ℕ) + 1 : ℝ) / N := lt_of_lt_of_le h₁.1 h₂.2
        have hlt₂ : (k₂ i : ℝ) / N < ((k₁ i : ℕ) + 1 : ℝ) / N := lt_of_lt_of_le h₂.1 h₁.2
        have hlt₁' : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := by
          have := mul_lt_mul_of_pos_right hlt₁ hN_pos
          field_simp at this
          exact this
        have hlt₂' : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := by
          have := mul_lt_mul_of_pos_right hlt₂ hN_pos
          field_simp at this
          exact this
        have h1 : (k₁ i : ℕ) < (k₂ i : ℕ) + 1 := by exact_mod_cast hlt₁'
        have h2 : (k₂ i : ℕ) < (k₁ i : ℕ) + 1 := by exact_mod_cast hlt₂'
        omega
      exact hne hk_eq
    have h_union : unit_cube.toSet = ⋃ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin N)), f k := by
      ext y
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      constructor
      · intro hy
        have hex (i : Fin d) : ∃ k : Fin N, (k : ℝ) / N < y i ∧ y i ≤ ((k : ℕ) + 1 : ℝ) / N := by
          have hyi := hy i
          simp only [unit_cube, BoundedInterval.set_Ioc, Set.mem_Ioc] at hyi
          have h_pos : 0 < (N : ℝ) * y i := mul_pos hN_pos hyi.1
          have h_le : (N : ℝ) * y i ≤ N := mul_le_of_le_one_right hN_pos.le hyi.2
          let m : ℤ := ⌈(N : ℝ) * y i⌉
          have hm_pos : 0 < m := Int.ceil_pos.mpr h_pos
          have hm_le : m ≤ N := Int.ceil_le.mpr h_le
          have hm_lt : (m : ℝ) - 1 < (N : ℝ) * y i := by linarith [Int.ceil_lt_add_one ((N : ℝ) * y i)]
          have hm_ge : (N : ℝ) * y i ≤ m := Int.le_ceil _
          have hk_lt : (m - 1).toNat < N := by omega
          refine ⟨⟨(m - 1).toNat, hk_lt⟩, ?_, ?_⟩
          · have hk_cast : ((m - 1).toNat : ℝ) = (m : ℝ) - 1 := by
              exact_mod_cast Int.toNat_of_nonneg (by omega)
            rw [hk_cast, div_lt_iff₀ hN_pos]
            linarith
          · have hk_cast : (((m - 1).toNat : ℕ) + 1 : ℝ) = (m : ℝ) := by
              have : ((m - 1).toNat : ℤ) + 1 = m := by omega
              exact_mod_cast this
            rw [hk_cast, le_div_iff₀ hN_pos]
            linarith
        choose k hk using hex
        exact ⟨k, (hf_mem_iff k y).mpr hk⟩
      · rintro ⟨k, hyk⟩ i
        have hyi := (hf_mem_iff k y).mp hyk i
        simp only [unit_cube, BoundedInterval.set_Ioc, Set.mem_Ioc]
        have hk_nonneg : (0 : ℝ) ≤ (k i : ℝ) / N := by positivity
        have hk_le : ((k i : ℕ) + 1 : ℝ) / N ≤ 1 := by
          rw [div_le_one hN_pos]
          exact_mod_cast Nat.succ_le_of_lt (k i).isLt
        exact ⟨lt_of_le_of_lt hk_nonneg hyi.1, le_trans hyi.2 hk_le⟩
    have h_card_eq : (Finset.univ : Finset ((i : Fin d) → Fin N)).card = N ^ d := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h_sum_eq : ∑ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin N)),
        m' (f k) (hf_el k) = (N : ℝ) ^ d * m' Q.toSet (IsElementary.box Q) := by
      have h_const : ∀ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin N)),
          m' (f k) (hf_el k) = m' Q.toSet (IsElementary.box Q) :=
        fun k _ ↦ htrans Q.toSet (IsElementary.box Q) (t k)
      rw [Finset.sum_congr rfl h_const, Finset.sum_const, h_card_eq, nsmul_eq_mul]
      push_cast
      rfl
    have hc_eq : c = (N : ℝ) ^ d * m' Q.toSet (IsElementary.box Q) := by
      calc c = m' unit_cube.toSet (IsElementary.box unit_cube) := rfl
        _ = m' (⋃ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin N)), f k)
              (hElem_biUnion _ _ hf_el) := hm_congr h_union _ _
        _ = ∑ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin N)),
              m' (f k) (hf_el k) := hm_finset_disj _ f hf_el hf_disj
        _ = (N : ℝ) ^ d * m' Q.toSet (IsElementary.box Q) := h_sum_eq
    have hNd_ne : (N : ℝ) ^ d ≠ 0 := pow_ne_zero d hN_pos.ne'
    calc m' Q.toSet (IsElementary.box Q)
        = ((N : ℝ) ^ d)⁻¹ * ((N : ℝ) ^ d * m' Q.toSet (IsElementary.box Q)) := by field_simp
      _ = ((N : ℝ) ^ d)⁻¹ * c := by rw [← hc_eq]
      _ = c * (N : ℝ)⁻¹ ^ d := by rw [inv_pow, mul_comm]
  have hm_Ioc_rat : ∀ (N : ℕ), 1 ≤ N → ∀ (m : Fin d → ℕ),
      let B : Box d := ⟨fun i ↦ BoundedInterval.Ioc 0 ((m i : ℝ) / N)⟩
      m' B.toSet (IsElementary.box B) = c * ∏ i : Fin d, ((m i : ℝ) / N) := by
    intro N hN m B
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let Q : Box d := ⟨fun _ ↦ BoundedInterval.Ioc 0 ((N : ℝ)⁻¹)⟩
    let t : ((i : Fin d) → Fin (m i)) → EuclideanSpace' d :=
      fun k ↦ .toLp 2 (fun i ↦ (k i : ℝ) / N)
    let f : ((i : Fin d) → Fin (m i)) → Set (EuclideanSpace' d) := fun k ↦ Q.toSet + {t k}
    have hf_el : ∀ k : (i : Fin d) → Fin (m i), IsElementary (f k) :=
      fun k ↦ (IsElementary.box Q).translate (t k)
    have hf_mem_iff (k : (i : Fin d) → Fin (m i)) (y : EuclideanSpace' d) :
        y ∈ f k ↔ ∀ i, (k i : ℝ) / N < y i ∧ y i ≤ ((k i : ℕ) + 1 : ℝ) / N := by
      constructor
      · intro hy i
        obtain ⟨z, hz, w, hw, rfl⟩ := Set.mem_add.mp hy
        rw [Set.mem_singleton_iff.mp hw]
        have hzi := hz i
        simp only [Q, BoundedInterval.set_Ioc, Set.mem_Ioc] at hzi
        simp only [PiLp.add_apply, t]
        constructor
        · linarith
        · have : ((k i : ℕ) + 1 : ℝ) / N = (N : ℝ)⁻¹ + (k i : ℝ) / N := by ring
          linarith
      · intro hy
        refine Set.mem_add.mpr ⟨.toLp 2 (fun i ↦ y i - (k i : ℝ) / N), ?_, t k, rfl, ?_⟩
        · intro i
          have hyi := hy i
          simp only [Q, BoundedInterval.set_Ioc, Set.mem_Ioc]
          have : ((k i : ℕ) + 1 : ℝ) / N = (N : ℝ)⁻¹ + (k i : ℝ) / N := by ring
          constructor <;> linarith
        · apply PiLp.ext; intro i; simp [t]
    have hf_disj : ((Finset.univ : Finset ((i : Fin d) → Fin (m i))) : Set _).PairwiseDisjoint f := by
      intro k₁ _ k₂ _ hne
      change Disjoint (f k₁) (f k₂)
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      have hk_eq : k₁ = k₂ := by
        ext i
        have h₁ := (hf_mem_iff k₁ y).mp hy₁ i
        have h₂ := (hf_mem_iff k₂ y).mp hy₂ i
        have hlt₁ : (k₁ i : ℝ) / N < ((k₂ i : ℕ) + 1 : ℝ) / N := lt_of_lt_of_le h₁.1 h₂.2
        have hlt₂ : (k₂ i : ℝ) / N < ((k₁ i : ℕ) + 1 : ℝ) / N := lt_of_lt_of_le h₂.1 h₁.2
        have hlt₁' : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := by
          have := mul_lt_mul_of_pos_right hlt₁ hN_pos
          field_simp at this
          exact this
        have hlt₂' : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := by
          have := mul_lt_mul_of_pos_right hlt₂ hN_pos
          field_simp at this
          exact this
        have h1 : (k₁ i : ℕ) < (k₂ i : ℕ) + 1 := by exact_mod_cast hlt₁'
        have h2 : (k₂ i : ℕ) < (k₁ i : ℕ) + 1 := by exact_mod_cast hlt₂'
        omega
      exact hne hk_eq
    have h_union : B.toSet = ⋃ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin (m i))), f k := by
      ext y
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      constructor
      · intro hy
        have hex (i : Fin d) : ∃ k : Fin (m i), (k : ℝ) / N < y i ∧ y i ≤ ((k : ℕ) + 1 : ℝ) / N := by
          have hyi := hy i
          simp only [B, BoundedInterval.set_Ioc, Set.mem_Ioc] at hyi
          have h_pos : 0 < (N : ℝ) * y i := mul_pos hN_pos hyi.1
          have h_le : (N : ℝ) * y i ≤ m i := by
            have := mul_le_mul_of_nonneg_left hyi.2 hN_pos.le
            field_simp at this
            exact this
          let p : ℤ := ⌈(N : ℝ) * y i⌉
          have hp_pos : 0 < p := Int.ceil_pos.mpr h_pos
          have hp_le : p ≤ m i := Int.ceil_le.mpr h_le
          have hp_lt : (p : ℝ) - 1 < (N : ℝ) * y i := by linarith [Int.ceil_lt_add_one ((N : ℝ) * y i)]
          have hp_ge : (N : ℝ) * y i ≤ p := Int.le_ceil _
          have hk_lt : (p - 1).toNat < m i := by omega
          refine ⟨⟨(p - 1).toNat, hk_lt⟩, ?_, ?_⟩
          · have hk_cast : ((p - 1).toNat : ℝ) = (p : ℝ) - 1 := by
              exact_mod_cast Int.toNat_of_nonneg (by omega)
            rw [hk_cast, div_lt_iff₀ hN_pos]
            linarith
          · have hk_cast : (((p - 1).toNat : ℕ) + 1 : ℝ) = (p : ℝ) := by
              have : ((p - 1).toNat : ℤ) + 1 = p := by omega
              exact_mod_cast this
            rw [hk_cast, le_div_iff₀ hN_pos]
            linarith
        choose k hk using hex
        exact ⟨k, (hf_mem_iff k y).mpr hk⟩
      · rintro ⟨k, hyk⟩ i
        have hyi := (hf_mem_iff k y).mp hyk i
        simp only [B, BoundedInterval.set_Ioc, Set.mem_Ioc]
        have hk_nonneg : (0 : ℝ) ≤ (k i : ℝ) / N := by positivity
        have hk_le : ((k i : ℕ) + 1 : ℝ) / N ≤ (m i : ℝ) / N := by
          gcongr
          exact_mod_cast Nat.succ_le_of_lt (k i).isLt
        exact ⟨lt_of_le_of_lt hk_nonneg hyi.1, le_trans hyi.2 hk_le⟩
    have h_card_eq : (Finset.univ : Finset ((i : Fin d) → Fin (m i))).card = ∏ i : Fin d, m i := by
      rw [Finset.card_univ, Fintype.card_pi]
      simp [Fintype.card_fin]
    have h_sum_eq : ∑ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin (m i))),
        m' (f k) (hf_el k) =
          (∏ i : Fin d, (m i : ℝ)) * m' Q.toSet (IsElementary.box Q) := by
      have h_const : ∀ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin (m i))),
          m' (f k) (hf_el k) = m' Q.toSet (IsElementary.box Q) :=
        fun k _ ↦ htrans Q.toSet (IsElementary.box Q) (t k)
      rw [Finset.sum_congr rfl h_const, Finset.sum_const, h_card_eq, nsmul_eq_mul]
      push_cast
      rfl
    calc m' B.toSet (IsElementary.box B)
        = m' (⋃ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin (m i))), f k)
            (hElem_biUnion _ _ hf_el) := hm_congr h_union _ _
      _ = ∑ k ∈ (Finset.univ : Finset ((i : Fin d) → Fin (m i))),
            m' (f k) (hf_el k) := hm_finset_disj _ f hf_el hf_disj
      _ = (∏ i : Fin d, (m i : ℝ)) * m' Q.toSet (IsElementary.box Q) := h_sum_eq
      _ = (∏ i : Fin d, (m i : ℝ)) * (c * (N : ℝ)⁻¹ ^ d) := by rw [hm_Q N hN]
      _ = c * ((∏ i : Fin d, (m i : ℝ)) * (N : ℝ)⁻¹ ^ d) := by ring
      _ = c * ∏ i : Fin d, ((m i : ℝ) / N) := by
          simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
  have hm_Ioc : ∀ (a b : Fin d → ℝ), (∀ i, a i < b i) →
      let B : Box d := ⟨fun i ↦ BoundedInterval.Ioc (a i) (b i)⟩
      m' B.toSet (IsElementary.box B) = c * |B|ᵥ := by
    intro a b hab B
    let l : Fin d → ℝ := fun i ↦ b i - a i
    have hl_pos : ∀ i, 0 < l i := fun i ↦ sub_pos.mpr (hab i)
    let B₀ : Box d := ⟨fun i ↦ BoundedInterval.Ioc 0 (l i)⟩
    let x_neg : EuclideanSpace' d := .toLp 2 (fun i ↦ - a i)
    have h_trans_eq : B.toSet + {x_neg} = B₀.toSet := by
      ext y
      constructor
      · intro hy i
        obtain ⟨z, hz, w, hw, rfl⟩ := Set.mem_add.mp hy
        rw [Set.mem_singleton_iff.mp hw]
        have hzi := hz i
        simp only [B, B₀, BoundedInterval.set_Ioc, Set.mem_Ioc, PiLp.add_apply, x_neg] at hzi ⊢
        constructor <;> linarith
      · intro hy
        refine Set.mem_add.mpr ⟨.toLp 2 (fun i ↦ y i + a i), ?_, x_neg, rfl, ?_⟩
        · intro i
          have hyi := hy i
          simp only [B, B₀, BoundedInterval.set_Ioc, Set.mem_Ioc] at hyi ⊢
          constructor <;> linarith
        · apply PiLp.ext; intro i; simp [x_neg]
    have hm_B₀ : m' B.toSet (IsElementary.box B) = m' B₀.toSet (IsElementary.box B₀) := by
      rw [← htrans B.toSet (IsElementary.box B) x_neg]
      exact hm_congr h_trans_eq _ _
    have hB_vol : |B|ᵥ = ∏ i : Fin d, l i := by
      simp only [Box.volume, B, BoundedInterval.length]
      refine Finset.prod_congr rfl (fun i _ ↦ max_eq_left (hl_pos i).le)
    let m_low : ℕ → Fin d → ℕ := fun N i ↦ ⌊(N : ℝ) * l i⌋.toNat
    let m_high : ℕ → Fin d → ℕ := fun N i ↦ ⌈(N : ℝ) * l i⌉.toNat
    have h_low_le : ∀ N : ℕ, 1 ≤ N →
        c * (∏ i : Fin d, ((m_low N i : ℝ) / N)) ≤ m' B₀.toSet (IsElementary.box B₀) := by
      intro N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      let B_low : Box d := ⟨fun i ↦ BoundedInterval.Ioc 0 ((m_low N i : ℝ) / N)⟩
      have h_sub : B_low.toSet ⊆ B₀.toSet := by
        intro y hy i
        have hyi := hy i
        simp only [B_low, B₀, BoundedInterval.set_Ioc, Set.mem_Ioc] at hyi ⊢
        have hm_le : (m_low N i : ℝ) / N ≤ l i := by
          rw [div_le_iff₀ hN_pos]
          have h_nonneg : 0 ≤ ⌊(N : ℝ) * l i⌋ := Int.floor_nonneg.mpr (mul_nonneg hN_pos.le (hl_pos i).le)
          have h_cast : (m_low N i : ℝ) = (⌊(N : ℝ) * l i⌋ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg h_nonneg
          rw [h_cast, mul_comm]
          exact Int.floor_le _
        exact ⟨hyi.1, le_trans hyi.2 hm_le⟩
      rw [← hm_Ioc_rat N hN (m_low N)]
      exact hm_mono h_sub _ _
    have h_high_le : ∀ N : ℕ, 1 ≤ N →
        m' B₀.toSet (IsElementary.box B₀) ≤ c * (∏ i : Fin d, ((m_high N i : ℝ) / N)) := by
      intro N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      let B_high : Box d := ⟨fun i ↦ BoundedInterval.Ioc 0 ((m_high N i : ℝ) / N)⟩
      have h_sub : B₀.toSet ⊆ B_high.toSet := by
        intro y hy i
        have hyi := hy i
        simp only [B_high, B₀, BoundedInterval.set_Ioc, Set.mem_Ioc] at hyi ⊢
        have hl_le : l i ≤ (m_high N i : ℝ) / N := by
          rw [le_div_iff₀ hN_pos]
          have h_nonneg : 0 ≤ ⌈(N : ℝ) * l i⌉ :=
            Int.ceil_nonneg (mul_nonneg hN_pos.le (hl_pos i).le)
          have h_cast : (m_high N i : ℝ) = (⌈(N : ℝ) * l i⌉ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg h_nonneg
          rw [h_cast, mul_comm]
          exact Int.le_ceil _
        exact ⟨hyi.1, le_trans hyi.2 hl_le⟩
      rw [← hm_Ioc_rat N hN (m_high N)]
      exact hm_mono h_sub _ _
    have h_inv : Filter.atTop.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h_tend_low_coord (i : Fin d) :
        Filter.atTop.Tendsto (fun N : ℕ ↦ (m_low N i : ℝ) / N) (nhds (l i)) := by
      have h1 : ∀ N : ℕ, 1 ≤ N → l i - (N : ℝ)⁻¹ ≤ (m_low N i : ℝ) / N := by
        intro N hN
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have h_nonneg : 0 ≤ ⌊(N : ℝ) * l i⌋ := Int.floor_nonneg.mpr (mul_nonneg hN_pos.le (hl_pos i).le)
        have h_cast : (m_low N i : ℝ) = (⌊(N : ℝ) * l i⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg h_nonneg
        have hlt : (N : ℝ) * l i - 1 < (m_low N i : ℝ) := by
          rw [h_cast]; linarith [Int.lt_floor_add_one ((N : ℝ) * l i)]
        calc l i - (N : ℝ)⁻¹ = ((N : ℝ) * l i - 1) / N := by field_simp
          _ ≤ (m_low N i : ℝ) / N := by gcongr
      have h2 : ∀ N : ℕ, 1 ≤ N → (m_low N i : ℝ) / N ≤ l i := by
        intro N hN
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have h_nonneg : 0 ≤ ⌊(N : ℝ) * l i⌋ := Int.floor_nonneg.mpr (mul_nonneg hN_pos.le (hl_pos i).le)
        have h_cast : (m_low N i : ℝ) = (⌊(N : ℝ) * l i⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg h_nonneg
        rw [div_le_iff₀ hN_pos, h_cast, mul_comm]
        exact Int.floor_le _
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using tendsto_const_nhds.sub h_inv) tendsto_const_nhds
        (Filter.eventually_atTop.mpr ⟨1, h1⟩) (Filter.eventually_atTop.mpr ⟨1, h2⟩)
    have h_tend_high_coord (i : Fin d) :
        Filter.atTop.Tendsto (fun N : ℕ ↦ (m_high N i : ℝ) / N) (nhds (l i)) := by
      have h1 : ∀ N : ℕ, 1 ≤ N → l i ≤ (m_high N i : ℝ) / N := by
        intro N hN
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have h_nonneg : 0 ≤ ⌈(N : ℝ) * l i⌉ :=
          Int.ceil_nonneg (mul_nonneg hN_pos.le (hl_pos i).le)
        have h_cast : (m_high N i : ℝ) = (⌈(N : ℝ) * l i⌉ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg h_nonneg
        rw [le_div_iff₀ hN_pos, h_cast, mul_comm]
        exact Int.le_ceil _
      have h2 : ∀ N : ℕ, 1 ≤ N → (m_high N i : ℝ) / N ≤ l i + (N : ℝ)⁻¹ := by
        intro N hN
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have h_nonneg : 0 ≤ ⌈(N : ℝ) * l i⌉ :=
          Int.ceil_nonneg (mul_nonneg hN_pos.le (hl_pos i).le)
        have h_cast : (m_high N i : ℝ) = (⌈(N : ℝ) * l i⌉ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg h_nonneg
        have hlt : (m_high N i : ℝ) < (N : ℝ) * l i + 1 := by
          rw [h_cast]; exact Int.ceil_lt_add_one _
        calc (m_high N i : ℝ) / N ≤ ((N : ℝ) * l i + 1) / N := by gcongr
          _ = l i + (N : ℝ)⁻¹ := by field_simp
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (by simpa using tendsto_const_nhds.add h_inv)
        (Filter.eventually_atTop.mpr ⟨1, h1⟩) (Filter.eventually_atTop.mpr ⟨1, h2⟩)
    have h_tend_low : Filter.atTop.Tendsto
        (fun N : ℕ ↦ c * ∏ i : Fin d, ((m_low N i : ℝ) / N)) (nhds (c * ∏ i : Fin d, l i)) :=
      (tendsto_finsetProd Finset.univ (fun i _ ↦ h_tend_low_coord i)).const_mul c
    have h_tend_high : Filter.atTop.Tendsto
        (fun N : ℕ ↦ c * ∏ i : Fin d, ((m_high N i : ℝ) / N)) (nhds (c * ∏ i : Fin d, l i)) :=
      (tendsto_finsetProd Finset.univ (fun i _ ↦ h_tend_high_coord i)).const_mul c
    have h_le1 : c * ∏ i : Fin d, l i ≤ m' B₀.toSet (IsElementary.box B₀) :=
      le_of_tendsto_of_tendsto h_tend_low tendsto_const_nhds (Filter.eventually_atTop.mpr ⟨1, h_low_le⟩)
    have h_le2 : m' B₀.toSet (IsElementary.box B₀) ≤ c * ∏ i : Fin d, l i :=
      le_of_tendsto_of_tendsto tendsto_const_nhds h_tend_high (Filter.eventually_atTop.mpr ⟨1, h_high_le⟩)
    rw [hm_B₀, hB_vol]
    exact le_antisymm h_le2 h_le1
  have hm_box : ∀ B : Box d, m' B.toSet (IsElementary.box B) = c * |B|ᵥ := by
    intro B
    by_cases hne : B.toSet.Nonempty
    · have h_le : ∀ i : Fin d, (B.side i).a ≤ (B.side i).b :=
        fun i ↦ (B.side i).nonempty_implies_le (B.side_nonempty_of_nonempty hne i)
      by_cases h_strict : ∀ i : Fin d, (B.side i).a < (B.side i).b
      · let B_open : Box d := ⟨fun i ↦ BoundedInterval.Ioo (B.side i).a (B.side i).b⟩
        let B_oc : Box d := ⟨fun i ↦ BoundedInterval.Ioc (B.side i).a (B.side i).b⟩
        let B_closed : Box d := ⟨fun i ↦ BoundedInterval.Icc (B.side i).a (B.side i).b⟩
        let B_L : Fin d → Box d := fun i ↦
          ⟨fun j ↦ if j = i then BoundedInterval.Icc (B.side i).a (B.side i).a
                    else BoundedInterval.Icc (B.side j).a (B.side j).b⟩
        let B_R : Fin d → Box d := fun i ↦
          ⟨fun j ↦ if j = i then BoundedInterval.Icc (B.side i).b (B.side i).b
                    else BoundedInterval.Icc (B.side j).a (B.side j).b⟩
        have h_cover : B_closed.toSet ⊆
            B_open.toSet ∪ ((⋃ i ∈ (Finset.univ : Finset (Fin d)), (B_L i).toSet) ∪
              (⋃ i ∈ (Finset.univ : Finset (Fin d)), (B_R i).toSet)) := by
          intro x hx
          by_cases hx_open : x ∈ B_open.toSet
          · exact Or.inl hx_open
          · right
            have hx_not : ∃ i, x i ∉ (B_open.side i : Set ℝ) := by
              by_contra h_all
              push Not at h_all
              exact hx_open h_all
            obtain ⟨i, hi⟩ := hx_not
            have hxi_closed := hx i
            simp only [B_closed, BoundedInterval.set_Icc, Set.mem_Icc] at hxi_closed
            simp only [B_open, BoundedInterval.set_Ioo, Set.mem_Ioo] at hi
            rcases eq_or_lt_of_le hxi_closed.1 with ha_eq | ha_lt
            · left
              rw [Set.mem_iUnion₂]
              refine ⟨i, Finset.mem_univ i, fun j ↦ ?_⟩
              by_cases hj : j = i
              · subst hj; simp [B_L, ha_eq]
              · simp [B_L, hj]; exact hx j
            · right
              have hb_eq : x i = (B.side i).b := by
                rcases eq_or_lt_of_le hxi_closed.2 with h_eq | h_lt
                · exact h_eq
                · exact False.elim (hi ⟨ha_lt, h_lt⟩)
              rw [Set.mem_iUnion₂]
              refine ⟨i, Finset.mem_univ i, fun j ↦ ?_⟩
              by_cases hj : j = i
              · subst hj; simp [B_R, hb_eq]
              · simp [B_R, hj]; exact hx j
        have hL_zero : ∀ i ∈ (Finset.univ : Finset (Fin d)),
            m' (B_L i).toSet (IsElementary.box (B_L i)) = 0 :=
          fun i _ ↦ hm_singleton (i₀ := i) (x₀ := (B.side i).a) (by simp [B_L])
        have hR_zero : ∀ i ∈ (Finset.univ : Finset (Fin d)),
            m' (B_R i).toSet (IsElementary.box (B_R i)) = 0 :=
          fun i _ ↦ hm_singleton (i₀ := i) (x₀ := (B.side i).b) (by simp [B_R])
        have h_closed_le_open :
            m' B_closed.toSet (IsElementary.box B_closed) ≤
              m' B_open.toSet (IsElementary.box B_open) := by
          have h_el_L : ∀ i : Fin d, IsElementary (B_L i).toSet :=
            fun i ↦ IsElementary.box (B_L i)
          have h_el_R : ∀ i : Fin d, IsElementary (B_R i).toSet :=
            fun i ↦ IsElementary.box (B_R i)
          have h1 := hm_mono h_cover (IsElementary.box B_closed)
            ((IsElementary.box B_open).union ((hElem_biUnion Finset.univ _ h_el_L).union (hElem_biUnion Finset.univ _ h_el_R)))
          have h2 := hm_union (IsElementary.box B_open)
            ((hElem_biUnion Finset.univ _ h_el_L).union (hElem_biUnion Finset.univ _ h_el_R))
          have h3 := hm_union (hElem_biUnion Finset.univ _ h_el_L) (hElem_biUnion Finset.univ _ h_el_R)
          have h4 := hm_finset_subadd Finset.univ (fun i ↦ (B_L i).toSet) h_el_L
          have h5 := hm_finset_subadd Finset.univ (fun i ↦ (B_R i).toSet) h_el_R
          rw [Finset.sum_eq_zero hL_zero] at h4
          rw [Finset.sum_eq_zero hR_zero] at h5
          linarith
        have h_open_B : B_open.toSet ⊆ B.toSet := fun x hx i ↦
          (BoundedInterval.subset_iff _ _).mp (BoundedInterval.Ioo_subset (B.side i)) (hx i)
        have h_B_closed : B.toSet ⊆ B_closed.toSet := fun x hx i ↦
          (BoundedInterval.subset_iff _ _).mp (BoundedInterval.subset_Icc (B.side i)) (hx i)
        have h_open_oc : B_open.toSet ⊆ B_oc.toSet := fun x hx i ↦
          (BoundedInterval.subset_iff _ _).mp (BoundedInterval.Ioo_subset (B_oc.side i)) (hx i)
        have h_oc_closed : B_oc.toSet ⊆ B_closed.toSet := fun x hx i ↦
          (BoundedInterval.subset_iff _ _).mp (BoundedInterval.subset_Icc (B_oc.side i)) (hx i)
        have hm_B_eq_open : m' B.toSet (IsElementary.box B) = m' B_open.toSet (IsElementary.box B_open) := by
          have h1 := hm_mono h_open_B (IsElementary.box B_open) (IsElementary.box B)
          have h2 := hm_mono h_B_closed (IsElementary.box B) (IsElementary.box B_closed)
          linarith
        have hm_oc_eq_open : m' B_oc.toSet (IsElementary.box B_oc) = m' B_open.toSet (IsElementary.box B_open) := by
          have h1 := hm_mono h_open_oc (IsElementary.box B_open) (IsElementary.box B_oc)
          have h2 := hm_mono h_oc_closed (IsElementary.box B_oc) (IsElementary.box B_closed)
          linarith
        have h_vol_eq : |B_oc|ᵥ = |B|ᵥ := by
          simp only [Box.volume, B_oc, BoundedInterval.length]
        rw [hm_B_eq_open, ← hm_oc_eq_open, ← h_vol_eq]
        exact hm_Ioc (fun i ↦ (B.side i).a) (fun i ↦ (B.side i).b) h_strict
      · push Not at h_strict
        obtain ⟨i₀, hi₀⟩ := h_strict
        have ha_eq : (B.side i₀).a = (B.side i₀).b := le_antisymm (h_le i₀) hi₀
        have hside_ne : (B.side i₀).toSet.Nonempty := B.side_nonempty_of_nonempty hne i₀
        have hside_eq : B.side i₀ = BoundedInterval.Icc (B.side i₀).a (B.side i₀).a := by
          apply BoundedInterval.toSet_injective_of_nonempty hside_ne ⟨(B.side i₀).a, by simp⟩
          ext x
          constructor
          · intro hx
            have hx_Icc := (BoundedInterval.subset_iff _ _).mp
              (BoundedInterval.subset_Icc (B.side i₀)) hx
            simpa [BoundedInterval.set_Icc, ha_eq] using hx_Icc
          · intro hx
            simp only [BoundedInterval.set_Icc, Set.mem_Icc] at hx
            have hx_eq : x = (B.side i₀).a := le_antisymm hx.2 hx.1
            obtain ⟨y, hy⟩ := hside_ne
            have hy_Icc := (BoundedInterval.subset_iff _ _).mp
              (BoundedInterval.subset_Icc (B.side i₀)) hy
            have hy_eq : y = (B.side i₀).a := by
              simp only [BoundedInterval.set_Icc, Set.mem_Icc] at hy_Icc
              linarith [hy_Icc.1, hy_Icc.2, ha_eq]
            rwa [hx_eq, ← hy_eq]
        have hm_zero : m' B.toSet (IsElementary.box B) = 0 := hm_singleton hside_eq
        have hvol_zero : |B|ᵥ = 0 := by
          rw [Box.volume]
          apply Finset.prod_eq_zero (Finset.mem_univ i₀)
          rw [hside_eq]
          simp [BoundedInterval.length]
        rw [hm_zero, hvol_zero, mul_zero]
    · have hB_empty : B.toSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hm_congr hB_empty (IsElementary.box B) (IsElementary.empty d), hm_empty,
          Box.volume_eq_zero_of_empty B hB_empty, mul_zero]
  intro E hE
  set T := hE.partition.choose
  have hT_disj : (T : Set (Box d)).PairwiseDisjoint Box.toSet := hE.partition.choose_spec.1
  have hE_eq : E = ⋃ B ∈ T, B.toSet := hE.partition.choose_spec.2
  have h_el : ∀ B : Box d, IsElementary B.toSet := fun B ↦ IsElementary.box B
  calc m' E hE
      = m' (⋃ B ∈ T, B.toSet) (hElem_biUnion T Box.toSet h_el) := hm_congr hE_eq _ _
    _ = ∑ B ∈ T, m' B.toSet (IsElementary.box B) := hm_finset_disj T Box.toSet h_el hT_disj
    _ = ∑ B ∈ T, c * |B|ᵥ := Finset.sum_congr rfl (fun B _ ↦ hm_box B)
    _ = c * ∑ B ∈ T, |B|ᵥ := (Finset.mul_sum T (fun B ↦ |B|ᵥ) c).symm
    _ = c * hE.measure := by rw [hE.measure_eq hT_disj hE_eq]

/-- The d-dimensional unit cube (0,1\]^d. -/
abbrev Box.unit_cube (d:ℕ) : Box d := { side := fun _ ↦ BoundedInterval.Ioc 0 1}

/-- Any measure satisfying normalization m'(unit cube) = 1 must equal the standard elementary measure. -/
theorem IsElementary.measure_uniq' {d:ℕ} {m': (E: Set (EuclideanSpace' d)) → (IsElementary E) → ℝ}
  (hnonneg: ∀ E: Set (EuclideanSpace' d), ∀ hE: IsElementary E, m' E hE ≥ 0)
  (hadd: ∀ E F: Set (EuclideanSpace' d), ∀ (hE: IsElementary E) (hF: IsElementary F),
   Disjoint E F → m' (E ∪ F) (hE.union hF) = m' E hE + m' F hF)
  (htrans: ∀ E: Set (EuclideanSpace' d), ∀ (hE: IsElementary E) (x: EuclideanSpace' d), m' (E + {x}) (hE.translate x) = m' E hE)
  (hcube : m' (Box.unit_cube d) (IsElementary.box _) = 1) :
  ∀ E: Set (EuclideanSpace' d), ∀ hE: IsElementary E, m' E hE = hE.measure := by
  -- [Exercise solution]
  obtain ⟨c, _, hc⟩ := IsElementary.measure_uniq hnonneg hadd htrans
  have hunit : (IsElementary.box (Box.unit_cube d)).measure = 1 := by
    rw [IsElementary.measure_of_box]
    simp [Box.volume, BoundedInterval.length]
  have hc1 : c = 1 := by
    have h := hc (Box.unit_cube d) (IsElementary.box (Box.unit_cube d))
    rw [hcube, hunit, mul_one] at h
    exact h.symm
  intro E hE
  rw [hc E hE, hc1, one_mul]

/-- The Cartesian product of two boxes is a box in the sum dimension. -/
abbrev Box.prod {d₁ d₂:ℕ} (B₁: Box d₁) (B₂: Box d₂) : Box (d₁ + d₂) where
  side i := by
    obtain ⟨ i, hi ⟩ := i
    exact if h : i < d₁ then B₁.side ⟨i, h⟩ else (B₂.side ⟨i - d₁, by omega⟩)

/-- Unfold {name}`Box.prod` on a coordinate. -/
lemma Box.prod_side {d₁ d₂:ℕ} (B₁: Box d₁) (B₂: Box d₂) (i : Fin (d₁ + d₂)) :
    (B₁.prod B₂).side i =
      if h : (i : ℕ) < d₁ then B₁.side ⟨i, h⟩
      else B₂.side ⟨(i : ℕ) - d₁, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) i.isLt⟩ := by
  rcases i with ⟨i, hi⟩
  rfl

/-- Coordinate of a product vector in the first block. -/
lemma EuclideanSpace'.prod_equiv_symm_apply_left {d₁ d₂:ℕ}
    (y : EuclideanSpace' d₁) (z : EuclideanSpace' d₂) {i : ℕ} (hi : i < d₁) :
    (EuclideanSpace'.prod_equiv d₁ d₂).symm (y, z) ⟨i, Nat.lt_add_right d₂ hi⟩ = y ⟨i, hi⟩ := by
  simp [EuclideanSpace'.prod_equiv, dite_eq_left hi]

/-- Coordinate of a product vector in the second block. -/
lemma EuclideanSpace'.prod_equiv_symm_apply_right {d₁ d₂:ℕ}
    (y : EuclideanSpace' d₁) (z : EuclideanSpace' d₂) {j : ℕ} (hj : j < d₂) :
    (EuclideanSpace'.prod_equiv d₁ d₂).symm (y, z) ⟨d₁ + j, Nat.add_lt_add_left hj d₁⟩ =
      z ⟨j, hj⟩ := by
  have hnot : ¬ d₁ + j < d₁ := Nat.not_lt.mpr (Nat.le_add_right _ _)
  simp [EuclideanSpace'.prod_equiv, dite_eq_right hnot, Nat.add_sub_cancel_left]

/-- First factor of {name}`prod_equiv`. -/
lemma EuclideanSpace'.prod_equiv_apply_fst {d₁ d₂:ℕ}
    (x : EuclideanSpace' (d₁ + d₂)) (i : Fin d₁) :
    (EuclideanSpace'.prod_equiv d₁ d₂ x).1 i = x ⟨i, Nat.lt_add_right d₂ i.isLt⟩ := by
  simp [EuclideanSpace'.prod_equiv]

/-- Second factor of {name}`prod_equiv`. Matches `toFun`, which uses `i + d₁`. -/
lemma EuclideanSpace'.prod_equiv_apply_snd {d₁ d₂:ℕ}
    (x : EuclideanSpace' (d₁ + d₂)) (j : Fin d₂) :
    (EuclideanSpace'.prod_equiv d₁ d₂ x).2 j =
      x ⟨(j : ℕ) + d₁, by omega⟩ := by
  simp [EuclideanSpace'.prod_equiv]

/-- The set of a product box is the Cartesian product of the two boxes. -/
lemma Box.prod_toSet {d₁ d₂:ℕ} (B₁: Box d₁) (B₂: Box d₂) :
    EuclideanSpace'.prod B₁.toSet B₂.toSet = (B₁.prod B₂).toSet := by
  ext x
  constructor
  · rintro ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
    intro i
    rcases i with ⟨i, hi⟩
    simp only [Box.prod]
    split_ifs with h
    · simp [EuclideanSpace'.prod_equiv, dite_eq_left h]
      exact hy ⟨i, h⟩
    · simp [EuclideanSpace'.prod_equiv, dite_eq_right h]
      exact hz ⟨i - d₁, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) hi⟩
  · intro hx
    refine ⟨⟨(EuclideanSpace'.prod_equiv d₁ d₂ x).1, (EuclideanSpace'.prod_equiv d₁ d₂ x).2⟩, ?_,
      (EuclideanSpace'.prod_equiv d₁ d₂).left_inv x⟩
    constructor
    · intro i
      have hx' := hx ⟨(i : ℕ), Nat.lt_add_right d₂ i.isLt⟩
      simp [Box.prod, EuclideanSpace'.prod_equiv, dite_eq_left i.isLt] at hx' ⊢
      exact hx'
    · intro j
      have hnot : ¬ (j : ℕ) + d₁ < d₁ := Nat.not_lt.mpr (Nat.le_add_left d₁ _)
      have hx' := hx ⟨(j : ℕ) + d₁, by omega⟩
      simp [Box.prod, EuclideanSpace'.prod_equiv, dite_eq_right hnot] at hx' ⊢
      convert hx' <;> (apply Fin.ext; exact Nat.add_sub_cancel (j : ℕ) d₁)

/-- Recovering the factors from a product box. -/
lemma Box.prod_injective {d₁ d₂:ℕ} :
    Function.Injective (fun p : Box d₁ × Box d₂ => p.1.prod p.2) := by
  intro ⟨B₁, C₁⟩ ⟨B₂, C₂⟩ h
  have hside := congrArg Box.side h
  refine Prod.ext ?_ ?_
  · ext i
    have := congrFun hside ⟨i, Nat.lt_add_right d₂ i.isLt⟩
    rw [Box.prod_side, Box.prod_side, dite_eq_left i.isLt, dite_eq_left i.isLt] at this
    exact this
  · ext j
    have hnot : ¬ (j : ℕ) + d₁ < d₁ := Nat.not_lt.mpr (Nat.le_add_left d₁ _)
    have := congrFun hside ⟨(j : ℕ) + d₁, by omega⟩
    rw [Box.prod_side, Box.prod_side, dite_eq_right hnot, dite_eq_right hnot] at this
    have hj (C : Box d₂) : C.side ⟨(j : ℕ) + d₁ - d₁,
        Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hnot)
          (by omega)⟩ = C.side j :=
      congrArg C.side (Fin.eq_of_val_eq (Nat.add_sub_cancel (j : ℕ) d₁))
    rwa [hj C₁, hj C₂] at this

/-- Volume of a product box is the product of the volumes. -/
lemma Box.volume_prod {d₁ d₂:ℕ} (B₁: Box d₁) (B₂: Box d₂) :
    |(B₁.prod B₂)|ᵥ = |B₁|ᵥ * |B₂|ᵥ := by
  simp only [Box.volume]
  rw [Fin.prod_univ_add]
  refine congrArg₂ (· * ·) ?_ ?_
  · apply Finset.prod_congr rfl
    intro i _
    simp [Box.prod]
  · apply Finset.prod_congr rfl
    intro j _
    simp [Box.prod] <;>
      (apply Fin.ext; simp [Fin.natAdd, Nat.add_sub_cancel_left])

/-- Exercise 1.1.4: The Cartesian product of two elementary sets is elementary. -/
theorem IsElementary.prod {d₁ d₂:ℕ} {E₁: Set (EuclideanSpace' d₁)} {E₂: Set (EuclideanSpace' d₂)}
  (hE₁: IsElementary E₁) (hE₂: IsElementary E₂) : IsElementary (EuclideanSpace'.prod E₁ E₂) := by
  obtain ⟨S, rfl⟩ := hE₁
  obtain ⟨T, rfl⟩ := hE₂
  refine ⟨(S ×ˢ T).image (fun p => p.1.prod p.2), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩ := hx
    rw [Set.mem_iUnion₂] at hy hz ⊢
    obtain ⟨B, hB, hyB⟩ := hy
    obtain ⟨C, hC, hzC⟩ := hz
    exact ⟨B.prod C,
      Finset.mem_image.mpr ⟨⟨B, C⟩, Finset.mem_product.mpr ⟨hB, hC⟩, rfl⟩,
      by
        rw [← Box.prod_toSet]
        exact ⟨⟨y, z⟩, ⟨hyB, hzC⟩, rfl⟩⟩
  · intro hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨BC, hBC, hxBC⟩ := hx
    obtain ⟨⟨B, C⟩, hBC', rfl⟩ := Finset.mem_image.mp hBC
    obtain ⟨hB, hC⟩ := Finset.mem_product.mp hBC'
    rw [← Box.prod_toSet] at hxBC
    obtain ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩ := hxBC
    exact ⟨⟨y, z⟩,
      ⟨Set.mem_iUnion₂.mpr ⟨B, hB, hy⟩, Set.mem_iUnion₂.mpr ⟨C, hC, hz⟩⟩, rfl⟩

/-- The product of two pairwise disjoint box families remains pairwise disjoint. -/
lemma Box.prod_pairwiseDisjoint {d₁ d₂:ℕ} {S : Finset (Box d₁)} {T : Finset (Box d₂)}
    (hS : (S : Set (Box d₁)).PairwiseDisjoint Box.toSet)
    (hT : (T : Set (Box d₂)).PairwiseDisjoint Box.toSet) :
    (((S ×ˢ T).image (fun p => p.1.prod p.2) : Finset (Box (d₁ + d₂))) :
      Set (Box (d₁ + d₂))).PairwiseDisjoint Box.toSet := by
  rw [Set.pairwiseDisjoint_iff]
  intro B₁ hB₁ B₂ hB₂ hne
  obtain ⟨⟨C₁, D₁⟩, hmem₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB₁)
  obtain ⟨⟨C₂, D₂⟩, hmem₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB₂)
  obtain ⟨hC₁, hD₁⟩ := Finset.mem_product.mp hmem₁
  obtain ⟨hC₂, hD₂⟩ := Finset.mem_product.mp hmem₂
  obtain ⟨x, hx⟩ := hne
  rw [Set.mem_inter_iff, ← Box.prod_toSet, ← Box.prod_toSet] at hx
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨⟨y, z⟩, ⟨hy1, hz1⟩, rfl⟩ := hx1
  obtain ⟨⟨y', z'⟩, ⟨hy2, hz2⟩, hyz⟩ := hx2
  have hyz' : (y, z) = (y', z') :=
    (EuclideanSpace'.prod_equiv d₁ d₂).symm.injective hyz.symm
  rcases hyz' with ⟨rfl, rfl⟩
  have hC : C₁ = C₂ := by
    by_contra hneC
    exact Set.disjoint_left.mp (hS hC₁ hC₂ hneC) hy1 hy2
  have hD : D₁ = D₂ := by
    by_contra hneD
    exact Set.disjoint_left.mp (hT hD₁ hD₂ hneD) hz1 hz2
  subst hC; subst hD
  rfl

/-- Measure is multiplicative on products: μ(E₁ × E₂) = μ(E₁) \* μ(E₂). -/
theorem IsElementary.measure_of_prod {d₁ d₂:ℕ} {E₁: Set (EuclideanSpace' d₁)} {E₂: Set (EuclideanSpace' d₂)}
  (hE₁: IsElementary E₁) (hE₂: IsElementary E₂)
  : (hE₁.prod hE₂).measure = hE₁.measure * hE₂.measure := by
  classical
  set S := hE₁.partition.choose
  set T := hE₂.partition.choose
  have hS_disj : (S : Set (Box d₁)).PairwiseDisjoint Box.toSet := hE₁.partition.choose_spec.1
  have hT_disj : (T : Set (Box d₂)).PairwiseDisjoint Box.toSet := hE₂.partition.choose_spec.1
  have hE₁_eq : E₁ = ⋃ B ∈ S, B.toSet := hE₁.partition.choose_spec.2
  have hE₂_eq : E₂ = ⋃ C ∈ T, C.toSet := hE₂.partition.choose_spec.2
  set U := (S ×ˢ T).image (fun p => p.1.prod p.2)
  have hU_disj : (U : Set (Box (d₁ + d₂))).PairwiseDisjoint Box.toSet :=
    Box.prod_pairwiseDisjoint hS_disj hT_disj
  have hprod_eq : EuclideanSpace'.prod E₁ E₂ = ⋃ B ∈ U, B.toSet := by
    rw [hE₁_eq, hE₂_eq]
    ext x
    constructor
    · intro hx
      obtain ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩ := hx
      rw [Set.mem_iUnion₂] at hy hz ⊢
      obtain ⟨B, hB, hyB⟩ := hy
      obtain ⟨C, hC, hzC⟩ := hz
      exact ⟨B.prod C,
        Finset.mem_image.mpr ⟨⟨B, C⟩, Finset.mem_product.mpr ⟨hB, hC⟩, rfl⟩,
        by
          rw [← Box.prod_toSet]
          exact ⟨⟨y, z⟩, ⟨hyB, hzC⟩, rfl⟩⟩
    · intro hx
      rw [Set.mem_iUnion₂] at hx
      obtain ⟨BC, hBC, hxBC⟩ := hx
      obtain ⟨⟨B, C⟩, hBC', rfl⟩ := Finset.mem_image.mp hBC
      obtain ⟨hB, hC⟩ := Finset.mem_product.mp hBC'
      rw [← Box.prod_toSet] at hxBC
      obtain ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩ := hxBC
      exact ⟨⟨y, z⟩,
        ⟨Set.mem_iUnion₂.mpr ⟨B, hB, hy⟩, Set.mem_iUnion₂.mpr ⟨C, hC, hz⟩⟩, rfl⟩
  have hmeas : (hE₁.prod hE₂).measure = ∑ B ∈ U, |B|ᵥ :=
    (hE₁.prod hE₂).measure_eq hU_disj hprod_eq
  have hE₁m : hE₁.measure = ∑ B ∈ S, |B|ᵥ := hE₁.measure_eq hS_disj hE₁_eq
  have hE₂m : hE₂.measure = ∑ C ∈ T, |C|ᵥ := hE₂.measure_eq hT_disj hE₂_eq
  have hinj : ∀ p ∈ S ×ˢ T, ∀ q ∈ S ×ˢ T,
      (fun r : Box d₁ × Box d₂ => r.1.prod r.2) p = (fun r => r.1.prod r.2) q → p = q := by
    intro p _ q _ hpq
    exact Box.prod_injective hpq
  rw [hmeas, hE₁m, hE₂m, Finset.sum_image hinj, Finset.sum_product]
  simp_rw [Box.volume_prod]
  rw [Finset.sum_mul_sum]
