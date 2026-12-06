import Mathlib.MeasureTheory.Measure.NullMeasurable
import Analysis.MeasureTheory.Section_1_4_2

/-!
# Introduction to Measure Theory, Section 1.4.3: Countably additive measures and measure spaces

A companion to (the introduction to) Section 1.4.3 of the book "An introduction to Measure Theory".

Note: initially this section will use custom-notions of concrete sigma algebras and countably additive measures, but will transition to the Mathlib notions of {name}`Measurable` and {name}`MeasureTheory.Measure`, which will be in use going forward. In particular, exercises past this point will be easier
to solve using the Mathlib library for measure theory than the custom results defined here.
-/

/-- Definition 1.4.19 (Finitely additive measure) -/
class FinitelyAdditiveMeasure {X:Type*} (B: ConcreteBooleanAlgebra X) where
  measure : Set X → EReal
  measure_pos : ∀ A : Set X, B.measurable A → 0 ≤ measure A
  measure_empty : measure ∅ = 0
  measure_finite_additive : ∀ E F : Set X, B.measurable E → B.measurable F → Disjoint E F →
    measure (E ∪ F) = measure E + measure F

/-- Two finitely additive measures on the same algebra are equal as soon as they assign the same
value to every set; the other fields are propositions, so proof irrelevance disposes of them.
Tagged so that the `ext` tactic applies to these measures. -/
@[ext] theorem FinitelyAdditiveMeasure.ext {X:Type*} {B: ConcreteBooleanAlgebra X}
    {μ ν : FinitelyAdditiveMeasure B} (h : ∀ A, μ.measure A = ν.measure A) : μ = ν := by
  cases μ with | mk m hpos hempty hadd =>
  cases ν with | mk m' hpos' hempty' hadd' =>
  have hm : m = m' := funext h
  subst hm
  rfl

/-- Example 1.4.21 (Lebesgue measure) -/
@[instance_reducible]
noncomputable def FinitelyAdditiveMeasure.lebesgue (d:ℕ) : FinitelyAdditiveMeasure (LebesgueMeasurable.boolean_algebra d) :=
  {
    measure A := Lebesgue_measure A
    measure_pos := fun A _ => Lebesgue_outer_measure.nonneg A
    measure_empty := Lebesgue_measure.empty
    measure_finite_additive := by
      -- [Exercise solution]
      intro E F hE hF hdisj
      exact Lebesgue_measure.union hE hF hdisj.inter_eq
  }

/-- Example 1.4.21 (restriction to a subalgebra) -/
@[instance_reducible]
def FinitelyAdditiveMeasure.restrict_alg {X:Type*} {B: ConcreteBooleanAlgebra X} (μ: FinitelyAdditiveMeasure B) {B':ConcreteBooleanAlgebra X} (hBB': B' ≤ B) : FinitelyAdditiveMeasure B' :=
  {
    measure := μ.measure
    measure_pos := fun A hA => μ.measure_pos A (hBB' A hA)
    measure_empty := μ.measure_empty
    measure_finite_additive := fun E F hE hF hdisj =>
      μ.measure_finite_additive E F (hBB' E hE) (hBB' F hF) hdisj
  }

/-- Example 1.4.21 (Jordan measure) -/
@[instance_reducible]
noncomputable def FinitelyAdditiveMeasure.jordan (d:ℕ) : FinitelyAdditiveMeasure (JordanMeasurable.boolean_algebra d) :=
(FinitelyAdditiveMeasure.lebesgue d).restrict_alg (LebesgueMeasurable.gt_jordan_boolean_algebra d)

/-- Example 1.4.21 (null sets) -/
@[instance_reducible]
noncomputable def FinitelyAdditiveMeasure.null (d:ℕ) : FinitelyAdditiveMeasure (IsNull.boolean_algebra d) :=
(FinitelyAdditiveMeasure.lebesgue d).restrict_alg (IsNull.lt_lebesgue_boolean_algebra d)

/-- Example 1.4.21 (elementary sets) -/
@[instance_reducible]
noncomputable def FinitelyAdditiveMeasure.elem (d:ℕ) : FinitelyAdditiveMeasure (EuclideanSpace'.elementary_boolean_algebra d) :=
(FinitelyAdditiveMeasure.lebesgue d).restrict_alg
  (le_trans (JordanMeasurable.gt_elementary_boolean_algebra d)
    (LebesgueMeasurable.gt_jordan_boolean_algebra d))

open Classical in
/-- Example 1.4.22 (Dirac measure) -/
@[instance_reducible]
noncomputable def FinitelyAdditiveMeasure.dirac {X:Type*} (x₀:X) (B: ConcreteBooleanAlgebra X) : FinitelyAdditiveMeasure B :=
  {
    measure := fun A => if x₀ ∈ A then 1 else 0
    measure_pos := by
      intro A _
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    measure_empty := by simp
    measure_finite_additive := by
      intro E F _ _ hdisj
      by_cases hxE : x₀ ∈ E
      · have hxF : x₀ ∉ F := fun hxF =>
          (Set.disjoint_left.mp hdisj hxE hxF)
        have hxU : x₀ ∈ E ∪ F := Or.inl hxE
        simp [hxE, hxF, hxU]
      · by_cases hxF : x₀ ∈ F
        · have hxU : x₀ ∈ E ∪ F := Or.inr hxF
          simp [hxE, hxF, hxU]
        · have hxU : x₀ ∉ E ∪ F := by simp [hxE, hxF]
          simp [hxE, hxF, hxU]
  }

/-- Example 1.4.23 (Zero measure) -/
noncomputable instance FinitelyAdditiveMeasure.instZero {X:Type*} (B: ConcreteBooleanAlgebra X) : Zero (FinitelyAdditiveMeasure B) :=
  {
    zero := {
      measure := fun A => 0
      measure_pos := fun _ _ => le_rfl
      measure_empty := rfl
      measure_finite_additive := fun _ _ _ _ _ => by simp
    }
  }

/-- Example 1.4.24 (linear combinations of measures) -/
noncomputable instance FinitelyAdditiveMeasure.instAdd {X:Type*} {B: ConcreteBooleanAlgebra X} : Add (FinitelyAdditiveMeasure B) :=
  {
    add := fun μ ν =>
      {
        measure := fun A => μ.measure A + ν.measure A
        measure_pos := fun A hA => add_nonneg (μ.measure_pos A hA) (ν.measure_pos A hA)
        measure_empty := by simp [μ.measure_empty, ν.measure_empty]
        measure_finite_additive := fun E F hE hF hdisj => by
          simp [μ.measure_finite_additive E F hE hF hdisj,
            ν.measure_finite_additive E F hE hF hdisj]
          abel
      }
  }

noncomputable instance FinitelyAdditiveMeasure.instSmul {X:Type*} {B: ConcreteBooleanAlgebra X} : SMul ENNReal (FinitelyAdditiveMeasure B) :=
{
    smul := fun c μ =>
        {
        measure := fun A => c * μ.measure A
        measure_pos := fun A hA => mul_nonneg (EReal.coe_ennreal_nonneg c) (μ.measure_pos A hA)
        measure_empty := by simp [μ.measure_empty]
        measure_finite_additive := fun E F hE hF hdisj => by
          rw [μ.measure_finite_additive E F hE hF hdisj]
          exact EReal.left_distrib_of_nonneg (μ.measure_pos E hE) (μ.measure_pos F hF)
        }
}

noncomputable instance FinitelyAdditiveMeasure.instAddCommMonoid {X:Type*} {B: ConcreteBooleanAlgebra X} : AddCommMonoid (FinitelyAdditiveMeasure B) :=
{
  add_assoc := by
    intro μ ν ρ
    ext A
    exact add_assoc _ _ _
  zero_add := by
    intro μ
    ext A
    exact zero_add _
  add_zero := by
    intro μ
    ext A
    exact add_zero _
  add_comm := by
    intro μ ν
    ext A
    exact add_comm _ _
  nsmul := nsmulRec
}

noncomputable instance FinitelyAdditiveMeasure.instDistribMulAction {X:Type*} {B: ConcreteBooleanAlgebra X}
    [hB : Fact (∀ A : Set X, B.measurable A)] : DistribMulAction ENNReal (FinitelyAdditiveMeasure B) :=
{
  smul_zero := by
    intro c
    ext A
    exact mul_zero _
  -- NOTE: `smul_add` is left open on purpose.  Pointwise it asks for
  -- `c * (μ A + ν A) = c * μ A + c * ν A` for an *arbitrary* set `A`, but `EReal` is only
  -- distributive on nonnegative summands ({name}`EReal.left_distrib_of_nonneg`), and
  -- {name}`FinitelyAdditiveMeasure.measure_pos` constrains the sign of `μ A` only for
  -- `B`-measurable `A`.  So this field is not provable as the definitions currently stand;
  -- see the discussion on the PR that restored this file to the build.
  smul_add := by
    -- [Exercise solution] (Upstream statement fix: added `[Fact (∀ A : Set X, B.measurable A)]` because `measure_pos` only constrains `B`-measurable sets; e.g. on `B = ⊥ : ConcreteBooleanAlgebra Bool` with `μ {true} = 2`, `ν {true} = -1`, `c = ⊤`, `c * (μ {true} + ν {true}) = ⊤ ≠ ⊥ = c * μ {true} + c * ν {true}`)
    intro c μ ν
    ext A
    show ((c : ENNReal) : EReal) * (μ.measure A + ν.measure A) =
      ((c : ENNReal) : EReal) * μ.measure A + ((c : ENNReal) : EReal) * ν.measure A
    exact EReal.left_distrib_of_nonneg (μ.measure_pos A (hB.out A)) (ν.measure_pos A (hB.out A))
  one_smul := by
    intro μ
    ext A
    show ((1:ENNReal):EReal) * μ.measure A = μ.measure A
    rw [EReal.coe_ennreal_one, one_mul]
  mul_smul := by
    intro a b μ
    ext A
    show ((a * b : ENNReal):EReal) * μ.measure A = (a:EReal) * ((b:EReal) * μ.measure A)
    rw [EReal.coe_ennreal_mul, mul_assoc]
}

/-- Example 1.4.25 (Restriction of a measure) -/
@[instance_reducible]
def FinitelyAdditiveMeasure.restrict {X:Type*} {B: ConcreteBooleanAlgebra X} (μ: FinitelyAdditiveMeasure B) (A:Set X) (hA:B.measurable A) : FinitelyAdditiveMeasure (B.restrict A) :=
  {
    measure := fun E => μ.measure E
    measure_pos := fun E hE =>
      μ.measure_pos (Subtype.val '' E) ((B.restrict_iff hA E).mp hE)
    measure_empty := by
      simpa using μ.measure_empty
    measure_finite_additive := fun E F hE hF hdisj => by
      simpa [Set.image_union] using
        μ.measure_finite_additive (Subtype.val '' E) (Subtype.val '' F)
          ((B.restrict_iff hA E).mp hE) ((B.restrict_iff hA F).mp hF)
          (hdisj.image Subtype.val_injective.injOn (Set.subset_univ _) (Set.subset_univ _))
  }

/-- Example 1.4.26 (Counting a measure) -/
@[instance_reducible]
noncomputable def FinitelyAdditiveMeasure.counting (X:Type*) : FinitelyAdditiveMeasure (⊤  : ConcreteBooleanAlgebra X) :=
  {
    measure := fun E => ENat.card E
    measure_pos := fun _ _ => by positivity
    measure_empty := by simp
    measure_finite_additive := fun E F _ _ hdisj => by
      simp only [ENat.card_coe_set_eq, Set.encard_union_eq hdisj]
      norm_cast
  }

/-- Boolean algebras are closed under intersection. -/
lemma ConcreteBooleanAlgebra.inter_mem {X:Type*} (B: ConcreteBooleanAlgebra X) {E F : Set X}
    (hE : B.measurable E) (hF : B.measurable F) : B.measurable (E ∩ F) := by
  rw [Set.inter_eq_compl_compl_union_compl]
  exact B.compl_mem _ (B.union_mem _ _ (B.compl_mem E hE) (B.compl_mem F hF))

/-- Boolean algebras are closed under set difference. -/
lemma ConcreteBooleanAlgebra.diff_mem {X:Type*} (B: ConcreteBooleanAlgebra X) {E F : Set X}
    (hE : B.measurable E) (hF : B.measurable F) : B.measurable (E \ F) := by
  rw [Set.sdiff_eq]
  exact B.inter_mem hE (B.compl_mem F hF)

/-- Boolean algebras are closed under finite unions. -/
lemma ConcreteBooleanAlgebra.finite_biUnion_mem {X J:Type*} (B: ConcreteBooleanAlgebra X)
    {I: Finset J} {E: J → Set X} (hE: ∀ j, B.measurable (E j)) :
    B.measurable (⋃ j ∈ I, E j) := by
  classical
  refine Finset.induction_on I ?empty ?step
  · simpa using B.empty_mem
  · intro a s ha hs
    rw [Finset.set_biUnion_insert]
    exact B.union_mem _ _ (hE a) hs

/-- Exercise 1.4.20(i) -/
theorem FinitelyAdditiveMeasure.mono {X:Type*} {B: ConcreteBooleanAlgebra X} (μ: FinitelyAdditiveMeasure B) {E F : Set X} (hE : B.measurable E) (hF : B.measurable F) (hsub : E ⊆ F) : μ.measure E ≤ μ.measure F := by
  have hdiff := B.diff_mem hF hE
  have hdisj : Disjoint E (F \ E) := Set.disjoint_left.mpr fun _ hxE hxd => hxd.2 hxE
  have hunion : E ∪ (F \ E) = F := Set.union_sdiff_cancel hsub
  have hsum := μ.measure_finite_additive E (F \ E) hE hdiff hdisj
  rw [← hunion, hsum]
  exact le_add_of_nonneg_right (μ.measure_pos (F \ E) hdiff)

/-- Exercise 1.4.20(ii) -/
theorem FinitelyAdditiveMeasure.finite_additivity {X:Type*} {B: ConcreteBooleanAlgebra X} (μ: FinitelyAdditiveMeasure B) {J:Type*} {I: Finset J} {E: J → Set X} (hE: ∀ j:J, B.measurable (E j)) (hdisj: Set.univ.PairwiseDisjoint E) :
  μ.measure (⋃ j ∈ I, E j) = ∑ j ∈ I, μ.measure (E j) := by
  classical
  refine Finset.induction_on I ?empty ?step
  · simp [μ.measure_empty]
  · intro a s ha ih
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hunion : B.measurable (⋃ j ∈ s, E j) := B.finite_biUnion_mem hE
    have hdisj' : Disjoint (E a) (⋃ j ∈ s, E j) := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact hdisj (Set.mem_univ a) (Set.mem_univ j) (ne_of_mem_of_not_mem hj ha).symm
    rw [μ.measure_finite_additive (E a) (⋃ j ∈ s, E j) (hE a) hunion hdisj', ih]

/-- Exercise 1.4.20(iii) -/
theorem FinitelyAdditiveMeasure.finite_subadditivity {X:Type*} {B: ConcreteBooleanAlgebra X} (μ: FinitelyAdditiveMeasure B) {J:Type*} {I: Finset J} {E: J → Set X} (hE: ∀ j:J, B.measurable (E j)) :
  μ.measure (⋃ j ∈ I, E j) ≤ ∑ j ∈ I, μ.measure (E j) := by
  classical
  have htwo : ∀ {A C : Set X}, B.measurable A → B.measurable C →
      μ.measure (A ∪ C) ≤ μ.measure A + μ.measure C := by
    intro A C hA hC
    have hdiff := B.diff_mem hC hA
    have hdisj : Disjoint A (C \ A) := Set.disjoint_left.mpr fun _ hxA hxd => hxd.2 hxA
    have hunion : A ∪ (C \ A) = A ∪ C := Set.union_sdiff_self
    have hsum := μ.measure_finite_additive A (C \ A) hA hdiff hdisj
    rw [← hunion, hsum]
    exact add_le_add (le_refl _) (μ.mono hdiff hC Set.sdiff_subset)
  refine Finset.induction_on I ?empty ?step
  · simp [μ.measure_empty]
  · intro a s ha ih
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (htwo (hE a) (B.finite_biUnion_mem hE)).trans (add_le_add (le_refl _) ih)

/-- Exercise 1.4.20(iv) -/
theorem FinitelyAdditiveMeasure.mes_union_add_mes_inter {X:Type*} {B: ConcreteBooleanAlgebra X} (μ: FinitelyAdditiveMeasure B) {E F : Set X}
    (hE: B.measurable E) (hF: B.measurable F) :
  μ.measure (E ∪ F) + μ.measure (E ∩ F) = μ.measure E + μ.measure F := by
  have hinter := B.inter_mem hE hF
  have hdiff := B.diff_mem hF hE
  have hdisj₁ : Disjoint E (F \ E) := Set.disjoint_left.mpr fun _ hxE hxd => hxd.2 hxE
  have hdisj₂ : Disjoint (E ∩ F) (F \ E) :=
    Set.disjoint_left.mpr fun _ hx hxd => hxd.2 hx.1
  have h₁ : E ∪ (F \ E) = E ∪ F := Set.union_sdiff_self
  have h₂ : (E ∩ F) ∪ (F \ E) = F := by
    ext x
    simp [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hsum₁ := μ.measure_finite_additive E (F \ E) hE hdiff hdisj₁
  have hsum₂ := μ.measure_finite_additive (E ∩ F) (F \ E) hinter hdiff hdisj₂
  rw [← h₁, hsum₁, add_assoc, add_comm (μ.measure (F \ E)), ← hsum₂, h₂]

open Classical in
/-- Exercise 1.4.21 -/
theorem FinitelyAdditiveMeasure.finite_atomic_eq {I X: Type*} [Fintype I] {atoms: I → Set X} (h_part: IsPartition atoms) (μ : FinitelyAdditiveMeasure h_part.to_ConcreteBooleanAlgebra) : ∃! c : I → ENNReal, ∀ E, h_part.to_ConcreteBooleanAlgebra.measurable E → μ.measure E = ∑ i ∈ Finset.univ.filter (fun i => atoms i ⊆ E), c i := by
  -- [Exercise solution]
  let B := h_part.to_ConcreteBooleanAlgebra
  have hatom_meas : ∀ i : I, B.measurable (atoms i) := fun i => ⟨{i}, by simp⟩
  have hcoe_sum : ∀ (s : Finset I) (f : I → ENNReal),
      ((∑ i ∈ s, f i : ENNReal) : EReal) = ∑ i ∈ s, (f i : EReal) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_ennreal_add, ih]
  let c : I → ENNReal := fun i => (μ.measure (atoms i)).toENNReal
  refine ⟨c, ?_, ?_⟩
  · intro E hE
    obtain ⟨J, hJ⟩ := hE
    let S := Finset.univ.filter (fun i => atoms i ⊆ E)
    have hE_eq : E = ⋃ i ∈ S, atoms i := by
      ext x
      simp only [Set.mem_iUnion, exists_prop, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hxE
        have hxJ : x ∈ ⋃ i ∈ J, atoms i := hJ ▸ hxE
        rw [Set.mem_iUnion₂] at hxJ
        obtain ⟨i, hiJ, hxi⟩ := hxJ
        refine ⟨i, ?_, hxi⟩
        intro y hy
        rw [hJ]
        exact Set.mem_biUnion hiJ hy
      · rintro ⟨i, hiE, hxi⟩
        exact hiE hxi
    have hsum := μ.finite_additivity (I := S) hatom_meas h_part.1
    rw [← hE_eq] at hsum
    rw [hsum, hcoe_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact (EReal.coe_toENNReal (μ.measure_pos (atoms i) (hatom_meas i))).symm
  · intro c' hc'
    ext i
    have h_empty : μ.measure ∅ = ∑ j ∈ Finset.univ.filter (fun j => atoms j ⊆ ∅), c' j :=
      hc' ∅ B.empty_mem
    rw [μ.measure_empty] at h_empty
    have h_zero_of_empty : ∀ j, atoms j = ∅ → c' j = 0 := by
      intro j hj
      have hj_mem : j ∈ Finset.univ.filter (fun k => atoms k ⊆ ∅) := by simp [hj]
      have hle : (c' j : EReal) ≤ ∑ k ∈ Finset.univ.filter (fun k => atoms k ⊆ ∅), (c' k : EReal) := by
        rw [← hcoe_sum]
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (Finset.single_le_sum (fun _ _ => by simp) hj_mem)
      rw [← hcoe_sum, ← h_empty] at hle
      exact EReal.coe_ennreal_eq_zero.mp (le_antisymm hle (EReal.coe_ennreal_nonneg _))
    have hi_meas := hc' (atoms i) (hatom_meas i)
    have hfilter_sum : ∑ j ∈ Finset.univ.filter (fun j => atoms j ⊆ atoms i), c' j = c' i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Set.Subset.rfl⟩)]
      have hrest : ∑ j ∈ (Finset.univ.filter (fun j => atoms j ⊆ atoms i)).erase i, c' j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        have hsub : atoms j ⊆ atoms i := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
        apply h_zero_of_empty
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hxj
        exact (h_part.1 (Set.mem_univ j) (Set.mem_univ i) hne).le_bot ⟨hxj, hsub hxj⟩
      rw [hrest, add_zero]
    rw [hfilter_sum] at hi_meas
    have hci : (c i : EReal) = (c' i : EReal) := by
      rw [EReal.coe_toENNReal (μ.measure_pos (atoms i) (hatom_meas i)), hi_meas]
    exact EReal.coe_ennreal_injective hci.symm

/-- Definition 1.4.27 (Countably additive measure) -/
class CountablyAdditiveMeasure {X:Type*} (B: ConcreteSigmaAlgebra X) extends FinitelyAdditiveMeasure B.toConcreteBooleanAlgebra where
  measure_countable_additive : ∀ (E : ℕ → Set X), (∀ n, B.measurable (E n)) → Set.univ.PairwiseDisjoint E →
    measure (⋃ n, E n) = ∑' n, (measure (E n))

/-- The analogue of {name}`FinitelyAdditiveMeasure.ext` for countably additive measures.  The
underlying finitely additive measure is an instance-implicit parent field, so it is enough to
know the two agree on every set. -/
@[ext] theorem CountablyAdditiveMeasure.ext {X:Type*} {B: ConcreteSigmaAlgebra X}
    {μ ν : CountablyAdditiveMeasure B} (h : ∀ A, μ.measure A = ν.measure A) : μ = ν := by
  have hf : μ.toFinitelyAdditiveMeasure = ν.toFinitelyAdditiveMeasure :=
    FinitelyAdditiveMeasure.ext h
  cases μ with | mk hcount =>
  cases ν with | mk hcount' =>
  subst hf
  rfl

def FinitelyAdditiveMeasure.isCountablyAdditive {X:Type*} {B: ConcreteBooleanAlgebra X} (μ: FinitelyAdditiveMeasure B) : Prop :=
  B.isSigmaAlgebra ∧ ∀ (E : ℕ → Set X), (∀ n, B.measurable (E n)) → Set.univ.PairwiseDisjoint E →
    μ.measure (⋃ n, E n) = ∑' n, (μ.measure (E n))

@[instance_reducible]
def FinitelyAdditiveMeasure.isCountablyAdditive.toCountablyAdditive {X:Type*} {B: ConcreteBooleanAlgebra X} (μ: FinitelyAdditiveMeasure B) (h: μ.isCountablyAdditive) : CountablyAdditiveMeasure h.1.toSigmaAlgebra :=
  {
    measure := μ.measure
    measure_pos := μ.measure_pos
    measure_empty := μ.measure_empty
    measure_finite_additive := μ.measure_finite_additive
    measure_countable_additive := h.2
  }

/-- Example 1.4.28 -/
theorem FinitelyAdditiveMeasure.lebesgue_isCountablyAdditive (d:ℕ) : (FinitelyAdditiveMeasure.lebesgue d).isCountablyAdditive :=
  ⟨LebesgueMeasurable.boolean_algebra.isSigmaAlgebra d,
    fun _ hE hdisj => Lebesgue_measure.countable_union hE hdisj⟩

theorem FinitelyAdditiveMeasure.isCountablyAdditive_restrict_alg {X:Type*} {B B': ConcreteSigmaAlgebra X} (μ: CountablyAdditiveMeasure B) (hBB': B' ≤ B) : (μ.toFinitelyAdditiveMeasure.restrict_alg hBB').isCountablyAdditive :=
  ⟨B'.countable_union_mem, fun E hE hdisj =>
    μ.measure_countable_additive E (fun n => hBB' (E n) (hE n)) hdisj⟩

@[instance_reducible]
def CountablyAdditiveMeasure.restrict_alg {X:Type*} {B B': ConcreteSigmaAlgebra X} (μ: CountablyAdditiveMeasure B) (hBB' : B' ≤ B) : CountablyAdditiveMeasure B' :=
  {
    toFinitelyAdditiveMeasure := μ.toFinitelyAdditiveMeasure.restrict_alg hBB',
    measure_countable_additive := fun E hE hdisj =>
      μ.measure_countable_additive E (fun n => hBB' (E n) (hE n)) hdisj
  }

private lemma EReal.tsum_eq_coe_ennreal {ι : Type*} {f : ι → EReal} (hf : ∀ i, 0 ≤ f i) :
    ∑' i, f i = ((∑' i, (f i).toENNReal : ENNReal) : EReal) := by
  let φ : ENNReal →+ EReal := {
    toFun := (↑·)
    map_zero' := rfl
    map_add' := EReal.coe_ennreal_add
  }
  have h_coe : ∀ i, f i = ((f i).toENNReal : EReal) := fun i => (EReal.coe_toENNReal (hf i)).symm
  conv_lhs => arg 1; ext i; rw [h_coe i]
  exact (Summable.map_tsum CompleteLattice.summable φ continuous_coe_ennreal_ereal).symm

/-- Example 1.4.29 (Dirac measure) -/
theorem FinitelyAdditiveMeasure.dirac_isCountablyAdditive {X:Type*} (x₀:X) (B: ConcreteBooleanAlgebra X) (hB: B.isSigmaAlgebra) : (FinitelyAdditiveMeasure.dirac x₀ B).isCountablyAdditive := by
  -- [Exercise solution]
  refine ⟨hB, fun E _ hdisj => ?_⟩
  classical
  change (if x₀ ∈ ⋃ n, E n then (1 : EReal) else 0) = ∑' n, if x₀ ∈ E n then (1 : EReal) else 0
  by_cases hx : ∃ n₀ : ℕ, x₀ ∈ E n₀
  · obtain ⟨n₀, hn₀⟩ := hx
    have hxU : x₀ ∈ ⋃ n, E n := Set.mem_iUnion.mpr ⟨n₀, hn₀⟩
    have h_other : ∀ n, n ≠ n₀ → x₀ ∉ E n := fun n hne hxn =>
      (hdisj (Set.mem_univ n) (Set.mem_univ n₀) hne).le_bot ⟨hxn, hn₀⟩
    have h_term : ∀ n, (if x₀ ∈ E n then (1 : EReal) else 0) = if n = n₀ then 1 else 0 := by
      intro n
      by_cases h : n = n₀
      · subst h; simp [hn₀]
      · simp [h, h_other n h]
    simp_rw [h_term]
    rw [tsum_ite_eq]
    simp [hxU]
  · push Not at hx
    have hxU : x₀ ∉ ⋃ n, E n := by simpa [Set.mem_iUnion] using hx
    have h_term : ∀ n, (if x₀ ∈ E n then (1 : EReal) else 0) = 0 := fun n => by simp [hx n]
    simp_rw [h_term]
    simp [hxU]

/-- Example 1.4.29 (Counting measure) -/
theorem FinitelyAdditiveMeasure.counting_isCountablyAdditive {X:Type*} : (FinitelyAdditiveMeasure.counting X).isCountablyAdditive := by
  -- [Exercise solution]
  classical
  refine ⟨(⊤ : ConcreteSigmaAlgebra X).countable_union_mem, fun E _ hdisj => ?_⟩
  have hcard_tsum : ∀ S : Set X, ((ENat.card S : ENat) : EReal).toENNReal = ∑' _ : S, (1 : ENNReal) := by
    intro S
    by_cases hfin : S.Finite
    · let _ : Fintype S := hfin.fintype
      have _ : Finite S := hfin
      rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, tsum_fintype,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have h_nat : ((Fintype.card S : ENat) : EReal) = ((Fintype.card S : ENNReal) : EReal) := rfl
      rw [h_nat, EReal.toENNReal_coe]
    · have _ : Infinite S := Set.infinite_coe_iff.mpr hfin
      rw [ENat.card_eq_top_of_infinite]
      have htop : ((⊤ : ENat) : EReal).toENNReal = ⊤ := by norm_cast
      rw [htop]
      symm
      rw [tsum_eq_iSup_sum]
      refine iSup_eq_top.mpr fun b hb => ?_
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hb.ne
      obtain ⟨t, ht_sub, ht_card⟩ := (show S.Infinite from hfin).exists_subset_card_eq n
      let f : Finset S := (t.attach.map ⟨fun x : ↥t => (⟨x.1, ht_sub x.2⟩ : S),
        fun a b h => Subtype.ext (congrArg (Subtype.val : S → X) h)⟩)
      refine ⟨f, ?_⟩
      simpa [f, ht_card] using hn
  have h_pos : ∀ n, 0 ≤ (FinitelyAdditiveMeasure.counting X).measure (E n) := fun n =>
    (FinitelyAdditiveMeasure.counting X).measure_pos (E n) trivial
  rw [EReal.tsum_eq_coe_ennreal h_pos]
  have h_union_pos : 0 ≤ (FinitelyAdditiveMeasure.counting X).measure (⋃ n, E n) :=
    (FinitelyAdditiveMeasure.counting X).measure_pos (⋃ n, E n) trivial
  rw [← EReal.coe_toENNReal h_union_pos]
  congr 1
  change ((ENat.card (⋃ n, E n) : ENat) : EReal).toENNReal =
    ∑' n, ((ENat.card (E n) : ENat) : EReal).toENNReal
  simp_rw [hcard_tsum]
  let e : (↥(⋃ n, E n)) ≃ Σ n : ℕ, ↥(E n) := {
    toFun := fun x =>
      have hx : ∃ n, x.1 ∈ E n := Set.mem_iUnion.mp x.2
      ⟨hx.choose, ⟨x.1, hx.choose_spec⟩⟩
    invFun := fun p => ⟨p.2.1, Set.mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩
    left_inv := fun ⟨_, _⟩ => rfl
    right_inv := fun ⟨n, x, hx⟩ => by
      have hx' : ∃ m, x ∈ E m := Set.mem_iUnion.mp (Set.mem_iUnion.mpr ⟨n, hx⟩)
      have hne : hx'.choose = n := by
        by_contra h
        exact (hdisj (Set.mem_univ _) (Set.mem_univ n) h).le_bot ⟨hx'.choose_spec, hx⟩
      ext
      · exact hne
      · simp
  }
  rw [e.tsum_eq (fun _ : Σ n : ℕ, ↥(E n) => (1 : ENNReal))]
  exact tsum_sigma' (fun _ : Σ n : ℕ, ↥(E n) => (1 : ENNReal))

/-- Example 1.4.30 -/
@[instance_reducible]
def CountablyAdditiveMeasure.restrict {X:Type*} {B: ConcreteSigmaAlgebra X} (μ: CountablyAdditiveMeasure B) (A:Set X) (hA:B.measurable A) : CountablyAdditiveMeasure (B.restrict A) :=
  {
    toFinitelyAdditiveMeasure := μ.toFinitelyAdditiveMeasure.restrict A hA,
    measure_countable_additive := by
      -- [Exercise solution]
      intro E hE hdisj
      change μ.measure (Subtype.val '' ⋃ n, E n) = ∑' n, μ.measure (Subtype.val '' E n)
      have hE' : ∀ n, B.measurable (Subtype.val '' E n) := fun n =>
        (B.restrict_iff hA (E n)).mp (hE n)
      have hdisj' : Set.univ.PairwiseDisjoint (fun n => Subtype.val '' E n) := fun i _ j _ hij =>
        (hdisj (Set.mem_univ i) (Set.mem_univ j) hij).image Subtype.val_injective.injOn (Set.subset_univ _) (Set.subset_univ _)
      rw [Set.image_iUnion]
      exact μ.measure_countable_additive (fun n => Subtype.val '' E n) hE' hdisj'
  }

noncomputable instance CountablyAdditiveMeasure.instZero {X:Type*} (B: ConcreteSigmaAlgebra X) : Zero (CountablyAdditiveMeasure B) :=
  {
    zero := {
      toFinitelyAdditiveMeasure := 0
      measure_countable_additive := fun _ _ _ => tsum_zero.symm
    }
  }

noncomputable instance CountablyAdditiveMeasure.instAdd {X:Type*} {B: ConcreteSigmaAlgebra X} : Add (CountablyAdditiveMeasure B) :=
  {
    add := fun μ ν =>
      {
        toFinitelyAdditiveMeasure := μ.toFinitelyAdditiveMeasure + ν.toFinitelyAdditiveMeasure
        measure_countable_additive := by
          -- [Exercise solution]
          intro E hE hdisj
          show μ.measure (⋃ n, E n) + ν.measure (⋃ n, E n) = ∑' n, (μ.measure (E n) + ν.measure (E n))
          rw [μ.measure_countable_additive E hE hdisj, ν.measure_countable_additive E hE hdisj]
          rw [EReal.tsum_eq_coe_ennreal (fun n => μ.measure_pos (E n) (hE n)),
              EReal.tsum_eq_coe_ennreal (fun n => ν.measure_pos (E n) (hE n)),
              EReal.tsum_eq_coe_ennreal (fun n => add_nonneg (μ.measure_pos (E n) (hE n)) (ν.measure_pos (E n) (hE n)))]
          rw [← EReal.coe_ennreal_add]
          congr 1
          have h_pt : ∀ n, (μ.measure (E n) + ν.measure (E n)).toENNReal =
              (μ.measure (E n)).toENNReal + (ν.measure (E n)).toENNReal := fun n =>
            EReal.toENNReal_add (μ.measure_pos (E n) (hE n)) (ν.measure_pos (E n) (hE n))
          simp_rw [h_pt]
          exact tsum_add.symm
      }
  }

noncomputable instance CountablyAdditiveMeasure.instAddCommMonoid {X:Type*} {B: ConcreteSigmaAlgebra X} : AddCommMonoid (CountablyAdditiveMeasure B) :=
{
  add_assoc := by
    intro μ ν ρ
    ext A
    exact add_assoc _ _ _
  zero_add := by
    intro μ
    ext A
    exact zero_add _
  add_zero := by
    intro μ
    ext A
    exact add_zero _
  add_comm := by
    intro μ ν
    ext A
    exact add_comm _ _
  nsmul := nsmulRec
}

/-- Exercise 1.4.22(i) -/
noncomputable instance CountablyAdditiveMeasure.instSmul {X:Type*} {B: ConcreteSigmaAlgebra X} : SMul ENNReal (CountablyAdditiveMeasure B) :=
{
    smul := fun c μ =>
        {
        toFinitelyAdditiveMeasure := c • μ.toFinitelyAdditiveMeasure
        measure_countable_additive := by
          -- [Exercise solution]
          intro E hE hdisj
          show (c : EReal) * μ.measure (⋃ n, E n) = ∑' n, (c : EReal) * μ.measure (E n)
          rw [μ.measure_countable_additive E hE hdisj]
          rw [EReal.tsum_eq_coe_ennreal (fun n => μ.measure_pos (E n) (hE n)),
              EReal.tsum_eq_coe_ennreal (fun n => mul_nonneg (EReal.coe_ennreal_nonneg c) (μ.measure_pos (E n) (hE n)))]
          rw [← EReal.coe_ennreal_mul]
          congr 1
          have h_pt : ∀ n, ((c : EReal) * μ.measure (E n)).toENNReal = c * (μ.measure (E n)).toENNReal := fun n => by
            rw [EReal.toENNReal_mul (EReal.coe_ennreal_nonneg c), EReal.toENNReal_coe]
          simp_rw [h_pt]
          exact (ENNReal.tsum_mul_left).symm
        }
}

noncomputable instance CountablyAdditiveMeasure.instDistribMulAction {X:Type*} {B: ConcreteSigmaAlgebra X}
    [hB : Fact (∀ A : Set X, B.measurable A)] : DistribMulAction ENNReal (CountablyAdditiveMeasure B) :=
{
  smul_zero := by
    intro c
    ext A
    exact mul_zero _
  -- NOTE: `smul_add` is left open on purpose.  Pointwise it asks for
  -- `c * (μ A + ν A) = c * μ A + c * ν A` for an *arbitrary* set `A`, but `EReal` is only
  -- distributive on nonnegative summands ({name}`EReal.left_distrib_of_nonneg`), and
  -- {name}`FinitelyAdditiveMeasure.measure_pos` constrains the sign of `μ A` only for
  -- `B`-measurable `A`.  So this field is not provable as the definitions currently stand;
  -- see the discussion on the PR that restored this file to the build.
  smul_add := by
    -- [Exercise solution] (Upstream statement fix: added `[Fact (∀ A : Set X, B.measurable A)]` because `measure_pos` only constrains `B`-measurable sets; e.g. on `B = ⊥ : ConcreteSigmaAlgebra Bool` with `μ {true} = 2`, `ν {true} = -1`, `c = ⊤`, `c * (μ + ν) {true} = ⊤ ≠ ⊥ = c * μ {true} + c * ν {true}`)
    intro c μ ν
    ext A
    show ((c : ENNReal) : EReal) * (μ.measure A + ν.measure A) =
      ((c : ENNReal) : EReal) * μ.measure A + ((c : ENNReal) : EReal) * ν.measure A
    exact EReal.left_distrib_of_nonneg (μ.measure_pos A (hB.out A)) (ν.measure_pos A (hB.out A))
  one_smul := by
    intro μ
    ext A
    show ((1:ENNReal):EReal) * μ.measure A = μ.measure A
    rw [EReal.coe_ennreal_one, one_mul]
  mul_smul := by
    intro a b μ
    ext A
    show ((a * b : ENNReal):EReal) * μ.measure A = (a:EReal) * ((b:EReal) * μ.measure A)
    rw [EReal.coe_ennreal_mul, mul_assoc]
}

/-- Exercise 1.4.22(ii) -/
@[instance_reducible]
noncomputable def CountablyAdditiveMeasure.sum {X:Type*} {B: ConcreteSigmaAlgebra X} (μ: ℕ → CountablyAdditiveMeasure B) : CountablyAdditiveMeasure B :=
  {
    toFinitelyAdditiveMeasure := {
      measure := fun A => ∑' n, (μ n).toFinitelyAdditiveMeasure.measure A
      measure_pos := by
        -- [Exercise solution]
        intro A hA
        rw [EReal.tsum_eq_coe_ennreal (fun n => (μ n).measure_pos A hA)]
        exact EReal.coe_ennreal_nonneg _
      measure_empty := by
        -- [Exercise solution]
        simp [fun n => (μ n).measure_empty]
      measure_finite_additive := by
        -- [Exercise solution]
        intro E F hE hF hdisj
        have h_eq : ∀ n, (μ n).measure (E ∪ F) = (μ n).measure E + (μ n).measure F :=
          fun n => (μ n).measure_finite_additive E F hE hF hdisj
        simp_rw [h_eq]
        rw [EReal.tsum_eq_coe_ennreal (fun n => add_nonneg ((μ n).measure_pos E hE) ((μ n).measure_pos F hF)),
            EReal.tsum_eq_coe_ennreal (fun n => (μ n).measure_pos E hE),
            EReal.tsum_eq_coe_ennreal (fun n => (μ n).measure_pos F hF),
            ← EReal.coe_ennreal_add]
        congr 1
        have h_pt : ∀ n, ((μ n).measure E + (μ n).measure F).toENNReal =
            ((μ n).measure E).toENNReal + ((μ n).measure F).toENNReal := fun n =>
          EReal.toENNReal_add ((μ n).measure_pos E hE) ((μ n).measure_pos F hF)
        simp_rw [h_pt]
        exact tsum_add
    }
    measure_countable_additive := by
      -- [Exercise solution]
      intro E hE hdisj
      have h_eq : ∀ k, (μ k).measure (⋃ n, E n) = ∑' n, (μ k).measure (E n) :=
        fun k => (μ k).measure_countable_additive E hE hdisj
      simp_rw [h_eq]
      rw [EReal.tsum_eq_coe_ennreal (fun k => by
        rw [EReal.tsum_eq_coe_ennreal (fun n => (μ k).measure_pos (E n) (hE n))]
        exact EReal.coe_ennreal_nonneg _)]
      rw [EReal.tsum_eq_coe_ennreal (fun n => by
        rw [EReal.tsum_eq_coe_ennreal (fun k => (μ k).measure_pos (E n) (hE n))]
        exact EReal.coe_ennreal_nonneg _)]
      congr 1
      have h_lhs : ∀ k, (∑' n, (μ k).measure (E n)).toENNReal = ∑' n, ((μ k).measure (E n)).toENNReal := fun k => by
        rw [EReal.tsum_eq_coe_ennreal (fun n => (μ k).measure_pos (E n) (hE n))]
        simp
      have h_rhs : ∀ n, (∑' k, (μ k).measure (E n)).toENNReal = ∑' k, ((μ k).measure (E n)).toENNReal := fun n => by
        rw [EReal.tsum_eq_coe_ennreal (fun k => (μ k).measure_pos (E n) (hE n))]
        simp
      simp_rw [h_lhs, h_rhs]
      exact tsum_comm
  }

open MeasureTheory

noncomputable def CountablyAdditiveMeasure.toMeasure {X:Type*} {B: ConcreteSigmaAlgebra X} (μ: CountablyAdditiveMeasure B) :
  @Measure X B.measurableSpace :=
  let _measurable := B.measurableSpace
  -- [Exercise solution]
  Measure.ofMeasurable
    (fun E _ => (μ.measure E).toENNReal)
    (by simp [μ.measure_empty])
    (fun {f} hf hdisj => by
      have hdisj' : Set.univ.PairwiseDisjoint f := fun i _ j _ hij => hdisj hij
      have hca := μ.measure_countable_additive f hf hdisj'
      rw [EReal.tsum_eq_coe_ennreal (fun n => μ.measure_pos (f n) (hf n))] at hca
      have hca' := congrArg EReal.toENNReal hca
      simpa using hca')

noncomputable def FinitelyAdditiveMeasure.isCountablyAdditive.toMeasure {X:Type*} {B: ConcreteBooleanAlgebra X} {μ: FinitelyAdditiveMeasure B} (h: μ.isCountablyAdditive) :
  @Measure X h.1.toSigmaAlgebra.measurableSpace := h.toCountablyAdditive.toMeasure

@[instance_reducible]
noncomputable def Measure.toCountablyAdditiveMeasure {X:Type*} [M : MeasurableSpace X] (μ: Measure X) : CountablyAdditiveMeasure M.sigmaAlgebra :=
  {
    toFinitelyAdditiveMeasure := {
      measure E := μ.measureOf E
      measure_pos := fun _ _ => by
        -- [Exercise solution]
        exact EReal.coe_ennreal_nonneg _
      measure_empty := by
        -- [Exercise solution]
        simp
      measure_finite_additive := fun E F _ hF hdisj => by
        -- [Exercise solution]
        show ((μ (E ∪ F) : ENNReal) : EReal) = ((μ E : ENNReal) : EReal) + ((μ F : ENNReal) : EReal)
        rw [measure_union₀ (MeasurableSet.nullMeasurableSet hF) hdisj.aedisjoint, EReal.coe_ennreal_add]
    }
    measure_countable_additive := by
      -- [Exercise solution]
      intro E hE hdisj
      have hdisj' : Pairwise (Function.onFun Disjoint E) := fun i j hij =>
        hdisj (Set.mem_univ i) (Set.mem_univ j) hij
      show ((μ (⋃ n, E n) : ENNReal) : EReal) = ∑' n, ((μ (E n) : ENNReal) : EReal)
      rw [measure_iUnion hdisj' hE, EReal.tsum_eq_coe_ennreal (fun _ => EReal.coe_ennreal_nonneg _)]
      simp
  }

/-- Exercise 1.4.23(i) -/
theorem Measure.countable_subadditivity {X:Type*} [MeasurableSpace X] (μ: Measure X) {E : ℕ → Set X} (hE: ∀ n, MeasurableSet (E n)) :
  μ.measureOf (⋃ n, E n) ≤ ∑' n, μ.measureOf (E n) := by
  -- [Exercise solution]
  exact measure_iUnion_le (μ := μ) E

/-- Exercise 1.4.23(ii) -/
theorem Measure.upwards_mono {X:Type*} [MeasurableSpace X] (μ: Measure X) {E : ℕ → Set X} (hE: ∀ n, MeasurableSet (E n))
  (hmono : Monotone E) : μ (⋃ n, E n) = ⨆ n, μ.measureOf (E n) := by
  -- [Exercise solution]
  let D : ℕ → Set X := fun n => match n with
    | 0 => E 0
    | k + 1 => E (k + 1) \ E k
  have hD_meas : ∀ n, MeasurableSet (D n) := fun n => by
    cases n with
    | zero => exact hE 0
    | succ k => exact (hE (k + 1)).diff (hE k)
  have hD_disj : Pairwise (Function.onFun Disjoint D) := by
    have hlt : ∀ i j, i < j → Disjoint (D i) (D j) := by
      intro i j hij
      cases j with
      | zero => omega
      | succ k =>
        have hik : i ≤ k := Nat.lt_succ_iff.mp hij
        have hDi_sub : D i ⊆ E k := by
          cases i with
          | zero => exact hmono hik
          | succ m => exact Set.sdiff_subset.trans (hmono hik)
        exact Set.disjoint_left.mpr fun x hxi hxj => hxj.2 (hDi_sub hxi)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  have hD_fin : ∀ N, (⋃ n ∈ Finset.range (N + 1), D n) = E N := by
    intro N
    induction N with
    | zero => simp [D]
    | succ k ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm, ih]
      ext x
      simp only [D, Set.mem_union, Set.mem_sdiff]
      constructor
      · rintro (hx | ⟨hx, _⟩)
        · exact hmono (Nat.le_succ k) hx
        · exact hx
      · intro hx
        by_cases hxk : x ∈ E k
        · exact Or.inl hxk
        · exact Or.inr ⟨hx, hxk⟩
  have hD_union : (⋃ n, D n) = ⋃ n, E n := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hxn⟩
      cases n with
      | zero => exact ⟨0, hxn⟩
      | succ k => exact ⟨k + 1, hxn.1⟩
    · rintro ⟨n, hxn⟩
      have hx_fin : x ∈ ⋃ k ∈ Finset.range (n + 1), D k := (hD_fin n).symm ▸ hxn
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hx_fin
      obtain ⟨k, _, hxk⟩ := hx_fin
      exact ⟨k, hxk⟩
  have h_fin_add : ∀ N, μ (⋃ n ∈ Finset.range N, D n) = ∑ n ∈ Finset.range N, μ (D n) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
      have hdisj_k : Disjoint (D k) (⋃ n ∈ Finset.range k, D n) := by
        rw [Set.disjoint_iUnion₂_right]
        intro n hn
        exact hD_disj (ne_of_lt (Finset.mem_range.mp hn)).symm
      have hmeas_u : MeasurableSet (⋃ n ∈ Finset.range k, D n) :=
        MeasurableSet.biUnion (Set.to_countable _) fun n _ => hD_meas n
      rw [measure_union₀ hmeas_u.nullMeasurableSet hdisj_k.aedisjoint, ih]
  have h_sum_eq : ∀ N, μ (E N) = ∑ n ∈ Finset.range (N + 1), μ (D n) := by
    intro N
    rw [← hD_fin N]
    exact h_fin_add (N + 1)
  rw [← hD_union, measure_iUnion hD_disj hD_meas, ENNReal.tsum_eq_iSup_nat]
  apply le_antisymm
  · refine iSup_le fun N => ?_
    cases N with
    | zero => simp
    | succ k =>
      rw [← h_sum_eq k]
      exact le_iSup (fun m => μ.measureOf (E m)) k
  · refine iSup_le fun N => ?_
    change μ (E N) ≤ ⨆ i, ∑ x ∈ Finset.range i, μ (D x)
    rw [h_sum_eq N]
    exact le_iSup (fun i => ∑ x ∈ Finset.range i, μ (D x)) (N + 1)

/-- Exercise 1.4.23(iii) -/
theorem Measure.downwards_mono {X:Type*} [MeasurableSpace X] (μ: Measure X) {E : ℕ → Set X} (hE: ∀ n, MeasurableSet (E n))
  (hmono : Antitone E) (hfin : ∃ n, μ (E n) < ⊤) : μ (⋂ n, E n) = ⨅ n, μ.measureOf (E n) := by
  -- [Exercise solution]
  obtain ⟨n₀, hn₀⟩ := hfin
  let F : ℕ → Set X := fun n => E n₀ \ E (n + n₀)
  have hF_meas : ∀ n, MeasurableSet (F n) := fun n => (hE n₀).diff (hE (n + n₀))
  have hF_mono : Monotone F := fun i j hij =>
    Set.sdiff_subset_sdiff_right (hmono (Nat.add_le_add_right hij n₀))
  have hF_union : (⋃ n, F n) = E n₀ \ ⋂ n, E n := by
    ext x
    simp only [F, Set.mem_iUnion, Set.mem_sdiff, Set.mem_iInter, not_forall]
    constructor
    · rintro ⟨n, hxn₀, hxn⟩
      exact ⟨hxn₀, ⟨n + n₀, hxn⟩⟩
    · rintro ⟨hxn₀, ⟨k, hxk⟩⟩
      by_cases hk : k ≤ n₀
      · exact False.elim (hxk (hmono hk hxn₀))
      · refine ⟨k - n₀, hxn₀, ?_⟩
        rwa [Nat.sub_add_cancel (le_of_not_ge hk)]
  have h_up := _root_.Measure.upwards_mono μ hF_meas hF_mono
  rw [hF_union] at h_up
  have h_inter_meas : MeasurableSet (⋂ n, E n) := MeasurableSet.iInter hE
  have h_split_inter : μ (E n₀) = μ (⋂ n, E n) + μ (E n₀ \ ⋂ n, E n) := by
    have hun : (⋂ n, E n) ∪ (E n₀ \ ⋂ n, E n) = E n₀ :=
      Set.union_sdiff_cancel (Set.iInter_subset E n₀)
    have hdisj : Disjoint (⋂ n, E n) (E n₀ \ ⋂ n, E n) :=
      Set.disjoint_left.mpr fun _ hx hxd => hxd.2 hx
    conv_lhs => rw [← hun]
    exact measure_union₀ ((hE n₀).diff h_inter_meas).nullMeasurableSet hdisj.aedisjoint
  have h_split_n : ∀ n, μ (E n₀) = μ (E (n + n₀)) + μ (F n) := by
    intro n
    have hun : E (n + n₀) ∪ F n = E n₀ :=
      Set.union_sdiff_cancel (hmono (Nat.le_add_left n₀ n))
    have hdisj : Disjoint (E (n + n₀)) (F n) :=
      Set.disjoint_left.mpr fun _ hx hxd => hxd.2 hx
    conv_lhs => rw [← hun]
    exact measure_union₀ (hF_meas n).nullMeasurableSet hdisj.aedisjoint
  apply le_antisymm
  · exact le_iInf fun n => measure_mono (Set.iInter_subset E n)
  · have h_fin_diff : μ (E n₀ \ ⋂ n, E n) ≠ ⊤ := by
      have hle : μ (E n₀ \ ⋂ n, E n) ≤ μ (E n₀) := measure_mono Set.sdiff_subset
      exact ne_top_of_le_ne_top hn₀.ne hle
    have h_bound : (⨅ k, μ.measureOf (E k)) + μ (E n₀ \ ⋂ n, E n) ≤
        μ (⋂ n, E n) + μ (E n₀ \ ⋂ n, E n) := by
      rw [← h_split_inter, h_up, ENNReal.add_iSup]
      refine iSup_le fun n => ?_
      calc (⨅ k, μ.measureOf (E k)) + μ (F n)
          ≤ μ.measureOf (E (n + n₀)) + μ (F n) := add_le_add (iInf_le _ (n + n₀)) le_rfl
        _ = μ (E n₀) := (h_split_n n).symm
    exact (ENNReal.add_le_add_iff_right h_fin_diff).mp h_bound

theorem Measure.downwards_mono_counter : ∃ (X:Type) (M: MeasurableSpace X) (μ: Measure X) (E : ℕ → Set X) (hE: ∀ n, MeasurableSet (E n))
  (hmono : Antitone E), μ (⋂ n, E n) ≠ ⨅ n, μ.measureOf (E n) := by
  -- [Exercise solution]
  let _ : MeasurableSpace ℕ := (⊤ : ConcreteSigmaAlgebra ℕ).measurableSpace
  let μ : @Measure ℕ (⊤ : ConcreteSigmaAlgebra ℕ).measurableSpace :=
    (FinitelyAdditiveMeasure.counting_isCountablyAdditive (X := ℕ)).toMeasure
  refine ⟨ℕ, (⊤ : ConcreteSigmaAlgebra ℕ).measurableSpace, μ, Set.Ici, fun _ => trivial,
    fun i j hij => Set.Ici_subset_Ici.mpr hij, ?_⟩
  have h_inter : (⋂ n : ℕ, Set.Ici n) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    exact ⟨x + 1, Nat.lt_succ_self x⟩
  have h_meas_n : ∀ n : ℕ, μ.measureOf (Set.Ici n) = ⊤ := fun n => by
    change μ (Set.Ici n) = ⊤
    dsimp [μ, FinitelyAdditiveMeasure.isCountablyAdditive.toMeasure, CountablyAdditiveMeasure.toMeasure]
    rw [Measure.ofMeasurable_apply (Set.Ici n) (trivial : MeasurableSet (Set.Ici n))]
    change ((ENat.card (Set.Ici n) : ENat) : EReal).toENNReal = ⊤
    have hinf : (Set.Ici n).Infinite := Set.Ici_infinite n
    have _ : Infinite ↥(Set.Ici n) := Set.infinite_coe_iff.mpr hinf
    rw [ENat.card_eq_top_of_infinite]
    norm_cast
  have h_inf : (⨅ n : ℕ, μ.measureOf (Set.Ici n)) = ⊤ := by
    simp [h_meas_n]
  rw [h_inter, h_inf]
  simp

/-- A sequence of sets converges pointwise to a set when their indicator functions converge pointwise. -/
def Set.PointwiseConvergesTo {X:Type*} (E : ℕ → Set X) (E' : Set X) : Prop :=
  _root_.PointwiseConvergesTo (fun n ↦ (E n).indicator (1 : X → ℝ)) (E'.indicator 1)

/-- Exercise 1.4.24 (i) (Dominated convergence for sets) -/
theorem Measure.measurable_of_lim {X:Type*} [MeasurableSpace X] (μ: Measure X) {E : ℕ → Set X} (hE: ∀ n, MeasurableSet (E n))
  {E' : Set X} (hlim : Set.PointwiseConvergesTo E E') : MeasurableSet E' := by
  -- [Exercise solution]
  have h_eq : E' = ⋃ N : ℕ, ⋂ k : ℕ, E (N + k) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_iInter]
    have hx_lim := hlim x
    constructor
    · intro hxE'
      have h1 : E'.indicator (1 : X → ℝ) x = 1 := Set.indicator_of_mem hxE' 1
      rw [h1] at hx_lim
      rw [Metric.tendsto_atTop] at hx_lim
      obtain ⟨N, hN⟩ := hx_lim (1 / 2) (by norm_num)
      refine ⟨N, fun k => ?_⟩
      have hdist := hN (N + k) (Nat.le_add_right N k)
      dsimp only at hdist
      by_contra hnot
      have h0 : (E (N + k)).indicator (1 : X → ℝ) x = 0 := Set.indicator_of_notMem hnot 1
      rw [h0, Real.dist_eq] at hdist
      norm_num at hdist
    · rintro ⟨N, hN⟩
      have hev : ∀ᶠ n in Filter.atTop, (E n).indicator (1 : X → ℝ) x = 1 :=
        Filter.eventually_atTop.mpr ⟨N, fun n hn => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
          exact Set.indicator_of_mem (hN k) 1⟩
      have h_eq1 : E'.indicator (1 : X → ℝ) x = 1 :=
        tendsto_nhds_unique hx_lim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      by_contra hnot
      have h0 : E'.indicator (1 : X → ℝ) x = 0 := Set.indicator_of_notMem hnot 1
      linarith
  rw [h_eq]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => hE (N + k)

/-- Exercise 1.4.24 (ii) (Dominated convergence for sets) -/
theorem Measure.measure_of_lim {X:Type*} [MeasurableSpace X] (μ: Measure X) {E : ℕ → Set X} (hE: ∀ n, MeasurableSet (E n))
  {E' F : Set X} (hlim : Set.PointwiseConvergesTo E E') (hF : MeasurableSet F) (hfin : μ F < ⊤) (hcon : ∀ n, E n ⊆ F) :
  Filter.atTop.Tendsto (fun n ↦ μ (E n)) (nhds (μ E')) := by
  -- [Exercise solution]
  let A : ℕ → Set X := fun N => ⋂ k : ℕ, E (N + k)
  let B : ℕ → Set X := fun N => ⋃ k : ℕ, E (N + k)
  have hA_meas : ∀ N, MeasurableSet (A N) := fun N => MeasurableSet.iInter fun k => hE (N + k)
  have hB_meas : ∀ N, MeasurableSet (B N) := fun N => MeasurableSet.iUnion fun k => hE (N + k)
  have hA_mono : Monotone A := fun i j hij x hx => by
    simp only [A, Set.mem_iInter] at hx ⊢
    intro k
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [show i + m + k = i + (m + k) by omega]
    exact hx (m + k)
  have hB_antitone : Antitone B := fun i j hij x hx => by
    simp only [B, Set.mem_iUnion] at hx ⊢
    obtain ⟨k, hxk⟩ := hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact ⟨m + k, by rwa [show i + (m + k) = i + m + k by omega]⟩
  have hA_union : (⋃ N, A N) = E' := by
    ext x
    simp only [A, Set.mem_iUnion, Set.mem_iInter]
    have hx_lim := hlim x
    constructor
    · rintro ⟨N, hN⟩
      have hev : ∀ᶠ n in Filter.atTop, (E n).indicator (1 : X → ℝ) x = 1 :=
        Filter.eventually_atTop.mpr ⟨N, fun n hn => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
          exact Set.indicator_of_mem (hN k) 1⟩
      have h_eq1 : E'.indicator (1 : X → ℝ) x = 1 :=
        tendsto_nhds_unique hx_lim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      by_contra hnot
      have h0 : E'.indicator (1 : X → ℝ) x = 0 := Set.indicator_of_notMem hnot 1
      linarith
    · intro hxE'
      have h1 : E'.indicator (1 : X → ℝ) x = 1 := Set.indicator_of_mem hxE' 1
      rw [h1, Metric.tendsto_atTop] at hx_lim
      obtain ⟨N, hN⟩ := hx_lim (1 / 2) (by norm_num)
      refine ⟨N, fun k => ?_⟩
      have hdist := hN (N + k) (Nat.le_add_right N k)
      dsimp only at hdist
      by_contra hnot
      have h0 : (E (N + k)).indicator (1 : X → ℝ) x = 0 := Set.indicator_of_notMem hnot 1
      rw [h0, Real.dist_eq] at hdist
      norm_num at hdist
  have hB_inter : (⋂ N, B N) = E' := by
    ext x
    simp only [B, Set.mem_iInter, Set.mem_iUnion]
    have hx_lim := hlim x
    constructor
    · intro hxB
      by_contra hnot
      have h0 : E'.indicator (1 : X → ℝ) x = 0 := Set.indicator_of_notMem hnot 1
      rw [h0, Metric.tendsto_atTop] at hx_lim
      obtain ⟨N, hN⟩ := hx_lim (1 / 2) (by norm_num)
      obtain ⟨k, hxk⟩ := hxB N
      have hdist := hN (N + k) (Nat.le_add_right N k)
      dsimp only at hdist
      have h1 : (E (N + k)).indicator (1 : X → ℝ) x = 1 := Set.indicator_of_mem hxk 1
      rw [h1, Real.dist_eq] at hdist
      norm_num at hdist
    · intro hxE' N
      have h1 : E'.indicator (1 : X → ℝ) x = 1 := Set.indicator_of_mem hxE' 1
      rw [h1, Metric.tendsto_atTop] at hx_lim
      obtain ⟨M, hM⟩ := hx_lim (1 / 2) (by norm_num)
      have hdist := hM (N + M) (Nat.le_add_left M N)
      dsimp only at hdist
      refine ⟨M, ?_⟩
      by_contra hnot
      have h0 : (E (N + M)).indicator (1 : X → ℝ) x = 0 := Set.indicator_of_notMem hnot 1
      rw [h0, Real.dist_eq] at hdist
      norm_num at hdist
  have hB0_fin : μ (B 0) < ⊤ := by
    have hB0_sub : B 0 ⊆ F := Set.iUnion_subset fun k => hcon (0 + k)
    exact lt_of_le_of_lt (measure_mono hB0_sub) hfin
  have h_up := _root_.Measure.upwards_mono μ hA_meas hA_mono
  have h_down := _root_.Measure.downwards_mono μ hB_meas hB_antitone ⟨0, hB0_fin⟩
  rw [hA_union] at h_up
  rw [hB_inter] at h_down
  have h_tendA : Filter.atTop.Tendsto (fun N => μ (A N)) (nhds (μ E')) := by
    rw [h_up]
    exact tendsto_atTop_iSup fun i j hij => measure_mono (hA_mono hij)
  have h_tendB : Filter.atTop.Tendsto (fun N => μ (B N)) (nhds (μ E')) := by
    rw [h_down]
    exact tendsto_atTop_iInf fun i j hij => measure_mono (hB_antitone hij)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h_tendA h_tendB ?_ ?_
  · intro N
    exact measure_mono (Set.iInter_subset (fun k => E (N + k)) 0)
  · intro N
    exact measure_mono (Set.subset_iUnion (fun k => E (N + k)) 0)

/-- Exercise 1.4.24 (iii) (Dominated convergence for sets) -/
theorem Measure.measure_of_lim_counter : ∃ (X:Type) (M:MeasurableSpace X) (μ: Measure X) (E : ℕ → Set X) (hE: ∀ n, MeasurableSet (E n))
  (E' F : Set X) (hlim : Set.PointwiseConvergesTo E E') (hF : MeasurableSet F) (hcon : ∀ n, E n ⊆ F),
  ¬ Filter.atTop.Tendsto (fun n ↦ μ (E n)) (nhds (μ E')) := by
  -- [Exercise solution]
  let _ : MeasurableSpace ℕ := (⊤ : ConcreteSigmaAlgebra ℕ).measurableSpace
  let μ : @Measure ℕ (⊤ : ConcreteSigmaAlgebra ℕ).measurableSpace :=
    (FinitelyAdditiveMeasure.counting_isCountablyAdditive (X := ℕ)).toMeasure
  let E : ℕ → Set ℕ := fun n => {n}
  refine ⟨ℕ, (⊤ : ConcreteSigmaAlgebra ℕ).measurableSpace, μ, E, fun _ => trivial,
    ∅, Set.univ, ?_, trivial, fun _ _ _ => trivial, ?_⟩
  · intro x
    have hev : ∀ᶠ n in Filter.atTop, (E n).indicator (1 : ℕ → ℝ) x = 0 :=
      Filter.eventually_atTop.mpr ⟨x + 1, fun n hn => by
        apply Set.indicator_of_notMem
        simp only [E, Set.mem_singleton_iff]
        omega⟩
    have h_zero : (∅ : Set ℕ).indicator (1 : ℕ → ℝ) x = 0 := by simp
    rw [h_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  · intro htend
    have h_meas : ∀ n, μ (E n) = 1 := fun n => by
      dsimp [μ, FinitelyAdditiveMeasure.isCountablyAdditive.toMeasure, CountablyAdditiveMeasure.toMeasure]
      rw [Measure.ofMeasurable_apply (E n) (trivial : MeasurableSet (E n))]
      change ((ENat.card ({n} : Set ℕ) : ENat) : EReal).toENNReal = 1
      simp only [ENat.card_coe_set_eq, Set.encard_singleton]
      rw [show ((1 : ENat) : EReal) = ((1 : ENNReal) : EReal) by rfl, EReal.toENNReal_coe]
    have h_empty : μ ∅ = 0 := by simp
    rw [h_empty] at htend
    simp_rw [h_meas] at htend
    have h01 : (1 : ENNReal) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ENNReal))) htend
    exact one_ne_zero h01

/-- Exercise 1.4.25 -/
theorem Measure.on_countable {X:Type*} [Countable X] [M: MeasurableSpace X] (hM: M = ⊤) (μ: Measure X) :
  ∃! c : X → ENNReal, ∀ E : Set X, μ E = ∑' x : E, c x := by
  -- [Exercise solution]
  refine ⟨fun x => μ {x}, ?_, ?_⟩
  · intro E
    have hE_eq : E = ⋃ x : E, ({x.1} : Set X) := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_singleton_iff]
      exact ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, fun ⟨⟨z, hz⟩, hyz⟩ => hyz ▸ hz⟩
    have hdisj : Pairwise (Function.onFun Disjoint (fun x : E => ({x.1} : Set X))) := by
      intro a b hab
      simp only [Function.onFun, Set.disjoint_singleton]
      intro heq
      exact hab (Subtype.ext heq)
    have hmeas : ∀ x : E, MeasurableSet ({x.1} : Set X) := fun _ => by rw [hM]; trivial
    conv_lhs => rw [hE_eq]
    exact measure_iUnion hdisj hmeas
  · intro c' hc'
    ext x
    have h := hc' {x}
    have hsum : (∑' y : ({x} : Set X), c' y) = c' x := by
      rw [tsum_eq_single ⟨x, Set.mem_singleton x⟩]
      rintro ⟨y, hy⟩ hne
      exact False.elim (hne (Subtype.ext (Set.mem_singleton_iff.mp hy)))
    rw [hsum] at h
    exact h.symm

-- Definition 1.4.31
#check Measure.IsComplete

#check NullMeasurableSpace

#check Measure.completion

/-- Exercise 1.4.26 (Completion) -/
theorem Measure.completion_lt {X:Type*} [M : MeasurableSpace X] (μ: Measure X) (M' : MeasurableSpace X) (μ' : @Measure X M')
  (hcomplete : μ'.IsComplete) (hMM' : M ≤ M') (hμ : ∀ E, M.MeasurableSet' E → μ E = μ' E) : ∀ E : Set X, @NullMeasurableSet X M E μ → (M'.MeasurableSet' E ∧ μ' E = μ.completion E)
   := by
  -- [Exercise solution]
  intro E hE
  obtain ⟨A, hAE, hA_meas, hAE_ae⟩ := hE.exists_measurable_subset_ae_eq
  have hdiff_null : μ (E \ A) = 0 := by
    have h_ae : μ {x | ¬ (x ∈ A ↔ x ∈ E)} = 0 := ae_iff.mp hAE_ae
    have h_eq : {x | ¬ (x ∈ A ↔ x ∈ E)} = E \ A := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · intro h
        by_cases hxE : x ∈ E
        · exact ⟨hxE, fun hxA => h ⟨fun _ => hxE, fun _ => hxA⟩⟩
        · exact False.elim (h ⟨fun hxA => (hxE (hAE hxA)).elim, fun hx => (hxE hx).elim⟩)
      · intro ⟨hxE, hxA⟩ h
        exact hxA (h.2 hxE)
    rwa [← h_eq]
  let N := @toMeasurable X M μ (E \ A)
  have hN_meas : M.MeasurableSet' N := @measurableSet_toMeasurable X M μ (E \ A)
  have hN_sub : E \ A ⊆ N := @subset_toMeasurable X M μ (E \ A)
  have hN_null : μ N = 0 := by
    rw [@measure_toMeasurable X M μ (E \ A)]
    exact hdiff_null
  have hN_null' : μ' N = 0 := by
    rw [← hμ N hN_meas]
    exact hN_null
  have hdiff_null' : μ' (E \ A) = 0 := measure_mono_null hN_sub hN_null'
  have hdiff_meas' : M'.MeasurableSet' (E \ A) := (Measure.isComplete_iff.mp hcomplete) (E \ A) hdiff_null'
  have hA_meas' : M'.MeasurableSet' A := hMM' A hA_meas
  have hE_eq : A ∪ (E \ A) = E := Set.union_sdiff_cancel hAE
  have hE_meas' : M'.MeasurableSet' E := by
    rw [← hE_eq]
    exact @MeasurableSet.union X M' A (E \ A) hA_meas' hdiff_meas'
  refine ⟨hE_meas', ?_⟩
  have hdisj : Disjoint A (E \ A) := Set.disjoint_left.mpr fun _ hx hxd => hxd.2 hx
  calc μ' E
      = μ' (A ∪ (E \ A)) := by rw [hE_eq]
    _ = μ' A + μ' (E \ A) := @measure_union₀ X M' μ' A (E \ A) (MeasurableSet.nullMeasurableSet hdiff_meas') hdisj.aedisjoint
    _ = μ' A := by rw [hdiff_null', add_zero]
    _ = μ A := (hμ A hA_meas).symm
    _ = μ E := measure_congr hAE_ae
    _ = μ.completion E := (Measure.completion_apply μ E).symm

noncomputable def EuclideanSpace'.lebesgueMeasure (d:ℕ) := (FinitelyAdditiveMeasure.lebesgue_isCountablyAdditive d).toMeasure

noncomputable def EuclideanSpace'.borelMeasure (d:ℕ) := ((FinitelyAdditiveMeasure.lebesgue_isCountablyAdditive d).toCountablyAdditive.restrict_alg (BorelSigmaAlgebra.le_LebesgueSigmaAlgebra d)).toMeasure

def Measure.equiv {X:Type*} {M M' : MeasurableSpace X} (μ: @Measure X M) (μ': @Measure X M') : Prop := M = M' ∧ ∀ E, M.MeasurableSet' E → μ E = μ' E

/-- Exercise 1.4.27 -/
theorem EuclideanSpace'.borel_completion_eq_lebesgue {d:ℕ} :
  Measure.equiv (EuclideanSpace'.borelMeasure d).completion (EuclideanSpace'.lebesgueMeasure d) := by
  -- [Exercise solution]
  have h_borel_val : ∀ S, (BorelSigmaAlgebra (EuclideanSpace' d)).measurable S →
      EuclideanSpace'.borelMeasure d S = (Lebesgue_measure S).toENNReal := fun S hS => by
    let _ : MeasurableSpace (EuclideanSpace' d) := (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSpace
    dsimp [EuclideanSpace'.borelMeasure, CountablyAdditiveMeasure.toMeasure]
    rw [Measure.ofMeasurable_apply S (hS : MeasurableSet S)]
    rfl
  have h_lebesgue_val : ∀ S, LebesgueMeasurable S →
      EuclideanSpace'.lebesgueMeasure d S = (Lebesgue_measure S).toENNReal := fun S hS => by
    let _ : MeasurableSpace (EuclideanSpace' d) := (LebesgueMeasurable.sigmaAlgebra d).measurableSpace
    dsimp [EuclideanSpace'.lebesgueMeasure, FinitelyAdditiveMeasure.isCountablyAdditive.toMeasure,
      CountablyAdditiveMeasure.toMeasure]
    rw [Measure.ofMeasurable_apply S (hS : MeasurableSet S)]
    rfl
  have hM : (@NullMeasurableSpace.instMeasurableSpace (EuclideanSpace' d)
      (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSpace (EuclideanSpace'.borelMeasure d)) =
      (LebesgueMeasurable.sigmaAlgebra d).measurableSpace := by
    ext E₀
    let E : Set (EuclideanSpace' d) := E₀
    change @NullMeasurableSet (EuclideanSpace' d) (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSpace
      E (EuclideanSpace'.borelMeasure d) ↔ LebesgueMeasurable E
    constructor
    · intro hE
      obtain ⟨A, hAE, hA_borel, hAE_ae⟩ := hE.exists_measurable_subset_ae_eq
      have hdiff_null : EuclideanSpace'.borelMeasure d (E \ A) = 0 := by
        have h_ae : EuclideanSpace'.borelMeasure d {x | ¬ (x ∈ A ↔ x ∈ E)} = 0 := ae_iff.mp hAE_ae
        have h_eq : {x | ¬ (x ∈ A ↔ x ∈ E)} = E \ A := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
          constructor
          · intro h
            by_cases hxE : x ∈ E
            · exact ⟨hxE, fun hxA => h ⟨fun _ => hxE, fun _ => hxA⟩⟩
            · exact False.elim (h ⟨fun hxA => (hxE (hAE hxA)).elim, fun hx => (hxE hx).elim⟩)
          · intro ⟨hxE, hxA⟩ h
            exact hxA (h.2 hxE)
        rwa [← h_eq]
      let N := @toMeasurable _ (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSpace
        (EuclideanSpace'.borelMeasure d) (E \ A)
      have hN_borel : (BorelSigmaAlgebra (EuclideanSpace' d)).measurable N :=
        @measurableSet_toMeasurable _ (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSpace
          (EuclideanSpace'.borelMeasure d) (E \ A)
      have hN_sub : E \ A ⊆ N :=
        @subset_toMeasurable _ (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSpace
          (EuclideanSpace'.borelMeasure d) (E \ A)
      have hN_null_borel : EuclideanSpace'.borelMeasure d N = 0 := by
        rw [@measure_toMeasurable _ (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSpace
          (EuclideanSpace'.borelMeasure d) (E \ A)]
        exact hdiff_null
      rw [h_borel_val N hN_borel] at hN_null_borel
      have hN_lebesgue : LebesgueMeasurable N := BorelSigmaAlgebra.le_LebesgueSigmaAlgebra d N hN_borel
      have hN_null : IsNull N := by
        change Lebesgue_outer_measure N = 0
        have hN_nonneg : 0 ≤ Lebesgue_measure N := Lebesgue_outer_measure.nonneg N
        exact EReal.toENNReal_eq_zero_iff.mp hN_null_borel |> fun h => le_antisymm h hN_nonneg
      have hdiff_null_lebesgue : IsNull (E \ A) := by
        change Lebesgue_outer_measure (E \ A) = 0
        have h_le : Lebesgue_outer_measure (E \ A) ≤ Lebesgue_outer_measure N :=
          Lebesgue_outer_measure.mono hN_sub
        rw [hN_null] at h_le
        exact le_antisymm h_le (Lebesgue_outer_measure.nonneg _)
      have hA_lebesgue : LebesgueMeasurable A := BorelSigmaAlgebra.le_LebesgueSigmaAlgebra d A hA_borel
      rw [← Set.union_sdiff_cancel hAE]
      exact LebesgueMeasurable.union hA_lebesgue hdiff_null_lebesgue.measurable
    · intro hE
      obtain ⟨F, N, hF_Gδ, hN_null, rfl⟩ := ((LebesgueMeasurable.TFAE' E).out 1 2).mp hE
      obtain ⟨U, hU_open, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hF_Gδ
      let _ : MeasurableSpace (EuclideanSpace' d) := (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSpace
      have h_open_borel : ∀ (W : Set (EuclideanSpace' d)), IsOpen W →
          (BorelSigmaAlgebra (EuclideanSpace' d)).measurable W := fun W hW =>
        fun B hB => hB W hW
      have hF_borel : MeasurableSet (⋂ n, U n) :=
        MeasurableSet.iInter fun n => (h_open_borel (U n) (hU_open n) : MeasurableSet (U n))
      have hN_approx : ∀ n : ℕ, ∃ V : Set (EuclideanSpace' d),
          IsOpen V ∧ N ⊆ V ∧ Lebesgue_outer_measure (V \ N) ≤ ((1 / ((n : ℝ) + 1) : ℝ) : EReal) :=
        fun n => hN_null.measurable ((1 / ((n : ℝ) + 1) : ℝ) : EReal) (EReal.coe_pos.mpr (by positivity))
      choose V hV_open hNV hV_le using hN_approx
      let N' : Set (EuclideanSpace' d) := ⋂ n : ℕ, V n
      have hN'_borel : (BorelSigmaAlgebra (EuclideanSpace' d)).measurable N' := by
        change MeasurableSet (⋂ n, V n)
        exact MeasurableSet.iInter fun n => (h_open_borel (V n) (hV_open n) : MeasurableSet (V n))
      have hNN' : N ⊆ N' := Set.subset_iInter hNV
      have hN'_null_lebesgue : Lebesgue_measure N' = 0 := by
        have h_nonneg : 0 ≤ Lebesgue_measure N' := Lebesgue_outer_measure.nonneg N'
        have h_le_all : ∀ n : ℕ, Lebesgue_measure N' ≤ ((1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
          intro n
          have h1 : Lebesgue_measure N' ≤ Lebesgue_measure (V n) :=
            Lebesgue_outer_measure.mono (Set.iInter_subset V n)
          have hun : N ∪ (V n \ N) = V n := Set.union_sdiff_cancel (hNV n)
          have hdisj : Disjoint N (V n \ N) := Set.disjoint_left.mpr fun _ hx hxd => hxd.2 hx
          have hdiff_meas : LebesgueMeasurable (V n \ N) := by
            rw [Set.sdiff_eq]
            exact LebesgueMeasurable.inter (hV_open n).measurable hN_null.measurable.complement
          have h2 : Lebesgue_measure (V n) = Lebesgue_measure N + Lebesgue_measure (V n \ N) := by
            conv_lhs => rw [← hun]
            exact Lebesgue_measure.union hN_null.measurable hdiff_meas hdisj.inter_eq
          have hN0 : Lebesgue_measure N = 0 := hN_null
          rw [hN0, zero_add] at h2
          exact h1.trans (h2 ▸ hV_le n)
        have h_le_zero : Lebesgue_measure N' ≤ 0 := by
          by_contra hgt
          push Not at hgt
          rcases lt_or_eq_of_le (le_top : Lebesgue_measure N' ≤ ⊤) with hlt | htop
          · have hpos : 0 < (Lebesgue_measure N').toReal :=
              EReal.toReal_pos hgt hlt.ne
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
            have hle_n := h_le_all n
            have hr : ((Lebesgue_measure N').toReal : EReal) = Lebesgue_measure N' :=
              EReal.coe_toReal hlt.ne (ne_of_gt (lt_trans EReal.bot_lt_zero hgt))
            rw [← hr, EReal.coe_le_coe_iff] at hle_n
            linarith
          · have hle_0 := h_le_all 0
            rw [htop] at hle_0
            exact not_le_of_gt (EReal.coe_lt_top _) hle_0
        exact le_antisymm h_le_zero h_nonneg
      have hN'_null_borel : EuclideanSpace'.borelMeasure d N' = 0 := by
        rw [h_borel_val N' hN'_borel, hN'_null_lebesgue]
        simp
      have h_ae : (⋂ n, U n) \ N =ᵐ[EuclideanSpace'.borelMeasure d] (⋂ n, U n) := by
        change ∀ᵐ x ∂(EuclideanSpace'.borelMeasure d), x ∈ (⋂ n, U n) \ N ↔ x ∈ ⋂ n, U n
        rw [ae_iff]
        refine measure_mono_null ?_ hN'_null_borel
        intro x hx
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff] at hx ⊢
        by_contra hxN'
        have hxN : x ∉ N := fun h => hxN' (hNN' h)
        exact hx (by tauto)
      exact (MeasurableSet.nullMeasurableSet hF_borel).congr h_ae.symm
  refine ⟨hM, fun E₀ hE₀ => ?_⟩
  let E : Set (EuclideanSpace' d) := E₀
  change (EuclideanSpace'.borelMeasure d).completion E = EuclideanSpace'.lebesgueMeasure d E
  rw [@Measure.completion_apply _ (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSpace (EuclideanSpace'.borelMeasure d) E]
  have hE : @NullMeasurableSet (EuclideanSpace' d) (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSpace
      E (EuclideanSpace'.borelMeasure d) := hE₀
  have hE_lebesgue : LebesgueMeasurable E := by
    have := congrArg (fun M : MeasurableSpace (EuclideanSpace' d) => M.MeasurableSet' E) hM
    exact (iff_of_eq this).mp hE
  obtain ⟨A, hAE, hA_borel, hAE_ae⟩ := hE.exists_measurable_subset_ae_eq
  have h_diff_null : EuclideanSpace'.borelMeasure d (E \ A) = 0 := by
    have h_ae : EuclideanSpace'.borelMeasure d {x | ¬ (x ∈ A ↔ x ∈ E)} = 0 := ae_iff.mp hAE_ae
    have h_eq : {x | ¬ (x ∈ A ↔ x ∈ E)} = E \ A := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · intro h
        by_cases hxE : x ∈ E
        · exact ⟨hxE, fun hxA => h ⟨fun _ => hxE, fun _ => hxA⟩⟩
        · exact False.elim (h ⟨fun hxA => (hxE (hAE hxA)).elim, fun hx => (hxE hx).elim⟩)
      · intro ⟨hxE, hxA⟩ h
        exact hxA (h.2 hxE)
    rwa [← h_eq]
  let N := @toMeasurable _ (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSpace
    (EuclideanSpace'.borelMeasure d) (E \ A)
  have hN_borel : (BorelSigmaAlgebra (EuclideanSpace' d)).measurable N :=
    @measurableSet_toMeasurable _ (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSpace
      (EuclideanSpace'.borelMeasure d) (E \ A)
  have hN_sub : E \ A ⊆ N :=
    @subset_toMeasurable _ (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSpace
      (EuclideanSpace'.borelMeasure d) (E \ A)
  have hN_null_borel : EuclideanSpace'.borelMeasure d N = 0 := by
    rw [@measure_toMeasurable _ (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSpace
      (EuclideanSpace'.borelMeasure d) (E \ A)]
    exact h_diff_null
  have hN_lebesgue : LebesgueMeasurable N := BorelSigmaAlgebra.le_LebesgueSigmaAlgebra d N hN_borel
  have hN_null_lebesgue : EuclideanSpace'.lebesgueMeasure d N = 0 := by
    rw [h_lebesgue_val N hN_lebesgue, ← h_borel_val N hN_borel]
    exact hN_null_borel
  have h_diff_null_lebesgue : EuclideanSpace'.lebesgueMeasure d (E \ A) = 0 :=
    measure_mono_null hN_sub hN_null_lebesgue
  have hA_lebesgue : LebesgueMeasurable A := BorelSigmaAlgebra.le_LebesgueSigmaAlgebra d A hA_borel
  have hdiff_lebesgue : LebesgueMeasurable (E \ A) := by
    rw [Set.sdiff_eq]
    exact LebesgueMeasurable.inter hE_lebesgue hA_lebesgue.complement
  have hdisj : Disjoint A (E \ A) := Set.disjoint_left.mpr fun _ hx hxd => hxd.2 hx
  calc EuclideanSpace'.borelMeasure d E
      = EuclideanSpace'.borelMeasure d A := (measure_congr hAE_ae).symm
    _ = (Lebesgue_measure A).toENNReal := h_borel_val A hA_borel
    _ = EuclideanSpace'.lebesgueMeasure d A := (h_lebesgue_val A hA_lebesgue).symm
    _ = EuclideanSpace'.lebesgueMeasure d A + EuclideanSpace'.lebesgueMeasure d (E \ A) := by
        rw [h_diff_null_lebesgue, add_zero]
    _ = EuclideanSpace'.lebesgueMeasure d (A ∪ (E \ A)) :=
        (@measure_union₀ _ (LebesgueMeasurable.sigmaAlgebra d).measurableSpace
          (EuclideanSpace'.lebesgueMeasure d) A (E \ A)
          (MeasurableSet.nullMeasurableSet hdiff_lebesgue) hdisj.aedisjoint).symm
    _ = EuclideanSpace'.lebesgueMeasure d E := by rw [Set.union_sdiff_cancel hAE]

/-- Exercise 1.4.28(i) (Approximation by an algebra) -/
theorem BooleanAlgebra.approx_finite {X:Type*} {B: ConcreteBooleanAlgebra X} (μ: @Measure X (ConcreteSigmaAlgebra.generated_by B.measurableSets).measurableSpace) (hfin: μ Set.univ < ⊤) : ∀ (ε : ℝ) (hε: ε>0) (E : Set X) (hE: (ConcreteSigmaAlgebra.generated_by B.measurableSets).measurable E),
  ∃ F : Set X, B.measurable F ∧ μ (symmDiff E F) < ENNReal.ofReal ε := by
  -- [Exercise solution]
  intro ε hε E hE
  let _ : MeasurableSpace X := (ConcreteSigmaAlgebra.generated_by B.measurableSets).measurableSpace
  have h_symm_tri : ∀ A C D : Set X, symmDiff A D ⊆ symmDiff A C ∪ symmDiff C D := by
    intro A C D x hx
    simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
    tauto
  let S : ConcreteSigmaAlgebra X := {
    measurable := fun E => MeasurableSet E ∧ ∀ ε > 0, ∃ F : Set X, B.measurable F ∧ μ (symmDiff E F) < ENNReal.ofReal ε
    empty_mem := ⟨MeasurableSet.empty, fun ε hε => ⟨∅, B.empty_mem, by simpa using ENNReal.ofReal_pos.mpr hε⟩⟩
    compl_mem := fun E ⟨hEm, hE⟩ => ⟨hEm.compl, fun ε hε => by
      obtain ⟨F, hF, hμF⟩ := hE ε hε
      refine ⟨Fᶜ, B.compl_mem F hF, ?_⟩
      have hsymm : symmDiff Eᶜ Fᶜ = symmDiff E F := by
        ext x; simp [Set.mem_symmDiff]
      rwa [hsymm]⟩
    union_mem := fun E₁ E₂ ⟨hE₁m, hE₁⟩ ⟨hE₂m, hE₂⟩ => ⟨hE₁m.union hE₂m, fun ε hε => by
      obtain ⟨F₁, hF₁, hμ₁⟩ := hE₁ (ε / 2) (half_pos hε)
      obtain ⟨F₂, hF₂, hμ₂⟩ := hE₂ (ε / 2) (half_pos hε)
      refine ⟨F₁ ∪ F₂, B.union_mem F₁ F₂ hF₁ hF₂, ?_⟩
      have hsub : symmDiff (E₁ ∪ E₂) (F₁ ∪ F₂) ⊆ symmDiff E₁ F₁ ∪ symmDiff E₂ F₂ := by
        intro x hx
        simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
        tauto
      calc μ (symmDiff (E₁ ∪ E₂) (F₁ ∪ F₂))
          ≤ μ (symmDiff E₁ F₁ ∪ symmDiff E₂ F₂) := measure_mono hsub
        _ ≤ μ (symmDiff E₁ F₁) + μ (symmDiff E₂ F₂) := measure_union_le _ _
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hμ₁ hμ₂
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]⟩
    countable_union_mem := fun E hE => ⟨MeasurableSet.iUnion fun n => (hE n).1, fun ε hε => by
      let U : ℕ → Set X := fun N => ⋃ n ∈ Finset.range N, E n
      let D : ℕ → Set X := fun N => (⋃ n, E n) \ U N
      have hU_meas : ∀ N, MeasurableSet (U N) := fun N =>
        MeasurableSet.biUnion (Set.to_countable _) fun n _ => (hE n).1
      have hD_meas : ∀ N, MeasurableSet (D N) := fun N =>
        (MeasurableSet.iUnion fun n => (hE n).1).diff (hU_meas N)
      have hD_anti : Antitone D := fun i j hij => by
        refine Set.sdiff_subset_sdiff_right ?_
        intro x hx
        simp only [U, Set.mem_iUnion, Finset.mem_range, exists_prop] at hx ⊢
        obtain ⟨n, hn, hxn⟩ := hx
        exact ⟨n, lt_of_lt_of_le hn hij, hxn⟩
      have hD_inter : (⋂ N, D N) = ∅ := by
        ext x
        simp only [D, U, Set.mem_iInter, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range,
          exists_prop, Set.mem_empty_iff_false, iff_false]
        intro h
        obtain ⟨n, hxn⟩ := (h 0).1
        exact (h (n + 1)).2 ⟨n, Nat.lt_succ_self n, hxn⟩
      have hD0_fin : μ (D 0) < ⊤ := lt_of_le_of_lt (measure_mono (Set.subset_univ _)) hfin
      have h_down := _root_.Measure.downwards_mono μ hD_meas hD_anti ⟨0, hD0_fin⟩
      rw [hD_inter, measure_empty] at h_down
      have h_tend : Filter.atTop.Tendsto (fun N => μ (D N)) (nhds 0) := by
        rw [h_down]
        exact tendsto_atTop_iInf fun i j hij => measure_mono (hD_anti hij)
      have h_lt : ∀ᶠ N in Filter.atTop, μ (D N) < ENNReal.ofReal (ε / 2) :=
        h_tend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))
      obtain ⟨N, hN⟩ := h_lt.exists
      by_cases hN0 : N = 0
      · subst hN0
        have hU0 : U 0 = ∅ := by simp [U]
        have hD0_eq : D 0 = ⋃ n, E n := by simp [D, hU0]
        rw [hD0_eq] at hN
        refine ⟨∅, B.empty_mem, ?_⟩
        have hse : symmDiff (⋃ n, E n) ∅ = ⋃ n, E n := by ext x; simp [Set.mem_symmDiff]
        rw [hse]
        exact lt_trans hN ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
      · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        have h_approx : ∀ n : ℕ, ∃ F : Set X, B.measurable F ∧
            μ (symmDiff (E n) F) < ENNReal.ofReal (ε / (2 * N)) :=
          fun n => (hE n).2 (ε / (2 * N)) (by positivity)
        choose F_fn hF_meas hF_lt using h_approx
        let F := ⋃ n ∈ Finset.range N, F_fn n
        have hF_B : B.measurable F := B.finite_biUnion_mem hF_meas
        have h_symm_UN : symmDiff (U N) F ⊆ ⋃ n ∈ Finset.range N, symmDiff (E n) (F_fn n) := by
          intro x hx
          simp only [U, F, Set.mem_symmDiff, Set.mem_iUnion, Finset.mem_range, exists_prop] at hx ⊢
          rcases hx with ⟨⟨n, hn, hxn⟩, hnot⟩ | ⟨⟨n, hn, hxn⟩, hnot⟩
          · exact ⟨n, hn, Or.inl ⟨hxn, fun hxF => hnot ⟨n, hn, hxF⟩⟩⟩
          · exact ⟨n, hn, Or.inr ⟨hxn, fun hxE => hnot ⟨n, hn, hxE⟩⟩⟩
        have h_sum_lt : μ (symmDiff (U N) F) < ENNReal.ofReal (ε / 2) := by
          have h1 : μ (symmDiff (U N) F) ≤ ∑ n ∈ Finset.range N, μ (symmDiff (E n) (F_fn n)) := by
            calc μ (symmDiff (U N) F)
                ≤ μ (⋃ n ∈ Finset.range N, symmDiff (E n) (F_fn n)) := measure_mono h_symm_UN
              _ ≤ ∑ n ∈ Finset.range N, μ (symmDiff (E n) (F_fn n)) := by
                  have h_bi : ∀ s : Finset ℕ, μ (⋃ n ∈ s, symmDiff (E n) (F_fn n)) ≤
                      ∑ n ∈ s, μ (symmDiff (E n) (F_fn n)) := by
                    intro s
                    induction s using Finset.induction_on with
                    | empty => simp
                    | insert a s ha ih =>
                      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
                      exact (measure_union_le _ _).trans (add_le_add le_rfl ih)
                  exact h_bi (Finset.range N)
          have h2 : ∑ n ∈ Finset.range N, μ (symmDiff (E n) (F_fn n)) <
              (N : ENNReal) * ENNReal.ofReal (ε / (2 * N)) := by
            have h_ind : ∀ k : ℕ, 0 < k → (∀ n < k, μ (symmDiff (E n) (F_fn n)) < ENNReal.ofReal (ε / (2 * N))) →
                ∑ n ∈ Finset.range k, μ (symmDiff (E n) (F_fn n)) < (k : ENNReal) * ENNReal.ofReal (ε / (2 * N)) := by
              intro k hk hlt
              induction k with
              | zero => omega
              | succ m ih =>
                rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
                rcases Nat.eq_zero_or_pos m with rfl | hm
                · simpa using hlt 0 (Nat.zero_lt_succ 0)
                · exact ENNReal.add_lt_add (ih hm fun n hn => hlt n (Nat.lt_succ_of_lt hn))
                    (hlt m (Nat.lt_succ_self m))
            exact h_ind N (Nat.pos_of_ne_zero hN0) fun n _ => hF_lt n
          have h3 : (N : ENNReal) * ENNReal.ofReal (ε / (2 * N)) = ENNReal.ofReal (ε / 2) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
            congr 1
            field_simp
          exact lt_of_le_of_lt h1 (h3 ▸ h2)
        have h_symm_D : symmDiff (⋃ n, E n) (U N) = D N := by
          ext x
          simp only [D, U, Set.mem_symmDiff, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, exists_prop]
          constructor
          · rintro (⟨hxU, hxnot⟩ | ⟨⟨n, hn, hxn⟩, hxnot⟩)
            · exact ⟨hxU, hxnot⟩
            · exact False.elim (hxnot ⟨n, hxn⟩)
          · rintro ⟨hxU, hxnot⟩
            exact Or.inl ⟨hxU, hxnot⟩
        refine ⟨F, hF_B, ?_⟩
        calc μ (symmDiff (⋃ n, E n) F)
            ≤ μ (symmDiff (⋃ n, E n) (U N) ∪ symmDiff (U N) F) := measure_mono (h_symm_tri _ _ _)
          _ ≤ μ (symmDiff (⋃ n, E n) (U N)) + μ (symmDiff (U N) F) := measure_union_le _ _
          _ = μ (D N) + μ (symmDiff (U N) F) := by rw [h_symm_D]
          _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hN h_sum_lt
          _ = ENNReal.ofReal ε := by
              rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]⟩
  }
  have hB_le_S : ∀ G ∈ B.measurableSets, S.measurable G := by
    intro G hG
    have hGm : MeasurableSet G := fun C hC => hC G hG
    exact ⟨hGm, fun ε hε => ⟨G, hG, by simpa using ENNReal.ofReal_pos.mpr hε⟩⟩
  exact (hE S hB_le_S).2 ε hε

/-- Exercise 1.4.28(ii) (Approximation by an algebra) -/
theorem BooleanAlgebra.approx_sigma_finite {X:Type*} {B: ConcreteBooleanAlgebra X} (μ: @Measure X (ConcreteSigmaAlgebra.generated_by B.measurableSets).measurableSpace) (hσfin: ∃ A : ℕ → Set X, (∀ n, B.measurable (A n) ∧ μ (A n) < ⊤) ∧ ⋃ n, A n = ⊤) : ∀ (ε : ℝ) (hε: ε>0) (E : Set X) (hE: (ConcreteSigmaAlgebra.generated_by B.measurableSets).measurable E) (hEfin: μ E < ⊤),
  ∃ F : Set X, B.measurable F ∧ μ (symmDiff E F) < ENNReal.ofReal ε := by
  -- [Exercise solution]
  intro ε hε E hE hEfin
  let _ : MeasurableSpace X := (ConcreteSigmaAlgebra.generated_by B.measurableSets).measurableSpace
  obtain ⟨A, hA_props, hA_univ⟩ := hσfin
  let U : ℕ → Set X := fun N => ⋃ n ∈ Finset.range N, A n
  have hU_B : ∀ N, B.measurable (U N) := fun N =>
    B.finite_biUnion_mem (fun n => (hA_props n).1)
  have hU_meas : ∀ N, MeasurableSet (U N) := fun N =>
    fun C hC => hC (U N) (hU_B N)
  have hU_fin : ∀ N, μ (U N) < ⊤ := fun N => by
    induction N with
    | zero => simp [U]
    | succ k ih =>
      simp only [U, Finset.range_add_one, Finset.set_biUnion_insert]
      exact lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨(hA_props k).2, ih⟩)
  have hU_union : (⋃ N, U N) = Set.univ := by
    ext x
    simp only [U, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ n, A n := by rw [hA_univ]; trivial
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
    exact ⟨n + 1, n, Nat.lt_succ_self n, hxn⟩
  let D : ℕ → Set X := fun N => E \ U N
  have hD_meas : ∀ N, MeasurableSet (D N) := fun N => MeasurableSet.diff hE (hU_meas N)
  have hD_anti : Antitone D := fun i j hij => by
    refine Set.sdiff_subset_sdiff_right ?_
    intro x hx
    simp only [U, Set.mem_iUnion, Finset.mem_range, exists_prop] at hx ⊢
    obtain ⟨n, hn, hxn⟩ := hx
    exact ⟨n, lt_of_lt_of_le hn hij, hxn⟩
  have hD_inter : (⋂ N, D N) = ∅ := by
    ext x
    simp only [D, Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    intro h
    have hxU : x ∈ ⋃ N, U N := hU_union.symm ▸ trivial
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hxU
    exact (h N).2 hN
  have hD0_fin : μ (D 0) < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hEfin
  have h_down := _root_.Measure.downwards_mono μ hD_meas hD_anti ⟨0, hD0_fin⟩
  rw [hD_inter, measure_empty] at h_down
  have h_tend : Filter.atTop.Tendsto (fun N => μ (D N)) (nhds 0) := by
    rw [h_down]
    exact tendsto_atTop_iInf fun i j hij => measure_mono (hD_anti hij)
  have h_lt : ∀ᶠ N in Filter.atTop, μ (D N) < ENNReal.ofReal (ε / 2) :=
    h_tend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))
  obtain ⟨N, hN⟩ := h_lt.exists
  let ν : @Measure X (ConcreteSigmaAlgebra.generated_by B.measurableSets).measurableSpace :=
    Measure.ofMeasurable (fun S _ => μ (S ∩ U N)) (by simp) (fun {f} hf hdisj => by
      have h_eq : (⋃ i, f i) ∩ U N = ⋃ i, f i ∩ U N := Set.iUnion_inter _ _
      rw [h_eq]
      refine measure_iUnion (fun i j hij => (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left)
        (fun i => (hf i).inter (hU_meas N)))
  have hν_fin : ν Set.univ < ⊤ := by
    dsimp [ν]
    rw [Measure.ofMeasurable_apply _ MeasurableSet.univ, Set.univ_inter]
    exact hU_fin N
  obtain ⟨F₀, hF₀_B, hF₀_lt⟩ := BooleanAlgebra.approx_finite ν hν_fin (ε / 2) (half_pos hε) E hE
  have hF₀_meas : MeasurableSet F₀ := fun C hC => hC F₀ hF₀_B
  have h_symm_meas : MeasurableSet (symmDiff E F₀) := MeasurableSet.symmDiff hE hF₀_meas
  dsimp [ν] at hF₀_lt
  rw [Measure.ofMeasurable_apply _ h_symm_meas] at hF₀_lt
  let F := F₀ ∩ U N
  have hF_B : B.measurable F := B.inter_mem hF₀_B (hU_B N)
  have h_symm_sub : symmDiff E F ⊆ D N ∪ (symmDiff E F₀ ∩ U N) := by
    intro x hx
    simp only [D, F, Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff] at hx ⊢
    tauto
  refine ⟨F, hF_B, ?_⟩
  calc μ (symmDiff E F)
      ≤ μ (D N ∪ (symmDiff E F₀ ∩ U N)) := measure_mono h_symm_sub
    _ ≤ μ (D N) + μ (symmDiff E F₀ ∩ U N) := measure_union_le _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hN hF₀_lt
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
