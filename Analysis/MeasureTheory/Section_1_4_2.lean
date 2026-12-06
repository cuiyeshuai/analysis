import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Analysis.MeasureTheory.Section_1_4_1
/-!
# Introduction to Measure Theory, Section 1.4.2: $\sigma$-algebras and measurable spaces

A companion to (the introduction to) Section 1.4.2 of the book "An introduction to Measure Theory".

-/

/-- Definition 1.4.12 (Sigma algebra) -/
class ConcreteSigmaAlgebra (X:Type*) extends ConcreteBooleanAlgebra X where
  countable_union_mem : ∀ E : ℕ → Set X, (∀ n, measurable (E n)) → measurable (⋃ n, E n)

def ConcreteBooleanAlgebra.isSigmaAlgebra {X: Type*} (B: ConcreteBooleanAlgebra X) : Prop := ∀ E : ℕ → Set X, (∀ n, measurable (E n)) → measurable (⋃ n, E n)

theorem ConcreteSigmaAlgebra.isSigmaAlgebra {X: Type*} (B: ConcreteSigmaAlgebra X) : B.isSigmaAlgebra :=
  B.countable_union_mem

@[instance_reducible]
def ConcreteBooleanAlgebra.isSigmaAlgebra.toSigmaAlgebra {X: Type*} {B: ConcreteBooleanAlgebra X} (h: B.isSigmaAlgebra) : ConcreteSigmaAlgebra X :=
  { countable_union_mem := h }

/-- Exercise 1.4.10 -/
theorem ConcreteBooleanAlgebra.isAtomic.isSigmaAlgebra {X: Type*} {B: ConcreteBooleanAlgebra X} (h: B.isAtomic) : B.isSigmaAlgebra := by
  -- [Exercise solution]
  obtain ⟨I, parts, hI, rfl⟩ := h
  intro E hE
  choose J hJ using hE
  refine ⟨⋃ n, J n, ?_⟩
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨n, hxn⟩
    rw [hJ n, Set.mem_iUnion₂] at hxn
    obtain ⟨i, hiJ, hxi⟩ := hxn
    exact ⟨i, ⟨n, hiJ⟩, hxi⟩
  · rintro ⟨i, ⟨n, hiJ⟩, hxi⟩
    refine ⟨n, ?_⟩
    rw [hJ n]
    exact Set.mem_biUnion hiJ hxi

/-- Exercise 1.4.11 -/
theorem LebesgueMeasurable.boolean_algebra.isSigmaAlgebra (d:ℕ) : (LebesgueMeasurable.boolean_algebra d).isSigmaAlgebra :=
  fun E hE => LebesgueMeasurable.countable_union hE

@[instance_reducible]
def LebesgueMeasurable.sigmaAlgebra (d:ℕ) : ConcreteSigmaAlgebra (EuclideanSpace' d) :=
  (LebesgueMeasurable.boolean_algebra.isSigmaAlgebra d).toSigmaAlgebra

theorem IsNull.boolean_algebra.isSigmaAlgebra (d:ℕ) : (IsNull.boolean_algebra d).isSigmaAlgebra := by
  -- [Exercise solution]
  intro E hE
  by_cases h : ∀ n, IsNull (E n)
  · refine Or.inl ?_
    apply le_antisymm _ (Lebesgue_outer_measure.nonneg _)
    calc Lebesgue_outer_measure (⋃ n, E n)
        ≤ ∑' n, Lebesgue_outer_measure (E n) := Lebesgue_outer_measure.union_le E
      _ = ∑' _n : ℕ, (0 : EReal) := by
          congr 1; ext n; exact h n
      _ = 0 := tsum_zero
  · push Not at h
    obtain ⟨n, hn⟩ := h
    have hn_compl : IsNull (E n)ᶜ := by
      rcases hE n with h_null | h_compl
      · exact (hn h_null).elim
      · exact h_compl
    refine Or.inr (IsNull.subset hn_compl ?_)
    intro x hx hx_union
    exact hx ((Set.mem_iUnion.mpr ⟨n, hx_union⟩))

@[instance_reducible]
def IsNull.sigmaAlgebra (d:ℕ) : ConcreteSigmaAlgebra (EuclideanSpace' d) :=
  (IsNull.boolean_algebra.isSigmaAlgebra d).toSigmaAlgebra

theorem JordanMeasurable.boolean_algebra.not_isSigmaAlgebra (d:ℕ) (hd: d ≥ 1) :
  ¬ (JordanMeasurable.boolean_algebra d).isSigmaAlgebra := by
  -- [Exercise solution]
  intro h_sig
  let Q : Set (EuclideanSpace' d) :=
    { x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : ℚ, x i = q }
  have hQ_cnt : Q.Countable := by
    let f : (Fin d → ℚ) → EuclideanSpace' d := fun q => .toLp 2 (fun i => (q i : ℝ))
    have h_sub : Q ⊆ Set.range f := by
      intro x hx
      choose q hq using fun i => (hx i).2
      refine ⟨q, ?_⟩
      apply PiLp.ext
      intro i
      exact (hq i).symm
    exact (Set.countable_range f).mono h_sub
  have h0_mem : (0 : EuclideanSpace' d) ∈ Q := fun i => ⟨⟨le_rfl, zero_le_one⟩, ⟨0, by simp⟩⟩
  have : Countable Q := hQ_cnt.to_subtype
  have : Nonempty Q := ⟨⟨0, h0_mem⟩⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat Q
  let E : ℕ → Set (EuclideanSpace' d) := fun n => {(g n).1}
  have hE_meas : ∀ n, (JordanMeasurable.boolean_algebra d).measurable (E n) := by
    intro n
    left
    let B : Box d := { side := fun i => BoundedInterval.Icc ((g n).1 i) ((g n).1 i) }
    have hB_eq : B.toSet = E n := by
      ext x
      simp only [Box.mem_toSet, E, Set.mem_singleton_iff]
      constructor
      · intro hx
        apply PiLp.ext
        intro i
        exact le_antisymm (hx i).2 (hx i).1
      · intro hx i
        subst hx
        exact ⟨le_rfl, le_rfl⟩
    rw [← hB_eq]
    exact (IsElementary.box B).jordanMeasurable
  have hQ_union : (⋃ n, E n) = Q := by
    ext x
    simp only [Set.mem_iUnion, E, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩
      exact (g n).2
    · intro hx
      obtain ⟨n, hn⟩ := hg ⟨x, hx⟩
      exact ⟨n, congrArg Subtype.val hn.symm⟩
  have hQ_meas : (JordanMeasurable.boolean_algebra d).measurable Q := by
    rw [← hQ_union]
    exact h_sig E hE_meas
  rcases hQ_meas with hQ_jm | hQc_jm
  · have hQ_bdd : Bornology.IsBounded Q := hQ_jm.1
    have h_inner_le : Jordan_inner_measure Q ≤ 0 := by
      unfold Jordan_inner_measure
      apply csSup_le (Jordan_inner_nonempty Q)
      rintro m ⟨A, hA, hAQ, rfl⟩
      have hA_cnt : A.Countable := hQ_cnt.mono hAQ
      have hA_null : Lebesgue_outer_measure A = 0 := Countable.Lebesgue_measure hd hA_cnt
      rw [Lebesgue_outer_measure.elementary A hA] at hA_null
      have hA_zero : hA.measure = 0 := EReal.coe_eq_zero.mp hA_null
      linarith
    have h_cube_sub : (Box.unit_cube d).toSet ⊆ closure Q := by
      intro x hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := ε / (2 * (d : ℝ))
      have hδ_pos : 0 < δ := by
        have hd_pos : (0 : ℝ) < d := by positivity
        positivity
      have h_coord : ∀ i : Fin d, ∃ q : ℚ,
          max 0 (x i - δ) < (q : ℝ) ∧ (q : ℝ) < min 1 (x i + δ) := by
        intro i
        have hxi := hx i
        simp only [BoundedInterval.set_Ioc, Set.mem_Ioc] at hxi
        apply exists_rat_btwn
        apply max_lt
        · apply lt_min (by norm_num) (by linarith [hxi.1])
        · apply lt_min (by linarith [hxi.2]) (by linarith)
      choose q hq using h_coord
      let y : EuclideanSpace' d := .toLp 2 (fun i => (q i : ℝ))
      have hy_mem : y ∈ Q := by
        intro i
        refine ⟨⟨?_, ?_⟩, ⟨q i, rfl⟩⟩
        · exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) (hq i).1)
        · exact le_of_lt (lt_of_lt_of_le (hq i).2 (min_le_left _ _))
      have hy_dist : dist x y < ε := by
        rw [dist_eq_norm, EuclideanSpace'.norm_eq]
        have h_sum_lt : ∑ i : Fin d, (x i - y i) ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
          calc ∑ i : Fin d, (x i - y i) ^ 2
              ≤ ∑ _i : Fin d, δ ^ 2 := by
                apply Finset.sum_le_sum
                intro i _
                have h1 : x i - δ < (q i : ℝ) := lt_of_le_of_lt (le_max_right _ _) (hq i).1
                have h2 : (q i : ℝ) < x i + δ := lt_of_lt_of_le (hq i).2 (min_le_right _ _)
                have habs : |x i - y i| ≤ δ := by
                  change |x i - (q i : ℝ)| ≤ δ
                  rw [abs_le]
                  constructor <;> linarith
                nlinarith [abs_nonneg (x i - y i)]
            _ = (d : ℝ) * δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        have h_sqrt_le : √(∑ i : Fin d, (x i - y i) ^ 2) ≤ √((d : ℝ) * δ ^ 2) :=
          Real.sqrt_le_sqrt h_sum_lt
        have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have h_bound : √((d : ℝ) * δ ^ 2) < ε := by
          calc √((d : ℝ) * δ ^ 2)
              ≤ √((d : ℝ) ^ 2 * δ ^ 2) := by
                apply Real.sqrt_le_sqrt
                gcongr
                nlinarith
            _ = √(((d : ℝ) * δ) ^ 2) := by ring_nf
            _ = (d : ℝ) * δ := Real.sqrt_sq (by positivity)
            _ = ε / 2 := by
                dsimp [δ]
                have hd_ne : (d : ℝ) ≠ 0 := by positivity
                field_simp
            _ < ε := by linarith
        exact lt_of_le_of_lt h_sqrt_le h_bound
      exact ⟨y, hy_mem, hy_dist⟩
    have h_outer_ge : 1 ≤ Jordan_outer_measure Q := by
      rw [← JordanMeasurable.outer_measure_of_closure hQ_bdd]
      unfold Jordan_outer_measure
      apply le_csInf
      · obtain ⟨A, hA, hclA⟩ := IsElementary.contains_bounded hQ_bdd.closure
        exact ⟨hA.measure, A, hA, hclA, rfl⟩
      · rintro _ ⟨A, hA, hclA, rfl⟩
        have h_sub : (Box.unit_cube d).toSet ⊆ A := h_cube_sub.trans hclA
        have h_unit := IsElementary.measure_mono (IsElementary.box (Box.unit_cube d)) hA h_sub
        have h_vol : (IsElementary.box (Box.unit_cube d)).measure = 1 := by
          rw [IsElementary.measure_of_box]
          simp [Box.volume]
        linarith
    linarith [hQ_jm.2]
  · obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hQc_jm.1
    let x : EuclideanSpace' d := .toLp 2 (fun _ => max M 0 + 2)
    have hx_compl : x ∈ Qᶜ := by
      intro hxQ
      have hle : x ⟨0, hd⟩ ≤ 1 := (hxQ ⟨0, hd⟩).1.2
      have hval : x ⟨0, hd⟩ = max M 0 + 2 := rfl
      linarith [le_max_right M 0]
    have hx_ball := hM hx_compl
    rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
    have h_coord : |x ⟨0, hd⟩| ≤ ‖x‖ := EuclideanSpace'.coord_le_norm x ⟨0, hd⟩
    have hval : x ⟨0, hd⟩ = max M 0 + 2 := rfl
    have hpos : 0 ≤ max M 0 + 2 := by linarith [le_max_right M 0]
    rw [hval, abs_of_nonneg hpos] at h_coord
    linarith [le_max_left M 0]

/-- Exercise 1.4.12 -/
theorem ConcreteSigmaAlgebra.restrict_is_sigma {X:Type*} (B: ConcreteSigmaAlgebra X) (A:Set X): (B.restrict A).isSigmaAlgebra := by
  classical
  intro E hE
  choose E' hmeas heq using hE
  refine ⟨⋃ n, E' n, B.countable_union_mem E' hmeas, ?_⟩
  ext x
  simp [heq]

@[instance_reducible]
def ConcreteSigmaAlgebra.restrict {X:Type*} (B: ConcreteSigmaAlgebra X) (A:Set X) : ConcreteSigmaAlgebra A := (B.restrict_is_sigma A).toSigmaAlgebra

instance ConcreteSigmaAlgebra.instLE (X:Type*) : LE (ConcreteSigmaAlgebra X) :=
  ⟨fun B1 B2 => ∀ E, B1.measurable E → B2.measurable E⟩

instance ConcreteSigmaAlgebra.instPartialOrder (X:Type*) : PartialOrder (ConcreteSigmaAlgebra X) :=
  {
    le_refl := fun B E hE => hE
    le_trans := fun A B C hAB hBC E hE => hBC E (hAB E hE)
    le_antisymm := by
      intro A B hAB hBA
      have h : A.toConcreteBooleanAlgebra = B.toConcreteBooleanAlgebra :=
        le_antisymm hAB hBA
      cases A
      cases B
      cases h
      rfl
  }

instance ConcreteSigmaAlgebra.instOrderTop {X:Type*} : OrderTop (ConcreteSigmaAlgebra X) :=
  {
    top := {
      measurable := fun _ => True
      empty_mem := trivial
      compl_mem := fun _ _ => trivial
      union_mem := fun _ _ _ _ => trivial
      countable_union_mem := fun _ _ => trivial
    }
    le_top := fun _ _ _ => trivial
  }

instance ConcreteSigmaAlgebra.instOrderBot {X:Type*} : OrderBot (ConcreteSigmaAlgebra X) :=
  {
    bot := {
      measurable := fun E => E = ∅ ∨ E = Set.univ
      empty_mem := by grind
      compl_mem := fun E hE => by grind
      union_mem := fun E F hE hF => by grind
      countable_union_mem := fun E hE => by
        by_cases h : ∃ n, E n = Set.univ
        · obtain ⟨n, hn⟩ := h
          refine Or.inr ?_
          ext x
          simp
          exact ⟨n, by simp [hn]⟩
        · refine Or.inl ?_
          ext x
          simp
          intro n
          have hEn := hE n
          rcases hEn with h0 | h1
          · simp [h0]
          · exact (h ⟨n, h1⟩).elim
    }
    bot_le := fun B E hE => by
      rcases hE with h | h
      · simpa [h] using B.empty_mem
      · simpa [h, Set.compl_empty] using B.compl_mem ∅ B.empty_mem
  }

/-- Exercise 1.4.13 (Intersection of sigma-algebras) -/
instance ConcreteSigmaAlgebra.instInfSet {X:Type*} : InfSet (ConcreteSigmaAlgebra X) :=
  {
      sInf S :=
        {
          measurable := fun E => ∀ B ∈ S, B.measurable E
          empty_mem := fun B _ => B.empty_mem
          compl_mem := fun E hE B hB => B.compl_mem E (hE B hB)
          union_mem := fun E F hE hF B hB => B.union_mem E F (hE B hB) (hF B hB)
          countable_union_mem := fun E hE B hB => B.countable_union_mem E (fun n => hE n B hB)
        }
  }

@[instance_reducible]
def ConcreteSigmaAlgebra.generated_by {X:Type*} (F: Set (Set X)) : ConcreteSigmaAlgebra X :=
  sInf { B | ∀ E ∈ F, B.measurable E }

/-- Definition 1.4.14 (Generation of σ-algebras) -/
instance ConcreteSigmaAlgebra.instSupSet {X:Type*} : SupSet (ConcreteSigmaAlgebra X) :=
  {
      sSup S := ConcreteSigmaAlgebra.generated_by (⋃ B ∈ S, B.measurableSets)
  }

instance ConcreteSigmaAlgebra.instCompleteLattice {X:Type*} : CompleteLattice (ConcreteSigmaAlgebra X) :=
  {
    -- [Exercise solution]
    sup := fun A B => sSup {A, B}
    le_sup_left := fun A B E hE C hC =>
      hC E (Set.mem_iUnion₂.mpr ⟨A, Set.mem_insert A {B}, hE⟩)
    le_sup_right := fun A B E hE C hC =>
      hC E (Set.mem_iUnion₂.mpr ⟨B, Set.mem_insert_of_mem A (Set.mem_singleton B), hE⟩)
    sup_le := fun A B C hAC hBC E hE => by
      apply hE C
      intro E' hE'
      obtain ⟨D, hD, hDE'⟩ := Set.mem_iUnion₂.mp hE'
      rcases hD with rfl | rfl
      · exact hAC E' hDE'
      · exact hBC E' hDE'
    inf := fun A B => sInf {A, B}
    inf_le_left := fun A B E hE => hE A (Set.mem_insert A {B})
    inf_le_right := fun A B E hE => hE B (Set.mem_insert_of_mem A (Set.mem_singleton B))
    le_inf := fun A B C hAB hAC E hE D hD => by
      rcases hD with rfl | rfl
      · exact hAB E hE
      · exact hAC E hE
    le_top := OrderTop.le_top
    bot_le := OrderBot.bot_le
    isLUB_sSup := fun S => by
      refine ⟨?_, ?_⟩
      · intro B hB E hE C hC
        exact hC E (Set.mem_iUnion₂.mpr ⟨B, hB, hE⟩)
      · intro C hC E hE
        apply hE C
        intro E' hE'
        obtain ⟨B, hB, hBE'⟩ := Set.mem_iUnion₂.mp hE'
        exact hC hB E' hBE'
    isGLB_sInf := fun S => by
      refine ⟨?_, ?_⟩
      · intro B hB E hE
        exact hE B hB
      · intro C hC E hE B hB
        exact hC hB E hE
  }

theorem ConcreteSigmaAlgebra.generated_by_le {X:Type*} (F: Set (Set X)) : ConcreteBooleanAlgebra.generated_by F ≤ (ConcreteSigmaAlgebra.generated_by F).toConcreteBooleanAlgebra := by
  intro E hE B hB
  exact hE B.toConcreteBooleanAlgebra fun A hA => hB A hA

example : ∃ (X:Type*) (F: Set (Set X)), ConcreteBooleanAlgebra.generated_by F ≠ (ConcreteSigmaAlgebra.generated_by F).toConcreteBooleanAlgebra := by
  -- [Exercise solution]
  let F : Set (Set (ULift ℕ)) := { E | ∃ n : ℕ, E = {ULift.up n} }
  refine ⟨ULift ℕ, F, ?_⟩
  let B_fin : ConcreteBooleanAlgebra (ULift ℕ) := {
    measurable := fun E => E.Finite ∨ Eᶜ.Finite
    empty_mem := Or.inl Set.finite_empty
    compl_mem := fun E hE => by simpa only [compl_compl] using hE.symm
    union_mem := fun E F hE hF => by
      rcases hE with hE | hE <;> rcases hF with hF | hF
      · exact Or.inl (hE.union hF)
      · refine Or.inr (hF.subset ?_)
        intro x hx hxF
        exact hx (Or.inr hxF)
      · refine Or.inr (hE.subset ?_)
        intro x hx hxE
        exact hx (Or.inl hxE)
      · refine Or.inr (hE.subset ?_)
        intro x hx hxE
        exact hx (Or.inl hxE)
  }
  have hB_le : ConcreteBooleanAlgebra.generated_by F ≤ B_fin := by
    intro E hE
    exact hE B_fin (fun E' ⟨n, hn⟩ => Or.inl (hn ▸ Set.finite_singleton (ULift.up n)))
  let evens : Set (ULift ℕ) := { x | Even x.down }
  have hevens_sig : (ConcreteSigmaAlgebra.generated_by F).measurable evens := by
    have h_eq : evens = ⋃ k : ℕ, ({ULift.up (2 * k)} : Set (ULift ℕ)) := by
      ext x
      simp only [evens, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k, ULift.ext ?_⟩
        dsimp
        omega
      · rintro ⟨k, hk⟩
        have hdown : x.down = 2 * k := congrArg ULift.down hk
        exact ⟨k, by omega⟩
    rw [h_eq]
    apply (ConcreteSigmaAlgebra.generated_by F).countable_union_mem
    intro k B hB
    exact hB {ULift.up (2 * k)} ⟨2 * k, rfl⟩
  have hevens_not_fin : ¬ B_fin.measurable evens := by
    rintro (hfin | hcfin)
    · have h_inf : evens.Infinite := by
        refine Set.infinite_of_injective_forall_mem
          (f := fun k : ℕ => ULift.up (2 * k))
          (fun a b h => by
            have hd : 2 * a = 2 * b := congrArg ULift.down h
            omega) ?_
        intro k
        exact ⟨k, by dsimp; omega⟩
      exact h_inf hfin
    · have h_inf : evensᶜ.Infinite := by
        refine Set.infinite_of_injective_forall_mem
          (f := fun k : ℕ => ULift.up (2 * k + 1))
          (fun a b h => by
            have hd : 2 * a + 1 = 2 * b + 1 := congrArg ULift.down h
            omega) ?_
        intro k hk
        obtain ⟨m, hm⟩ := hk
        dsimp at hm
        omega
      exact h_inf hcfin
  intro heq
  apply hevens_not_fin
  apply hB_le
  rw [heq]
  exact hevens_sig

/-- Remark 1.4.15 -/
theorem ConcreteSigmaAlgebra.induction {X:Type*} {F: Set (Set X)} {P: Set X → Prop}
  (h1: P ∅) (h2: ∀ E ∈ F, P E) (h3: ∀ E, P E → P Eᶜ)
  (h4: ∀ (E : ℕ → Set X), (∀ n, P (E n)) → P (⋃ n, E n)) : ∀ E, (ConcreteSigmaAlgebra.generated_by F).measurable E → P E := by
  -- [Exercise solution]
  let B : ConcreteSigmaAlgebra X := {
    measurable := P
    empty_mem := h1
    compl_mem := h3
    union_mem := fun E₁ E₂ hE₁ hE₂ => by
      have hunion : E₁ ∪ E₂ = ⋃ n : ℕ, if n = 0 then E₁ else E₂ := by
        ext x
        simp only [Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro (hx | hx)
          · exact ⟨0, by simp [hx]⟩
          · exact ⟨1, by simp [hx]⟩
        · rintro ⟨n, hx⟩
          by_cases hn : n = 0
          · exact Or.inl (by simpa [hn] using hx)
          · exact Or.inr (by simpa [hn] using hx)
      rw [hunion]
      exact h4 _ (fun n => by by_cases hn : n = 0 <;> simp [hn, hE₁, hE₂])
    countable_union_mem := h4
  }
  intro E hE
  exact hE B h2

/-- Definition 1.4.16 (Borel σ-algebra) -/
@[instance_reducible]
def BorelSigmaAlgebra (X:Type*) [TopologicalSpace X] : ConcreteSigmaAlgebra X :=
  ConcreteSigmaAlgebra.generated_by { U : Set X | IsOpen U }

private lemma ConcreteSigmaAlgebra.iUnion_mem_of_countable {X : Type*} (B : ConcreteSigmaAlgebra X)
    {ι : Type*} [Countable ι] (f : ι → Set X) (hf : ∀ i, B.measurable (f i)) :
    B.measurable (⋃ i, f i) := by
  rcases isEmpty_or_nonempty ι with h_empty | h_nonempty
  · have h_eq : (⋃ i, f i) = ∅ := Set.iUnion_of_empty f
    rw [h_eq]
    exact B.empty_mem
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    have h_eq : (⋃ i, f i) = ⋃ n : ℕ, f (g n) := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨n, rfl⟩ := hg i
        exact ⟨n, hi⟩
      · rintro ⟨n, hn⟩
        exact ⟨g n, hn⟩
    rw [h_eq]
    exact B.countable_union_mem (fun n => f (g n)) (fun n => hf (g n))

private lemma ConcreteSigmaAlgebra.inter_mem {X : Type*} (B : ConcreteSigmaAlgebra X)
    {E F : Set X} (hE : B.measurable E) (hF : B.measurable F) : B.measurable (E ∩ F) := by
  have h_eq : E ∩ F = (Eᶜ ∪ Fᶜ)ᶜ := by simp
  rw [h_eq]
  exact B.compl_mem _ (B.union_mem _ _ (B.compl_mem _ hE) (B.compl_mem _ hF))

private lemma ConcreteSigmaAlgebra.finset_iInter_mem {X : Type*} (B : ConcreteSigmaAlgebra X)
    {ι : Type*} (S : Finset ι) (f : ι → Set X) (hf : ∀ i ∈ S, B.measurable (f i)) :
    B.measurable (⋂ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h_eq : (⋂ i ∈ (∅ : Finset ι), f i) = Set.univ := by simp
    rw [h_eq, ← Set.compl_empty]
    exact B.compl_mem ∅ B.empty_mem
  | insert a S' _ ih =>
    rw [Finset.set_biInter_insert]
    exact B.inter_mem (hf a (Finset.mem_insert_self a S'))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma ConcreteSigmaAlgebra.finset_iUnion_mem {X : Type*} (B : ConcreteSigmaAlgebra X)
    {ι : Type*} (S : Finset ι) (f : ι → Set X) (hf : ∀ i ∈ S, B.measurable (f i)) :
    B.measurable (⋃ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using B.empty_mem
  | insert a S' _ ih =>
    rw [Finset.set_biUnion_insert]
    exact B.union_mem _ _ (hf a (Finset.mem_insert_self a S'))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Exercise 1.4.14 (i) -/
theorem BorelSigmaAlgebra.generated_by_open (d:ℕ) : BorelSigmaAlgebra (EuclideanSpace' d) = ConcreteSigmaAlgebra.generated_by { U : Set (EuclideanSpace' d) | IsOpen U } := rfl

/-- Exercise 1.4.14 (ii) -/
theorem BorelSigmaAlgebra.generated_by_closed (d:ℕ) : BorelSigmaAlgebra (EuclideanSpace' d) = ConcreteSigmaAlgebra.generated_by { F : Set (EuclideanSpace' d) | IsClosed F } := by
  -- [Exercise solution]
  apply le_antisymm
  · intro E hE B hB
    apply hE B
    intro U hU
    have hUc : B.measurable Uᶜ := hB Uᶜ (isClosed_compl_iff.mpr hU)
    simpa only [compl_compl] using B.compl_mem Uᶜ hUc
  · intro E hE B hB
    apply hE B
    intro F hF
    have hFc : B.measurable Fᶜ := hB Fᶜ (isOpen_compl_iff.mpr hF)
    simpa only [compl_compl] using B.compl_mem Fᶜ hFc

/-- Exercise 1.4.14 (iii) -/
theorem BorelSigmaAlgebra.generated_by_compact (d:ℕ) : BorelSigmaAlgebra (EuclideanSpace' d) = ConcreteSigmaAlgebra.generated_by { K : Set (EuclideanSpace' d) | IsCompact K } := by
  -- [Exercise solution]
  apply le_antisymm
  · rw [BorelSigmaAlgebra.generated_by_closed]
    intro E hE B hB
    apply hE B
    intro F hF
    have h_eq : F = ⋃ n : ℕ, F ∩ Metric.closedBall (0 : EuclideanSpace' d) n := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
        exact ⟨n, hx, hn⟩
      · rintro ⟨_, hx, _⟩
        exact hx
    rw [h_eq]
    apply B.countable_union_mem
    intro n
    apply hB
    exact (isCompact_closedBall (0 : EuclideanSpace' d) n).inter_left hF
  · rw [BorelSigmaAlgebra.generated_by_closed]
    intro E hE B hB
    apply hE B
    intro K hK
    exact hB K hK.isClosed

/-- Exercise 1.4.14 (iv) -/
theorem BorelSigmaAlgebra.generated_by_open_balls (d:ℕ) : BorelSigmaAlgebra (EuclideanSpace' d) = ConcreteSigmaAlgebra.generated_by { B : Set (EuclideanSpace' d) | ∃ x₀ r, B = Metric.ball x₀ r } := by
  -- [Exercise solution]
  apply le_antisymm
  · intro E hE B hB
    apply hE B
    intro U hU
    let C : Set ((Fin d → ℚ) × ℚ) :=
      { p | 0 < p.2 ∧ Metric.ball (.toLp 2 (fun i => (p.1 i : ℝ))) (p.2 : ℝ) ⊆ U }
    have hU_eq : U = ⋃ p : C, Metric.ball (.toLp 2 (fun i => (p.1.1 i : ℝ))) (p.1.2 : ℝ) := by
      ext x
      simp only [Set.mem_iUnion, Subtype.exists]
      constructor
      · intro hxU
        obtain ⟨ε, hε, h_ball⟩ := Metric.isOpen_iff.mp hU x hxU
        let δ : ℝ := ε / (3 * ((d : ℝ) + 1))
        have hδ_pos : 0 < δ := by positivity
        have h_coord : ∀ i : Fin d, ∃ q : ℚ, x i - δ < (q : ℝ) ∧ (q : ℝ) < x i + δ :=
          fun i => exists_rat_btwn (by linarith)
        choose q hq using h_coord
        let c : EuclideanSpace' d := .toLp 2 (fun i => (q i : ℝ))
        have h_dist_lt : dist x c < ε / 3 := by
          rw [dist_eq_norm, EuclideanSpace'.norm_eq]
          have h_sum : ∑ i : Fin d, (x i - c i) ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
            calc ∑ i : Fin d, (x i - c i) ^ 2
                ≤ ∑ _i : Fin d, δ ^ 2 := by
                  apply Finset.sum_le_sum
                  intro i _
                  have habs : |x i - c i| ≤ δ := by
                    change |x i - (q i : ℝ)| ≤ δ
                    rw [abs_le]
                    constructor <;> linarith [hq i]
                  rw [← sq_abs (x i - c i)]
                  exact pow_le_pow_left₀ (abs_nonneg _) habs 2
              _ = (d : ℝ) * δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          have h_strict : (d : ℝ) * δ ^ 2 < ((d : ℝ) + 1) ^ 2 * δ ^ 2 := by
            have hd_lt : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by
              nlinarith [show (0 : ℝ) ≤ d by positivity]
            exact mul_lt_mul_of_pos_right hd_lt (sq_pos_of_pos hδ_pos)
          calc √(∑ i : Fin d, (x i - c i) ^ 2)
              ≤ √((d : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt h_sum
            _ < √(((d : ℝ) + 1) ^ 2 * δ ^ 2) := Real.sqrt_lt_sqrt (by positivity) h_strict
            _ = √((((d : ℝ) + 1) * δ) ^ 2) := by ring_nf
            _ = ((d : ℝ) + 1) * δ := Real.sqrt_sq (by positivity)
            _ = ε / 3 := by
                dsimp [δ]
                have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
                field_simp
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 3 < 2 * ε / 3 by linarith)
        have hr_pos : (0 : ℚ) < r := by
          exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < ε / 3) hr1)
        have h_sub : Metric.ball c (r : ℝ) ⊆ U := by
          intro y hy
          apply h_ball
          rw [Metric.mem_ball] at hy ⊢
          calc dist y x ≤ dist y c + dist c x := dist_triangle y c x
            _ = dist y c + dist x c := by rw [dist_comm c x]
            _ < (r : ℝ) + ε / 3 := add_lt_add hy h_dist_lt
            _ < 2 * ε / 3 + ε / 3 := by linarith
            _ = ε := by ring
        refine ⟨(q, r), ⟨hr_pos, h_sub⟩, ?_⟩
        rw [Metric.mem_ball]
        exact h_dist_lt.trans hr1
      · rintro ⟨⟨q, r⟩, ⟨_, h_sub⟩, hx⟩
        exact h_sub hx
    rw [hU_eq]
    have : Countable C := Subtype.countable
    apply B.iUnion_mem_of_countable
    intro p
    exact hB _ ⟨_, _, rfl⟩
  · intro E hE B hB
    apply hE B
    rintro _ ⟨x₀, r, rfl⟩
    exact hB _ (@Metric.isOpen_ball _ _ x₀ r)

/-- Exercise 1.4.14 (v) -/
theorem BorelSigmaAlgebra.generated_by_boxes (d:ℕ) : BorelSigmaAlgebra (EuclideanSpace' d) = ConcreteSigmaAlgebra.generated_by (Box.toSet '' Set.univ) := by
  -- [Exercise solution]
  apply le_antisymm
  · intro E hE B hB
    apply hE B
    intro U hU
    let C : Set ((Fin d → ℚ) × (Fin d → ℚ)) :=
      { p | (∀ i, p.1 i < p.2 i) ∧
        (Box.mk (fun i => BoundedInterval.Ioo (p.1 i : ℝ) (p.2 i : ℝ))).toSet ⊆ U }
    have hU_eq : U = ⋃ p : C, (Box.mk (fun i => BoundedInterval.Ioo (p.1.1 i : ℝ) (p.1.2 i : ℝ))).toSet := by
      ext x
      simp only [Set.mem_iUnion, Subtype.exists]
      constructor
      · intro hxU
        obtain ⟨ε, hε, h_ball⟩ := Metric.isOpen_iff.mp hU x hxU
        let δ : ℝ := ε / (2 * ((d : ℝ) + 1))
        have hδ_pos : 0 < δ := by positivity
        have h_lo : ∀ i : Fin d, ∃ p : ℚ, x i - δ < (p : ℝ) ∧ (p : ℝ) < x i :=
          fun i => exists_rat_btwn (by linarith)
        have h_hi : ∀ i : Fin d, ∃ q : ℚ, x i < (q : ℝ) ∧ (q : ℝ) < x i + δ :=
          fun i => exists_rat_btwn (by linarith)
        choose p hp using h_lo
        choose q hq using h_hi
        let box : Box d := { side := fun i => BoundedInterval.Ioo (p i : ℝ) (q i : ℝ) }
        have hpq : ∀ i, p i < q i := by
          intro i
          exact_mod_cast (lt_trans (hp i).2 (hq i).1)
        have h_sub : box.toSet ⊆ U := by
          intro y hy
          apply h_ball
          rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace'.norm_eq]
          have h_sum : ∑ i : Fin d, (y i - x i) ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
            calc ∑ i : Fin d, (y i - x i) ^ 2
                ≤ ∑ _i : Fin d, δ ^ 2 := by
                  apply Finset.sum_le_sum
                  intro i _
                  have hyi := hy i
                  simp only [box, BoundedInterval.set_Ioo, Set.mem_Ioo] at hyi
                  have habs : |y i - x i| ≤ δ := by
                    rw [abs_le]
                    constructor <;> linarith [(hp i).1, (hq i).2, hyi.1, hyi.2]
                  rw [← sq_abs (y i - x i)]
                  exact pow_le_pow_left₀ (abs_nonneg _) habs 2
              _ = (d : ℝ) * δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          calc √(∑ i : Fin d, (y i - x i) ^ 2)
              ≤ √((d : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt h_sum
            _ ≤ √(((d : ℝ) + 1) ^ 2 * δ ^ 2) := by
                apply Real.sqrt_le_sqrt
                gcongr
                nlinarith
            _ = √((((d : ℝ) + 1) * δ) ^ 2) := by ring_nf
            _ = ((d : ℝ) + 1) * δ := Real.sqrt_sq (by positivity)
            _ = ε / 2 := by
                dsimp [δ]
                have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
                field_simp
            _ < ε := by linarith
        refine ⟨(p, q), ⟨hpq, h_sub⟩, ?_⟩
        intro i
        simp only [BoundedInterval.set_Ioo, Set.mem_Ioo]
        exact ⟨(hp i).2, (hq i).1⟩
      · rintro ⟨⟨p, q⟩, ⟨_, h_sub⟩, hx⟩
        exact h_sub hx
    rw [hU_eq]
    have : Countable C := Subtype.countable
    apply B.iUnion_mem_of_countable
    intro p
    exact hB _ ⟨_, Set.mem_univ _, rfl⟩
  · intro E hE B hB
    apply hE B
    rintro _ ⟨box, _, rfl⟩
    have h_box_eq : box.toSet = ⋂ i ∈ (Finset.univ : Finset (Fin d)),
        { x : EuclideanSpace' d | x i ∈ (box.side i).toSet } := by
      ext x
      simp [Box.mem_toSet]
    rw [h_box_eq]
    apply B.finset_iInter_mem
    intro i _
    have hcont : Continuous (fun x : EuclideanSpace' d => x i) :=
      PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i
    have h_open : ∀ r : ℝ, B.measurable { x : EuclideanSpace' d | r < x i } := fun r =>
      hB _ (isOpen_Ioi.preimage hcont)
    have h_open' : ∀ r : ℝ, B.measurable { x : EuclideanSpace' d | x i < r } := fun r =>
      hB _ (isOpen_Iio.preimage hcont)
    have h_closed : ∀ r : ℝ, B.measurable { x : EuclideanSpace' d | r ≤ x i } := fun r => by
      have h_eq : { x : EuclideanSpace' d | r ≤ x i } = { x : EuclideanSpace' d | x i < r }ᶜ := by
        ext x; simp
      rw [h_eq]
      exact B.compl_mem _ (h_open' r)
    have h_closed' : ∀ r : ℝ, B.measurable { x : EuclideanSpace' d | x i ≤ r } := fun r => by
      have h_eq : { x : EuclideanSpace' d | x i ≤ r } = { x : EuclideanSpace' d | r < x i }ᶜ := by
        ext x; simp
      rw [h_eq]
      exact B.compl_mem _ (h_open r)
    cases h_side : box.side i with
    | Ioo a b =>
      have h_eq : { x : EuclideanSpace' d | x i ∈ (BoundedInterval.Ioo a b).toSet } =
          { x : EuclideanSpace' d | a < x i } ∩ { x : EuclideanSpace' d | x i < b } := by
        ext x; simp [BoundedInterval.set_Ioo]
      rw [h_eq]
      exact B.inter_mem (h_open a) (h_open' b)
    | Icc a b =>
      have h_eq : { x : EuclideanSpace' d | x i ∈ (BoundedInterval.Icc a b).toSet } =
          { x : EuclideanSpace' d | a ≤ x i } ∩ { x : EuclideanSpace' d | x i ≤ b } := by
        ext x; simp [BoundedInterval.set_Icc]
      rw [h_eq]
      exact B.inter_mem (h_closed a) (h_closed' b)
    | Ioc a b =>
      have h_eq : { x : EuclideanSpace' d | x i ∈ (BoundedInterval.Ioc a b).toSet } =
          { x : EuclideanSpace' d | a < x i } ∩ { x : EuclideanSpace' d | x i ≤ b } := by
        ext x; simp [BoundedInterval.set_Ioc]
      rw [h_eq]
      exact B.inter_mem (h_open a) (h_closed' b)
    | Ico a b =>
      have h_eq : { x : EuclideanSpace' d | x i ∈ (BoundedInterval.Ico a b).toSet } =
          { x : EuclideanSpace' d | a ≤ x i } ∩ { x : EuclideanSpace' d | x i < b } := by
        ext x; simp [BoundedInterval.set_Ico]
      rw [h_eq]
      exact B.inter_mem (h_closed a) (h_open' b)

/-- Exercise 1.4.14 (vi) -/
theorem BorelSigmaAlgebra.generated_by_elementary (d:ℕ) : BorelSigmaAlgebra (EuclideanSpace' d) = ConcreteSigmaAlgebra.generated_by { E : Set (EuclideanSpace' d) | IsElementary E } := by
  -- [Exercise solution]
  apply le_antisymm
  · rw [BorelSigmaAlgebra.generated_by_boxes]
    intro E hE B hB
    apply hE B
    rintro _ ⟨box, _, rfl⟩
    exact hB _ (IsElementary.box box)
  · rw [BorelSigmaAlgebra.generated_by_boxes]
    intro E hE B hB
    apply hE B
    rintro E' ⟨S, rfl⟩
    apply B.finset_iUnion_mem
    intro box _
    exact hB _ ⟨box, Set.mem_univ _, rfl⟩

private noncomputable def sigma_stage {X : Type*} (F : Set (Set X)) (α : Ordinal) : Set (Set X) :=
  Ordinal.limitRecOn (motive := fun _ => Set (Set X)) α F
    (fun _ G => { E : Set X | (∃ S : Set G, Countable S ∧ E = ⋃ (H : S), H) ∨
      (∃ S : Set G, Countable S ∧ E = (⋃ (H : S), H)ᶜ) })
    (fun α _ G => ⋃ (β : Ordinal) (h : β < α), G β h)

private lemma sigma_stage_zero {X : Type*} (F : Set (Set X)) : sigma_stage F 0 = F := by
  unfold sigma_stage
  exact Ordinal.limitRecOn_zero _ _ _

private lemma sigma_stage_succ {X : Type*} (F : Set (Set X)) (α : Ordinal) :
    sigma_stage F (α + 1) =
      { E : Set X | (∃ S : Set (sigma_stage F α), Countable S ∧ E = ⋃ (H : S), H) ∨
        (∃ S : Set (sigma_stage F α), Countable S ∧ E = (⋃ (H : S), H)ᶜ) } := by
  unfold sigma_stage
  exact Ordinal.limitRecOn_add_one α _ _ _

private lemma sigma_stage_limit {X : Type*} (F : Set (Set X)) (α : Ordinal)
    (hα : Order.IsSuccLimit α) :
    sigma_stage F α = ⋃ (β : Ordinal) (_ : β < α), sigma_stage F β := by
  unfold sigma_stage
  exact Ordinal.limitRecOn_limit α _ _ _ hα

private lemma sigma_stage_mono {X : Type*} (F : Set (Set X)) (α β : Ordinal) (h : β ≤ α) :
    sigma_stage F β ⊆ sigma_stage F α := by
  induction α using Ordinal.limitRecOn generalizing β with
  | zero =>
    have hβ0 : β = 0 := le_antisymm h bot_le
    subst hβ0
    exact Set.Subset.rfl
  | add_one o ih =>
    rcases Order.le_succ_iff_eq_or_le.mp h with rfl | hβo
    · exact Set.Subset.rfl
    · have h_sub : sigma_stage F β ⊆ sigma_stage F o := ih β hβo
      intro E hE
      have hEo : E ∈ sigma_stage F o := h_sub hE
      rw [sigma_stage_succ]
      refine Or.inl ⟨{⟨E, hEo⟩}, Set.countable_singleton _, ?_⟩
      ext x
      simp
  | limit o ho ih =>
    rcases eq_or_lt_of_le h with rfl | hβo
    · exact Set.Subset.rfl
    · rw [sigma_stage_limit F o ho]
      exact Set.subset_iUnion_of_subset β (Set.subset_iUnion_of_subset hβo Set.Subset.rfl)

private lemma generated_by_eq_sub {X : Type*} (F : Set (Set X))
    (O : Ordinal) (hO_lim : Order.IsSuccLimit O)
    (hO_sup : ∀ (f : ℕ → Ordinal), (∀ n, f n < O) → ⨆ n, f n < O) :
    (ConcreteSigmaAlgebra.generated_by F).measurableSets ⊆ ⋃ α < O, sigma_stage F α := by
  let B : ConcreteSigmaAlgebra X := {
    measurable := fun E => E ∈ ⋃ α < O, sigma_stage F α
    empty_mem := by
      have h0_lt : (0 : Ordinal) < O := hO_lim.pos
      have h1_lt : (1 : Ordinal) < O := by
        simpa using hO_lim.add_one_lt h0_lt
      refine Set.mem_iUnion₂.mpr ⟨1, h1_lt, ?_⟩
      rw [show (1 : Ordinal) = 0 + 1 by simp, sigma_stage_succ]
      refine Or.inl ⟨∅, Set.countable_empty, ?_⟩
      simp
    compl_mem := fun E hE => by
      obtain ⟨α, hα, hEα⟩ := Set.mem_iUnion₂.mp hE
      have h_succ_lt : α + 1 < O := hO_lim.add_one_lt hα
      refine Set.mem_iUnion₂.mpr ⟨α + 1, h_succ_lt, ?_⟩
      rw [sigma_stage_succ]
      refine Or.inr ⟨{⟨E, hEα⟩}, Set.countable_singleton _, ?_⟩
      ext x
      simp
    union_mem := fun E₁ E₂ hE₁ hE₂ => by
      obtain ⟨α₁, hα₁, hE₁α⟩ := Set.mem_iUnion₂.mp hE₁
      obtain ⟨α₂, hα₂, hE₂α⟩ := Set.mem_iUnion₂.mp hE₂
      let α := max α₁ α₂
      have hα_lt : α < O := max_lt hα₁ hα₂
      have h_succ_lt : α + 1 < O := hO_lim.add_one_lt hα_lt
      have hE₁α' : E₁ ∈ sigma_stage F α := sigma_stage_mono F α α₁ (le_max_left α₁ α₂) hE₁α
      have hE₂α' : E₂ ∈ sigma_stage F α := sigma_stage_mono F α α₂ (le_max_right α₁ α₂) hE₂α
      refine Set.mem_iUnion₂.mpr ⟨α + 1, h_succ_lt, ?_⟩
      rw [sigma_stage_succ]
      let S : Set (sigma_stage F α) := {⟨E₁, hE₁α'⟩, ⟨E₂, hE₂α'⟩}
      have hS_cnt : Countable S := ((Set.countable_singleton _).insert _).to_subtype
      refine Or.inl ⟨S, hS_cnt, ?_⟩
      ext x
      simp only [S, Set.mem_union, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff,
        Subtype.exists]
      constructor
      · rintro (hx | hx)
        · exact ⟨E₁, hE₁α', Or.inl rfl, hx⟩
        · exact ⟨E₂, hE₂α', Or.inr rfl, hx⟩
      · rintro ⟨H, _, hmem, hx⟩
        rcases hmem with h1 | h1
        · have hHE : H = E₁ := congrArg Subtype.val h1
          exact Or.inl (hHE ▸ hx)
        · have hHE : H = E₂ := congrArg Subtype.val h1
          exact Or.inr (hHE ▸ hx)
    countable_union_mem := fun E hE => by
      choose α hα hEα using fun n => Set.mem_iUnion₂.mp (hE n)
      let β : Ordinal := ⨆ n : ℕ, α n
      have hβ_lt : β < O := hO_sup α hα
      have h_succ_lt : β + 1 < O := hO_lim.add_one_lt hβ_lt
      have hEβ : ∀ n : ℕ, E n ∈ sigma_stage F β := fun n =>
        sigma_stage_mono F β (α n) (Ordinal.le_iSup α n) (hEα n)
      refine Set.mem_iUnion₂.mpr ⟨β + 1, h_succ_lt, ?_⟩
      rw [sigma_stage_succ]
      let S : Set (sigma_stage F β) := Set.range (fun n : ℕ => (⟨E n, hEβ n⟩ : sigma_stage F β))
      have hS_cnt : Countable S := (Set.countable_range _).to_subtype
      refine Or.inl ⟨S, hS_cnt, ?_⟩
      ext x
      simp only [S, Set.mem_iUnion, Set.mem_range, Subtype.exists]
      constructor
      · rintro ⟨n, hxn⟩
        exact ⟨E n, hEβ n, ⟨n, rfl⟩, hxn⟩
      · rintro ⟨H, _, ⟨n, hn⟩, hxn⟩
        have heq : E n = H := congrArg Subtype.val hn
        exact ⟨n, heq ▸ hxn⟩
  }
  intro E hE
  apply hE B
  intro A hA
  refine Set.mem_iUnion₂.mpr ⟨0, hO_lim.pos, ?_⟩
  rw [sigma_stage_zero]
  exact hA

open Ordinal in
/-- Exercise 1.4.15 (Recursive definition of generated sigma-algebra). -/
theorem ConcreteSigmaAlgebra.generated_by_eq {X:Type*} (F: Set (Set X)) :
  (ConcreteSigmaAlgebra.generated_by F).measurableSets =
  ⋃ α < ω₁,
  Ordinal.limitRecOn (motive := fun _ ↦ Set (Set X)) α F (fun n G ↦ { E: Set X | (∃ S: Set G, Countable S ∧ E = ⋃ (H:S), H) ∨ (∃ S: Set G, Countable S ∧ E = (⋃ (H:S), H)ᶜ) }) (fun α _ G ↦ ⋃ (β : Ordinal) (h : β < α), G β h) := by
  -- [Exercise solution]
  change (ConcreteSigmaAlgebra.generated_by F).measurableSets = ⋃ α < ω₁, sigma_stage F α
  apply le_antisymm
  · exact generated_by_eq_sub F ω₁ (Cardinal.isSuccLimit_omega 1) (fun _ h => Ordinal.iSup_lt_omega_one h)
  · have h_all : ∀ α : Ordinal, sigma_stage F α ⊆ (ConcreteSigmaAlgebra.generated_by F).measurableSets := by
      intro α
      induction α using Ordinal.limitRecOn with
      | zero =>
        rw [sigma_stage_zero]
        intro E hE B hB
        exact hB E hE
      | add_one o ih =>
        rw [sigma_stage_succ]
        rintro E (⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩)
        · exact (ConcreteSigmaAlgebra.generated_by F).iUnion_mem_of_countable
            (fun H : S => (H : Set X)) (fun H => ih H.1.2)
        · apply (ConcreteSigmaAlgebra.generated_by F).compl_mem
          exact (ConcreteSigmaAlgebra.generated_by F).iUnion_mem_of_countable
            (fun H : S => (H : Set X)) (fun H => ih H.1.2)
      | limit o ho ih =>
        rw [sigma_stage_limit F o ho]
        intro E hE
        obtain ⟨β, hβ, hEβ⟩ := Set.mem_iUnion₂.mp hE
        exact ih β hβ hEβ
    intro E hE
    obtain ⟨α, _, hEα⟩ := Set.mem_iUnion₂.mp hE
    exact h_all α hEα

open Ordinal Cardinal in
/-- Exercise 1.4.16 -/
theorem ConcreteSigmaAlgebra.card_of_generated_by {X:Type*} {F: Set (Set X)} [Infinite F] :
  Cardinal.mk (ConcreteSigmaAlgebra.generated_by F).measurableSets ≤ (Cardinal.mk F) ^ ℵ₀ := by
  -- [Exercise solution]
  rw [ConcreteSigmaAlgebra.generated_by_eq.{_, _} F]
  change Cardinal.mk (⋃ α < (ω₁ : Ordinal), sigma_stage F α) ≤ (Cardinal.mk F) ^ ℵ₀
  let κ : Cardinal := (Cardinal.mk F) ^ ℵ₀
  have hF_inf : ℵ₀ ≤ Cardinal.mk F := Cardinal.aleph0_le_mk_iff.mpr inferInstance
  have h2_le_F : 2 ≤ Cardinal.mk F := le_trans (by norm_num) hF_inf
  have hκ_inf : ℵ₀ ≤ κ := by
    calc ℵ₀ ≤ Cardinal.mk F := hF_inf
      _ = (Cardinal.mk F) ^ (1 : Cardinal) := (Cardinal.power_one _).symm
      _ ≤ (Cardinal.mk F) ^ ℵ₀ := Cardinal.power_le_power_left (by positivity) Cardinal.one_le_aleph0
  have hκ_pow : κ ^ ℵ₀ = κ := by
    dsimp [κ]
    rw [← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  have hκ_add : κ + κ = κ := Cardinal.add_eq_self hκ_inf
  have hκ_mul : κ * κ = κ := Cardinal.mul_eq_self hκ_inf
  have h_aleph1_le : ℵ₁ ≤ κ := by
    have h_lt : ℵ₀ < (2 : Cardinal) ^ ℵ₀ := Cardinal.cantor ℵ₀
    have h1 : ℵ₁ ≤ (2 : Cardinal) ^ ℵ₀ := Cardinal.aleph_one_le_iff.mpr h_lt
    exact h1.trans (Cardinal.power_le_power_right h2_le_F)
  have hR_card : ∀ α : Ordinal, α < ω₁ → Cardinal.mk (sigma_stage F α) ≤ κ := by
    intro α
    induction α using Ordinal.limitRecOn with
    | zero =>
      intro _
      rw [sigma_stage_zero]
      calc Cardinal.mk F = (Cardinal.mk F) ^ (1 : Cardinal) := (Cardinal.power_one _).symm
        _ ≤ (Cardinal.mk F) ^ ℵ₀ := Cardinal.power_le_power_left (by positivity) Cardinal.one_le_aleph0
    | add_one o ih =>
      intro ho
      have ho_lt : o < ω₁ := lt_trans (Order.lt_succ o) ho
      have hRo : Cardinal.mk (sigma_stage F o) ≤ κ := ih ho_lt
      let C := { S : Set (sigma_stage F o) // Countable S }
      have hC_card : Cardinal.mk C ≤ κ := by
        let φ : (ULift ℕ → Option (sigma_stage F o)) → C := fun f =>
          ⟨{ x | ∃ n : ULift ℕ, f n = some x }, by
            have h_eq : { x : sigma_stage F o | ∃ n : ULift ℕ, f n = some x } =
                some ⁻¹' Set.range f := by
              ext x; simp
            rw [h_eq]
            exact ((Set.countable_range f).preimage (@Option.some_injective (sigma_stage F o))).to_subtype⟩
        have hφ_surj : Function.Surjective φ := by
          rintro ⟨S, hS⟩
          rcases S.eq_empty_or_nonempty with rfl | hne
          · refine ⟨fun _ => none, Subtype.ext ?_⟩
            ext x; simp [φ]
          · have : Nonempty S := hne.to_subtype
            obtain ⟨g, hg⟩ := exists_surjective_nat S
            refine ⟨fun n => some (g n.down).1, Subtype.ext ?_⟩
            ext x
            simp only [φ, Set.mem_ofPred_eq, Option.some.injEq]
            constructor
            · rintro ⟨n, hn⟩
              exact hn ▸ (g n.down).2
            · intro hx
              obtain ⟨k, hk⟩ := hg ⟨x, hx⟩
              exact ⟨ULift.up k, congrArg Subtype.val hk⟩
        have h_mk_le := Cardinal.mk_le_of_surjective hφ_surj
        have h_opt : Cardinal.mk (Option (sigma_stage F o)) ≤ κ := by
          rw [Cardinal.mk_option]
          calc Cardinal.mk (sigma_stage F o) + 1 ≤ κ + 1 := add_le_add hRo le_rfl
            _ ≤ κ + κ := add_le_add le_rfl (Cardinal.one_le_aleph0.trans hκ_inf)
            _ = κ := hκ_add
        have h_fun : Cardinal.mk (ULift ℕ → Option (sigma_stage F o)) ≤ κ := by
          simp only [Cardinal.mk_arrow, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_id,
            Cardinal.lift_aleph0]
          calc (Cardinal.mk (Option (sigma_stage F o))) ^ ℵ₀ ≤ κ ^ ℵ₀ :=
                Cardinal.power_le_power_right h_opt
            _ = κ := hκ_pow
        exact h_mk_le.trans h_fun
      let g : C ⊕ C → sigma_stage F (o + 1) := fun x => match x with
        | Sum.inl S => ⟨⋃ H : S.1, (H : Set X), by
            rw [sigma_stage_succ]
            exact Or.inl ⟨S.1, S.2, rfl⟩⟩
        | Sum.inr S => ⟨(⋃ H : S.1, (H : Set X))ᶜ, by
            rw [sigma_stage_succ]
            exact Or.inr ⟨S.1, S.2, rfl⟩⟩
      have hg_surj : Function.Surjective g := by
        rintro ⟨E, hE⟩
        rw [sigma_stage_succ] at hE
        rcases hE with ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
        · exact ⟨Sum.inl ⟨S, hS⟩, rfl⟩
        · exact ⟨Sum.inr ⟨S, hS⟩, rfl⟩
      calc Cardinal.mk (sigma_stage F (o + 1))
          ≤ Cardinal.mk (C ⊕ C) := Cardinal.mk_le_of_surjective hg_surj
        _ = Cardinal.mk C + Cardinal.mk C := by simp only [Cardinal.mk_sum, Cardinal.lift_id]
        _ ≤ κ + κ := add_le_add hC_card hC_card
        _ = κ := hκ_add
    | limit o ho ih =>
      intro ho_lt
      rw [sigma_stage_limit F o ho]
      have h_eq : (⋃ (β : Ordinal) (_ : β < o), sigma_stage F β) =
          ⋃ i : o.ToType, sigma_stage F (Ordinal.ToType.toOrd i).1 := by
        ext E
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨β, hβ, hEβ⟩
          refine ⟨Ordinal.ToType.mk ⟨β, hβ⟩, ?_⟩
          simpa using hEβ
        · rintro ⟨i, hi⟩
          exact ⟨(Ordinal.ToType.toOrd i).1, (Ordinal.ToType.toOrd i).2, hi⟩
      rw [h_eq]
      have h_cnt : Countable o.ToType := Cardinal.countable_toType_of_lt_omega_one ho_lt
      have h_o_le : Cardinal.mk o.ToType ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr h_cnt
      have h_sup_le : (⨆ i : o.ToType, Cardinal.mk (sigma_stage F (Ordinal.ToType.toOrd i).1)) ≤ κ := by
        apply ciSup_le'
        intro i
        exact ih _ (Ordinal.ToType.toOrd i).2 (lt_trans (Ordinal.ToType.toOrd i).2 ho_lt)
      calc Cardinal.mk (⋃ i : o.ToType, sigma_stage F (Ordinal.ToType.toOrd i).1)
          ≤ Cardinal.mk o.ToType *
              ⨆ i : o.ToType, Cardinal.mk (sigma_stage F (Ordinal.ToType.toOrd i).1) :=
            Cardinal.mk_iUnion_le _
        _ ≤ ℵ₀ * κ := mul_le_mul' h_o_le h_sup_le
        _ ≤ κ * κ := mul_le_mul' hκ_inf le_rfl
        _ = κ := hκ_mul
  have h_eq_omega : (⋃ α < ω₁, sigma_stage F α) =
      ⋃ i : (ω₁ : Ordinal).ToType, sigma_stage F (Ordinal.ToType.toOrd i).1 := by
    ext E
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨α, hα, hEα⟩
      refine ⟨Ordinal.ToType.mk ⟨α, hα⟩, ?_⟩
      simpa using hEα
    · rintro ⟨i, hi⟩
      exact ⟨(Ordinal.ToType.toOrd i).1, (Ordinal.ToType.toOrd i).2, hi⟩
  rw [h_eq_omega]
  have h_omega_card : Cardinal.mk (ω₁ : Ordinal).ToType = ℵ₁ := by
    rw [Cardinal.mk_toType, Ordinal.card_omega]
  have h_sup_le : (⨆ i : (ω₁ : Ordinal).ToType,
      Cardinal.mk (sigma_stage F (Ordinal.ToType.toOrd i).1)) ≤ κ := by
    apply ciSup_le'
    intro i
    exact hR_card _ (Ordinal.ToType.toOrd i).2
  calc Cardinal.mk (⋃ i : (ω₁ : Ordinal).ToType, sigma_stage F (Ordinal.ToType.toOrd i).1)
      ≤ Cardinal.mk (ω₁ : Ordinal).ToType *
          ⨆ i : (ω₁ : Ordinal).ToType, Cardinal.mk (sigma_stage F (Ordinal.ToType.toOrd i).1) :=
        Cardinal.mk_iUnion_le _
    _ = ℵ₁ * ⨆ i : (ω₁ : Ordinal).ToType,
          Cardinal.mk (sigma_stage F (Ordinal.ToType.toOrd i).1) := by
        rw [h_omega_card]
    _ ≤ κ * κ := mul_le_mul' h_aleph1_le h_sup_le
    _ = κ := hκ_mul

open Cardinal in
theorem BorelSigmaAlgebra.card (d:ℕ) : Cardinal.mk (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSets ≤ 2 ^ ℵ₀ := by
  -- [Exercise solution]
  by_cases hd : d = 0
  · subst hd
    have h_fin : Finite (EuclideanSpace' 0) := by
      refine Finite.of_fintype _
    have h_set_fin : Finite (Set (EuclideanSpace' 0)) := inferInstance
    have h_meas_fin : Finite (BorelSigmaAlgebra (EuclideanSpace' 0)).measurableSets :=
      Subtype.finite
    have h_le : Cardinal.mk (BorelSigmaAlgebra (EuclideanSpace' 0)).measurableSets < ℵ₀ :=
      Cardinal.lt_aleph0_iff_finite.mpr h_meas_fin
    exact (le_of_lt h_le).trans (le_of_lt (Cardinal.cantor ℵ₀))
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    let F : Set (Set (EuclideanSpace' d)) :=
      { B | ∃ (c : Fin d → ℚ) (r : ℚ), 0 < r ∧
          B = Metric.ball (.toLp 2 (fun i => (c i : ℝ))) (r : ℝ) }
    have hF_cnt : F.Countable := by
      let φ : ((Fin d → ℚ) × ℚ) → Set (EuclideanSpace' d) := fun p =>
        Metric.ball (.toLp 2 (fun i => (p.1 i : ℝ))) (p.2 : ℝ)
      have h_sub : F ⊆ Set.range φ := by
        rintro B ⟨c, r, _, rfl⟩
        exact ⟨(c, r), rfl⟩
      exact (Set.countable_range φ).mono h_sub
    have hF_inf : Infinite F := by
      let ψ : ℕ → F := fun n =>
        ⟨Metric.ball (WithLp.toLp 2 (fun _ : Fin d => (n : ℝ))) (1 / 2 : ℝ),
          ⟨fun _ => (n : ℚ), 1 / 2, by norm_num, by simp⟩⟩
      have hψ_inj : Function.Injective ψ := by
        intro m n hmn
        have h_eq : Metric.ball (WithLp.toLp 2 (fun _ : Fin d => (m : ℝ))) (1 / 2 : ℝ) =
            Metric.ball (WithLp.toLp 2 (fun _ : Fin d => (n : ℝ))) (1 / 2 : ℝ) :=
          congrArg Subtype.val hmn
        have hm_in : (WithLp.toLp 2 (fun _ : Fin d => (m : ℝ))) ∈
            Metric.ball (WithLp.toLp 2 (fun _ : Fin d => (n : ℝ))) (1 / 2 : ℝ) := by
          rw [← h_eq, Metric.mem_ball, dist_self]
          norm_num
        rw [Metric.mem_ball, dist_eq_norm] at hm_in
        have h_coord : |((m : ℝ) - (n : ℝ))| ≤
            ‖WithLp.toLp 2 (fun _ : Fin d => (m : ℝ)) - WithLp.toLp 2 (fun _ : Fin d => (n : ℝ))‖ := by
          simpa using EuclideanSpace'.coord_le_norm
            (WithLp.toLp 2 (fun _ : Fin d => (m : ℝ)) - WithLp.toLp 2 (fun _ : Fin d => (n : ℝ))) ⟨0, hd_pos⟩
        have h_lt : |((m : ℝ) - (n : ℝ))| < 1 / 2 := lt_of_le_of_lt h_coord hm_in
        have : m = n := by
          by_contra hne
          have h_ge : (1 : ℝ) ≤ |((m : ℝ) - (n : ℝ))| := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
              rw [abs_of_neg (by linarith)]
              linarith
            · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hgt
              rw [abs_of_nonneg (by linarith)]
              linarith
          linarith
        exact this
      exact Infinite.of_injective ψ hψ_inj
    have h_borel_eq : BorelSigmaAlgebra (EuclideanSpace' d) = ConcreteSigmaAlgebra.generated_by F := by
      apply le_antisymm
      · intro E hE B hB
        apply hE B
        intro U hU
        let C : Set ((Fin d → ℚ) × ℚ) :=
          { p | 0 < p.2 ∧ Metric.ball (.toLp 2 (fun i => (p.1 i : ℝ))) (p.2 : ℝ) ⊆ U }
        have hU_eq : U = ⋃ p : C, Metric.ball (.toLp 2 (fun i => (p.1.1 i : ℝ))) (p.1.2 : ℝ) := by
          ext x
          simp only [Set.mem_iUnion, Subtype.exists]
          constructor
          · intro hxU
            obtain ⟨ε, hε, h_ball⟩ := Metric.isOpen_iff.mp hU x hxU
            let δ : ℝ := ε / (3 * ((d : ℝ) + 1))
            have hδ_pos : 0 < δ := by positivity
            have h_coord : ∀ i : Fin d, ∃ q : ℚ, x i - δ < (q : ℝ) ∧ (q : ℝ) < x i + δ :=
              fun i => exists_rat_btwn (by linarith)
            choose q hq using h_coord
            let c : EuclideanSpace' d := .toLp 2 (fun i => (q i : ℝ))
            have h_dist_lt : dist x c < ε / 3 := by
              rw [dist_eq_norm, EuclideanSpace'.norm_eq]
              have h_sum : ∑ i : Fin d, (x i - c i) ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
                calc ∑ i : Fin d, (x i - c i) ^ 2
                    ≤ ∑ _i : Fin d, δ ^ 2 := by
                      apply Finset.sum_le_sum
                      intro i _
                      have habs : |x i - c i| ≤ δ := by
                        change |x i - (q i : ℝ)| ≤ δ
                        rw [abs_le]
                        constructor <;> linarith [hq i]
                      rw [← sq_abs (x i - c i)]
                      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
                  _ = (d : ℝ) * δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
              have h_strict : (d : ℝ) * δ ^ 2 < ((d : ℝ) + 1) ^ 2 * δ ^ 2 := by
                have hd_lt : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by
                  nlinarith [show (0 : ℝ) ≤ d by positivity]
                exact mul_lt_mul_of_pos_right hd_lt (sq_pos_of_pos hδ_pos)
              calc √(∑ i : Fin d, (x i - c i) ^ 2)
                  ≤ √((d : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt h_sum
                _ < √(((d : ℝ) + 1) ^ 2 * δ ^ 2) := Real.sqrt_lt_sqrt (by positivity) h_strict
                _ = √((((d : ℝ) + 1) * δ) ^ 2) := by ring_nf
                _ = ((d : ℝ) + 1) * δ := Real.sqrt_sq (by positivity)
                _ = ε / 3 := by
                    dsimp [δ]
                    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
                    field_simp
            obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 3 < 2 * ε / 3 by linarith)
            have hr_pos : (0 : ℚ) < r :=
              by exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < ε / 3) hr1)
            have h_sub : Metric.ball c (r : ℝ) ⊆ U := by
              intro y hy
              apply h_ball
              rw [Metric.mem_ball] at hy ⊢
              calc dist y x ≤ dist y c + dist c x := dist_triangle y c x
                _ = dist y c + dist x c := by rw [dist_comm c x]
                _ < (r : ℝ) + ε / 3 := add_lt_add hy h_dist_lt
                _ < 2 * ε / 3 + ε / 3 := by linarith
                _ = ε := by ring
            refine ⟨(q, r), ⟨hr_pos, h_sub⟩, ?_⟩
            rw [Metric.mem_ball]
            exact h_dist_lt.trans hr1
          · rintro ⟨⟨q, r⟩, ⟨_, h_sub⟩, hx⟩
            exact h_sub hx
        rw [hU_eq]
        have : Countable C := Subtype.countable
        apply B.iUnion_mem_of_countable
        intro p
        exact hB _ ⟨p.1.1, p.1.2, p.2.1, rfl⟩
      · intro E hE B hB
        apply hE B
        rintro _ ⟨c, r, _, rfl⟩
        exact hB _ (@Metric.isOpen_ball (EuclideanSpace' d) _ _ _)
    rw [h_borel_eq]
    have hF_card : Cardinal.mk F ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hF_cnt.to_subtype
    calc Cardinal.mk (ConcreteSigmaAlgebra.generated_by F).measurableSets
        ≤ (Cardinal.mk F) ^ ℵ₀ := ConcreteSigmaAlgebra.card_of_generated_by
      _ ≤ ℵ₀ ^ ℵ₀ := Cardinal.power_le_power_right hF_card
      _ ≤ (2 ^ ℵ₀) ^ ℵ₀ := Cardinal.power_le_power_right (le_of_lt (Cardinal.cantor ℵ₀))
      _ = 2 ^ ℵ₀ := by rw [← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

theorem JordanMeasurable.not_borel {d:ℕ} (hd: d ≥ 1) : ∃ E: Set (EuclideanSpace' d), JordanMeasurable E ∧ ¬ (BorelSigmaAlgebra (EuclideanSpace' d)).measurable E := by
  -- [Exercise solution]
  let ι : ℝ → EuclideanSpace' d := fun t => .toLp 2 (fun i => if i.val = 0 then t else 0)
  have hι_inj : Function.Injective ι := by
    intro t₁ t₂ h
    have h0 := congrArg (fun v : EuclideanSpace' d => v ⟨0, hd⟩) h
    simpa [ι] using h0
  let K : Set (EuclideanSpace' d) := ι '' CantorSet
  have hK_sub_box : K ⊆ (Box.mk (fun _ => BoundedInterval.Icc (0 : ℝ) 1)).toSet := by
    rintro _ ⟨t, ht, rfl⟩ i
    have ht0 : t ∈ CantorInterval 0 := Set.mem_iInter.mp ht 0
    simp only [CantorInterval, Set.mem_iUnion, BoundedInterval.set_Icc, Set.mem_Icc] at ht0
    obtain ⟨_, ha⟩ := ht0
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by simpa using ha
    simp only [BoundedInterval.set_Icc, Set.mem_Icc, ι]
    split_ifs
    · exact ht_icc
    · exact ⟨le_rfl, zero_le_one⟩
  have hK_bdd : Bornology.IsBounded K :=
    (IsElementary.box _).isBounded.subset hK_sub_box
  have hK_outer : Jordan_outer_measure K = 0 := by
    apply le_antisymm _ (Jordan_outer_measure_nonneg K)
    have h_bound : ∀ n : ℕ, Jordan_outer_measure K ≤ (2 / 3 : ℝ) ^ n := by
      intro n
      let box_of : (Fin n → ({0, 2} : Set ℕ)) → Box d := fun a =>
        { side := fun j => if j.val = 0 then
            BoundedInterval.Icc (∑ i : Fin n, ((a i : ℕ) : ℝ) / (3 : ℝ) ^ (i.val + 1))
              (∑ i : Fin n, ((a i : ℕ) : ℝ) / (3 : ℝ) ^ (i.val + 1) + 1 / (3 : ℝ) ^ n)
          else BoundedInterval.Icc 0 0 }
      have h_cover : K ⊆ ⋃ a : Fin n → ({0, 2} : Set ℕ), (box_of a).toSet := by
        rintro _ ⟨t, ht, rfl⟩
        have htn : t ∈ CantorInterval n := Set.mem_iInter.mp ht n
        simp only [CantorInterval, Set.mem_iUnion] at htn
        obtain ⟨a, ha⟩ := htn
        refine Set.mem_iUnion.mpr ⟨a, ?_⟩
        intro j
        simp only [box_of, ι]
        split_ifs with hj
        · simpa [BoundedInterval.set_Icc] using ha
        · simp [BoundedInterval.set_Icc]
      let _ : Fintype ({0, 2} : Set ℕ) :=
        Set.Finite.fintype ((Set.finite_singleton 2).insert 0)
      let S_box : Finset (Box d) := Finset.univ.image box_of
      have h_cover' : K ⊆ ⋃ B ∈ S_box, B.toSet := by
        intro x hx
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (h_cover hx)
        exact Set.mem_biUnion (Finset.mem_image_of_mem box_of (Finset.mem_univ a)) ha
      have hS_elem : IsElementary (⋃ B ∈ S_box, B.toSet) := ⟨S_box, rfl⟩
      have h_outer_le : Jordan_outer_measure K ≤ hS_elem.measure :=
        Jordan_outer_le hS_elem h_cover'
      have h_sum_le : hS_elem.measure ≤ ∑ a : Fin n → ({0, 2} : Set ℕ), |(box_of a)|ᵥ := by
        have h_gen : ∀ (T : Finset (Fin n → ({0, 2} : Set ℕ))) (hT : IsElementary (⋃ a ∈ T, (box_of a).toSet)),
            hT.measure ≤ ∑ a ∈ T, |(box_of a)|ᵥ := by
          classical
          intro T
          induction T using Finset.induction_on with
          | empty =>
            intro hT
            have h_eq : (⋃ a ∈ (∅ : Finset _), (box_of a).toSet) = ∅ := by simp
            rw [IsElementary.measure_eq_of_set_eq hT (IsElementary.empty d) h_eq,
              IsElementary.measure_of_empty]
            simp
          | insert a T ha ih =>
            intro hT
            have h_eq : (⋃ b ∈ insert a T, (box_of b).toSet) =
                (box_of a).toSet ∪ (⋃ b ∈ T, (box_of b).toSet) := Finset.set_biUnion_insert _ _ _
            have h_a : IsElementary (box_of a).toSet := IsElementary.box (box_of a)
            have h_T : IsElementary (⋃ b ∈ T, (box_of b).toSet) := by
              refine ⟨T.image box_of, ?_⟩
              ext x; simp
            rw [IsElementary.measure_eq_of_set_eq hT (h_a.union h_T) h_eq]
            calc (h_a.union h_T).measure
                ≤ h_a.measure + h_T.measure := IsElementary.measure_of_union h_a h_T
              _ = |(box_of a)|ᵥ + h_T.measure := by rw [IsElementary.measure_of_box]
              _ ≤ |(box_of a)|ᵥ + ∑ b ∈ T, |(box_of b)|ᵥ := add_le_add (le_refl _) (ih h_T)
              _ = ∑ b ∈ insert a T, |(box_of b)|ᵥ := (Finset.sum_insert ha).symm
        have h_eq : (⋃ B ∈ S_box, B.toSet) = ⋃ a ∈ Finset.univ, (box_of a).toSet := by
          ext x
          simp only [S_box, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop]
          constructor
          · rintro ⟨B, ⟨a, rfl⟩, hx⟩
            exact ⟨a, hx⟩
          · rintro ⟨a, hx⟩
            exact ⟨box_of a, ⟨a, rfl⟩, hx⟩
        have hU : IsElementary (⋃ a ∈ (Finset.univ : Finset (Fin n → ({0, 2} : Set ℕ))), (box_of a).toSet) := by
          rw [← h_eq]
          exact hS_elem
        rw [IsElementary.measure_eq_of_set_eq hS_elem hU h_eq]
        exact h_gen Finset.univ hU
      have h_vol : ∀ a : Fin n → ({0, 2} : Set ℕ), |(box_of a)|ᵥ ≤ 1 / (3 : ℝ) ^ n := by
        intro a
        have h_len0 : ((box_of a).side ⟨0, hd⟩).length = 1 / (3 : ℝ) ^ n := by
          simp only [box_of, ↓reduceIte, BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
          have h_pos : (0 : ℝ) ≤ 1 / (3 : ℝ) ^ n := by positivity
          rw [max_eq_left] <;> linarith
        by_cases hd1 : d = 1
        · subst hd1
          simp only [Box.volume]
          rw [Finset.prod_eq_single 0]
          · exact h_len0.le
          · intro j _ hj
            exact absurd (Fin.ext (by omega)) hj
          · intro h0
            exact absurd (Finset.mem_univ _) h0
        · have hd2 : 1 < d := by omega
          have h_zero : |(box_of a)|ᵥ = 0 := by
            simp only [Box.volume]
            refine Finset.prod_eq_zero (Finset.mem_univ ⟨1, hd2⟩) ?_
            have h1 : (⟨1, hd2⟩ : Fin d).val ≠ 0 := by dsimp; omega
            simp [box_of, h1, BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
          rw [h_zero]
          positivity
      have h_card_two : Fintype.card ({0, 2} : Set ℕ) = 2 := by
        let e : ({0, 2} : Set ℕ) ≃ Bool :=
          { toFun := fun x => decide (x.1 = 2)
            invFun := fun b => if b then ⟨2, by simp⟩ else ⟨0, by simp⟩
            left_inv := fun ⟨x, hx⟩ => by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
              rcases hx with rfl | rfl <;> rfl
            right_inv := fun b => by cases b <;> rfl }
        simp [Fintype.card_congr e]
      calc Jordan_outer_measure K
          ≤ hS_elem.measure := h_outer_le
        _ ≤ ∑ a : Fin n → ({0, 2} : Set ℕ), |(box_of a)|ᵥ := h_sum_le
        _ ≤ ∑ _a : Fin n → ({0, 2} : Set ℕ), 1 / (3 : ℝ) ^ n := Finset.sum_le_sum (fun a _ => h_vol a)
        _ = (Fintype.card (Fin n → ({0, 2} : Set ℕ)) : ℝ) * (1 / (3 : ℝ) ^ n) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (2 / 3 : ℝ) ^ n := by
            rw [Fintype.card_fun, Fintype.card_fin, h_card_two]
            push_cast
            rw [div_pow]
            ring
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    have h_tendsto : Filter.Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨n, hn⟩ := (h_tendsto.eventually (gt_mem_nhds hε)).exists
    exact (h_bound n).trans (le_of_lt hn)
  have hS_jm : ∀ S : Set K, JordanMeasurable (Subtype.val '' S) := by
    intro S
    have hS_sub : Subtype.val '' S ⊆ K := Subtype.coe_image_subset K S
    have hS_bdd : Bornology.IsBounded (Subtype.val '' S) := hK_bdd.subset hS_sub
    have hS_outer : Jordan_outer_measure (Subtype.val '' S) ≤ 0 := by
      apply le_of_forall_pos_le_add
      intro ε hε
      rw [zero_add]
      obtain ⟨A, hA, hKA, hAμ⟩ := le_Jordan_outer (show Jordan_outer_measure K < ε by linarith) hK_bdd
      exact (Jordan_outer_le hA (hS_sub.trans hKA)).trans (le_of_lt hAμ)
    refine ⟨hS_bdd, le_antisymm (Jordan_inner_le_outer hS_bdd) ?_⟩
    exact hS_outer.trans (Jordan_inner_measure_nonneg _)
  let digit : (ℕ → Bool) → ℕ → ℝ := fun b k => if b k then 2 else 0
  let φ : (ℕ → Bool) → ℝ := fun b => ∑' k : ℕ, digit b k / (3 : ℝ) ^ (k + 1)
  have h_summable : ∀ b : ℕ → Bool, Summable (fun k : ℕ => digit b k / (3 : ℝ) ^ (k + 1)) := by
    intro b
    have h_geom : Summable (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + 1)) := by
      have h_eq : (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + 1)) = fun k => (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := by
        ext k; rw [div_pow, one_pow]; field_simp; ring
      rw [h_eq]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    apply Summable.of_nonneg_of_le (fun k => by dsimp [digit]; split_ifs <;> positivity) _ h_geom
    intro k; dsimp [digit]; split_ifs <;> gcongr; norm_num
  have h_mem : ∀ b : ℕ → Bool, φ b ∈ CantorSet := by
    intro b
    rw [Set.mem_iInter]
    intro n
    rw [Set.mem_iUnion]
    let a : Fin n → ({0, 2} : Set ℕ) := fun i => ⟨if b i.val then 2 else 0, by split_ifs <;> simp⟩
    refine ⟨a, ?_⟩
    rw [BoundedInterval.set_Icc, Set.mem_Icc]
    have h_split : φ b = (∑ i ∈ Finset.range n, digit b i / (3 : ℝ) ^ (i + 1)) +
        ∑' k : ℕ, digit b (k + n) / (3 : ℝ) ^ (k + n + 1) :=
      (Summable.sum_add_tsum_nat_add n (h_summable b)).symm
    have h_prefix : ∑ i : Fin n, ((a i : ℕ) : ℝ) / (3 : ℝ) ^ (i.val + 1) =
        ∑ i ∈ Finset.range n, digit b i / (3 : ℝ) ^ (i + 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => digit b i / (3 : ℝ) ^ (i + 1))]
      apply Finset.sum_congr rfl
      intro i _; dsimp [a, digit]; split_ifs <;> simp
    have h_tail_summable := (summable_nat_add_iff n).mpr (h_summable b)
    have h_tail_nonneg : 0 ≤ ∑' k : ℕ, digit b (k + n) / (3 : ℝ) ^ (k + n + 1) :=
      tsum_nonneg (fun k => by dsimp [digit]; split_ifs <;> positivity)
    have h_geom_summable : Summable (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + n + 1)) := by
      have h_eq : (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + n + 1)) =
          fun k => (2 / (3 : ℝ) ^ (n + 1)) * (1 / 3 : ℝ) ^ k := by
        ext k; rw [show k + n + 1 = (n + 1) + k by omega, pow_add, div_pow, one_pow]; field_simp
      rw [h_eq]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have h_tail_geom : ∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (k + n + 1) = 1 / (3 : ℝ) ^ n := by
      have h_eq : (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + n + 1)) =
          fun k => (2 / (3 : ℝ) ^ (n + 1)) * (1 / 3 : ℝ) ^ k := by
        ext k; rw [show k + n + 1 = (n + 1) + k by omega, pow_add, div_pow, one_pow]; field_simp
      rw [h_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
      have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
      field_simp; ring
    have h_tail_le : ∑' k : ℕ, digit b (k + n) / (3 : ℝ) ^ (k + n + 1) ≤ 1 / (3 : ℝ) ^ n := by
      calc ∑' k : ℕ, digit b (k + n) / (3 : ℝ) ^ (k + n + 1)
          ≤ ∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (k + n + 1) :=
            h_tail_summable.tsum_le_tsum (fun k => by dsimp [digit]; split_ifs <;> gcongr; norm_num) h_geom_summable
        _ = 1 / (3 : ℝ) ^ n := h_tail_geom
    rw [h_split, h_prefix]
    constructor <;> linarith
  have h_inj : Function.Injective (fun b : ℕ → Bool => (⟨ι (φ b), ⟨φ b, h_mem b, rfl⟩⟩ : K)) := by
    intro b₁ b₂ heq
    have h_val : φ b₁ = φ b₂ := hι_inj (congrArg Subtype.val heq)
    by_contra hne
    have h_ex : ∃ k : ℕ, b₁ k ≠ b₂ k := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    classical
    let n := Nat.find h_ex
    have hn : b₁ n ≠ b₂ n := Nat.find_spec h_ex
    have h_lt : ∀ k < n, b₁ k = b₂ k := fun k hk => not_not.mp (Nat.find_min h_ex hk)
    have h_diff_lt : ∀ x y : ℕ → Bool, (∀ k < n, x k = y k) →
        x n = false → y n = true → φ x < φ y := by
      intro x y hxy hx hy
      have h_split_x : φ x = (∑ i ∈ Finset.range (n + 1), digit x i / (3 : ℝ) ^ (i + 1)) +
          ∑' k : ℕ, digit x (k + (n + 1)) / (3 : ℝ) ^ (k + (n + 1) + 1) :=
        (Summable.sum_add_tsum_nat_add (n + 1) (h_summable x)).symm
      have h_split_y : φ y = (∑ i ∈ Finset.range (n + 1), digit y i / (3 : ℝ) ^ (i + 1)) +
          ∑' k : ℕ, digit y (k + (n + 1)) / (3 : ℝ) ^ (k + (n + 1) + 1) :=
        (Summable.sum_add_tsum_nat_add (n + 1) (h_summable y)).symm
      have h_prefix_diff :
          ∑ i ∈ Finset.range (n + 1), digit y i / (3 : ℝ) ^ (i + 1) -
            ∑ i ∈ Finset.range (n + 1), digit x i / (3 : ℝ) ^ (i + 1) =
            2 / (3 : ℝ) ^ (n + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h_eq_sum : ∑ i ∈ Finset.range n, digit y i / (3 : ℝ) ^ (i + 1) =
            ∑ i ∈ Finset.range n, digit x i / (3 : ℝ) ^ (i + 1) :=
          Finset.sum_congr rfl (fun i hi => by rw [Finset.mem_range] at hi; simp [digit, hxy i hi])
        rw [h_eq_sum]; simp [digit, hx, hy]
      have h_geom_sum : Summable (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + (n + 1) + 1)) := by
        have h_eq : (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + (n + 1) + 1)) =
            fun k => (2 / (3 : ℝ) ^ (n + 2)) * (1 / 3 : ℝ) ^ k := by
          ext k; rw [show k + (n + 1) + 1 = (n + 2) + k by omega, pow_add, div_pow, one_pow]; field_simp
        rw [h_eq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have h_geom_val : ∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (k + (n + 1) + 1) = 1 / (3 : ℝ) ^ (n + 1) := by
        have h_eq : (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + (n + 1) + 1)) =
            fun k => (2 / (3 : ℝ) ^ (n + 2)) * (1 / 3 : ℝ) ^ k := by
          ext k; rw [show k + (n + 1) + 1 = (n + 2) + k by omega, pow_add, div_pow, one_pow]; field_simp
        rw [h_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
          show n + 2 = (n + 1) + 1 by omega, pow_succ]
        have h3 : (3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
        field_simp; ring
      have h_tail_x_le : ∑' k : ℕ, digit x (k + (n + 1)) / (3 : ℝ) ^ (k + (n + 1) + 1) ≤
          1 / (3 : ℝ) ^ (n + 1) := by
        calc ∑' k : ℕ, digit x (k + (n + 1)) / (3 : ℝ) ^ (k + (n + 1) + 1)
            ≤ ∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (k + (n + 1) + 1) :=
              ((summable_nat_add_iff (n + 1)).mpr (h_summable x)).tsum_le_tsum
                (fun k => by dsimp [digit]; split_ifs <;> gcongr; norm_num) h_geom_sum
          _ = 1 / (3 : ℝ) ^ (n + 1) := h_geom_val
      have h_tail_y_nonneg : 0 ≤ ∑' k : ℕ, digit y (k + (n + 1)) / (3 : ℝ) ^ (k + (n + 1) + 1) :=
        tsum_nonneg (fun k => by dsimp [digit]; split_ifs <;> positivity)
      have h_pos : (0 : ℝ) < 1 / (3 : ℝ) ^ (n + 1) := by positivity
      have h_two_sub : (2 : ℝ) / (3 : ℝ) ^ (n + 1) - 1 / (3 : ℝ) ^ (n + 1) = 1 / (3 : ℝ) ^ (n + 1) := by ring
      rw [h_split_x, h_split_y]
      linarith
    cases hx : b₁ n <;> cases hy : b₂ n
    · exact absurd (hx.trans hy.symm) hn
    · exact ne_of_lt (h_diff_lt b₁ b₂ h_lt hx hy) h_val
    · exact ne_of_gt (h_diff_lt b₂ b₁ (fun k hk => (h_lt k hk).symm) hy hx) h_val
    · exact absurd (hx.trans hy.symm) hn
  by_contra h_all_borel
  push Not at h_all_borel
  let ψ : Set K → (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSets :=
    fun S => ⟨Subtype.val '' S, h_all_borel (Subtype.val '' S) (hS_jm S)⟩
  have hψ_inj : Function.Injective ψ := by
    intro S₁ S₂ h
    have h_eq : Subtype.val '' S₁ = Subtype.val '' S₂ := congrArg Subtype.val h
    exact Set.image_injective.mpr Subtype.val_injective h_eq
  have h_card_le : Cardinal.mk (Set K) ≤
      Cardinal.mk (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSets :=
    Cardinal.mk_le_of_injective hψ_inj
  have h_K_ge : (2 : Cardinal) ^ Cardinal.aleph0 ≤ Cardinal.mk K := by
    have := Cardinal.mk_le_of_injective h_inj
    simpa [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat] using this
  have h_pow_lt : (2 : Cardinal) ^ Cardinal.aleph0 < Cardinal.mk (Set K) := by
    rw [Cardinal.mk_set]
    exact lt_of_lt_of_le (Cardinal.cantor (2 ^ Cardinal.aleph0))
      (Cardinal.power_le_power_left (by norm_num) h_K_ge)
  exact not_le_of_gt h_pow_lt (h_card_le.trans (BorelSigmaAlgebra.card d))

private lemma BorelSigmaAlgebra.preimage_of_continuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    {S : Set Y} (hS : (BorelSigmaAlgebra Y).measurable S) :
    (BorelSigmaAlgebra X).measurable (f ⁻¹' S) := by
  let B : ConcreteSigmaAlgebra Y := {
    measurable := fun E => (BorelSigmaAlgebra X).measurable (f ⁻¹' E)
    empty_mem := by simpa using (BorelSigmaAlgebra X).empty_mem
    compl_mem := fun E hE => by simpa [Set.preimage_compl] using (BorelSigmaAlgebra X).compl_mem _ hE
    union_mem := fun E F hE hF => by
      simpa [Set.preimage_union] using (BorelSigmaAlgebra X).union_mem _ _ hE hF
    countable_union_mem := fun E hE => by
      simpa [Set.preimage_iUnion] using (BorelSigmaAlgebra X).countable_union_mem _ hE
  }
  exact hS B (fun U hU C hC => hC (f ⁻¹' U) (hU.preimage hf))

/-- Exercise 1.4.17 -/
theorem BorelSigmaAlgebra.prod {d₁ d₂:ℕ} {E : Set (EuclideanSpace' d₁)} {F : Set (EuclideanSpace' d₂)}
  (hE: (BorelSigmaAlgebra (EuclideanSpace' d₁)).measurable E)
  (hF: (BorelSigmaAlgebra (EuclideanSpace' d₂)).measurable F) :
  (BorelSigmaAlgebra (EuclideanSpace' (d₁ + d₂))).measurable ((EuclideanSpace'.prod_equiv d₁ d₂).symm '' (E ×ˢ F))
  := by
  -- [Exercise solution]
  let π₁ : EuclideanSpace' (d₁ + d₂) → EuclideanSpace' d₁ :=
    fun x => (EuclideanSpace'.prod_equiv d₁ d₂ x).1
  let π₂ : EuclideanSpace' (d₁ + d₂) → EuclideanSpace' d₂ :=
    fun x => (EuclideanSpace'.prod_equiv d₁ d₂ x).2
  have hπ₁_cont : Continuous π₁ := by
    show Continuous (fun x : EuclideanSpace' (d₁ + d₂) =>
      WithLp.toLp 2 (fun i : Fin d₁ => x ⟨i.val, by omega⟩))
    exact continuous_induced_rng.mpr (continuous_pi (fun i =>
      PiLp.continuous_apply 2 (fun _ : Fin (d₁ + d₂) => ℝ) ⟨i.val, by omega⟩))
  have hπ₂_cont : Continuous π₂ := by
    show Continuous (fun x : EuclideanSpace' (d₁ + d₂) =>
      WithLp.toLp 2 (fun i : Fin d₂ => x ⟨i.val + d₁, by omega⟩))
    exact continuous_induced_rng.mpr (continuous_pi (fun i =>
      PiLp.continuous_apply 2 (fun _ : Fin (d₁ + d₂) => ℝ) ⟨i.val + d₁, by omega⟩))
  have h_eq : (EuclideanSpace'.prod_equiv d₁ d₂).symm '' (E ×ˢ F) = (π₁ ⁻¹' E) ∩ (π₂ ⁻¹' F) := by
    rw [Equiv.image_symm_eq_preimage]
    ext x
    simp [π₁, π₂, Set.mem_prod]
  rw [h_eq]
  exact (BorelSigmaAlgebra (EuclideanSpace' (d₁ + d₂))).inter_mem
    (BorelSigmaAlgebra.preimage_of_continuous hπ₁_cont hE)
    (BorelSigmaAlgebra.preimage_of_continuous hπ₂_cont hF)

/-- Exercise 1.4.18(i) (slice along first factor). -/
theorem BorelSigmaAlgebra.slice_fst {d₁ d₂:ℕ} {E : Set (EuclideanSpace' (d₁+d₂))}
  (hE: (BorelSigmaAlgebra (EuclideanSpace' (d₁+d₂))).measurable E)
  (x₂ : EuclideanSpace' d₂ ) :
  (BorelSigmaAlgebra (EuclideanSpace' d₁)).measurable { x₁ | (EuclideanSpace'.prod_equiv d₁ d₂).symm ⟨ x₁, x₂ ⟩ ∈ E }
  := by
  -- [Exercise solution]
  let f : EuclideanSpace' d₁ → EuclideanSpace' (d₁ + d₂) :=
    fun x₁ => (EuclideanSpace'.prod_equiv d₁ d₂).symm ⟨x₁, x₂⟩
  have hf_cont : Continuous f := by
    show Continuous (fun x₁ : EuclideanSpace' d₁ => WithLp.toLp 2 (fun j : Fin (d₁ + d₂) =>
      if h : j.val < d₁ then x₁ ⟨j.val, h⟩ else x₂ ⟨j.val - d₁, by omega⟩))
    refine continuous_induced_rng.mpr (continuous_pi (fun j : Fin (d₁ + d₂) => ?_))
    change Continuous (fun x₁ : EuclideanSpace' d₁ =>
      if h : j.val < d₁ then x₁ ⟨j.val, h⟩ else x₂ ⟨j.val - d₁, by omega⟩)
    by_cases h : j.val < d₁
    · simp only [h, ↓reduceDIte]
      exact PiLp.continuous_apply 2 (fun _ : Fin d₁ => ℝ) ⟨j.val, h⟩
    · simp only [h, ↓reduceDIte]
      exact continuous_const
  exact BorelSigmaAlgebra.preimage_of_continuous hf_cont hE

/-- Exercise 1.4.18(i) (slice along second factor). -/
theorem BorelSigmaAlgebra.slice_snd {d₁ d₂:ℕ} {E : Set (EuclideanSpace' (d₁+d₂))}
  (hE: (BorelSigmaAlgebra (EuclideanSpace' (d₁+d₂))).measurable E)
  (x₁ : EuclideanSpace' d₁ ) :
  (BorelSigmaAlgebra (EuclideanSpace' d₂)).measurable { x₂ | (EuclideanSpace'.prod_equiv d₁ d₂).symm ⟨ x₁, x₂ ⟩ ∈ E }
  := by
  -- [Exercise solution]
  let f : EuclideanSpace' d₂ → EuclideanSpace' (d₁ + d₂) :=
    fun x₂ => (EuclideanSpace'.prod_equiv d₁ d₂).symm ⟨x₁, x₂⟩
  have hf_cont : Continuous f := by
    show Continuous (fun x₂ : EuclideanSpace' d₂ => WithLp.toLp 2 (fun j : Fin (d₁ + d₂) =>
      if h : j.val < d₁ then x₁ ⟨j.val, h⟩ else x₂ ⟨j.val - d₁, by omega⟩))
    refine continuous_induced_rng.mpr (continuous_pi (fun j : Fin (d₁ + d₂) => ?_))
    change Continuous (fun x₂ : EuclideanSpace' d₂ =>
      if h : j.val < d₁ then x₁ ⟨j.val, h⟩ else x₂ ⟨j.val - d₁, by omega⟩)
    by_cases h : j.val < d₁
    · simp only [h, ↓reduceDIte]
      exact continuous_const
    · simp only [h, ↓reduceDIte]
      exact PiLp.continuous_apply 2 (fun _ : Fin d₂ => ℝ) ⟨j.val - d₁, by omega⟩
  exact BorelSigmaAlgebra.preimage_of_continuous hf_cont hE

/-- Exercise 1.4.18(ii) -/
example : ∃ (d₁ d₂ : ℕ) (E : Set (EuclideanSpace' (d₁+d₂))) (x₂ : EuclideanSpace' d₂),
  LebesgueMeasurable E ∧
  ¬ LebesgueMeasurable { x₁ | (EuclideanSpace'.prod_equiv d₁ d₂).symm ⟨ x₁, x₂ ⟩ ∈ E } := by
  -- [Exercise solution]
  obtain ⟨V, hV_sub, hV_not⟩ := LebesgueMeasurable.nonmeasurable
  let E : Set (EuclideanSpace' (1 + 1)) :=
    (EuclideanSpace'.prod_equiv 1 1).symm '' (V ×ˢ ({0} : Set (EuclideanSpace' 1)))
  refine ⟨1, 1, E, 0, ?_, ?_⟩
  · let B : Box (1 + 1) :=
      { side := fun i => if i.val = 0 then BoundedInterval.Icc 0 1 else BoundedInterval.Icc 0 0 }
    have hE_sub : E ⊆ B.toSet := by
      rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩ i
      have hx₂0 : x₂ = 0 := Set.mem_singleton_iff.mp hx₂
      subst hx₂0
      fin_cases i
      · have hx₁' := hV_sub hx₁
        obtain ⟨t, ht, rfl⟩ := hx₁'
        simp [B, EuclideanSpace'.prod_equiv, BoundedInterval.set_Icc]
        exact ht
      · simp [B, EuclideanSpace'.prod_equiv, BoundedInterval.set_Icc]
    have hB_vol : |B|ᵥ = 0 := by
      simp [B, Box.volume, BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
    have hE_null : IsNull E := by
      apply le_antisymm _ (Lebesgue_outer_measure.nonneg E)
      calc Lebesgue_outer_measure E
          ≤ Lebesgue_outer_measure B.toSet := Lebesgue_outer_measure.mono hE_sub
        _ = ((IsElementary.box B).measure : EReal) :=
            Lebesgue_outer_measure.elementary B.toSet (IsElementary.box B)
        _ = (|B|ᵥ : EReal) := by rw [IsElementary.measure_of_box]
        _ = 0 := by simp [hB_vol]
    exact IsNull.measurable hE_null
  · have h_slice : { x₁ | (EuclideanSpace'.prod_equiv 1 1).symm ⟨x₁, (0 : EuclideanSpace' 1)⟩ ∈ E } = V := by
      ext x₁
      simp only [E, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.exists]
      constructor
      · rintro ⟨a, b, ⟨ha, rfl⟩, hab⟩
        have h_eq := (EuclideanSpace'.prod_equiv 1 1).symm.injective hab
        have ha_eq : a = x₁ := congrArg Prod.fst h_eq
        exact ha_eq ▸ ha
      · intro hx₁
        exact ⟨x₁, 0, ⟨hx₁, rfl⟩, rfl⟩
    rw [h_slice]
    exact hV_not

/-- Exercise 1.4.19 -/
theorem LebesgueMeasurable.sigmaAlgebra_generated_by {d:ℕ} :
  LebesgueMeasurable.sigmaAlgebra d = ConcreteSigmaAlgebra.generated_by ( (BorelSigmaAlgebra (EuclideanSpace' d)).measurableSets ∪ (IsNull.sigmaAlgebra d).measurableSets) := by
  -- [Exercise solution]
  apply le_antisymm
  · intro E hE
    have h_approx : ∀ n : ℕ, ∃ U : Set (EuclideanSpace' d),
        IsOpen U ∧ E ⊆ U ∧ Lebesgue_outer_measure (U \ E) ≤ (((1 / ((n : ℝ) + 1)) : ℝ) : EReal) := by
      intro n
      have hpos : (0 : EReal) < (((1 / ((n : ℝ) + 1)) : ℝ) : EReal) :=
        EReal.coe_pos.mpr (by positivity)
      exact hE _ hpos
    choose U hU_open hEU hU_diff using h_approx
    let G : Set (EuclideanSpace' d) := ⋂ n : ℕ, U n
    have hG_borel : (BorelSigmaAlgebra (EuclideanSpace' d)).measurable G := by
      have h_eq : G = (⋃ n : ℕ, (U n)ᶜ)ᶜ := by
        ext x; simp [G]
      rw [h_eq]
      apply (BorelSigmaAlgebra (EuclideanSpace' d)).compl_mem
      apply (BorelSigmaAlgebra (EuclideanSpace' d)).countable_union_mem
      intro n
      apply (BorelSigmaAlgebra (EuclideanSpace' d)).compl_mem
      intro B hB
      exact hB (U n) (hU_open n)
    have hEG : E ⊆ G := Set.subset_iInter hEU
    have hGE_null : IsNull (G \ E) := by
      apply le_antisymm _ (Lebesgue_outer_measure.nonneg _)
      apply EReal.le_of_forall_pos_le_add'
      intro ε hε
      rw [zero_add]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have h_sub : G \ E ⊆ U n \ E := by
        intro x ⟨hxG, hxE⟩
        exact ⟨Set.mem_iInter.mp hxG n, hxE⟩
      calc Lebesgue_outer_measure (G \ E)
          ≤ Lebesgue_outer_measure (U n \ E) := Lebesgue_outer_measure.mono h_sub
        _ ≤ (((1 / ((n : ℝ) + 1)) : ℝ) : EReal) := hU_diff n
        _ ≤ (ε : EReal) := EReal.coe_le_coe_iff.mpr (le_of_lt hn)
    have h_eq : E = (Gᶜ ∪ (G \ E))ᶜ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
      tauto
    rw [h_eq]
    let B := ConcreteSigmaAlgebra.generated_by
      ((BorelSigmaAlgebra (EuclideanSpace' d)).measurableSets ∪ (IsNull.sigmaAlgebra d).measurableSets)
    apply B.compl_mem
    apply B.union_mem
    · apply B.compl_mem
      intro C hC
      exact hC G (Or.inl hG_borel)
    · intro C hC
      exact hC (G \ E) (Or.inr (Or.inl hGE_null))
  · intro E hE
    apply hE (LebesgueMeasurable.sigmaAlgebra d)
    rintro A (hA | hA)
    · exact hA (LebesgueMeasurable.sigmaAlgebra d) (fun U hU => IsOpen.measurable hU)
    · exact IsNull.lt_lebesgue_boolean_algebra d A hA

@[instance_reducible]
def ConcreteSigmaAlgebra.measurableSpace {X: Type*} (B: ConcreteSigmaAlgebra X) : MeasurableSpace X := {
  MeasurableSet' := B.measurable
  measurableSet_empty := B.empty_mem
  measurableSet_compl := B.compl_mem
  measurableSet_iUnion := B.countable_union_mem
}

@[instance_reducible]
def MeasurableSpace.sigmaAlgebra {X: Type*} (M: MeasurableSpace X) : ConcreteSigmaAlgebra X := {
  measurable := M.MeasurableSet'
  empty_mem := M.measurableSet_empty
  compl_mem := M.measurableSet_compl
  union_mem := fun E F hE hF => by
    have hunion : E ∪ F = ⋃ n, if n = 0 then E else F := by
      ext x
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (hx | hx)
        · exact ⟨0, by simp [hx]⟩
        · exact ⟨1, by simp [hx]⟩
      · rintro ⟨n, hx⟩
        by_cases hn : n = 0
        · exact Or.inl (by simpa [hn] using hx)
        · exact Or.inr (by simpa [hn] using hx)
    rw [hunion]
    exact M.measurableSet_iUnion _ (fun n => by
      by_cases hn : n = 0
      · simpa [hn] using hE
      · simpa [hn] using hF)
  countable_union_mem := M.measurableSet_iUnion
}

theorem BorelSigmaAlgebra.le_LebesgueSigmaAlgebra (d:ℕ) : BorelSigmaAlgebra (EuclideanSpace' d) ≤ LebesgueMeasurable.sigmaAlgebra d := by
  intro E hE
  exact hE (LebesgueMeasurable.sigmaAlgebra d) fun U hU => IsOpen.measurable hU

@[instance_reducible]
def ConcreteSigmaAlgebra.toMeasurableSpace {X: Type*} (B: ConcreteSigmaAlgebra X) : MeasurableSpace X :=
  B.measurableSpace

@[instance_reducible]
def MeasurableSpace.toConcreteSigmaAlgebra {X: Type*} (M: MeasurableSpace X) : ConcreteSigmaAlgebra X :=
  M.sigmaAlgebra
