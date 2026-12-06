import Mathlib.Order.BooleanAlgebra.Defs

import Analysis.MeasureTheory.Section_1_3_5

/-!
# Introduction to Measure Theory, Section 1.4.1: Boolean algebras

A companion to (the introduction to) Section 1.4.1 of the book "An introduction to Measure Theory".

-/

/-- Definition 1.4.1 -/
class ConcreteBooleanAlgebra (X:Type*) where
  measurable : Set X → Prop
  empty_mem : measurable (∅ : Set X)
  compl_mem : ∀ E, measurable E → measurable Eᶜ
  union_mem : ∀ E F, measurable E → measurable F → measurable (E ∪ F)

instance ConcreteBooleanAlgebra.instLE (X:Type*) : LE (ConcreteBooleanAlgebra X) :=
  ⟨fun B1 B2 => ∀ E, B1.measurable E → B2.measurable E⟩

instance ConcreteBooleanAlgebra.instPartialOrder (X:Type*) : PartialOrder (ConcreteBooleanAlgebra X) :=
  {
    le_refl := fun B E hE => hE
    le_trans := fun A B C hAB hBC E hE => hBC E (hAB E hE)
    le_antisymm := by
      intro A B hAB hBA
      have : A.measurable = B.measurable := by
        ext E
        exact ⟨hAB E, hBA E⟩
      cases A
      cases B
      congr
  }

def ConcreteBooleanAlgebra.measurableSets {X:Type*} (B: ConcreteBooleanAlgebra X) : Set (Set X) :=
  { E | B.measurable E }

/-- Example 1.4.3 (the largest algebra) -/
instance ConcreteBooleanAlgebra.instOrderTop {X:Type*} : OrderTop (ConcreteBooleanAlgebra X) :=
  {
    top := {
      measurable := fun _ => True
      empty_mem := trivial
      compl_mem := fun _ _ => trivial
      union_mem := fun _ _ _ _ => trivial
    }
    le_top := fun _ _ _ => trivial
  }

/-- Example 1.4.3 (the smallest algebra) -/
instance ConcreteBooleanAlgebra.instOrderBot {X:Type*} : OrderBot (ConcreteBooleanAlgebra X) :=
  {
    bot := {
      measurable := fun E => E = ∅ ∨ E = Set.univ
      empty_mem := by grind
      compl_mem := fun E hE => by grind
      union_mem := fun E F hE hF => by grind
    }
    bot_le := fun B E hE => by
      rcases hE with h | h
      · simpa [h] using B.empty_mem
      · simpa [h, Set.compl_empty] using B.compl_mem ∅ B.empty_mem
  }

/-- Exercise 1.4.1 (Elementary algebra) -/
@[instance_reducible]
def EuclideanSpace'.elementary_boolean_algebra (d:ℕ) : ConcreteBooleanAlgebra (EuclideanSpace' d) :=
  {
    measurable := fun E => IsElementary E ∨ IsElementary Eᶜ
    empty_mem := Or.inl (IsElementary.empty d)
    compl_mem := fun E hE => by simpa only [compl_compl] using hE.symm
    union_mem := fun E F hE hF => by
      -- [Exercise solution]
      rcases hE with hE | hE <;> rcases hF with hF | hF
      · exact Or.inl (hE.union hF)
      · refine Or.inr ?_
        have h_eq : (E ∪ F)ᶜ = Fᶜ \ E := by
          ext x
          simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, not_or]
          exact and_comm
        rw [h_eq]
        exact hF.sdiff hE
      · refine Or.inr ?_
        have h_eq : (E ∪ F)ᶜ = Eᶜ \ F := by
          ext x
          simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, not_or]
        rw [h_eq]
        exact hE.sdiff hF
      · refine Or.inr ?_
        rw [Set.compl_union]
        exact hE.inter hF
  }

/-- Example 1.4.4 (Jordan algebra) -/
@[instance_reducible]
def JordanMeasurable.boolean_algebra (d:ℕ) : ConcreteBooleanAlgebra (EuclideanSpace' d) :=
  {
    measurable := fun E => JordanMeasurable E ∨ JordanMeasurable Eᶜ
    empty_mem := Or.inl (JordanMeasurable.empty d)
    compl_mem := fun E hE => by simpa only [compl_compl] using hE.symm
    union_mem := fun E F hE hF => by
      -- [Exercise solution]
      rcases hE with hE | hE <;> rcases hF with hF | hF
      · exact Or.inl (hE.union hF)
      · refine Or.inr ?_
        have h_eq : (E ∪ F)ᶜ = Fᶜ \ E := by
          ext x
          simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, not_or]
          exact and_comm
        rw [h_eq]
        exact hF.sdiff hE
      · refine Or.inr ?_
        have h_eq : (E ∪ F)ᶜ = Eᶜ \ F := by
          ext x
          simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, not_or]
        rw [h_eq]
        exact hE.sdiff hF
      · refine Or.inr ?_
        rw [Set.compl_union]
        exact hE.inter hF
  }

theorem JordanMeasurable.gt_elementary_boolean_algebra (d:ℕ) :
  JordanMeasurable.boolean_algebra d ≥ EuclideanSpace'.elementary_boolean_algebra d := by
  intro E hE
  rcases hE with h | h
  · exact Or.inl h.jordanMeasurable
  · exact Or.inr h.jordanMeasurable

/-- Example 1.4.5 (Lebesgue algebra) -/
@[instance_reducible]
def LebesgueMeasurable.boolean_algebra (d:ℕ) : ConcreteBooleanAlgebra (EuclideanSpace' d) :=
  {
    measurable := fun E => LebesgueMeasurable E
    empty_mem := LebesgueMeasurable.empty
    compl_mem := fun _ hE => hE.complement
    union_mem := fun _ _ hE hF => hE.union hF
  }

theorem LebesgueMeasurable.gt_jordan_boolean_algebra (d:ℕ) :
  LebesgueMeasurable.boolean_algebra d ≥ JordanMeasurable.boolean_algebra d := by
  intro E hE
  rcases hE with h | h
  · exact Jordan_measurable.lebesgue h
  · show LebesgueMeasurable E; simpa using (Jordan_measurable.lebesgue h).complement

/-- Example 1.4.6 (Null algebra) -/
@[instance_reducible]
def IsNull.boolean_algebra (d:ℕ) : ConcreteBooleanAlgebra (EuclideanSpace' d) :=
  {
    measurable := fun E => IsNull E ∨ IsNull Eᶜ
    empty_mem := Or.inl Lebesgue_measure.empty
    compl_mem := fun E hE => by simpa only [compl_compl] using hE.symm
    union_mem := fun E F hE hF => by
      rcases hE with hE | hE <;> rcases hF with hF | hF
      · refine Or.inl ?_
        have hle : Lebesgue_outer_measure (E ∪ F) ≤
            Lebesgue_outer_measure E + Lebesgue_outer_measure F := by
          have h_union : (⋃ i : Fin 2, if i = 0 then E else F) = E ∪ F := by
            ext x
            simp [Fin.exists_fin_two]
          simpa [h_union, Fin.sum_univ_two] using
            Lebesgue_outer_measure.finite_union_le (fun i : Fin 2 => if i = 0 then E else F)
        simp [hE, hF] at hle
        exact le_antisymm hle (Lebesgue_outer_measure.nonneg _)
      · refine Or.inr (IsNull.subset hF ?_)
        intro x hx
        exact fun h => hx (Or.inr h)
      · refine Or.inr (IsNull.subset hE ?_)
        intro x hx
        exact fun h => hx (Or.inl h)
      · refine Or.inr (IsNull.subset hE ?_)
        intro x hx
        exact fun h => hx (Or.inl h)
  }

theorem IsNull.lt_lebesgue_boolean_algebra (d:ℕ) :
  IsNull.boolean_algebra d ≤ LebesgueMeasurable.boolean_algebra d := by
  intro E hE
  rcases hE with h | h
  · exact IsNull.measurable h
  · show LebesgueMeasurable E; simpa using (IsNull.measurable h).complement

/-- Exercise 1.4.2 (Restriction) -/
@[instance_reducible]
def ConcreteBooleanAlgebra.restrict {X:Type*} (B: ConcreteBooleanAlgebra X) (A:Set X) : ConcreteBooleanAlgebra A :=
  {
    measurable := fun E => ∃ E' : Set X, B.measurable E' ∧ E = Subtype.val ⁻¹' E'
    empty_mem := ⟨∅, B.empty_mem, by simp⟩
    compl_mem := fun E ⟨E', hE', hE⟩ =>
      ⟨E'ᶜ, B.compl_mem E' hE', by simp [hE]⟩
    union_mem := fun E F ⟨E', hE', hE⟩ ⟨F', hF', hF⟩ =>
      ⟨E' ∪ F', B.union_mem E' F' hE' hF', by simp [hE, hF]⟩
  }

theorem ConcreteBooleanAlgebra.restrict_iff {X:Type*} {B: ConcreteBooleanAlgebra X} {A:Set X} (h: B.measurable A) (E: Set A) :
  (B.restrict A).measurable E ↔ B.measurable (Subtype.val '' E) := by
  -- [Exercise solution]
  constructor
  · rintro ⟨E', hE', rfl⟩
    have h_img : Subtype.val '' (Subtype.val ⁻¹' E' : Set A) = A ∩ E' := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_inter_iff]
      constructor
      · rintro ⟨a, ha, ha', rfl⟩
        exact ⟨ha, ha'⟩
      · rintro ⟨ha, hx⟩
        exact ⟨x, ha, hx, rfl⟩
    rw [h_img]
    have h_inter : A ∩ E' = (Aᶜ ∪ E'ᶜ)ᶜ := by simp
    rw [h_inter]
    exact B.compl_mem _ (B.union_mem _ _ (B.compl_mem _ h) (B.compl_mem _ hE'))
  · intro hE
    refine ⟨Subtype.val '' E, hE, ?_⟩
    exact (Set.preimage_image_eq E Subtype.val_injective).symm

/-- Remark 1.4.2: {name}`ConcreteBooleanAlgebra`s are {name}`BooleanAlgebra`s -/
@[instance_reducible]
def ConcreteBooleanAlgebra.toBooleanAlgebra {X:Type*} (B: ConcreteBooleanAlgebra X) : BooleanAlgebra (B.measurableSets) :=
{
   -- [Exercise solution]
   sup := fun E F => ⟨E.1 ∪ F.1, B.union_mem E.1 F.1 E.2 F.2⟩
   le_sup_left := fun _ _ => Set.subset_union_left
   le_sup_right := fun _ _ => Set.subset_union_right
   sup_le := fun _ _ _ hEG hFG => Set.union_subset hEG hFG
   inf := fun E F => ⟨E.1 ∩ F.1, by
     have h_eq : E.1 ∩ F.1 = (E.1ᶜ ∪ F.1ᶜ)ᶜ := by simp
     rw [h_eq]
     exact B.compl_mem _ (B.union_mem _ _ (B.compl_mem _ E.2) (B.compl_mem _ F.2))⟩
   inf_le_left := fun _ _ => Set.inter_subset_left
   inf_le_right := fun _ _ => Set.inter_subset_right
   le_inf := fun _ _ _ hEF hEG => Set.subset_inter hEF hEG
   le_sup_inf := fun E F G => by
     change (E.1 ∪ F.1) ∩ (E.1 ∪ G.1) ⊆ E.1 ∪ (F.1 ∩ G.1)
     rw [← Set.union_inter_distrib_left]
   compl := fun E => ⟨E.1ᶜ, B.compl_mem E.1 E.2⟩
   top := ⟨Set.univ, by
     change B.measurable Set.univ
     simpa using B.compl_mem ∅ B.empty_mem⟩
   bot := ⟨∅, B.empty_mem⟩
   inf_compl_le_bot := fun E => by
     change E.1 ∩ E.1ᶜ ⊆ ∅
     simp
   top_le_sup_compl := fun E => by
     change Set.univ ⊆ E.1 ∪ E.1ᶜ
     simp
   le_top := fun E => Set.subset_univ E.1
   bot_le := fun E => Set.empty_subset E.1
}

def IsPartition {I X:Type*} (parts: I → Set X) : Prop := (Set.PairwiseDisjoint Set.univ parts) ∧ (⋃ i, parts i = Set.univ)

/-- Example 1.4.7 (Atomic algebra) -/
@[instance_reducible]
def IsPartition.to_ConcreteBooleanAlgebra {I X: Type*} {atoms: I → Set X} (h_part: IsPartition atoms) : ConcreteBooleanAlgebra X :=
  {
    measurable := fun E => ∃ J: Set I, E = ⋃ i ∈ J, atoms i
    empty_mem := ⟨∅, by simp⟩
    compl_mem := fun E ⟨J, hJ⟩ => by
      -- [Exercise solution]
      refine ⟨Jᶜ, ?_⟩
      ext x
      have hx_univ : x ∈ ⋃ i, atoms i := h_part.2.symm ▸ Set.mem_univ x
      rw [Set.mem_iUnion] at hx_univ
      obtain ⟨i₀, hi₀⟩ := hx_univ
      rw [hJ, Set.mem_compl_iff, Set.mem_iUnion₂, Set.mem_iUnion₂]
      constructor
      · intro hnot
        refine ⟨i₀, ?_, hi₀⟩
        intro hi₀J
        exact hnot ⟨i₀, hi₀J, hi₀⟩
      · rintro ⟨j, hjJ, hjx⟩ ⟨i, hiJ, hix⟩
        have hij : j = i := by
          by_contra hne
          exact (h_part.1 (Set.mem_univ j) (Set.mem_univ i) hne).le_bot ⟨hjx, hix⟩
        subst hij
        exact hjJ hiJ
    union_mem := fun E F ⟨J, hJ⟩ ⟨K, hK⟩ => by
      -- [Exercise solution]
      refine ⟨J ∪ K, ?_⟩
      rw [hJ, hK, ← Set.biUnion_union]
  }

theorem IsPartition.discrete (X:Type*) : IsPartition (fun x:X ↦ {x}) := by
  refine ⟨?_, ?_⟩
  · intro x _ y _ hxy
    exact Set.disjoint_singleton.mpr hxy
  · ext x
    simp [Set.mem_iUnion]

theorem ConcreteBooleanAlgebra.top_atomic (X:Type*) : (IsPartition.discrete X).to_ConcreteBooleanAlgebra = ⊤ := by
  -- [Exercise solution]
  apply le_antisymm le_top
  intro E _
  refine ⟨E, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

theorem IsPartition.trivial (X:Type*) : IsPartition (fun (x:Unit) ↦ (Set.univ: Set X)) := by
  refine ⟨?_, ?_⟩
  · intro a _ b _ hne
    exact (hne (Subsingleton.elim a b)).elim
  · ext x
    constructor
    · intro _
      trivial
    · intro _
      exact Set.mem_iUnion.mpr ⟨(), Set.mem_univ x⟩

theorem ConcreteBooleanAlgebra.bot_atomic (X:Type*) : (IsPartition.trivial X).to_ConcreteBooleanAlgebra = ⊥ := by
  -- [Exercise solution]
  apply le_antisymm _ bot_le
  intro E ⟨J, hJ⟩
  by_cases h : () ∈ J
  · right
    rw [hJ]
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨(), h, trivial⟩
  · left
    rw [hJ]
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, hu, _⟩
    exact h (Subsingleton.elim u () ▸ hu)

def IsPartition.finer_than {I J X:Type*} {parts_I: I → Set X} {parts_J: J → Set X}
  (_: IsPartition parts_I) (_: IsPartition parts_J) : Prop :=
  ∀ i:I, ∃ j:J, parts_I i ⊆ parts_J j

theorem IsPartition.mono {I J X:Type*} {parts_I: I → Set X} {parts_J: J → Set X}
  (hI: IsPartition parts_I) (hJ: IsPartition parts_J)
  (h_finer: hI.finer_than hJ) :
  hI.to_ConcreteBooleanAlgebra ≥ hJ.to_ConcreteBooleanAlgebra := by
  -- [Exercise solution]
  intro E ⟨K, hK⟩
  refine ⟨{ i : I | ∃ j ∈ K, parts_I i ⊆ parts_J j }, ?_⟩
  rw [hK]
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨j, hjK, hxj⟩
    have hx_univ : x ∈ ⋃ i, parts_I i := hI.2.symm ▸ Set.mem_univ x
    rw [Set.mem_iUnion] at hx_univ
    obtain ⟨i, hxi⟩ := hx_univ
    obtain ⟨j', hij'⟩ := h_finer i
    have hjj' : j = j' := by
      by_contra hne
      exact (hJ.1 (Set.mem_univ j) (Set.mem_univ j') hne).le_bot ⟨hxj, hij' hxi⟩
    subst hjj'
    exact ⟨i, ⟨j, hjK, hij'⟩, hxi⟩
  · rintro ⟨i, ⟨j, hjK, hij⟩, hxi⟩
    exact ⟨j, hjK, hij hxi⟩

theorem IsPartition.remove_empty {I X:Type*} {parts: I → Set X} (h_part: IsPartition parts) : IsPartition (fun (i:{i:I // parts i ≠ ∅}) ↦ parts i.val) := by
  -- [Exercise solution]
  refine ⟨?_, ?_⟩
  · intro a _ b _ hab
    apply h_part.1 (Set.mem_univ a.val) (Set.mem_univ b.val)
    intro heq
    exact hab (Subtype.ext heq)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx_univ : x ∈ ⋃ i, parts i := h_part.2.symm ▸ Set.mem_univ x
    rw [Set.mem_iUnion] at hx_univ
    obtain ⟨i, hxi⟩ := hx_univ
    exact ⟨⟨i, Set.nonempty_iff_ne_empty.mp ⟨x, hxi⟩⟩, hxi⟩

theorem IsPartition.remove_empty_to_ConcreteBooleanAlgebra {I X:Type*} {parts: I → Set X} (h_part: IsPartition parts) :
  h_part.to_ConcreteBooleanAlgebra =
  h_part.remove_empty.to_ConcreteBooleanAlgebra := by
  -- [Exercise solution]
  apply le_antisymm
  · intro E ⟨J, hJ⟩
    refine ⟨{ i : {i : I // parts i ≠ ∅} | i.val ∈ J }, ?_⟩
    rw [hJ]
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Subtype.exists]
    constructor
    · rintro ⟨i, hiJ, hxi⟩
      exact ⟨i, Set.nonempty_iff_ne_empty.mp ⟨x, hxi⟩, hiJ, hxi⟩
    · rintro ⟨i, _, hiJ, hxi⟩
      exact ⟨i, hiJ, hxi⟩
  · intro E ⟨J, hJ⟩
    refine ⟨Subtype.val '' J, ?_⟩
    rw [hJ]
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop, Subtype.exists]
    constructor
    · rintro ⟨i, hi, hiJ, hxi⟩
      exact ⟨i, ⟨⟨i, hi, hiJ, rfl⟩, hxi⟩⟩
    · rintro ⟨i, ⟨i', hi', hi'J, rfl⟩, hxi⟩
      exact ⟨i', hi', hi'J, hxi⟩

/-- A variant of {name}`DyadicCube` with {name}`BoundedInterval.Ico` intervals -/
noncomputable def DyadicCube' {d:ℕ} (n:ℤ) (a: Fin d → ℤ) : Box d := { side := fun i ↦ BoundedInterval.Ico (a i/2^n) ((a i + 1)/2^n) }

/-- Example 1.4.8 -/
theorem DyadicCube'.partition (d n:ℕ) : IsPartition (fun (a: Fin d → ℤ) ↦ (DyadicCube' n a).toSet) := by
  -- [Exercise solution]
  have hr : (0 : ℝ) < (2 : ℝ) ^ (n : ℤ) := by positivity
  have h_mem : ∀ (a : Fin d → ℤ) (x : EuclideanSpace' d),
      x ∈ (DyadicCube' n a).toSet ↔ ∀ i, a i = ⌊x i * (2 : ℝ) ^ (n : ℤ)⌋ := by
    intro a x
    simp only [DyadicCube', Box.mem_toSet, BoundedInterval.set_Ico, Set.mem_Ico]
    constructor
    · intro hx i
      have h1 : (a i : ℝ) ≤ x i * (2 : ℝ) ^ (n : ℤ) := (div_le_iff₀ hr).mp (hx i).1
      have h2 : x i * (2 : ℝ) ^ (n : ℤ) < (a i : ℝ) + 1 := (lt_div_iff₀ hr).mp (hx i).2
      exact (Int.floor_eq_iff.mpr ⟨h1, h2⟩).symm
    · intro hx i
      have hfl := Int.floor_eq_iff.mp (hx i).symm
      exact ⟨(div_le_iff₀ hr).mpr hfl.1, (lt_div_iff₀ hr).mpr hfl.2⟩
  refine ⟨?_, ?_⟩
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxa hxb
    apply hab
    ext i
    rw [(h_mem a x).mp hxa i, (h_mem b x).mp hxb i]
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun i => ⌊x i * (2 : ℝ) ^ (n : ℤ)⌋, ?_⟩
    exact (h_mem _ x).mpr (fun _ => rfl)

@[instance_reducible]
noncomputable def DyadicCube'.boolean_algebra (d n:ℕ) : ConcreteBooleanAlgebra (EuclideanSpace' d) :=
  (DyadicCube'.partition d n).to_ConcreteBooleanAlgebra

theorem DyadicCube'.boolean_algebra_mono (d:ℕ) {m n:ℕ} (h: m ≤ n) :
  DyadicCube'.boolean_algebra d m ≤ DyadicCube'.boolean_algebra d n := by
  -- [Exercise solution]
  apply IsPartition.mono (DyadicCube'.partition d n) (DyadicCube'.partition d m)
  intro a
  set k : ℕ := n - m
  have hmn : (n : ℤ) = (m : ℤ) + (k : ℤ) := by omega
  let b : Fin d → ℤ := fun i => ⌊(a i : ℝ) / (2 : ℝ) ^ (k : ℤ)⌋
  refine ⟨b, ?_⟩
  intro x hx i
  have hxi := hx i
  simp only [DyadicCube', BoundedInterval.set_Ico, Set.mem_Ico] at hxi ⊢
  have h2k_r_pos : (0 : ℝ) < (2 : ℝ) ^ (k : ℤ) := by positivity
  have h2m_r_pos : (0 : ℝ) < (2 : ℝ) ^ (m : ℤ) := by positivity
  have h1 : (b i : ℝ) ≤ (a i : ℝ) / (2 : ℝ) ^ (k : ℤ) := Int.floor_le _
  have h2 : (a i : ℝ) / (2 : ℝ) ^ (k : ℤ) < (b i : ℝ) + 1 := Int.lt_floor_add_one _
  have h_lt_int : a i < (b i + 1) * (2 ^ k : ℤ) := by
    have : (a i : ℝ) < ((b i + 1 : ℤ) : ℝ) * ((2 ^ k : ℤ) : ℝ) := by
      push_cast
      exact (div_lt_iff₀ h2k_r_pos).mp h2
    exact_mod_cast this
  have h_le_int : a i + 1 ≤ (b i + 1) * (2 ^ k : ℤ) := by omega
  have h2n_eq : (2 : ℝ) ^ (n : ℤ) = (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (m : ℤ) := by
    rw [hmn, add_comm (m : ℤ) (k : ℤ), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have h_left_real : (b i : ℝ) / (2 : ℝ) ^ (m : ℤ) ≤ (a i : ℝ) / (2 : ℝ) ^ (n : ℤ) := by
    rw [h2n_eq, ← div_div]
    exact div_le_div_of_nonneg_right h1 h2m_r_pos.le
  have h_right_real : ((a i : ℝ) + 1) / (2 : ℝ) ^ (n : ℤ) ≤ ((b i : ℝ) + 1) / (2 : ℝ) ^ (m : ℤ) := by
    rw [h2n_eq, ← div_div]
    refine div_le_div_of_nonneg_right ?_ h2m_r_pos.le
    rw [div_le_iff₀ h2k_r_pos]
    exact_mod_cast h_le_int
  exact ⟨h_left_real.trans hxi.1, hxi.2.trans_le h_right_real⟩

def IsPartition.relabels {I J X:Type*} {parts_I: I → Set X} (_: IsPartition parts_I) {parts_J : J → Set X} (_: IsPartition parts_J) : Prop := ∃ e : I ≃ J, ∀ i:I, parts_I i = parts_J (e i)

private lemma IsPartition.boolean_algebra_eq_iff_no_empty {I J X:Type*} {parts_I: I → Set X} {parts_J: J → Set X}
  (hI: IsPartition parts_I) (hJ: IsPartition parts_J) (hIn: ∀ i:I, parts_I i ≠ ∅) (hJn: ∀ j:J, parts_J j ≠ ∅) :
  hI.to_ConcreteBooleanAlgebra = hJ.to_ConcreteBooleanAlgebra ↔ hI.relabels hJ := by
  constructor
  · intro h_eq
    have h_match_I : ∀ i : I, ∃ j : J, parts_I i = parts_J j := by
      intro i
      have hi_meas : hJ.to_ConcreteBooleanAlgebra.measurable (parts_I i) := by
        rw [← h_eq]
        exact ⟨{i}, by simp⟩
      obtain ⟨K, hK⟩ := hi_meas
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr (hIn i)
      have hx' := hx
      rw [hK, Set.mem_iUnion₂] at hx'
      obtain ⟨j, hjK, _⟩ := hx'
      have hj_sub : parts_J j ⊆ parts_I i := by
        rw [hK]
        exact Set.subset_biUnion_of_mem hjK
      have hj_meas : hI.to_ConcreteBooleanAlgebra.measurable (parts_J j) := by
        rw [h_eq]
        exact ⟨{j}, by simp⟩
      obtain ⟨L, hL⟩ := hj_meas
      obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr (hJn j)
      have hy' := hy
      rw [hL, Set.mem_iUnion₂] at hy'
      obtain ⟨i', hi'L, hyi'⟩ := hy'
      have hii' : i = i' := by
        by_contra hne
        exact (hI.1 (Set.mem_univ i) (Set.mem_univ i') hne).le_bot ⟨hj_sub hy, hyi'⟩
      subst hii'
      have hi_sub : parts_I i ⊆ parts_J j := by
        rw [hL]
        exact Set.subset_biUnion_of_mem hi'L
      exact ⟨j, le_antisymm hi_sub hj_sub⟩
    choose f hf using h_match_I
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hfi
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr (hIn i₁)
      have hx₂ : x ∈ parts_I i₂ := by
        rw [hf i₂, ← hfi, ← hf i₁]
        exact hx
      by_contra hne
      exact (hI.1 (Set.mem_univ i₁) (Set.mem_univ i₂) hne).le_bot ⟨hx, hx₂⟩
    have hf_surj : Function.Surjective f := by
      intro j
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr (hJn j)
      have hx_univ : x ∈ ⋃ i, parts_I i := hI.2.symm ▸ Set.mem_univ x
      rw [Set.mem_iUnion] at hx_univ
      obtain ⟨i, hxi⟩ := hx_univ
      refine ⟨i, ?_⟩
      have hxf : x ∈ parts_J (f i) := hf i ▸ hxi
      by_contra hne
      exact (hJ.1 (Set.mem_univ (f i)) (Set.mem_univ j) hne).le_bot ⟨hxf, hx⟩
    exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf⟩
  · rintro ⟨e, he⟩
    apply le_antisymm
    · intro E ⟨K, hK⟩
      refine ⟨e '' K, ?_⟩
      rw [hK]
      ext x
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨i, hiK, hxi⟩
        exact ⟨e i, ⟨i, hiK, rfl⟩, he i ▸ hxi⟩
      · rintro ⟨j, ⟨i, hiK, rfl⟩, hxj⟩
        exact ⟨i, hiK, (he i).symm ▸ hxj⟩
    · intro E ⟨L, hL⟩
      refine ⟨e.symm '' L, ?_⟩
      rw [hL]
      ext x
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨j, hjL, hxj⟩
        refine ⟨e.symm j, ⟨j, hjL, rfl⟩, ?_⟩
        rw [he (e.symm j), Equiv.apply_symm_apply]
        exact hxj
      · rintro ⟨i, ⟨j, hjL, rfl⟩, hxi⟩
        refine ⟨j, hjL, ?_⟩
        rw [← Equiv.apply_symm_apply e j, ← he]
        exact hxi

/-- Exercise 1.4.3 (Non-empty atoms of an atomic algebra determined up to relabeling) -/
theorem IsPartition.boolean_algebra_eq_iff {I J X:Type*} {parts_I: I → Set X} {parts_J: J → Set X}
  (hI: IsPartition parts_I) (hJ: IsPartition parts_J) : hI.to_ConcreteBooleanAlgebra = hJ.to_ConcreteBooleanAlgebra ↔ hI.remove_empty.relabels hJ.remove_empty := by
  -- [Exercise solution]
  rw [hI.remove_empty_to_ConcreteBooleanAlgebra, hJ.remove_empty_to_ConcreteBooleanAlgebra]
  exact IsPartition.boolean_algebra_eq_iff_no_empty hI.remove_empty hJ.remove_empty
    (fun i => i.2) (fun j => j.2)

def IsPartition.no_empty {I X:Type*} {parts: I → Set X} (_: IsPartition parts) : Prop := ∀ i:I, parts i ≠ ∅

theorem IsPartition.boolean_algebra_eq_iff' {I J X:Type*} {parts_I: I → Set X} {parts_J: J → Set X}
  (hI: IsPartition parts_I) (hJ: IsPartition parts_J) (hIn: hI.no_empty) (hJn: hJ.no_empty) : hI.to_ConcreteBooleanAlgebra = hJ.to_ConcreteBooleanAlgebra ↔ hI.relabels hJ := by
  -- [Exercise solution]
  exact IsPartition.boolean_algebra_eq_iff_no_empty hI hJ hIn hJn

def ConcreteBooleanAlgebra.isAtomic {X:Type*} (B: ConcreteBooleanAlgebra X) : Prop :=
  ∃ (I:Type*) (parts: I → Set X) (hI:IsPartition parts), B = hI.to_ConcreteBooleanAlgebra

private lemma ConcreteBooleanAlgebra.finset_iUnion_mem {X:Type*} (B: ConcreteBooleanAlgebra X)
  {ι : Type*} (S : Finset ι) (f : ι → Set X) (hf : ∀ i ∈ S, B.measurable (f i)) :
  B.measurable (⋃ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using B.empty_mem
  | insert a S' ha ih =>
    rw [Finset.set_biUnion_insert]
    exact B.union_mem _ _ (hf a (Finset.mem_insert_self a S'))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma ConcreteBooleanAlgebra.finset_iInter_mem {X:Type*} (B: ConcreteBooleanAlgebra X)
  {ι : Type*} (S : Finset ι) (f : ι → Set X) (hf : ∀ i ∈ S, B.measurable (f i)) :
  B.measurable (⋂ i ∈ S, f i) := by
  classical
  have h_compl : B.measurable (⋃ i ∈ S, (f i)ᶜ) :=
    B.finset_iUnion_mem S (fun i => (f i)ᶜ) (fun i hi => B.compl_mem _ (hf i hi))
  have h_eq : ⋂ i ∈ S, f i = (⋃ i ∈ S, (f i)ᶜ)ᶜ := by
    ext x
    simp
  rw [h_eq]
  exact B.compl_mem _ h_compl

/-- Exercise 1.4.4 (Finite boolean algebras are atomic) -/
theorem ConcreteBooleanAlgebra.atomic_of_finite {X:Type*} (B: ConcreteBooleanAlgebra X) (h_fin: (B.measurableSets).Finite) : B.isAtomic := by
  -- [Exercise solution]
  let S : X → Set (Set X) := fun x => { E | B.measurable E ∧ x ∈ E }
  let atom : X → Set X := fun x => ⋂₀ (S x)
  have h_atom_mem : ∀ x, B.measurable (atom x) := by
    intro x
    have hSx_fin : (S x).Finite := h_fin.subset (fun E hE => hE.1)
    let F : Finset (Set X) := hSx_fin.toFinset
    have h_eq : atom x = ⋂ E ∈ F, E := by
      ext y
      simp only [atom, Set.mem_sInter, Set.mem_iInter, Set.Finite.mem_toFinset, F]
    rw [h_eq]
    exact B.finset_iInter_mem F id (fun E hE => (hSx_fin.mem_toFinset.mp hE).1)
  have h_atom_dichotomy : ∀ x y : X, atom x = atom y ∨ Disjoint (atom x) (atom y) := by
    intro x y
    by_cases hdisj : Disjoint (atom x) (atom y)
    · exact Or.inr hdisj
    · left
      rw [Set.not_disjoint_iff] at hdisj
      obtain ⟨z, hzx, hzy⟩ := hdisj
      have hxz : S x = S z := by
        ext E
        simp only [S, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hE, hxE⟩
          exact ⟨hE, hzx E ⟨hE, hxE⟩⟩
        · rintro ⟨hE, hzE⟩
          refine ⟨hE, ?_⟩
          by_contra hxE
          have hEc := hzx Eᶜ ⟨B.compl_mem E hE, hxE⟩
          exact hEc hzE
      have hyz : S y = S z := by
        ext E
        simp only [S, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hE, hyE⟩
          exact ⟨hE, hzy E ⟨hE, hyE⟩⟩
        · rintro ⟨hE, hzE⟩
          refine ⟨hE, ?_⟩
          by_contra hyE
          have hEc := hzy Eᶜ ⟨B.compl_mem E hE, hyE⟩
          exact hEc hzE
      simp only [atom, hxz, hyz]
  let I₀ : Type _ := Set.range atom
  have hI₀_fin : Finite I₀ := by
    let g : I₀ → B.measurableSets := fun i => ⟨i.1, by
      obtain ⟨x, hx⟩ := i.2
      rw [← hx]
      exact h_atom_mem x⟩
    have hg_inj : Function.Injective g := fun a b hab =>
      Subtype.ext (congr_arg (fun s : B.measurableSets => s.1) hab)
    have : Finite B.measurableSets := h_fin.to_subtype
    exact Finite.of_injective g hg_inj
  let : Fintype I₀ := Fintype.ofFinite I₀
  let e := Fintype.equivFin I₀
  let I := ULift (Fin (Fintype.card I₀))
  let parts : I → Set X := fun i => (e.symm i.down).1
  have hI : IsPartition parts := by
    refine ⟨?_, ?_⟩
    · intro a _ b _ hab
      have hne : (e.symm a.down) ≠ (e.symm b.down) := fun h =>
        hab (congr_arg ULift.up (e.symm.injective h))
      obtain ⟨x, hx⟩ := (e.symm a.down).2
      obtain ⟨y, hy⟩ := (e.symm b.down).2
      rcases h_atom_dichotomy x y with heq | hdisj
      · exact (hne (Subtype.ext (hx.symm.trans (heq.trans hy)))).elim
      · dsimp only [Function.onFun, parts]
        rw [← hx, ← hy]
        exact hdisj
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      let a₀ : I₀ := ⟨atom x, x, rfl⟩
      refine ⟨ULift.up (e a₀), ?_⟩
      change x ∈ (e.symm (e a₀)).1
      rw [Equiv.symm_apply_apply]
      intro E hE
      exact hE.2
  refine ⟨I, parts, hI, ?_⟩
  apply le_antisymm
  · intro E hE
    refine ⟨{ i : I | parts i ⊆ E }, ?_⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hxE
      let a₀ : I₀ := ⟨atom x, x, rfl⟩
      refine ⟨ULift.up (e a₀), ?_, ?_⟩
      · intro y hy
        change y ∈ (e.symm (e a₀)).1 at hy
        rw [Equiv.symm_apply_apply] at hy
        exact hy E ⟨hE, hxE⟩
      · change x ∈ (e.symm (e a₀)).1
        rw [Equiv.symm_apply_apply]
        intro F hF
        exact hF.2
    · rintro ⟨i, hi_sub, hxi⟩
      exact hi_sub hxi
  · intro E ⟨J, hJ⟩
    have hJ_fin : J.Finite := Set.toFinite J
    let F : Finset I := hJ_fin.toFinset
    have h_eq : E = ⋃ i ∈ F, parts i := by
      rw [hJ]
      ext x
      simp only [Set.mem_iUnion, F]
      constructor
      · rintro ⟨i, hiJ, hxi⟩
        exact ⟨i, hJ_fin.mem_toFinset.mpr hiJ, hxi⟩
      · rintro ⟨i, hiF, hxi⟩
        exact ⟨i, hJ_fin.mem_toFinset.mp hiF, hxi⟩
    rw [h_eq]
    exact B.finset_iUnion_mem F parts (fun i _ => by
      obtain ⟨x, hx⟩ := (e.symm i.down).2
      change B.measurable (e.symm i.down).1
      rw [← hx]
      exact h_atom_mem x)

theorem ConcreteBooleanAlgebra.card_of_finite {X:Type*} (B: ConcreteBooleanAlgebra X) (h_fin: (B.measurableSets).Finite) : ∃ n:ℕ, (B.measurableSets).ncard = 2^n := by
  -- [Exercise solution]
  obtain ⟨I, parts, hI, rfl⟩ := (B.atomic_of_finite h_fin : ∃ (I : Type) (parts : I → Set X) (hI : IsPartition parts), B = hI.to_ConcreteBooleanAlgebra)
  rw [hI.remove_empty_to_ConcreteBooleanAlgebra] at h_fin ⊢
  set hI' := hI.remove_empty
  set I' := { i : I // parts i ≠ ∅ }
  set parts' : I' → Set X := fun i => parts i.val
  let f : Set I' → Set X := fun J => ⋃ i ∈ J, parts' i
  have hf_range : Set.range f = hI'.to_ConcreteBooleanAlgebra.measurableSets := by
    ext E
    simp only [Set.mem_range, ConcreteBooleanAlgebra.measurableSets, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨J, rfl⟩
      exact ⟨J, rfl⟩
    · rintro ⟨J, hJ⟩
      exact ⟨J, hJ.symm⟩
  have hf_inj : Function.Injective f := by
    intro J₁ J₂ hJ
    ext i
    constructor
    · intro hi₁
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr i.2
      have hxf : x ∈ f J₂ := by
        rw [← hJ]
        exact Set.mem_biUnion hi₁ hx
      obtain ⟨j, hj₂, hxj⟩ := Set.mem_iUnion₂.mp hxf
      have hij : i = j := by
        by_contra hne
        exact (hI'.1 (Set.mem_univ i) (Set.mem_univ j) hne).le_bot ⟨hx, hxj⟩
      exact hij ▸ hj₂
    · intro hi₂
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr i.2
      have hxf : x ∈ f J₁ := by
        rw [hJ]
        exact Set.mem_biUnion hi₂ hx
      obtain ⟨j, hj₁, hxj⟩ := Set.mem_iUnion₂.mp hxf
      have hij : i = j := by
        by_contra hne
        exact (hI'.1 (Set.mem_univ i) (Set.mem_univ j) hne).le_bot ⟨hx, hxj⟩
      exact hij ▸ hj₁
  have h_set_fin : Finite (Set I') := by
    have : Finite hI'.to_ConcreteBooleanAlgebra.measurableSets := h_fin.to_subtype
    let g : Set I' → hI'.to_ConcreteBooleanAlgebra.measurableSets := fun J => ⟨f J, ⟨J, rfl⟩⟩
    have hg_inj : Function.Injective g := fun J₁ J₂ h => hf_inj (congr_arg Subtype.val h)
    exact Finite.of_injective g hg_inj
  have hI'_fin : Finite I' := Finite.of_injective (fun i : I' => ({i} : Set I')) Set.singleton_injective
  have : Fintype I' := Fintype.ofFinite I'
  use Fintype.card I'
  rw [← hf_range, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_set]

private lemma ConcreteBooleanAlgebra.eq_top_of_isAtomic_singletons {X:Type*} {B: ConcreteBooleanAlgebra X}
  (h_atom : B.isAtomic) (h_sing : ∀ x : X, B.measurable {x}) : B = ⊤ := by
  obtain ⟨I, parts, hI, rfl⟩ := h_atom
  apply le_antisymm le_top
  intro S _
  have h_part_sing : ∀ x : X, ∃ i : I, parts i = {x} := by
    intro x
    obtain ⟨J, hJ⟩ := h_sing x
    have hx : x ∈ ⋃ i ∈ J, parts i := hJ ▸ Set.mem_singleton x
    obtain ⟨i, hiJ, hxi⟩ := Set.mem_iUnion₂.mp hx
    refine ⟨i, Set.eq_singleton_iff_unique_mem.mpr ⟨hxi, ?_⟩⟩
    intro y hy
    have hy_sing : y ∈ ({x} : Set X) := by
      rw [hJ]
      exact Set.mem_biUnion hiJ hy
    exact hy_sing
  refine ⟨{ i : I | ∃ x ∈ S, parts i = {x} }, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hxS
    obtain ⟨i, hi⟩ := h_part_sing x
    exact ⟨i, ⟨x, hxS, hi⟩, hi ▸ Set.mem_singleton x⟩
  · rintro ⟨i, ⟨y, hyS, hi⟩, hxi⟩
    rw [hi, Set.mem_singleton_iff] at hxi
    exact hxi ▸ hyS

private lemma IsElementary.singleton {d:ℕ} (x : EuclideanSpace' d) : IsElementary ({x} : Set (EuclideanSpace' d)) := by
  let B : Box d := { side := fun i => BoundedInterval.Icc (x i) (x i) }
  have hB : B.toSet = {x} := by
    ext y
    simp only [B, Box.mem_toSet, BoundedInterval.set_Icc, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · intro h
      ext i
      linarith [h i]
    · rintro rfl i
      exact ⟨le_rfl, le_rfl⟩
  rw [← hB]
  exact IsElementary.box B

private lemma halfspace_unbounded {d:ℕ} (hd: d ≥ 1) :
    ¬ Bornology.IsBounded { x : EuclideanSpace' d | 0 ≤ x ⟨0, hd⟩ } ∧
    ¬ Bornology.IsBounded ({ x : EuclideanSpace' d | 0 ≤ x ⟨0, hd⟩ }ᶜ) := by
  constructor
  · intro h_bdd
    rw [Metric.isBounded_iff_subset_closedBall 0] at h_bdd
    obtain ⟨M, hM⟩ := h_bdd
    let x : EuclideanSpace' d := .toLp 2 (fun i => if i = ⟨0, hd⟩ then max M 0 + 1 else 0)
    have hx_mem : x ∈ { x : EuclideanSpace' d | 0 ≤ x ⟨0, hd⟩ } := by
      simp only [Set.mem_ofPred_eq, x, ↓reduceIte]
      positivity
    have hx_ball := hM hx_mem
    rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
    have h_coord := EuclideanSpace'.coord_le_norm x ⟨0, hd⟩
    have hx0 : x ⟨0, hd⟩ = max M 0 + 1 := by simp [x]
    rw [hx0, abs_of_pos (by positivity)] at h_coord
    linarith [le_max_left M 0]
  · intro h_bdd
    rw [Metric.isBounded_iff_subset_closedBall 0] at h_bdd
    obtain ⟨M, hM⟩ := h_bdd
    let x : EuclideanSpace' d := .toLp 2 (fun i => if i = ⟨0, hd⟩ then -(max M 0 + 1) else 0)
    have hx_mem : x ∈ ({ x : EuclideanSpace' d | 0 ≤ x ⟨0, hd⟩ }ᶜ) := by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, x, ↓reduceIte]
      linarith [le_max_right M 0]
    have hx_ball := hM hx_mem
    rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
    have h_coord := EuclideanSpace'.coord_le_norm x ⟨0, hd⟩
    have hx0 : x ⟨0, hd⟩ = -(max M 0 + 1) := by simp [x]
    rw [hx0, abs_neg, abs_of_pos (by positivity)] at h_coord
    linarith [le_max_left M 0]

/-- Exercise 1.4.5 (elementary algebra not atomic) -/
theorem EuclideanSpace'.elementary_boolean_algebra_not_atomic (d:ℕ) (hd: d ≥ 1) : ¬ (EuclideanSpace'.elementary_boolean_algebra d).isAtomic := by
  -- [Exercise solution]
  intro h_atom
  have h_top : EuclideanSpace'.elementary_boolean_algebra d = ⊤ :=
    ConcreteBooleanAlgebra.eq_top_of_isAtomic_singletons h_atom
      (fun x => Or.inl (IsElementary.singleton x))
  have h_meas : (EuclideanSpace'.elementary_boolean_algebra d).measurable
      { x : EuclideanSpace' d | 0 ≤ x ⟨0, hd⟩ } := by
    rw [h_top]
    trivial
  rcases h_meas with h | h
  · exact (halfspace_unbounded hd).1 h.isBounded
  · exact (halfspace_unbounded hd).2 h.isBounded

/-- Exercise 1.4.5 (Jordan algebra not atomic) -/
theorem JordanMeasurable.boolean_algebra_not_atomic (d:ℕ) (hd: d ≥ 1) : ¬ (JordanMeasurable.boolean_algebra d).isAtomic := by
  -- [Exercise solution]
  intro h_atom
  have h_top : JordanMeasurable.boolean_algebra d = ⊤ :=
    ConcreteBooleanAlgebra.eq_top_of_isAtomic_singletons h_atom
      (fun x => Or.inl (IsElementary.singleton x).jordanMeasurable)
  have h_meas : (JordanMeasurable.boolean_algebra d).measurable
      { x : EuclideanSpace' d | 0 ≤ x ⟨0, hd⟩ } := by
    rw [h_top]
    trivial
  rcases h_meas with h | h
  · exact (halfspace_unbounded hd).1 h.1
  · exact (halfspace_unbounded hd).2 h.1

section
open scoped Pointwise

/-- Exercise 1.4.5 (Lebesgue algebra not atomic) -/
theorem LebesgueMeasurable.boolean_algebra_not_atomic (d:ℕ) (hd: d ≥ 1) : ¬ (LebesgueMeasurable.boolean_algebra d).isAtomic := by
  -- [Exercise solution]
  intro h_atom
  have h_top : LebesgueMeasurable.boolean_algebra d = ⊤ :=
    ConcreteBooleanAlgebra.eq_top_of_isAtomic_singletons h_atom (fun x =>
      IsNull.measurable (Countable.Lebesgue_measure hd (Set.countable_singleton x)))
  have h_all : ∀ S : Set (EuclideanSpace' d), LebesgueMeasurable S := by
    intro S
    have : (LebesgueMeasurable.boolean_algebra d).measurable S := by rw [h_top]; trivial
    exact this
  let E : Set (EuclideanSpace' d) :=
    { x | x ⟨0, hd⟩ ∈ VitaliSet ∧ ∀ i : Fin d, i ≠ ⟨0, hd⟩ → x i ∈ Set.Icc 0 1 }
  have hE_meas : LebesgueMeasurable E := h_all E
  have hQ_countable : Set.Countable {q : ℚ | q ∈ Set.Icc (-1:ℚ) 1} := rat_Icc_countable
  have hQ_inf : Set.Infinite {q : ℚ | q ∈ Set.Icc (-1:ℚ) 1} :=
    Set.Icc_infinite (by norm_num : (-1:ℚ) < 1)
  have : Infinite {q : ℚ | q ∈ Set.Icc (-1:ℚ) 1} := hQ_inf.to_subtype
  have : Countable {q : ℚ | q ∈ Set.Icc (-1:ℚ) 1} := hQ_countable.to_subtype
  let denumQ : Denumerable {q : ℚ | q ∈ Set.Icc (-1:ℚ) 1} := (nonempty_denumerable _).some
  let eqvQ : {q : ℚ | q ∈ Set.Icc (-1:ℚ) 1} ≃ ℕ := Denumerable.eqv _
  let qSeq : ℕ → ℚ := fun n => (eqvQ.symm n : ℚ)
  have hq_inj : Function.Injective qSeq := Subtype.val_injective.comp eqvQ.symm.injective
  have hq_mem : ∀ n, qSeq n ∈ Set.Icc (-1:ℚ) 1 := fun n => (eqvQ.symm n).2
  have hq_range : {q | q ∈ Set.Icc (-1:ℚ) 1} = Set.range qSeq := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_range, qSeq]
    constructor
    · intro hq
      exact ⟨eqvQ ⟨q, hq⟩, by simp⟩
    · rintro ⟨n, rfl⟩
      exact (eqvQ.symm n).2
  let t : ℚ → EuclideanSpace' d := fun q => .toLp 2 (fun i => if i = ⟨0, hd⟩ then (q : ℝ) else 0)
  let translateE : ℕ → Set (EuclideanSpace' d) := fun n => E + ({t (qSeq n)} : Set (EuclideanSpace' d))
  have hmes : ∀ n, LebesgueMeasurable (translateE n) := fun n =>
    (LebesgueMeasurable.translate E _).mp hE_meas
  have hdisj : Set.univ.PairwiseDisjoint translateE := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rw [Set.mem_add] at hz1 hz2
    obtain ⟨x1, hx1, r1, hr1, hz1_eq⟩ := hz1
    obtain ⟨x2, hx2, r2, hr2, hz2_eq⟩ := hz2
    rw [Set.mem_singleton_iff] at hr1 hr2
    subst hr1 hr2
    have heq : x1 ⟨0, hd⟩ + (qSeq i : ℝ) = x2 ⟨0, hd⟩ + (qSeq j : ℝ) := by
      have h1 : z ⟨0, hd⟩ = x1 ⟨0, hd⟩ + (qSeq i : ℝ) := by
        rw [← hz1_eq]
        simp [t]
      have h2 : z ⟨0, hd⟩ = x2 ⟨0, hd⟩ + (qSeq j : ℝ) := by
        rw [← hz2_eq]
        simp [t]
      linarith
    have h_same_coset : QuotientAddGroup.mk (s := Rat.addSubgroup) (x1 ⟨0, hd⟩) =
        QuotientAddGroup.mk (s := Rat.addSubgroup) (x2 ⟨0, hd⟩) := by
      rw [QuotientAddGroup.eq]
      use qSeq i - qSeq j
      simp only [Rat.cast_sub]
      linarith
    obtain ⟨c1, hc1⟩ := hx1.1
    obtain ⟨c2, hc2⟩ := hx2.1
    have hc1_spec := (coset_intersects_unit_interval c1).choose_spec.2
    have hc2_spec := (coset_intersects_unit_interval c2).choose_spec.2
    have hc_eq : c1 = c2 := by
      rw [← hc1, ← hc2] at h_same_coset
      rw [← hc1_spec, ← hc2_spec]
      exact h_same_coset
    subst hc_eq
    have hv_eq : x1 ⟨0, hd⟩ = x2 ⟨0, hd⟩ := hc1.symm.trans hc2
    have hq_eq : (qSeq i : ℝ) = qSeq j := by linarith
    exact hij (hq_inj (Rat.cast_injective hq_eq))
  have h_union_measure : Lebesgue_measure (⋃ n, translateE n) = ∑' n, Lebesgue_measure (translateE n) :=
    Lebesgue_measure.countable_union hmes hdisj
  have h_translate_measure : ∀ n, Lebesgue_measure (translateE n) = Lebesgue_measure E := fun n =>
    Lebesgue_measure.translate _ hE_meas
  by_cases hE_zero : Lebesgue_measure E = 0
  · have h_sum_zero : ∑' n, Lebesgue_measure (translateE n) = 0 := by
      simp only [h_translate_measure, hE_zero]
      exact tsum_zero
    rw [h_sum_zero] at h_union_measure
    let B₁ : Box d := { side := fun _ => BoundedInterval.Icc 0 1 }
    have h_cover : B₁.toSet ⊆ ⋃ n, translateE n := by
      intro z hz
      have hz0 : z ⟨0, hd⟩ ∈ Set.Icc (0 : ℝ) 1 := hz ⟨0, hd⟩
      have hy_cov := unit_interval_covered_by_translates hz0
      rw [Set.mem_iUnion] at hy_cov
      obtain ⟨q, hq⟩ := hy_cov
      rw [Set.mem_iUnion] at hq
      obtain ⟨hq_bound, hz0_mem⟩ := hq
      have hq_in : q ∈ {r : ℚ | r ∈ Set.Icc (-1:ℚ) 1} := hq_bound
      rw [hq_range] at hq_in
      obtain ⟨n, rfl⟩ := hq_in
      rw [Set.mem_add] at hz0_mem
      obtain ⟨v, hv, r, hr, hv_eq⟩ := hz0_mem
      rw [Set.mem_singleton_iff] at hr
      subst hr
      rw [Set.mem_iUnion]
      refine ⟨n, ?_⟩
      let x : EuclideanSpace' d := .toLp 2 (fun i => if i = ⟨0, hd⟩ then v else z i)
      have hxE : x ∈ E := by
        refine ⟨?_, ?_⟩
        · simpa [x] using hv
        · intro i hi
          have hzi : z i ∈ Set.Icc (0 : ℝ) 1 := hz i
          simpa [x, hi] using hzi
      refine ⟨x, hxE, t (qSeq n), rfl, ?_⟩
      ext i
      by_cases hi : i = ⟨0, hd⟩
      · subst hi
        simp [x, t, hv_eq]
      · simp [x, t, hi]
    have hB₁_meas : Lebesgue_measure B₁.toSet = 1 := by
      unfold Lebesgue_measure
      rw [Lebesgue_outer_measure.elementary _ (IsElementary.box B₁), IsElementary.measure_of_box]
      have hvol : B₁.volume = 1 := by
        simp [B₁, Box.volume, BoundedInterval.length]
      rw [hvol]
      rfl
    have h_ge_one : (1 : EReal) ≤ Lebesgue_measure (⋃ n, translateE n) := by
      calc (1 : EReal) = Lebesgue_measure B₁.toSet := hB₁_meas.symm
        _ ≤ Lebesgue_measure (⋃ n, translateE n) := Lebesgue_outer_measure.mono h_cover
    rw [h_union_measure] at h_ge_one
    exact absurd h_ge_one (by norm_num)
  · have hE_nonneg : 0 ≤ Lebesgue_measure E := Lebesgue_outer_measure.nonneg E
    have hE_pos : 0 < Lebesgue_measure E := lt_of_le_of_ne hE_nonneg (Ne.symm hE_zero)
    have h_sum_top : ∑' n, Lebesgue_measure (translateE n) = ⊤ := by
      simp only [h_translate_measure]
      exact EReal.tsum_const_eq_top_of_pos hE_pos
    rw [h_sum_top] at h_union_measure
    let B₃ : Box d := { side := fun i => if i = ⟨0, hd⟩ then BoundedInterval.Icc (-1) 2 else BoundedInterval.Icc 0 1 }
    have h_bounded : ⋃ n, translateE n ⊆ B₃.toSet := by
      intro z hz
      rw [Set.mem_iUnion] at hz
      obtain ⟨n, x, hx, r, hr, hz_eq⟩ := hz
      rw [Set.mem_singleton_iff] at hr
      subst hr
      intro i
      by_cases hi : i = ⟨0, hd⟩
      · subst hi
        have hx0 : x ⟨0, hd⟩ ∈ Set.Icc (0 : ℝ) 1 := VitaliSet_subset_unit_interval hx.1
        have hq_b := hq_mem n
        have hq1 : (-1 : ℝ) ≤ qSeq n := by exact_mod_cast hq_b.1
        have hq2 : (qSeq n : ℝ) ≤ 1 := by exact_mod_cast hq_b.2
        have hz0 : z ⟨0, hd⟩ = x ⟨0, hd⟩ + qSeq n := by
          rw [← hz_eq]
          simp [t]
        simp only [B₃, ↓reduceIte, BoundedInterval.set_Icc, Set.mem_Icc]
        rw [hz0]
        constructor <;> linarith [hx0.1, hx0.2]
      · have hxi := hx.2 i hi
        have hzi : z i = x i := by
          rw [← hz_eq]
          simp [t, hi]
        simp only [B₃, hi, ↓reduceIte, BoundedInterval.set_Icc, Set.mem_Icc]
        rwa [hzi]
    have hB₃_meas : Lebesgue_measure B₃.toSet = 3 := by
      unfold Lebesgue_measure
      rw [Lebesgue_outer_measure.elementary _ (IsElementary.box B₃), IsElementary.measure_of_box]
      have hvol : B₃.volume = 3 := by
        simp only [B₃, Box.volume]
        rw [Finset.prod_eq_single ⟨0, hd⟩]
        · simp [BoundedInterval.length]
          norm_num
        · intro i _ hi
          simp [hi, BoundedInterval.length]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hvol]
      norm_cast
    have h_le_three : Lebesgue_measure (⋃ n, translateE n) ≤ 3 := by
      calc Lebesgue_measure (⋃ n, translateE n)
          ≤ Lebesgue_measure B₃.toSet := Lebesgue_outer_measure.mono h_bounded
        _ = 3 := hB₃_meas
    rw [h_union_measure] at h_le_three
    have h_three_ne_top : (3 : EReal) ≠ ⊤ := by decide
    exact h_three_ne_top (le_antisymm le_top h_le_three)

end

/-- Exercise 1.4.5 (Null algebra not atomic) -/
theorem IsNull.boolean_algebra_not_atomic (d:ℕ) (hd: d ≥ 1) : ¬ (IsNull.boolean_algebra d).isAtomic := by
  -- [Exercise solution]
  intro h_atom
  have h_top : IsNull.boolean_algebra d = ⊤ :=
    ConcreteBooleanAlgebra.eq_top_of_isAtomic_singletons h_atom
      (fun x => Or.inl (Countable.Lebesgue_measure hd (Set.countable_singleton x)))
  let H : Set (EuclideanSpace' d) := { x | 0 ≤ x ⟨0, hd⟩ }
  have h_meas : (IsNull.boolean_algebra d).measurable H := by
    rw [h_top]
    trivial
  rcases h_meas with h | h
  · let B₁ : Box d := { side := fun _ => BoundedInterval.Icc 0 1 }
    have h_sub : B₁.toSet ⊆ H := fun x hx => (hx ⟨0, hd⟩).1
    have h_one : Lebesgue_outer_measure B₁.toSet = 1 := by
      rw [Lebesgue_outer_measure.elementary _ (IsElementary.box B₁), IsElementary.measure_of_box]
      have hvol : B₁.volume = 1 := by simp [B₁, Box.volume, BoundedInterval.length]
      rw [hvol]
      rfl
    have h_le : (1 : EReal) ≤ 0 := by
      calc (1 : EReal) = Lebesgue_outer_measure B₁.toSet := h_one.symm
        _ ≤ Lebesgue_outer_measure H := Lebesgue_outer_measure.mono h_sub
        _ = 0 := h
    exact absurd h_le (by norm_num)
  · let B₂ : Box d := { side := fun i => if i = ⟨0, hd⟩ then BoundedInterval.Icc (-2) (-1) else BoundedInterval.Icc 0 1 }
    have h_sub : B₂.toSet ⊆ Hᶜ := by
      intro x hx
      have hx0 := hx ⟨0, hd⟩
      simp only [B₂, ↓reduceIte, BoundedInterval.set_Icc, Set.mem_Icc] at hx0
      simp only [H, Set.mem_compl_iff, Set.mem_ofPred_eq]
      linarith [hx0.2]
    have h_one : Lebesgue_outer_measure B₂.toSet = 1 := by
      rw [Lebesgue_outer_measure.elementary _ (IsElementary.box B₂), IsElementary.measure_of_box]
      have hvol : B₂.volume = 1 := by
        simp only [B₂, Box.volume]
        rw [Finset.prod_eq_single ⟨0, hd⟩]
        · simp [BoundedInterval.length]
          norm_num
        · intro i _ hi
          simp [hi, BoundedInterval.length]
        · intro h'
          exact absurd (Finset.mem_univ _) h'
      rw [hvol]
      rfl
    have h_le : (1 : EReal) ≤ 0 := by
      calc (1 : EReal) = Lebesgue_outer_measure B₂.toSet := h_one.symm
        _ ≤ Lebesgue_outer_measure Hᶜ := Lebesgue_outer_measure.mono h_sub
        _ = 0 := h
    exact absurd h_le (by norm_num)

/-- Exercise 1.4.6 (Intersection of algebras) -/
instance ConcreteBooleanAlgebra.instInfSet {X:Type*} : InfSet (ConcreteBooleanAlgebra X) :=
  {
      sInf S :=
        {
          measurable := fun E => ∀ B ∈ S, B.measurable E
          empty_mem := fun B _ => B.empty_mem
          compl_mem := fun E hE B hB => B.compl_mem E (hE B hB)
          union_mem := fun E F hE hF B hB => B.union_mem E F (hE B hB) (hF B hB)
        }
  }

@[instance_reducible]
def ConcreteBooleanAlgebra.generated_by {X:Type*} (F: Set (Set X)) : ConcreteBooleanAlgebra X :=
  sInf { B | ∀ E ∈ F, B.measurable E }

/-- Definition 1.4.10 (Generation of algebras) -/
instance ConcreteBooleanAlgebra.instSupSet {X:Type*} : SupSet (ConcreteBooleanAlgebra X) :=
  {
      sSup S := ConcreteBooleanAlgebra.generated_by (⋃ B ∈ S, B.measurableSets)
  }

instance ConcreteBooleanAlgebra.instCompleteLattice {X:Type*} : CompleteLattice (ConcreteBooleanAlgebra X) :=
  {
    -- [Exercise solution]
    sup := fun B₁ B₂ => ConcreteBooleanAlgebra.generated_by (B₁.measurableSets ∪ B₂.measurableSets)
    le_sup_left := fun _ _ E hE B hB => hB E (Or.inl hE)
    le_sup_right := fun _ _ E hE B hB => hB E (Or.inr hE)
    sup_le := fun _ _ B h₁ h₂ E hE => hE B (fun F hF => hF.elim (h₁ F) (h₂ F))
    inf := fun B₁ B₂ =>
      {
        measurable := fun E => B₁.measurable E ∧ B₂.measurable E
        empty_mem := ⟨B₁.empty_mem, B₂.empty_mem⟩
        compl_mem := fun E hE => ⟨B₁.compl_mem E hE.1, B₂.compl_mem E hE.2⟩
        union_mem := fun E F hE hF => ⟨B₁.union_mem E F hE.1 hF.1, B₂.union_mem E F hE.2 hF.2⟩
      }
    inf_le_left := fun _ _ _ hE => hE.1
    inf_le_right := fun _ _ _ hE => hE.2
    le_inf := fun _ _ _ h₁ h₂ E hE => ⟨h₁ E hE, h₂ E hE⟩
    le_top := fun _ _ _ => trivial
    bot_le := fun B E hE => by
      rcases hE with rfl | rfl
      · exact B.empty_mem
      · simpa using B.compl_mem ∅ B.empty_mem
    isLUB_sSup := fun S => by
      constructor
      · intro B hBS E hE B' hB'
        exact hB' E (Set.mem_iUnion₂.mpr ⟨B, hBS, hE⟩)
      · intro B hUB E hE
        apply hE B
        intro F hF
        obtain ⟨B', hB'S, hFB'⟩ := Set.mem_iUnion₂.mp hF
        exact hUB hB'S F hFB'
    isGLB_sInf := fun S => by
      constructor
      · intro B hBS E hE
        exact hE B hBS
      · intro B hLB E hE B' hB'S
        exact hLB hB'S E hE
  }

/-- Example 1.4.11 -/
theorem ConcreteBooleanAlgebra.eq_generated_by_iff {X:Type*} (F: Set (Set X)) : (∃ (B : ConcreteBooleanAlgebra X), B.measurableSets = F) ↔ (ConcreteBooleanAlgebra.generated_by F).measurableSets = F := by
  -- [Exercise solution]
  constructor
  · rintro ⟨B, rfl⟩
    have h_eq : ConcreteBooleanAlgebra.generated_by B.measurableSets = B := by
      apply le_antisymm
      · intro E hE
        exact hE B (fun _ h => h)
      · intro E hE B' hB'
        exact hB' E hE
    rw [h_eq]
  · intro h
    exact ⟨ConcreteBooleanAlgebra.generated_by F, h⟩

/-- Exercise 1.4.7 (Generation by boxes) -/
theorem EuclideanSpace'.elementary_boolean_algebra_generated_by_boxes (d:ℕ) : EuclideanSpace'.elementary_boolean_algebra d =
  ConcreteBooleanAlgebra.generated_by (Box.toSet '' Set.univ) := by
  -- [Exercise solution]
  apply le_antisymm
  · intro E hE B hB
    have h_elem : ∀ A : Set (EuclideanSpace' d), IsElementary A → B.measurable A := by
      rintro A ⟨S, rfl⟩
      exact B.finset_iUnion_mem S (fun box => box.toSet)
        (fun box _ => hB box.toSet ⟨box, Set.mem_univ _, rfl⟩)
    rcases hE with hE | hE
    · exact h_elem E hE
    · simpa only [compl_compl] using B.compl_mem Eᶜ (h_elem Eᶜ hE)
  · intro E hE
    apply hE (EuclideanSpace'.elementary_boolean_algebra d)
    rintro A ⟨box, _, rfl⟩
    exact Or.inl (IsElementary.box box)

/-- Exercise 1.4.9 (Recursive definition of generated Boolean algebra). -/
theorem ConcreteBooleanAlgebra.generated_by_eq {X:Type*} (F: Set (Set X)) :
  (ConcreteBooleanAlgebra.generated_by F).measurableSets =
  ⋃ n, Nat.rec (motive := fun _ ↦ Set (Set X)) F (fun n G ↦ { E: Set X | (∃ S: Finset G, E = ⋃ (H:S), H) ∨ (∃ S: Finset G, E = (⋃ (H:S), H)ᶜ) }) n := by
  -- [Exercise solution]
  let G : ℕ → Set (Set X) := Nat.rec (motive := fun _ ↦ Set (Set X)) F
    (fun _ G ↦ { E: Set X | (∃ S: Finset G, E = ⋃ (H:S), H) ∨ (∃ S: Finset G, E = (⋃ (H:S), H)ᶜ) })
  change (ConcreteBooleanAlgebra.generated_by F).measurableSets = ⋃ n, G n
  have hG_succ : ∀ n, G n ⊆ G (n + 1) := by
    intro n E hE
    left
    refine ⟨{⟨E, hE⟩}, ?_⟩
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      exact ⟨⟨⟨E, hE⟩, Finset.mem_singleton_self _⟩, hx⟩
    · rintro ⟨⟨⟨E', _⟩, hmem⟩, hx⟩
      rw [Finset.mem_singleton] at hmem
      cases hmem
      exact hx
  have hG_mono : Monotone G := monotone_nat_of_le_succ hG_succ
  let B' : ConcreteBooleanAlgebra X :=
    {
      measurable := fun E => E ∈ ⋃ n, G n
      empty_mem := by
        refine Set.mem_iUnion.mpr ⟨1, Or.inl ⟨∅, ?_⟩⟩
        ext x
        simp
      compl_mem := fun E hE => by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hE
        refine Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨{⟨E, hn⟩}, ?_⟩⟩
        ext x
        simp only [Set.mem_compl_iff, Set.mem_iUnion]
        constructor
        · intro hx ⟨⟨⟨E', _⟩, hmem⟩, hx'⟩
          rw [Finset.mem_singleton] at hmem
          cases hmem
          exact hx hx'
        · intro h hx
          exact h ⟨⟨⟨E, hn⟩, Finset.mem_singleton_self _⟩, hx⟩
      union_mem := fun E₁ E₂ h₁ h₂ => by
        obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp h₁
        obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp h₂
        let k := max n₁ n₂
        have hk₁ : E₁ ∈ G k := hG_mono (le_max_left n₁ n₂) hn₁
        have hk₂ : E₂ ∈ G k := hG_mono (le_max_right n₁ n₂) hn₂
        refine Set.mem_iUnion.mpr ⟨k + 1, Or.inl ⟨{⟨E₁, hk₁⟩, ⟨E₂, hk₂⟩}, ?_⟩⟩
        ext x
        simp only [Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro (hx | hx)
          · exact ⟨⟨⟨E₁, hk₁⟩, Finset.mem_insert_self _ _⟩, hx⟩
          · exact ⟨⟨⟨E₂, hk₂⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, hx⟩
        · rintro ⟨⟨⟨E', _⟩, hmem⟩, hx⟩
          rw [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with hmem | hmem <;> cases hmem
          · exact Or.inl hx
          · exact Or.inr hx
    }
  ext E
  constructor
  · intro hE
    exact hE B' (fun A hA => Set.mem_iUnion.mpr ⟨0, hA⟩)
  · intro hE
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hE
    have h_ind : ∀ (m : ℕ) (A : Set X), A ∈ G m → (ConcreteBooleanAlgebra.generated_by F).measurable A := by
      intro m
      induction m with
      | zero =>
        intro A hA B hB
        exact hB A hA
      | succ m ih =>
        intro A hA
        have h_finset : ∀ S : Finset ↥(G m),
            (ConcreteBooleanAlgebra.generated_by F).measurable (⋃ (H : S), H.1.1) := by
          intro S
          have h_eq : (⋃ (H : S), H.1.1) = ⋃ H ∈ S, H.1 := by
            ext x
            simp only [Set.mem_iUnion]
            constructor
            · rintro ⟨H, hx⟩
              exact ⟨H.1, H.2, hx⟩
            · rintro ⟨H, hH, hx⟩
              exact ⟨⟨H, hH⟩, hx⟩
          rw [h_eq]
          exact (ConcreteBooleanAlgebra.generated_by F).finset_iUnion_mem S (fun H => H.1)
            (fun H _ => ih H.1 H.2)
        rcases hA with ⟨S, rfl⟩ | ⟨S, rfl⟩
        · exact h_finset S
        · exact (ConcreteBooleanAlgebra.generated_by F).compl_mem _ (h_finset S)
    exact h_ind n E hn

  
