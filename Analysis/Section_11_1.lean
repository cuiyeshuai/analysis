import Mathlib.Tactic

/-!
# Analysis I, Section 11.1: Partitions

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Bounded intervals and partitions.
- Length of an interval; the lengths of a partition sum to the length of the interval.

-/

namespace Chapter11

inductive BoundedInterval where
  | Ioo (a b:ℝ) : BoundedInterval
  | Icc (a b:ℝ) : BoundedInterval
  | Ioc (a b:ℝ) : BoundedInterval
  | Ico (a b:ℝ) : BoundedInterval

open BoundedInterval

/-- There is a technical issue in that this coercion is not injective: the empty set is represented by multiple bounded intervals.  This causes some of the statements in this section to be a little uglier than necessary. -/
@[coe]
def BoundedInterval.toSet (I: BoundedInterval) : Set ℝ := match I with
  | Ioo a b => .Ioo a b
  | Icc a b => .Icc a b
  | Ioc a b => .Ioc a b
  | Ico a b => .Ico a b

instance BoundedInterval.inst_coeSet : Coe BoundedInterval (Set ℝ) where
  coe := toSet

instance BoundedInterval.instEmpty : EmptyCollection BoundedInterval where
  emptyCollection := Ioo 0 0

@[simp]
theorem BoundedInterval.coe_empty : ((∅ : BoundedInterval):Set ℝ) = ∅ := by
  show toSet (Ioo 0 0) = ∅; simp [toSet]

open Classical in
/-- This is to make {name}`Finset`s of {name}`BoundedInterval`s work properly -/
noncomputable instance BoundedInterval.decidableEq : DecidableEq BoundedInterval := instDecidableEqOfLawfulBEq

@[simp]
theorem BoundedInterval.set_Ioo (a b:ℝ) : (Ioo a b : Set ℝ) = .Ioo a b := by rfl

@[simp]
theorem BoundedInterval.set_Icc (a b:ℝ) : (Icc a b : Set ℝ) = .Icc a b := by rfl

@[simp]
theorem BoundedInterval.set_Ioc (a b:ℝ) : (Ioc a b : Set ℝ) = .Ioc a b := by rfl

@[simp]
theorem BoundedInterval.set_Ico (a b:ℝ) : (Ico a b : Set ℝ) = .Ico a b := by rfl

-- Definition 11.1.1
#check Set.ordConnected_def

/-- Examples 11.1.3 -/
example : (Set.Icc 1 2 : Set ℝ).OrdConnected := by
  -- [Exercise solution]
  rw [Set.ordConnected_def]
  intro x hx y hy z hz
  simp only [Set.mem_Icc] at hx hy hz ⊢
  constructor <;> linarith

example : (Set.Ioo 1 2 : Set ℝ).OrdConnected := by
  -- [Exercise solution]
  rw [Set.ordConnected_def]
  intro x hx y hy z hz
  simp only [Set.mem_Ioo] at hx hy ⊢
  simp only [Set.mem_Icc] at hz
  constructor <;> linarith

example : ¬(Set.Icc 1 2 ∪ Set.Icc 3 4 : Set ℝ).OrdConnected := by
  -- [Exercise solution]
  rw [Set.ordConnected_def]
  intro h
  have h1 : (1 : ℝ) ∈ Set.Icc 1 2 ∪ Set.Icc 3 4 := by left; norm_num
  have h4 : (4 : ℝ) ∈ Set.Icc 1 2 ∪ Set.Icc 3 4 := by right; norm_num
  have h25 : (2.5 : ℝ) ∈ Set.Icc (1 : ℝ) 4 := by norm_num
  have := h h1 h4 h25
  norm_num at this

example : (∅:Set ℝ).OrdConnected := by
  -- [Exercise solution]
  rw [Set.ordConnected_def]
  intro x hx
  simp at hx

example (x:ℝ) : ({x}: Set ℝ).OrdConnected := by
  -- [Exercise solution]
  rw [Set.ordConnected_def]
  intro y hy z hz w hw
  simp only [Set.mem_singleton_iff] at hy hz ⊢
  subst hy hz
  simp only [Set.mem_Icc] at hw
  linarith

/-- Lemma 11.1.4 / Exercise 11.1.1 -/
theorem Bornology.IsBounded.of_boundedInterval (I: BoundedInterval) : Bornology.IsBounded (I:Set ℝ) := by
  -- [Exercise solution]
  cases I with
  | Ioo a b => exact Metric.isBounded_Ioo a b
  | Icc a b => exact Metric.isBounded_Icc a b
  | Ioc a b => exact Metric.isBounded_Ioc a b
  | Ico a b => exact Metric.isBounded_Ico a b

theorem BoundedInterval.ordConnected_iff (X:Set ℝ) : Bornology.IsBounded X ∧ X.OrdConnected ↔ ∃ I: BoundedInterval, X = I := by
  -- [Exercise solution]
  constructor
  · rintro ⟨hB, hO⟩
    by_cases hne : X.Nonempty
    · have hba : BddAbove X := hB.bddAbove
      have hbb : BddBelow X := hB.bddBelow
      set a := sInf X
      set b := sSup X
      have hX_sub : X ⊆ Set.Icc a b := fun x hx => ⟨csInf_le hbb hx, le_csSup hba hx⟩
      have hIoo_sub : Set.Ioo a b ⊆ X := by
        intro z ⟨haz, hzb⟩
        obtain ⟨x, hx, hxz⟩ := exists_lt_of_csInf_lt hne haz
        obtain ⟨y, hy, hzy⟩ := exists_lt_of_lt_csSup hne hzb
        exact hO.out hx hy ⟨le_of_lt hxz, le_of_lt hzy⟩
      by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
      · refine ⟨Icc a b, ?_⟩
        ext x; constructor
        · intro hx; exact hX_sub hx
        · intro hx
          rcases eq_or_lt_of_le hx.1 with rfl | hax
          · exact ha
          · rcases eq_or_lt_of_le hx.2 with rfl | hxb
            · exact hb
            · exact hIoo_sub ⟨hax, hxb⟩
      · refine ⟨Ico a b, ?_⟩
        ext x; constructor
        · intro hx
          have hmem := hX_sub hx
          refine ⟨hmem.1, lt_of_le_of_ne hmem.2 ?_⟩
          rintro rfl; exact hb hx
        · intro ⟨hax, hxb⟩
          rcases eq_or_lt_of_le hax with rfl | hax'
          · exact ha
          · exact hIoo_sub ⟨hax', hxb⟩
      · refine ⟨Ioc a b, ?_⟩
        ext x; constructor
        · intro hx
          have hmem := hX_sub hx
          refine ⟨lt_of_le_of_ne hmem.1 ?_, hmem.2⟩
          rintro rfl; exact ha hx
        · intro ⟨hax, hxb⟩
          rcases eq_or_lt_of_le hxb with rfl | hxb'
          · exact hb
          · exact hIoo_sub ⟨hax, hxb'⟩
      · refine ⟨Ioo a b, ?_⟩
        ext x; constructor
        · intro hx
          have hmem := hX_sub hx
          refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
          · rintro rfl; exact ha hx
          · rintro rfl; exact hb hx
        · intro hx; exact hIoo_sub hx
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, coe_empty.symm⟩
  · rintro ⟨I, rfl⟩
    refine ⟨Bornology.IsBounded.of_boundedInterval I, ?_⟩
    cases I with
    | Ioo a b => exact Set.ordConnected_Ioo
    | Icc a b => exact Set.ordConnected_Icc
    | Ioc a b => exact Set.ordConnected_Ioc
    | Ico a b => exact Set.ordConnected_Ico

/-- Corollary 11.1.6 / Exercise 11.1.2 -/
theorem BoundedInterval.inter (I J: BoundedInterval) : ∃ K : BoundedInterval, (I:Set ℝ) ∩ (J:Set ℝ) = (K:Set ℝ) := by
  -- [Exercise solution]
  rw [← BoundedInterval.ordConnected_iff]
  constructor
  · exact (Bornology.IsBounded.of_boundedInterval I).subset Set.inter_subset_left
  · have hI : (I : Set ℝ).OrdConnected := ((BoundedInterval.ordConnected_iff _).mpr ⟨I, rfl⟩).2
    have hJ : (J : Set ℝ).OrdConnected := ((BoundedInterval.ordConnected_iff _).mpr ⟨J, rfl⟩).2
    exact hI.inter hJ

noncomputable instance BoundedInterval.instInter : Inter BoundedInterval where
  inter I J := (inter I J).choose

@[simp]
theorem BoundedInterval.inter_eq (I J: BoundedInterval) : (I ∩ J : BoundedInterval) = (I:Set ℝ) ∩ (J:Set ℝ)  :=
  (BoundedInterval.inter I J).choose_spec.symm

example :
  (Icc 2 4 ∩ Icc 4 6) = (Icc 4 4 : Set ℝ) := by
  -- [Exercise solution]
  rw [BoundedInterval.inter_eq]
  ext x
  simp only [Set.mem_inter_iff, set_Icc, Set.mem_Icc]
  constructor
  · intro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩
    exact ⟨h3, h2⟩
  · intro ⟨h1, h2⟩
    constructor <;> constructor <;> linarith

instance BoundedInterval.instMembership : Membership ℝ BoundedInterval where
  mem I x := x ∈ (I:Set ℝ)

theorem BoundedInterval.mem_iff (I: BoundedInterval) (x:ℝ) :
  x ∈ I ↔ x ∈ (I:Set ℝ) := by rfl

instance BoundedInterval.instSubset : HasSubset BoundedInterval where
  Subset I J := ∀ x, x ∈ I → x ∈ J

theorem BoundedInterval.subset_iff (I J: BoundedInterval) :
  I ⊆ J ↔ (I:Set ℝ) ⊆ (J:Set ℝ) := by rfl

abbrev BoundedInterval.a (I: BoundedInterval) : ℝ := match I with
  | Ioo a _ => a
  | Icc a _ => a
  | Ioc a _ => a
  | Ico a _ => a

abbrev BoundedInterval.b (I: BoundedInterval) : ℝ := match I with
  | Ioo _ b => b
  | Icc _ b => b
  | Ioc _ b => b
  | Ico _ b => b

theorem BoundedInterval.subset_Icc (I: BoundedInterval) : I ⊆ Icc I.a I.b := match I with
  | Ioo _ _ => by simp [subset_iff, Set.Ioo_subset_Icc_self]
  | Icc _ _ => by simp [subset_iff]
  | Ioc _ _ => by simp [subset_iff, Set.Ioc_subset_Icc_self]
  | Ico _ _ => by simp [subset_iff, Set.Ico_subset_Icc_self]

theorem BoundedInterval.Ioo_subset (I: BoundedInterval) : Ioo I.a I.b ⊆ I := match I with
  | Ioo _ _ => by simp [subset_iff]
  | Icc _ _ => by simp [subset_iff, Set.Ioo_subset_Icc_self]
  | Ioc _ _ => by simp [subset_iff, Set.Ioo_subset_Ioc_self]
  | Ico _ _ => by simp [subset_iff, Set.Ioo_subset_Ico_self]

instance BoundedInterval.instTrans : IsTrans BoundedInterval (· ⊆ ·) where
  trans I J K hIJ hJK := by grind [subset_iff]

@[simp]
theorem BoundedInterval.mem_inter (I J: BoundedInterval) (x:ℝ) :
  x ∈ (I ∩ J : BoundedInterval) ↔ x ∈ I ∧ x ∈ J := by simp [mem_iff]

abbrev BoundedInterval.length (I: BoundedInterval) : ℝ := max (I.b - I.a) 0

/-- Using ||ₗ subscript here to not override || -/
macro:max atomic("|" noWs) a:term noWs "|ₗ" : term => `(BoundedInterval.length $a)

example : |Icc 3 5|ₗ = 2 := by
  -- [Exercise solution]
  simp only [BoundedInterval.length]
  norm_num

example : |Ioo 3 5|ₗ = 2 := by
  -- [Exercise solution]
  simp only [BoundedInterval.length]
  norm_num

example : |Icc 5 5|ₗ = 0 := by
  -- [Exercise solution]
  simp only [BoundedInterval.length]
  norm_num

theorem BoundedInterval.length_nonneg (I: BoundedInterval) : 0 ≤ |I|ₗ := by
  simp

theorem BoundedInterval.empty_of_lt {I: BoundedInterval} (h: I.b < I.a) : (I:Set ℝ) = ∅ := by
  cases I with
  | Ioo _ _ => simp [le_of_lt h]
  | Icc _ _ => simp [h]
  | Ioc _ _ => simp [le_of_lt h]
  | Ico _ _ => simp [le_of_lt h]

theorem BoundedInterval.length_of_empty {I: BoundedInterval} (hI: (I:Set ℝ) = ∅) : |I|ₗ = 0 := by
  -- [Exercise solution]
  simp only [length, max_eq_right_iff, sub_nonpos]
  cases I with
  | Ioo a b => simp only [set_Ioo, Set.Ioo_eq_empty_iff, not_lt] at hI; exact hI
  | Icc a b => simp only [set_Icc, Set.Icc_eq_empty_iff, not_le] at hI; exact le_of_lt hI
  | Ioc a b => simp only [set_Ioc, Set.Ioc_eq_empty_iff, not_lt] at hI; exact hI
  | Ico a b => simp only [set_Ico, Set.Ico_eq_empty_iff, not_lt] at hI; exact hI

theorem BoundedInterval.length_of_subsingleton {I: BoundedInterval} : Subsingleton (I:Set ℝ) ↔ |I|ₗ = 0 := by
  -- [Exercise solution]
  simp only [Set.subsingleton_coe, length, max_eq_right_iff, sub_nonpos]
  constructor
  · intro hsub
    by_contra hlt
    push Not at hlt
    have hxIoo : (2 * I.a + I.b) / 3 ∈ Ioo I.a I.b := by
      simp only [mem_iff, set_Ioo, Set.mem_Ioo]
      constructor <;> linarith
    have hyIoo : (I.a + 2 * I.b) / 3 ∈ Ioo I.a I.b := by
      simp only [mem_iff, set_Ioo, Set.mem_Ioo]
      constructor <;> linarith
    have hx : (2 * I.a + I.b) / 3 ∈ (I : Set ℝ) := I.Ioo_subset _ hxIoo
    have hy : (I.a + 2 * I.b) / 3 ∈ (I : Set ℝ) := I.Ioo_subset _ hyIoo
    have hxy := hsub hx hy
    linarith
  · intro hba x hx y hy
    have hx' := I.subset_Icc x hx
    have hy' := I.subset_Icc y hy
    simp only [mem_iff, set_Icc, Set.mem_Icc] at hx' hy'
    linarith

theorem BoundedInterval.dist_le_length {I:BoundedInterval} {x y:ℝ} (hx: x ∈ I) (hy: y ∈ I) : |x - y| ≤ |I|ₗ := by
  apply subset_Icc I at hx; apply subset_Icc I at hy; simp_all [mem_iff, abs_le']; grind

abbrev BoundedInterval.joins (K I J: BoundedInterval) : Prop := (I:Set ℝ) ∩ (J:Set ℝ) = ∅
  ∧ (K:Set ℝ) = (I:Set ℝ) ∪ (J:Set ℝ) ∧ |K|ₗ = |I|ₗ + |J|ₗ

theorem BoundedInterval.join_Icc_Ioc {a b c:ℝ} (hab: a ≤ b) (hbc: b ≤ c) : (Icc a c).joins (Icc a b) (Ioc b c) := by
  simp_all [joins]; grind

theorem BoundedInterval.join_Icc_Ioo {a b c:ℝ} (hab: a ≤ b) (hbc: b < c) : (Ico a c).joins (Icc a b) (Ioo b c) := by
  simp_all [joins, le_of_lt hbc]; grind

theorem BoundedInterval.join_Ioc_Ioc {a b c:ℝ} (hab: a ≤ b) (hbc: b ≤ c) : (Ioc a c).joins (Ioc a b) (Ioc b c) := by
  simp_all [joins]; grind

theorem BoundedInterval.join_Ioc_Ioo {a b c:ℝ} (hab: a ≤ b) (hbc: b < c) : (Ioo a c).joins (Ioc a b) (Ioo b c) := by
  simp_all [joins, le_of_lt hbc]; grind

theorem BoundedInterval.join_Ico_Icc {a b c:ℝ} (hab: a ≤ b) (hbc: b ≤ c) : (Icc a c).joins (Ico a b) (Icc b c) := by
  simp_all [joins]; grind

theorem BoundedInterval.join_Ico_Ico {a b c:ℝ} (hab: a ≤ b) (hbc: b ≤ c) : (Ico a c).joins (Ico a b) (Ico b c) := by
  simp_all [joins]; grind

theorem BoundedInterval.join_Ioo_Icc {a b c:ℝ} (hab: a < b) (hbc: b ≤ c) : (Ioc a c).joins (Ioo a b) (Icc b c) := by
  simp_all [joins, le_of_lt hab]; grind

theorem BoundedInterval.join_Ioo_Ico {a b c:ℝ} (hab: a < b) (hbc: b ≤ c) : (Ioo a c).joins (Ioo a b) (Ico b c) := by
  simp_all [joins, le_of_lt hab]; grind

@[ext]
structure Partition (I: BoundedInterval) where
  intervals : Finset BoundedInterval
  exists_unique (x:ℝ) (hx : x ∈ I) : ∃! J, J ∈ intervals ∧ x ∈ J
  contains (J : BoundedInterval) (hJ : J ∈ intervals) : J ⊆ I

#check Partition.mk

instance Partition.instMembership (I: BoundedInterval) : Membership BoundedInterval (Partition I) where
  mem P J := J ∈ P.intervals

theorem Partition.mem_def {I: BoundedInterval} (P: Partition I) (J: BoundedInterval) :
  J ∈ P ↔ J ∈ P.intervals := by rfl

instance Partition.instBot (I: BoundedInterval) : Bot (Partition I) where
  bot := {
    intervals := {I}
    exists_unique x hx := by apply ExistsUnique.intro I <;> grind
    contains := by grind [subset_iff]
    }

@[simp]
theorem Partition.intervals_of_bot (I:BoundedInterval) : (⊥:Partition I).intervals = {I} := by
  rfl

noncomputable abbrev Partition.join {I J K:BoundedInterval} (P: Partition I) (Q: Partition J) (h: K.joins I J) : Partition K
:=
{
  intervals := P.intervals ∪ Q.intervals
  exists_unique x hx := by
    have := congr(x ∈ $(h.1))
    simp [mem_iff, h.2] at hx; obtain hx | hx := hx
    . obtain ⟨L, hLP, hxL⟩ := (P.exists_unique _ hx).exists
      apply ExistsUnique.intro L (by grind)
      intro K ⟨hK, hxK⟩; simp at hK; obtain _ | hKQ := hK
      map_tacs [apply (P.exists_unique _ hx).unique; apply (K.subset_iff _).mp (Q.contains _ hKQ) at hxK]
      all_goals grind
    obtain ⟨L, hLQ, hxL⟩ := (Q.exists_unique _ hx).exists
    apply ExistsUnique.intro L (by grind)
    intro K ⟨hK, hxK⟩; simp at hK; obtain hKP | _ := hK
    map_tacs [apply (K.subset_iff _).mp (P.contains _ hKP) at hxK; apply (Q.exists_unique _ hx).unique]
    all_goals grind
  contains L hL := by
    simp at hL; obtain hLP | hLQ := hL
    . apply _root_.trans (P.contains _ hLP); simp [h, subset_iff]
    apply _root_.trans (Q.contains _ hLQ); simp [h, subset_iff]
}

@[simp]
theorem Partition.intervals_of_join {I J K:BoundedInterval} {h:K.joins I J} (P: Partition I) (Q: Partition J) : (P.join Q h).intervals = P.intervals ∪ Q.intervals := by
  simp

noncomputable abbrev Partition.add_empty {I:BoundedInterval} (P: Partition I) : Partition I := {
  intervals := P.intervals ∪ {∅}
  exists_unique x hx := by
    obtain ⟨J, hJP, hxJ⟩ := (P.exists_unique _ hx).exists
    apply ExistsUnique.intro J (by aesop)
    intro K ⟨ hK, _ ⟩; simp at hK; obtain rfl | hK := hK
    · simp_all [mem_iff]
    apply (P.exists_unique _ hx).unique <;> grind
  contains L hL := by
    simp at hL; obtain rfl | hL := hL
    · simp [subset_iff]
    exact P.contains _ hL
}

open Classical in
noncomputable abbrev Partition.remove_empty {I:BoundedInterval} (P: Partition I) : Partition I := {
  intervals := P.intervals.filter (fun J ↦ (J:Set ℝ).Nonempty)
  exists_unique x hx := by
    obtain ⟨J, hJP, hxJ⟩ := (P.exists_unique _ hx).exists
    apply ExistsUnique.intro J (by grind [mem_iff, Set.nonempty_of_mem])
    intro K ⟨ hK, _ ⟩; simp at hK
    apply (P.exists_unique _ hx).unique <;> grind
  contains _ _ := P.contains _ (by grind)
}

@[simp]
theorem Partition.intervals_of_add_empty (I: BoundedInterval) (P: Partition I) : (P.add_empty).intervals = P.intervals ∪ {∅} := by
  simp

example : ∃ P:Partition (Icc 1 8),
  P.intervals = {Icc 1 1, Ioo 1 3, Ico 3 5, Icc 5 5, Ioc 5 8, ∅} := by
  set P1 : Partition (Icc 1 1) := ⊥
  set P2 : Partition (Ico 1 3) := P1.join (⊥:Partition (Ioo 1 3)) (join_Icc_Ioo (by norm_num) (by norm_num) )
  set P3 : Partition (Ico 1 5) := P2.join (⊥:Partition (Ico 3 5)) (join_Ico_Ico (by norm_num) (by norm_num) )
  set P4 : Partition (Icc 1 5) := P3.join (⊥:Partition (Icc 5 5)) (join_Ico_Icc (by norm_num) (by norm_num) )
  set P5 : Partition (Icc 1 8) := P4.join (⊥:Partition (Ioc 5 8)) (join_Icc_Ioc (by norm_num) (by norm_num) )
  use P5.add_empty; simp_all; aesop

example : ∃ P:Partition (Icc 1 8), P.intervals = {Icc 1 1, Ioo 1 3, Ico 3 5, Icc 5 5, Ioc 5 8} := by
  -- [Exercise solution]
  set P1 : Partition (Icc 1 1) := ⊥
  set P2 : Partition (Ico 1 3) := P1.join (⊥:Partition (Ioo 1 3)) (join_Icc_Ioo (by norm_num) (by norm_num))
  set P3 : Partition (Ico 1 5) := P2.join (⊥:Partition (Ico 3 5)) (join_Ico_Ico (by norm_num) (by norm_num))
  set P4 : Partition (Icc 1 5) := P3.join (⊥:Partition (Icc 5 5)) (join_Ico_Icc (by norm_num) (by norm_num))
  set P5 : Partition (Icc 1 8) := P4.join (⊥:Partition (Ioc 5 8)) (join_Icc_Ioc (by norm_num) (by norm_num))
  use P5; simp [P5, P4, P3, P2, P1]

example : ¬∃ P:Partition (Icc 1 5), P.intervals = {Icc 1 4, Icc 3 5} := by
  -- [Exercise solution]
  rintro ⟨P, hP⟩
  have h3 : (3 : ℝ) ∈ Icc 1 5 := by simp [mem_iff]; norm_num
  have h14 : Icc 1 4 ∈ P.intervals ∧ (3 : ℝ) ∈ Icc 1 4 := by
    rw [hP]; simp [mem_iff]; norm_num
  have h35 : Icc 3 5 ∈ P.intervals ∧ (3 : ℝ) ∈ Icc 3 5 := by
    rw [hP]; simp [mem_iff]; norm_num
  have heq : Icc 1 4 = Icc 3 5 := (P.exists_unique 3 h3).unique h14 h35
  have h1mem : (1 : ℝ) ∈ Icc 1 4 := by simp [mem_iff]
  rw [heq] at h1mem
  simp [mem_iff] at h1mem

example : ¬∃ P:Partition (Ioo 1 5), P.intervals = {Ioo 1 3, Ioo 3 5} := by
  -- [Exercise solution]
  rintro ⟨P, hP⟩
  have h3 : (3 : ℝ) ∈ Ioo 1 5 := by simp [mem_iff]; norm_num
  obtain ⟨J, hJ, hxJ⟩ := (P.exists_unique 3 h3).exists
  rw [hP] at hJ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
  rcases hJ with rfl | rfl <;> simp [mem_iff] at hxJ

example : ¬∃ P:Partition (Ioo 1 5), P.intervals = {Ioo 0 3, Ico 3 5} := by
  -- [Exercise solution]
  rintro ⟨P, hP⟩
  have hsub : Ioo 0 3 ⊆ Ioo 1 5 := P.contains (Ioo 0 3) (by rw [hP]; simp)
  have h05 : (0.5 : ℝ) ∈ Ioo 0 3 := by simp [mem_iff]; norm_num
  have := hsub 0.5 h05
  simp [mem_iff] at this
  norm_num at this


/-- Exercise 11.1.3.  The exercise only claims c ≤ b, but the stronger claim c < b is true and useful. -/
theorem Partition.exist_right {I: BoundedInterval} (hI: I.a < I.b) (hI': I.b ∉ I)
  {P: Partition I}
  : ∃ c ∈ Set.Ico I.a I.b, Ioo c I.b ∈ P ∨ Ico c I.b ∈ P := by
  -- [Exercise solution]
  classical
  let S : Finset BoundedInterval := P.intervals.filter (fun (J : BoundedInterval) => (J : Set ℝ).Nonempty)
  have hS_ne : S.Nonempty := by
    have hm : (I.a + I.b) / 2 ∈ I :=
      I.Ioo_subset _ (by simp only [mem_iff, set_Ioo, Set.mem_Ioo]; constructor <;> linarith)
    obtain ⟨J, hJ, hmJ⟩ := (P.exists_unique _ hm).exists
    exact ⟨J, Finset.mem_filter.mpr ⟨hJ, ⟨_, hmJ⟩⟩⟩
  have hJ_le : ∀ J ∈ S, J.b ≤ I.b := by
    intro J hJ
    obtain ⟨hJP, ⟨w, hw⟩⟩ := Finset.mem_filter.mp hJ
    have hJI := P.contains J hJP
    by_cases hJab : J.a < J.b
    · by_contra hgt
      push Not at hgt
      let z := (max J.a I.b + J.b) / 2
      have hzJ : z ∈ Ioo J.a J.b := by
        dsimp [z]
        simp only [mem_iff, set_Ioo, Set.mem_Ioo]
        have hmax : max J.a I.b < J.b := max_lt hJab hgt
        constructor <;> linarith [le_max_left J.a I.b]
      have hzI : z ∈ Icc I.a I.b := I.subset_Icc z (hJI z (J.Ioo_subset z hzJ))
      simp only [mem_iff, set_Icc, Set.mem_Icc] at hzI
      dsimp [z] at hzI
      linarith [le_max_right J.a I.b]
    · push Not at hJab
      have hwJ : w ∈ Icc J.a J.b := J.subset_Icc w hw
      have hwI : w ∈ Icc I.a I.b := I.subset_Icc w (hJI w hw)
      simp only [mem_iff, set_Icc, Set.mem_Icc] at hwJ hwI
      linarith
  have hex : ∃ J ∈ S, J.b = I.b := by
    by_contra hnone
    push Not at hnone
    have hlt : ∀ J ∈ S, J.b < I.b := fun J hJ => lt_of_le_of_ne (hJ_le J hJ) (hnone J hJ)
    let M := S.sup' hS_ne BoundedInterval.b
    have hMIb : M < I.b := by
      rw [Finset.sup'_lt_iff]
      exact hlt
    let x := (max I.a M + I.b) / 2
    have hxI : x ∈ I := by
      apply I.Ioo_subset x
      dsimp [x]
      simp only [mem_iff, set_Ioo, Set.mem_Ioo]
      have hmax : max I.a M < I.b := max_lt hI hMIb
      constructor <;> linarith [le_max_left I.a M]
    obtain ⟨J, hJ, hxJ⟩ := (P.exists_unique x hxI).exists
    have hJS : J ∈ S := Finset.mem_filter.mpr ⟨hJ, ⟨x, hxJ⟩⟩
    have hJbM : J.b ≤ M := Finset.le_sup' BoundedInterval.b hJS
    have hxJcc := J.subset_Icc x hxJ
    simp only [mem_iff, set_Icc, Set.mem_Icc] at hxJcc
    dsimp [x] at hxJcc
    linarith [le_max_right I.a M]
  obtain ⟨J, hJS, hJb⟩ := hex
  obtain ⟨hJP, ⟨w, hw⟩⟩ := Finset.mem_filter.mp hJS
  have hJI := P.contains J hJP
  have hJab : J.a < J.b := by
    by_contra hle
    push Not at hle
    have hwJ : w ∈ Icc J.a J.b := J.subset_Icc w hw
    simp only [mem_iff, set_Icc, Set.mem_Icc] at hwJ
    have hwIb : w = I.b := by linarith
    subst hwIb
    exact hI' (hJI I.b hw)
  have hIaJa : I.a ≤ J.a := by
    by_contra hlt
    push Not at hlt
    let z := (J.a + min I.a J.b) / 2
    have hzJ : z ∈ Ioo J.a J.b := by
      dsimp [z]
      simp only [mem_iff, set_Ioo, Set.mem_Ioo]
      have hmin : J.a < min I.a J.b := lt_min hlt hJab
      constructor <;> linarith [min_le_right I.a J.b]
    have hzI : z ∈ Icc I.a I.b := I.subset_Icc z (hJI z (J.Ioo_subset z hzJ))
    simp only [mem_iff, set_Icc, Set.mem_Icc] at hzI
    dsimp [z] at hzI
    linarith [min_le_left I.a J.b]
  have hIbJ : I.b ∉ J := fun h => hI' (hJI I.b h)
  refine ⟨J.a, ⟨hIaJa, hJb ▸ hJab⟩, ?_⟩
  cases J with
  | Ioo c d =>
    simp only [BoundedInterval.b] at hJb
    subst hJb
    left; exact hJP
  | Icc c d =>
    simp only [BoundedInterval.a, BoundedInterval.b] at hJab hJb
    subst hJb
    exfalso; apply hIbJ
    simp only [mem_iff, set_Icc, Set.mem_Icc]
    exact ⟨le_of_lt hJab, le_rfl⟩
  | Ioc c d =>
    simp only [BoundedInterval.a, BoundedInterval.b] at hJab hJb
    subst hJb
    exfalso; apply hIbJ
    simp only [mem_iff, set_Ioc, Set.mem_Ioc]
    exact ⟨hJab, le_rfl⟩
  | Ico c d =>
    simp only [BoundedInterval.b] at hJb
    subst hJb
    right; exact hJP

/-- Theorem 11.1.13 (Length is finitely additive). -/
theorem Partition.sum_of_length  (I: BoundedInterval) (P: Partition I) :
  ∑ J ∈ P.intervals, |J|ₗ = |I|ₗ := by
  -- This proof is written to follow the structure of the original text.
  generalize hcard: P.intervals.card = n
  revert I
  induction n with
  | zero =>
    intro I P hcard
    rw [Finset.card_eq_zero] at hcard
    have : (I:Set ℝ) = ∅ := by
      -- [Exercise solution]
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨J, hJ, _⟩ := (P.exists_unique x hx).exists
      simp [hcard] at hJ
    grind [length_of_empty]
  | succ n hn =>
    intro I P hcard
    -- the proof in the book treats the n=1 case separately, but this is unnecessary
    by_cases h : Subsingleton (I:Set ℝ)
    . have (J: BoundedInterval) (hJ: J ∈ P) : Subsingleton (J:Set ℝ) := by
        -- [Exercise solution]
        rw [Set.subsingleton_coe] at h ⊢
        intro x hx y hy
        exact h (P.contains J hJ x hx) (P.contains J hJ y hy)
      simp_rw [length_of_subsingleton] at *
      convert Finset.sum_eq_zero this
    simp [length_of_subsingleton, length, -Set.subsingleton_coe] at h
    have : ∃ K L : BoundedInterval, K ∈ P ∧ I.joins L K := by
      by_cases hI' : I.b ∈ I
      . obtain ⟨K, hK, hbK⟩ := (P.exists_unique I.b hI').exists
        observe hKI : K ⊆ I
        by_cases hsub : Subsingleton (K:Set ℝ)
        . simp_all [mem_iff]
          apply hsub.eq_singleton_of_mem at hbK
          have : K = Icc (I.b) (I.b) := by
            -- [Exercise solution]
            cases K with
            | Ioo c d =>
              have hc : I.b ∈ (Ioo c d : Set ℝ) := by rw [hbK]; rfl
              simp only [set_Ioo, Set.mem_Ioo] at hc
              have hz : (c + I.b) / 2 ∈ (Ioo c d : Set ℝ) := by
                simp only [set_Ioo, Set.mem_Ioo]
                constructor <;> linarith
              rw [hbK, Set.mem_singleton_iff] at hz
              linarith
            | Icc c d =>
              have hc : I.b ∈ (Icc c d : Set ℝ) := by rw [hbK]; rfl
              simp only [set_Icc, Set.mem_Icc] at hc
              have h1 : c = I.b := by
                by_contra hne
                have hz : (c + I.b) / 2 ∈ (Icc c d : Set ℝ) := by
                  simp only [set_Icc, Set.mem_Icc]
                  constructor <;> linarith
                rw [hbK, Set.mem_singleton_iff] at hz
                apply hne; linarith
              have h2 : d = I.b := by
                by_contra hne
                have hz : (I.b + d) / 2 ∈ (Icc c d : Set ℝ) := by
                  simp only [set_Icc, Set.mem_Icc]
                  constructor <;> linarith
                rw [hbK, Set.mem_singleton_iff] at hz
                apply hne; linarith
              rw [h1, h2]
            | Ioc c d =>
              have hc : I.b ∈ (Ioc c d : Set ℝ) := by rw [hbK]; rfl
              simp only [set_Ioc, Set.mem_Ioc] at hc
              have hz : (c + I.b) / 2 ∈ (Ioc c d : Set ℝ) := by
                simp only [set_Ioc, Set.mem_Ioc]
                constructor <;> linarith
              rw [hbK, Set.mem_singleton_iff] at hz
              linarith
            | Ico c d =>
              have hc : I.b ∈ (Ico c d : Set ℝ) := by rw [hbK]; rfl
              simp only [set_Ico, Set.mem_Ico] at hc
              have hz : (I.b + d) / 2 ∈ (Ico c d : Set ℝ) := by
                simp only [set_Ico, Set.mem_Ico]
                constructor <;> linarith
              rw [hbK, Set.mem_singleton_iff] at hz
              linarith
          subst this
          cases I with
          | Ioo _ _ => simp at hI'
          | Icc a b => use (Icc b b), hK, Ico a b; apply join_Ico_Icc <;> order
          | Ioc a b => use (Icc b b), hK, Ioo a b; apply join_Ioo_Icc <;> order
          | Ico _ _ => simp at hI'
        simp [length_of_subsingleton, -Set.subsingleton_coe] at hsub
        have hKI' := _root_.trans (_root_.trans K.Ioo_subset hKI) I.subset_Icc
        simp only [subset_iff] at hKI'
        have hKb : K.b = I.b := by
          rw [le_antisymm_iff]; constructor
          . apply csSup_le_csSup bddAbove_Icc (by simp [hsub]) at hKI'
            simp_all [csSup_Ioo hsub, csSup_Icc (le_of_lt h)]
          have := K.subset_Icc _ hbK; simp [mem_iff] at this; exact this.2
        have hKA : I.a ≤ K.a := by
          apply csInf_le_csInf bddBelow_Icc (by simp [hsub]) at hKI'
          simp_all [csInf_Icc (le_of_lt h), csInf_Ioo]
        cases I with
        | Ioo _ _ => simp [mem_iff] at hI'
        | Icc a₁ b₁ =>
          use K; cases K with
          | Ioo _ _ => simp [mem_iff, subset_iff] at *; grind
          | Icc c₂ b₂ => use Ico a₁ c₂, hK; simp_all; apply join_Ico_Icc <;> order
          | Ioc c₂ b₂ => use Icc a₁ c₂, hK; simp_all; apply join_Icc_Ioc <;> order
          | Ico _ _ => simp [mem_iff] at *; grind
        | Ioc a₁ b₁ =>
          use K; cases K with
          | Ioo _ _ => simp_all [mem_iff]
          | Icc c₂ b₂ =>
            use Ioo a₁ c₂, hK
            simp_all [subset_iff]
            have : c₂ ∈ Set.Icc c₂ b₁ := by grind
            apply hKI at this; grind [join_Ioo_Icc]
          | Ioc c₂ b₂ => use Ioc a₁ c₂, hK; simp_all; apply join_Ioc_Ioc <;> order
          | Ico _ _ => simp [mem_iff, subset_iff] at *; grind
        | Ico _ _ => simp [mem_iff] at hI'
      obtain ⟨c, hc, hK⟩ := P.exist_right h hI'
      cases I with
      | Ioo a₁ b₁ =>
        obtain hK | hK := hK <;> simp_all [mem_iff]
        . use Ioo c b₁, hK, Ioc a₁ c; apply join_Ioc_Ioo <;> simp_all
        use Ico c b₁, hK, Ioo a₁ c
        apply P.contains at hK; simp [subset_iff] at hK
        have : c ∈ Set.Ico c b₁ := by grind
        grind [join_Ioo_Ico]
      | Icc _ _ => simp [mem_iff] at hI' h; order
      | Ioc _ _ => simp [mem_iff] at hI' h; order
      | Ico a₁ b₁ =>
        obtain hK | hK := hK <;> simp_all [mem_iff]
        . use Ioo c b₁, hK, Icc a₁ c; grind [join_Icc_Ioo]
        use Ico c b₁, hK, Ico a₁ c; grind [join_Ico_Ico]
    obtain ⟨ K, L, hK, ⟨ h1, h2, h3 ⟩ ⟩ := this
    have : ∃ P' : Partition L, P'.intervals = P.intervals.erase K := by
      -- [Exercise solution]
      refine ⟨{
        intervals := P.intervals.erase K
        exists_unique := fun x hx => by
          have hxI : x ∈ I := by
            simp only [mem_iff, h2, Set.mem_union]
            left; exact hx
          have hxK : x ∉ K := by
            intro hxK
            have hmem : x ∈ (L : Set ℝ) ∩ (K : Set ℝ) := ⟨hx, hxK⟩
            rw [h1] at hmem
            exact hmem
          obtain ⟨J, ⟨hJP, hxJ⟩, huniq⟩ := P.exists_unique x hxI
          refine ⟨J, ⟨Finset.mem_erase.mpr ⟨?_, hJP⟩, hxJ⟩, ?_⟩
          · rintro rfl; exact hxK hxJ
          · intro J' ⟨hJ', hxJ'⟩
            exact huniq J' ⟨Finset.mem_of_mem_erase hJ', hxJ'⟩
        contains := fun J hJ x hx => by
          have hJK : J ≠ K := (Finset.mem_erase.mp hJ).1
          have hJP : J ∈ P.intervals := Finset.mem_of_mem_erase hJ
          have hxI : x ∈ I := P.contains J hJP x hx
          simp only [mem_iff, h2, Set.mem_union] at hxI
          rcases hxI with hxL | hxK
          · exact hxL
          · exfalso
            have hIx : x ∈ I := P.contains J hJP x hx
            have heq := (P.exists_unique x hIx).unique ⟨hJP, hx⟩ ⟨hK, hxK⟩
            exact hJK heq
      }, rfl⟩
    obtain ⟨P', hP'⟩ := this
    rw [h3, ←Finset.add_sum_erase _ _ hK, ←hP', add_comm]; congr
    apply hn; simp [hP', Finset.card_erase_of_mem hK, hcard]

/-- Definition 11.1.14 (Finer and coarser partitions) -/
instance Partition.instLE (I: BoundedInterval) : LE (Partition I) where
  le P P' := ∀ J ∈ P'.intervals, ∃ K ∈ P, J ⊆ K

instance Partition.instPreOrder (I: BoundedInterval) : Preorder (Partition I) where
  le_refl P := by
    -- [Exercise solution]
    intro J hJ
    exact ⟨J, hJ, fun _ hx => hx⟩
  le_trans P P' P'' hP hP' := by
    -- [Exercise solution]
    intro J hJ
    obtain ⟨K, hK, hJK⟩ := hP' J hJ
    obtain ⟨L, hL, hKL⟩ := hP K hK
    exact ⟨L, hL, fun x hx => hKL x (hJK x hx)⟩

instance Partition.instOrderBot (I: BoundedInterval) : OrderBot (Partition I) where
  bot_le := by
    -- [Exercise solution]
    intro P J hJ
    exact ⟨I, by simp [mem_def], P.contains J hJ⟩

/-- Example 11.1.15 -/
example : ∃ P P' : Partition (Icc 1 4),
  P.intervals = {Ico 1 2, Icc 2 2, Ioo 2 3,
                 Icc 3 4} ∧
  P'.intervals = {Icc 1 2, Ioc 2 4} ∧
  P' ≤ P := by
  -- [Exercise solution]
  set P1 : Partition (Ico 1 2) := ⊥
  set P2 : Partition (Icc 1 2) := P1.join (⊥ : Partition (Icc 2 2)) (join_Ico_Icc (by norm_num) (by norm_num))
  set P3 : Partition (Ico 1 3) := P2.join (⊥ : Partition (Ioo 2 3)) (join_Icc_Ioo (by norm_num) (by norm_num))
  set P : Partition (Icc 1 4) := P3.join (⊥ : Partition (Icc 3 4)) (join_Ico_Icc (by norm_num) (by norm_num))
  set P' : Partition (Icc 1 4) :=
    (⊥ : Partition (Icc 1 2)).join (⊥ : Partition (Ioc 2 4)) (join_Icc_Ioc (by norm_num) (by norm_num))
  refine ⟨P, P', ?_, ?_, ?_⟩
  · simp [P, P3, P2, P1]
  · simp [P']
  · intro J hJ
    simp [P, P3, P2, P1] at hJ
    rcases hJ with rfl | rfl | rfl | rfl
    · refine ⟨Icc 1 2, by simp [P', Partition.mem_def], ?_⟩
      intro x hx; simp [mem_iff] at hx ⊢; constructor <;> linarith
    · refine ⟨Icc 1 2, by simp [P', Partition.mem_def], ?_⟩
      intro x hx; simp [mem_iff] at hx ⊢; constructor <;> linarith
    · refine ⟨Ioc 2 4, by simp [P', Partition.mem_def], ?_⟩
      intro x hx; simp [mem_iff] at hx ⊢; constructor <;> linarith
    · refine ⟨Ioc 2 4, by simp [P', Partition.mem_def], ?_⟩
      intro x hx; simp [mem_iff] at hx ⊢; constructor <;> linarith

/-- Definition 11.1.16 (Common refinement). -/
noncomputable instance Partition.instMax (I: BoundedInterval) : Max (Partition I) where
  max P P' := {
    intervals := Finset.image₂ (fun J K ↦ J ∩ K) P.intervals P'.intervals
    exists_unique x hx := by
      obtain ⟨J, hJ, _⟩ := P.exists_unique _ hx
      obtain ⟨K, hK, _⟩ := P'.exists_unique _ hx
      simp at *
      apply ExistsUnique.intro (J ∩ K)
      . simp_all; grind
      simp; grind [mem_inter]
    contains L hL := by
      simp at hL; obtain ⟨ J, hJ, K, hK, rfl ⟩ := hL
      apply P.contains at hJ; apply P'.contains at hK
      simp [subset_iff] at *; grind [Set.inter_subset_left]
    }


/-- Example 11.1.17. -/
example : ∃ P P' : Partition (Icc 1 4),
    P.intervals = {Ico 1 3, Icc 3 4} ∧
    P'.intervals = {Icc 1 2, Ioc 2 4} ∧
    (P' ⊔ P).intervals.image toSet =
      {Set.Icc 1 2, Set.Ioo 2 3, Set.Icc 3 4, ∅} := by
  -- [Exercise solution]
  set P : Partition (Icc 1 4) :=
    (⊥ : Partition (Ico 1 3)).join (⊥ : Partition (Icc 3 4)) (join_Ico_Icc (by norm_num) (by norm_num))
  set P' : Partition (Icc 1 4) :=
    (⊥ : Partition (Icc 1 2)).join (⊥ : Partition (Ioc 2 4)) (join_Icc_Ioc (by norm_num) (by norm_num))
  refine ⟨P, P', ?_, ?_, ?_⟩
  · simp [P]
  · simp [P']
  · have hP : P.intervals = {Ico 1 3, Icc 3 4} := by simp [P]
    have hP' : P'.intervals = {Icc 1 2, Ioc 2 4} := by simp [P']
    have h11 : (Icc 1 2 ∩ Ico 1 3 : BoundedInterval).toSet = Set.Icc 1 2 := by
      rw [BoundedInterval.inter_eq]; ext x; simp; grind
    have h12 : (Icc 1 2 ∩ Icc 3 4 : BoundedInterval).toSet = ∅ := by
      rw [BoundedInterval.inter_eq]; ext x; simp; grind
    have h21 : (Ioc 2 4 ∩ Ico 1 3 : BoundedInterval).toSet = Set.Ioo 2 3 := by
      rw [BoundedInterval.inter_eq]; ext x; simp; grind
    have h22 : (Ioc 2 4 ∩ Icc 3 4 : BoundedInterval).toSet = Set.Icc 3 4 := by
      rw [BoundedInterval.inter_eq]; ext x; simp; grind
    show (Finset.image₂ (fun J K => J ∩ K) P'.intervals P.intervals).image toSet = _
    rw [hP, hP']
    ext S
    simp only [Finset.mem_image, Finset.mem_image₂, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨J, rfl | rfl, K, rfl | rfl, rfl⟩, rfl⟩
      · left; exact h11
      · right; right; right; exact h12
      · right; left; exact h21
      · right; right; left; exact h22
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨Icc 1 2 ∩ Ico 1 3, ⟨Icc 1 2, Or.inl rfl, Ico 1 3, Or.inl rfl, rfl⟩, h11⟩
      · exact ⟨Ioc 2 4 ∩ Ico 1 3, ⟨Ioc 2 4, Or.inr rfl, Ico 1 3, Or.inl rfl, rfl⟩, h21⟩
      · exact ⟨Ioc 2 4 ∩ Icc 3 4, ⟨Ioc 2 4, Or.inr rfl, Icc 3 4, Or.inr rfl, rfl⟩, h22⟩
      · exact ⟨Icc 1 2 ∩ Icc 3 4, ⟨Icc 1 2, Or.inl rfl, Icc 3 4, Or.inr rfl, rfl⟩, h12⟩

/-- Lemma 11.1.8 / Exercise 11.1.4 -/
theorem BoundedInterval.le_max {I: BoundedInterval} (P P': Partition I) :
  P ≤ P ⊔ P' ∧ P' ≤ P ⊔ P' := by
  -- [Exercise solution]
  constructor
  · intro L hL
    change L ∈ Finset.image₂ (fun J K => J ∩ K) P.intervals P'.intervals at hL
    obtain ⟨J, hJ, K, _, rfl⟩ := Finset.mem_image₂.mp hL
    exact ⟨J, hJ, fun x hx => (mem_inter J K x).mp hx |>.1⟩
  · intro L hL
    change L ∈ Finset.image₂ (fun J K => J ∩ K) P.intervals P'.intervals at hL
    obtain ⟨J, _, K, hK, rfl⟩ := Finset.mem_image₂.mp hL
    exact ⟨K, hK, fun x hx => (mem_inter J K x).mp hx |>.2⟩

/-- Not from textbook: the reverse inclusion -/
theorem BoundedInterval.max_le_iff (I: BoundedInterval) {P P' P'': Partition I}
  {hP : P ≤ P''} {hP': P' ≤ P''} : P ⊔ P' ≤ P''  := by
  -- [Exercise solution]
  intro L hL
  obtain ⟨J, hJ, hLJ⟩ := hP L hL
  obtain ⟨K, hK, hLK⟩ := hP' L hL
  refine ⟨J ∩ K, Finset.mem_image₂.mpr ⟨J, hJ, K, hK, rfl⟩, ?_⟩
  intro x hx
  exact (mem_inter J K x).mpr ⟨hLJ x hx, hLK x hx⟩

end Chapter11
