import Mathlib.Tactic
import Mathlib.Topology.Instances.Irrational
import Analysis.Section_11_6

set_option doc.verso.suggestions false

/-!
# Analysis I, Section 11.8: The Riemann-Stieltjes integral

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Definition of `α_length`.
- The piecewise constant Riemann-Stieltjes integral.
- The full Riemann-Stieltjes integral.

{open Set}

Technical notes:
- In Lean it is more convenient to make definitions such as `α_length` and the Riemann-Stieltjes
  integral totally defined, thus assigning "junk" values to the cases where the definition is
  not intended to be applied. For the definition of `α_length`, the definition is intended to be
  applied in contexts where left and right limits exist, and the function is extended by
  constants to the left and right of its intended domain of definition; for instance, if a
  function `x` `f` is defined on {lean}`Icc 0 1`, then it is intended that `f x = f 1` for all `x ≥ 1`
  and `f x = f 0` for all `x ≤ 0`; in particular, at a right endpoint, the value of a function
  is intended to agree with its right limit, and similarly for the left endpoint, although we
  do not enforce this in our definition of `α_length`. (For functions defined on open intervals,
  the extension is immaterial.)
- The notion of `α_length` and piecewise constant Riemann-Stieltjes integral is intended for
  situations where left and right limits exist, such as for monotone functions or continuous
  functions, though technically they make sense without these hypotheses. The full Riemann-Stieltjes
  integral is intended for functions that are of bounded variation, though we shall restrict
  attention to the special case of monotone increasing functions for the most part.
-/

namespace Chapter11

open BoundedInterval Chapter9

/-- Left and right limits. A junk value is assigned if the limit does not exist. -/
noncomputable abbrev right_lim (f: ℝ → ℝ) (x₀:ℝ) : ℝ := Filter.lim ((nhdsWithin x₀ (.Ioi x₀)).map f)

noncomputable abbrev left_lim (f: ℝ → ℝ) (x₀:ℝ) : ℝ := Filter.lim ((nhdsWithin x₀ (.Iio x₀)).map f)

theorem right_lim_def {f: ℝ → ℝ} {x₀ L:ℝ} (h: Convergesto (.Ioi x₀) f L x₀) :
  right_lim f x₀ = L := by
  show Filter.lim _ = L
  apply lim_eq; rwa [Convergesto.iff, Filter.Tendsto.eq_1] at h

theorem left_lim_def {f: ℝ → ℝ} {x₀ L:ℝ} (h: Convergesto (.Iio x₀) f L x₀) :
  left_lim f x₀ = L := by
  show Filter.lim _ = L
  apply lim_eq; rwa [Convergesto.iff, Filter.Tendsto.eq_1] at h

noncomputable abbrev jump (f: ℝ → ℝ) (x₀:ℝ) : ℝ :=
  right_lim f x₀ - left_lim f x₀

/-- Right limits exist for continuous functions -/
theorem right_lim_of_continuous {X:Set ℝ} {f: ℝ → ℝ} {x₀:ℝ}
  (h : ∃ ε>0, .Ico x₀ (x₀+ε) ⊆ X) (hf: ContinuousWithinAt f X x₀) :
  right_lim f x₀ = f x₀ := by
  obtain ⟨ε, hε, hX⟩ := h
  apply right_lim_def
  rw [ContinuousWithinAt.eq_1] at hf
  replace hf : (nhdsWithin x₀ (.Ioo x₀ (x₀ + ε))).Tendsto f  (nhds (f x₀)) :=
    tendsto_nhdsWithin_mono_left (Set.Ioo_subset_Ico_self.trans hX) hf
  rw [Convergesto.iff]
  convert hf using 1
  have h1 : .Ioo x₀ (x₀ + ε) ∈ nhdsWithin x₀ (.Ioi x₀) := by
    convert inter_mem_nhdsWithin (t := .Ioo (x₀-ε) (x₀+ε)) _ _
    . grind
    apply Ioo_mem_nhds <;> linarith
  rw [←nhdsWithin_inter_of_mem h1]; congr 1; simp [Set.Ioo_subset_Ioi_self]

/-- Left limits exist for continuous functions -/
theorem left_lim_of_continuous {X:Set ℝ} {f: ℝ → ℝ} {x₀:ℝ}
  (h : ∃ ε>0, .Ioc (x₀-ε) x₀ ⊆ X) (hf: ContinuousWithinAt f X x₀) :
  left_lim f x₀ = f x₀ := by
  obtain ⟨ε, hε, hX⟩ := h
  apply left_lim_def
  rw [ContinuousWithinAt.eq_1] at hf
  replace hf : (nhdsWithin x₀ (.Ioo (x₀ - ε) x₀)).Tendsto f (nhds (f x₀)) :=
    tendsto_nhdsWithin_mono_left (Set.Ioo_subset_Ioc_self.trans hX) hf
  rw [Convergesto.iff]
  convert hf using 1
  have h1 : .Ioo (x₀-ε) x₀ ∈ nhdsWithin x₀ (.Iio x₀) := by
    convert inter_mem_nhdsWithin (t := .Ioo (x₀-ε) (x₀+ε)) _ _
    . grind
    apply Ioo_mem_nhds <;> linarith
  rw [←nhdsWithin_inter_of_mem h1]
  congr 1; simp [Set.Ioo_subset_Iio_self]

/-- No jump for continuous functions -/
theorem jump_of_continuous {X:Set ℝ} {f: ℝ → ℝ} {x₀:ℝ}
  (h : X ∈ nhds x₀) (hf: ContinuousWithinAt f X x₀) :
  jump f x₀ = 0 := by
  rw [mem_nhds_iff_exists_Ioo_subset] at h
  obtain ⟨l, u, hx₀, hX⟩ := h; simp at hx₀
  have hl : ∃ ε>0, .Ioc (x₀-ε) x₀ ⊆ X :=
    ⟨ x₀-l, by linarith, Set.Subset.trans (by intro x ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩) hX ⟩
  have hu : ∃ ε>0, .Ico x₀ (x₀+ε) ⊆ X :=
    ⟨ u-x₀, by linarith, Set.Subset.trans (by intro x ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩) hX ⟩
  simp [jump, left_lim_of_continuous hl hf, right_lim_of_continuous hu hf]

/-- Right limits exist for monotone functions -/
theorem right_lim_of_monotone {f: ℝ → ℝ} (x₀:ℝ) (hf: Monotone f) :
  Convergesto (.Ioi x₀) f (sInf (f '' .Ioi x₀)) x₀ := by
  rw [Convergesto.iff]
  apply (hf.monotoneOn _).tendsto_nhdsGT
  rw [bddBelow_def]; use f x₀; intro y hy; simp at hy; obtain ⟨ x, hx, rfl ⟩ := hy; apply hf; grind

theorem right_lim_of_monotone' {f: ℝ → ℝ} (x₀:ℝ) (hf: Monotone f) :
  right_lim f x₀ = sInf (f '' .Ioi x₀) := right_lim_def (right_lim_of_monotone x₀ hf)

/-- Left limits exist for monotone functions -/
theorem left_lim_of_monotone {f: ℝ → ℝ} (x₀:ℝ) (hf: Monotone f) :
  Convergesto (.Iio x₀) f (sSup (f '' .Iio x₀)) x₀ := by
  rw [Convergesto.iff]
  apply (hf.monotoneOn _).tendsto_nhdsLT
  rw [bddAbove_def]; use f x₀; intro y hy; simp at hy; obtain ⟨ x, hx, rfl ⟩ := hy; apply hf; grind

theorem left_lim_of_monotone' {f: ℝ → ℝ} (x₀:ℝ) (hf: Monotone f) :
  left_lim f x₀ = sSup (f '' .Iio x₀) := left_lim_def (left_lim_of_monotone x₀ hf)

theorem jump_of_monotone {f: ℝ → ℝ} (x₀:ℝ) (hf: Monotone f) :
  0 ≤ jump f x₀  := by
  simp [jump, left_lim_of_monotone' x₀ hf, right_lim_of_monotone' x₀ hf]
  apply csSup_le (by simp); intro a ha
  apply le_csInf (by simp); intro b hb; simp at ha hb
  obtain ⟨ x, hx, rfl ⟩ := ha; obtain ⟨ y, hy, rfl ⟩ := hb
  apply hf; grind

theorem right_lim_le_left_lim_of_monotone {f:ℝ → ℝ} {a b:ℝ} (hab: a < b)
  (hf: Monotone f) :
  right_lim f a ≤ left_lim f b := by
  rw [left_lim_of_monotone' b hf, right_lim_of_monotone' a hf]
  calc
    _ ≤ f ((a+b)/2) := by
      apply csInf_le
      . rw [bddBelow_def]; use f a; intro y hy; simp at hy; obtain ⟨ x, hx, rfl ⟩ := hy; apply hf; grind
      simp; use (a+b)/2; simp; linarith
    _ ≤ _ := by
      apply le_csSup
      . rw [bddAbove_def]; use f b; intro y hy; simp at hy; obtain ⟨ x, hx, rfl ⟩ := hy; apply hf; grind
      simp; use (a+b)/2; simp; linarith

/-- Definition 11.8.1 -/
noncomputable abbrev α_length (α: ℝ → ℝ) (I: BoundedInterval) : ℝ := match I with
| Icc a b => if a ≤ b then (right_lim α b) - (left_lim α a) else 0
| Ico a b => if a ≤ b then (left_lim α b) - (left_lim α a) else 0
| Ioc a b => if a ≤ b then (right_lim α b) - (right_lim α a) else 0
| Ioo a b => if a < b then (left_lim α b) - (right_lim α a) else 0

syntax:max term "[" term "]ₗ" : term
macro_rules | `($α[$I]ₗ) => `(α_length $α $I)

theorem α_length_of_empty (α: ℝ → ℝ) {I: BoundedInterval} (hI: (I:Set ℝ) = ∅) : α[I]ₗ = 0 :=
  match I with
  | Icc _ _ => by simp [Set.Icc_eq_empty_iff] at *; simp [*]
  | Ico a b => by simp [Set.Ico_eq_empty_iff] at *; intro h; have := le_antisymm hI h; subst this; simp
  | Ioc a b => by simp [Set.Ioc_eq_empty_iff] at *; intro h; have := le_antisymm hI h; subst this; simp
  | Ioo _ _ => by simp [Set.Ioo_eq_empty_iff] at *; simp [*]

@[simp]
theorem α_length_of_pt {α: ℝ → ℝ} (a:ℝ) : α[Icc a a]ₗ = jump α a := by simp [α_length, jump]

theorem α_length_of_cts {α:ℝ → ℝ} {I: BoundedInterval} {a b: ℝ}
  (haa: a < I.a) (hab: I.a ≤ I.b) (hbb: I.b < b)
  (hI : I ⊆ Ioo a b) (hα: ContinuousOn α (Ioo a b)) :
  α[I]ₗ = α I.b - α I.a := by
  have ha_left : left_lim α I.a = α I.a := by
    apply left_lim_of_continuous _ (hα.continuousWithinAt (by simp; grind))
    exact ⟨ I.a - a, by grind, by intro _; simp; grind ⟩
  have ha_right : right_lim α I.a = α I.a := by
    apply right_lim_of_continuous _ (hα.continuousWithinAt (by simp; grind))
    exact ⟨ b - I.a, by grind, by intro _; simp; grind ⟩
  have hb_left : left_lim α I.b = α I.b := by
    apply left_lim_of_continuous _ (hα.continuousWithinAt (by simp; grind))
    exact ⟨ I.b - a, by grind, by intro _; simp; grind ⟩
  have hb_right : right_lim α I.b = α I.b := by
    apply right_lim_of_continuous _ (hα.continuousWithinAt (by simp; grind))
    exact ⟨ b - I.b, by grind, by intro _; simp; grind ⟩
  cases I with
  | Icc _ _ => grind
  | Ico _ _ => grind
  | Ioc _ _ => grind
  | Ioo _ _ => simp [α_length, ha_right, hb_left]; intro h; have := le_antisymm h (by linarith); subst this; simp

/-- Example 11.8.2 -/
example : (fun x ↦ x^2)[Icc 2 3]ₗ = 5 := by
  -- [Exercise solution]
  have hcts : (fun x : ℝ ↦ x^2)[Icc 2 3]ₗ = 3^2 - 2^2 := by
    apply α_length_of_cts (a := 0) (b := 4)
    · norm_num
    · norm_num
    · norm_num
    · intro x hx
      simp only [mem_iff, set_Icc, Set.mem_Icc, set_Ioo, Set.mem_Ioo] at hx ⊢
      constructor <;> linarith
    · exact (continuous_pow 2).continuousOn
  linarith

example : (fun x ↦ x^2)[Icc 2 2]ₗ = 0 := by
  -- [Exercise solution]
  have hcts : (fun x : ℝ ↦ x^2)[Icc 2 2]ₗ = 2^2 - 2^2 := by
    apply α_length_of_cts (a := 0) (b := 4)
    · norm_num
    · norm_num
    · norm_num
    · intro x hx
      simp only [mem_iff, set_Icc, Set.mem_Icc, set_Ioo, Set.mem_Ioo] at hx ⊢
      constructor <;> linarith
    · exact (continuous_pow 2).continuousOn
  linarith

example : (fun x ↦ x^2)[Ioo 2 2]ₗ = 0 := by
  -- [Exercise solution]
  apply α_length_of_empty
  simp

/-- Example 11.8.3 -/
@[simp]
theorem α_len_of_id (I: BoundedInterval) : (fun x ↦ x)[I]ₗ = |I|ₗ := by
  -- [Exercise solution]
  by_cases hab : I.a ≤ I.b
  · have hcts : (fun x : ℝ ↦ x)[I]ₗ = I.b - I.a := by
      apply α_length_of_cts (a := I.a - 1) (b := I.b + 1)
      · linarith
      · exact hab
      · linarith
      · intro x hx
        have hcc := I.subset_Icc x hx
        simp only [mem_iff, set_Icc, Set.mem_Icc] at hcc
        simp only [mem_iff, set_Ioo, Set.mem_Ioo]
        constructor <;> linarith
      · exact continuous_id.continuousOn
    rw [hcts, BoundedInterval.length, max_eq_left (sub_nonneg.mpr hab)]
  · have hlt : I.b < I.a := not_le.mp hab
    have hempty : (I : Set ℝ) = ∅ := BoundedInterval.empty_of_lt hlt
    rw [α_length_of_empty _ hempty, BoundedInterval.length_of_empty hempty]

/-- An improved version of {name}`BoundedInterval.joins` that also controls {name}`α_length`. -/
abbrev BoundedInterval.joins' (K I J: BoundedInterval) : Prop :=  K.joins I J ∧ ∀ α:ℝ → ℝ, α[K]ₗ = α[I]ₗ + α[J]ₗ

theorem BoundedInterval.join_Icc_Ioc' {a b c:ℝ} (hab: a ≤ b) (hbc: b ≤ c) : (Icc a c).joins' (Icc a b) (Ioc b c) := ⟨ join_Icc_Ioc hab hbc,
  by simp [α_length, show a ≤ b by grind, show b ≤ c by grind, show a ≤ c by grind] ⟩


theorem BoundedInterval.join_Icc_Ioo' {a b c:ℝ} (hab: a ≤ b) (hbc: b < c) : (Ico a c).joins' (Icc a b) (Ioo b c) := ⟨ join_Icc_Ioo hab hbc,
  by simp [α_length, show a ≤ b by grind, show b < c by grind, show a ≤ c by grind] ⟩

theorem BoundedInterval.join_Ioc_Ioc' {a b c:ℝ} (hab: a ≤ b) (hbc: b ≤ c) : (Ioc a c).joins' (Ioc a b) (Ioc b c) := ⟨ join_Ioc_Ioc hab hbc,
  by simp [α_length, show a ≤ b by grind, show b ≤ c by grind, show a ≤ c by grind] ⟩

theorem BoundedInterval.join_Ioc_Ioo' {a b c:ℝ} (hab: a ≤ b) (hbc: b < c) : (Ioo a c).joins' (Ioc a b) (Ioo b c) := ⟨ join_Ioc_Ioo hab hbc,
  by simp [α_length, show a ≤ b by grind, show b < c by grind, show a < c by grind] ⟩

theorem BoundedInterval.join_Ico_Icc' {a b c:ℝ} (hab: a ≤ b) (hbc: b ≤ c) : (Icc a c).joins' (Ico a b) (Icc b c) := ⟨ join_Ico_Icc hab hbc,
  by simp [α_length, show a ≤ b by grind, show b ≤ c by grind, show a ≤ c by grind] ⟩

theorem BoundedInterval.join_Ico_Ico' {a b c:ℝ} (hab: a ≤ b) (hbc: b ≤ c) : (Ico a c).joins' (Ico a b) (Ico b c) := ⟨ join_Ico_Ico hab hbc,
  by simp [α_length, show a ≤ b by grind, show b ≤ c by grind, show a ≤ c by grind] ⟩

theorem BoundedInterval.join_Ioo_Icc' {a b c:ℝ} (hab: a < b) (hbc: b ≤ c) : (Ioc a c).joins' (Ioo a b) (Icc b c) := ⟨ join_Ioo_Icc hab hbc,
  by simp [α_length, show a < b by grind, show b ≤ c by grind, show a ≤ c by grind] ⟩

theorem BoundedInterval.join_Ioo_Ico' {a b c:ℝ} (hab: a < b) (hbc: b ≤ c) : (Ioo a c).joins' (Ioo a b) (Ico b c) := ⟨ join_Ioo_Ico hab hbc,
  by simp [α_length, show a < b by grind, show b ≤ c by grind, show a < c by grind] ⟩

private lemma BoundedInterval.eq_Icc_of_eq_singleton {I : BoundedInterval} {x₀ : ℝ}
  (hI : (I : Set ℝ) = {x₀}) : I = Icc x₀ x₀ := by
  cases I with
  | Ioo c d =>
    have hc : x₀ ∈ (Ioo c d : Set ℝ) := by rw [hI]; rfl
    simp only [set_Ioo, Set.mem_Ioo] at hc
    have hz : (c + x₀) / 2 ∈ (Ioo c d : Set ℝ) := by
      simp only [set_Ioo, Set.mem_Ioo]; constructor <;> linarith
    rw [hI, Set.mem_singleton_iff] at hz; linarith
  | Icc c d =>
    have hc : x₀ ∈ (Icc c d : Set ℝ) := by rw [hI]; rfl
    simp only [set_Icc, Set.mem_Icc] at hc
    have h1 : c = x₀ := by
      by_contra hne'
      have hz : (c + x₀) / 2 ∈ (Icc c d : Set ℝ) := by
        simp only [set_Icc, Set.mem_Icc]; constructor <;> linarith
      rw [hI, Set.mem_singleton_iff] at hz; apply hne'; linarith
    have h2 : d = x₀ := by
      by_contra hne'
      have hz : (x₀ + d) / 2 ∈ (Icc c d : Set ℝ) := by
        simp only [set_Icc, Set.mem_Icc]; constructor <;> linarith
      rw [hI, Set.mem_singleton_iff] at hz; apply hne'; linarith
    rw [h1, h2]
  | Ioc c d =>
    have hc : x₀ ∈ (Ioc c d : Set ℝ) := by rw [hI]; rfl
    simp only [set_Ioc, Set.mem_Ioc] at hc
    have hz : (c + x₀) / 2 ∈ (Ioc c d : Set ℝ) := by
      simp only [set_Ioc, Set.mem_Ioc]; constructor <;> linarith
    rw [hI, Set.mem_singleton_iff] at hz; linarith
  | Ico c d =>
    have hc : x₀ ∈ (Ico c d : Set ℝ) := by rw [hI]; rfl
    simp only [set_Ico, Set.mem_Ico] at hc
    have hz : (x₀ + d) / 2 ∈ (Ico c d : Set ℝ) := by
      simp only [set_Ico, Set.mem_Ico]; constructor <;> linarith
    rw [hI, Set.mem_singleton_iff] at hz; linarith

/-- Theorem 11.8.4 / Exercise 11.8.1 -/
theorem Partition.sum_of_α_length  {I: BoundedInterval} (P: Partition I) (α: ℝ → ℝ) :
  ∑ J ∈ P.intervals, α[J]ₗ = α[I]ₗ := by
  -- [Exercise solution]
  generalize hcard : P.intervals.card = n
  revert I
  induction n with
  | zero =>
    intro I P hcard
    rw [Finset.card_eq_zero] at hcard
    have hI : (I : Set ℝ) = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨J, hJ, _⟩ := (P.exists_unique x hx).exists
      simp [hcard] at hJ
    rw [hcard, Finset.sum_empty, α_length_of_empty _ hI]
  | succ n hn =>
    intro I P hcard
    by_cases h : Subsingleton (I : Set ℝ)
    · by_cases hne : (I : Set ℝ).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hI_eq : (I : Set ℝ) = {x₀} := by
          ext y
          simp only [Set.mem_singleton_iff]
          exact ⟨fun hy ↦ congrArg Subtype.val (h.elim ⟨y, hy⟩ ⟨x₀, hx₀⟩), fun hy ↦ hy ▸ hx₀⟩
        have hI_Icc : I = Icc x₀ x₀ := BoundedInterval.eq_Icc_of_eq_singleton hI_eq
        subst hI_Icc
        obtain ⟨K, ⟨hK, hxK⟩, huniq⟩ := P.exists_unique x₀ (by simp [mem_iff])
        have hK_sub : Subsingleton (K : Set ℝ) := by
          rw [Set.subsingleton_coe] at h ⊢
          intro a ha b hb
          exact h (P.contains K hK a ha) (P.contains K hK b hb)
        have hK_eq_set : (K : Set ℝ) = {x₀} := by
          ext y
          simp only [Set.mem_singleton_iff]
          exact ⟨fun hy ↦ congrArg Subtype.val (hK_sub.elim ⟨y, hy⟩ ⟨x₀, hxK⟩), fun hy ↦ hy ▸ hxK⟩
        have hK_eq : K = Icc x₀ x₀ := BoundedInterval.eq_Icc_of_eq_singleton hK_eq_set
        rw [← Finset.add_sum_erase _ _ hK]
        have h_rest : ∑ J ∈ P.intervals.erase K, α[J]ₗ = 0 := by
          apply Finset.sum_eq_zero
          intro J hJ
          have hJK : J ≠ K := (Finset.mem_erase.mp hJ).1
          have hJP : J ∈ P.intervals := Finset.mem_of_mem_erase hJ
          have hJ_empty : (J : Set ℝ) = ∅ := by
            ext y
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hyJ
            have hyI : y ∈ Icc x₀ x₀ := P.contains J hJP y hyJ
            have hyx : y = x₀ := by
              simp only [mem_iff, set_Icc, Set.mem_Icc] at hyI
              linarith
            subst hyx
            exact hJK (huniq J ⟨hJP, hyJ⟩)
          exact α_length_of_empty α hJ_empty
        rw [h_rest, add_zero, hK_eq]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have h_zero : ∀ J ∈ P.intervals, α[J]ₗ = 0 := by
          intro J hJ
          have hJ_empty : (J : Set ℝ) = ∅ := by
            ext x
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hx
            have hxI : x ∈ (I : Set ℝ) := P.contains J hJ x hx
            rw [hne] at hxI
            exact hxI
          exact α_length_of_empty α hJ_empty
        rw [Finset.sum_eq_zero h_zero, α_length_of_empty α hne]
    rw [BoundedInterval.length_of_subsingleton, BoundedInterval.length] at h
    simp only [max_eq_right_iff, sub_nonpos, not_le] at h
    have : ∃ K L : BoundedInterval, K ∈ P ∧ I.joins' L K := by
      by_cases hI' : I.b ∈ I
      · obtain ⟨K, hK, hbK⟩ := (P.exists_unique I.b hI').exists
        have hKI : K ⊆ I := P.contains K hK
        by_cases hsub : Subsingleton (K : Set ℝ)
        · simp_all [mem_iff]
          have hK_eq_set : (K : Set ℝ) = {I.b} := by
            ext y
            simp only [Set.mem_singleton_iff]
            exact ⟨fun hy ↦ hsub hy hbK, fun hy ↦ hy ▸ hbK⟩
          have : K = Icc I.b I.b := BoundedInterval.eq_Icc_of_eq_singleton hK_eq_set
          subst this
          cases I with
          | Ioo _ _ => simp at hI'
          | Icc a b => use Icc b b, hK, Ico a b; apply BoundedInterval.join_Ico_Icc' <;> order
          | Ioc a b => use Icc b b, hK, Ioo a b; apply BoundedInterval.join_Ioo_Icc' <;> order
          | Ico _ _ => simp at hI'
        simp [BoundedInterval.length_of_subsingleton, -Set.subsingleton_coe] at hsub
        have hKI' := _root_.trans (_root_.trans K.Ioo_subset hKI) I.subset_Icc
        simp only [subset_iff] at hKI'
        have hKb : K.b = I.b := by
          rw [le_antisymm_iff]; constructor
          · apply csSup_le_csSup bddAbove_Icc (by simp [hsub]) at hKI'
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
          | Icc c₂ b₂ => use Ico a₁ c₂, hK; simp_all; apply BoundedInterval.join_Ico_Icc' <;> order
          | Ioc c₂ b₂ => use Icc a₁ c₂, hK; simp_all; apply BoundedInterval.join_Icc_Ioc' <;> order
          | Ico _ _ => simp [mem_iff] at *; grind
        | Ioc a₁ b₁ =>
          use K; cases K with
          | Ioo _ _ => simp_all [mem_iff]
          | Icc c₂ b₂ =>
            use Ioo a₁ c₂, hK
            simp_all [subset_iff]
            have : c₂ ∈ Set.Icc c₂ b₁ := by grind
            apply hKI at this; grind [BoundedInterval.join_Ioo_Icc']
          | Ioc c₂ b₂ => use Ioc a₁ c₂, hK; simp_all; apply BoundedInterval.join_Ioc_Ioc' <;> order
          | Ico _ _ => simp [mem_iff, subset_iff] at *; grind
        | Ico _ _ => simp [mem_iff] at hI'
      obtain ⟨c, hc, hK⟩ := P.exist_right h hI'
      cases I with
      | Ioo a₁ b₁ =>
        obtain hK | hK := hK <;> simp_all [mem_iff]
        · use Ioo c b₁, hK, Ioc a₁ c; apply BoundedInterval.join_Ioc_Ioo' <;> simp_all
        use Ico c b₁, hK, Ioo a₁ c
        apply P.contains at hK; simp [subset_iff] at hK
        have : c ∈ Set.Ico c b₁ := by grind
        grind [BoundedInterval.join_Ioo_Ico']
      | Icc _ _ => simp [mem_iff] at hI' h; order
      | Ioc _ _ => simp [mem_iff] at hI' h; order
      | Ico a₁ b₁ =>
        obtain hK | hK := hK <;> simp_all [mem_iff]
        · use Ioo c b₁, hK, Icc a₁ c; grind [BoundedInterval.join_Icc_Ioo']
        use Ico c b₁, hK, Ico a₁ c; grind [BoundedInterval.join_Ico_Ico']
    obtain ⟨K, L, hK, ⟨⟨h1, h2, _⟩, hα_join⟩⟩ := this
    have hP'_ex : ∃ P' : Partition L, P'.intervals = P.intervals.erase K := by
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
    obtain ⟨P', hP'⟩ := hP'_ex
    rw [hα_join α, ← Finset.add_sum_erase _ _ hK, ← hP', add_comm]
    congr 1
    apply hn
    simp [hP', Finset.card_erase_of_mem hK, hcard]

/-- Definition 11.8.5 (Piecewise constant RS integral). -/
noncomputable abbrev PiecewiseConstantWith.RS_integ (f:ℝ → ℝ) {I: BoundedInterval} (P: Partition I) (α: ℝ → ℝ)   :
  ℝ := ∑ J ∈ P.intervals, constant_value_on f (J:Set ℝ) * α[J]ₗ

/-- Example 11.8.6 -/
noncomputable abbrev f_11_8_6 (x:ℝ) : ℝ := if x < 2 then 4 else 2

noncomputable abbrev P_11_8_6 : Partition (Icc 1 3) :=
  (⊥: Partition (Ico 1 2)).join (⊥ : Partition (Icc 2 3))
  (join_Ico_Icc (by norm_num) (by norm_num) )

theorem f_11_8_6_RS_integ : PiecewiseConstantWith.RS_integ f_11_8_6 P_11_8_6 (fun x ↦ x^2) = 22 := by
  -- [Exercise solution]
  have h_intervals : P_11_8_6.intervals = {Ico 1 2, Icc 2 3} := by
    ext J; simp
  rw [PiecewiseConstantWith.RS_integ, h_intervals]
  have hne : Ico (1 : ℝ) 2 ≠ Icc 2 3 := by
    intro h
    have h2 : (2 : ℝ) ∈ (Ico (1 : ℝ) 2 : Set ℝ) := by rw [h]; simp; norm_num
    simp at h2
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  have hf1 : constant_value_on f_11_8_6 (Ico 1 2 : Set ℝ) = 4 := by
    apply ConstantOn.const_eq ⟨1, by simp⟩
    intro x hx
    simp only [set_Ico, Set.mem_Ico] at hx
    simp [f_11_8_6, hx.2]
  have hf2 : constant_value_on f_11_8_6 (Icc 2 3 : Set ℝ) = 2 := by
    apply ConstantOn.const_eq ⟨2, by simp; norm_num⟩
    intro x hx
    simp only [set_Icc, Set.mem_Icc] at hx
    simp [f_11_8_6, show ¬ x < 2 by linarith]
  have hl1 : (fun x : ℝ ↦ x^2)[Ico 1 2]ₗ = 2^2 - 1^2 := by
    apply α_length_of_cts (a := 0) (b := 4) (by norm_num) (by norm_num) (by norm_num)
    · intro x hx; simp only [mem_iff, set_Ico, Set.mem_Ico, set_Ioo, Set.mem_Ioo] at hx ⊢
      constructor <;> linarith
    · exact (continuous_pow 2).continuousOn
  have hl2 : (fun x : ℝ ↦ x^2)[Icc 2 3]ₗ = 3^2 - 2^2 := by
    apply α_length_of_cts (a := 0) (b := 4) (by norm_num) (by norm_num) (by norm_num)
    · intro x hx; simp only [mem_iff, set_Icc, Set.mem_Icc, set_Ioo, Set.mem_Ioo] at hx ⊢
      constructor <;> linarith
    · exact (continuous_pow 2).continuousOn
  rw [hf1, hf2, hl1, hl2]
  norm_num

/-- Example 11.8.7 -/
theorem PiecewiseConstantWith.RS_integ_eq_integ {f:ℝ → ℝ} {I: BoundedInterval} (P: Partition I) :RS_integ f P (fun x ↦ x) = integ f P := by
  -- [Exercise solution]
  simp only [RS_integ, integ, α_len_of_id]

open Classical in
private theorem PiecewiseConstantWith.RS_integ_remove_empty {f : ℝ → ℝ} {I : BoundedInterval} (P : Partition I) (α : ℝ → ℝ) :
  RS_integ f P α = RS_integ f P.remove_empty α := by
  rw [RS_integ, RS_integ]
  change ∑ J ∈ P.intervals, constant_value_on f (J : Set ℝ) * α[J]ₗ =
    ∑ J ∈ P.intervals.filter (fun (J : BoundedInterval) ↦ (J : Set ℝ).Nonempty),
      constant_value_on f (J : Set ℝ) * α[J]ₗ
  rw [← Finset.sum_filter_add_sum_filter_not P.intervals (fun (J : BoundedInterval) ↦ (J : Set ℝ).Nonempty)]
  have h_zero : ∑ J ∈ P.intervals.filter (fun (J : BoundedInterval) ↦ ¬ (J : Set ℝ).Nonempty),
      constant_value_on f (J : Set ℝ) * α[J]ₗ = 0 := by
    apply Finset.sum_eq_zero
    intro J hJ
    rw [Finset.mem_filter, Set.not_nonempty_iff_eq_empty] at hJ
    rw [α_length_of_empty α hJ.2, mul_zero]
  rw [h_zero, add_zero]

open Classical in
private theorem PiecewiseConstantWith.RS_integ_eq_of_le {f : ℝ → ℝ} {I : BoundedInterval} {P Q : Partition I}
  (hPQ : P ≤ Q) (hP : PiecewiseConstantWith f P) (α : ℝ → ℝ) : RS_integ f P α = RS_integ f Q α := by
  rw [RS_integ_remove_empty P α, RS_integ_remove_empty Q α]
  set P₁ := P.remove_empty
  set Q₁ := Q.remove_empty
  have hP₁Q₁ : P₁ ≤ Q₁ := by
    intro K hK
    have hK' : K ∈ Q.intervals ∧ (K : Set ℝ).Nonempty := by
      simpa [Q₁, Partition.remove_empty, Partition.mem_def] using hK
    obtain ⟨J, hJ, hKJ⟩ := hPQ K hK'.1
    obtain ⟨x, hx⟩ := hK'.2
    refine ⟨J, ?_, hKJ⟩
    simp [P₁, Partition.remove_empty, Partition.mem_def]
    exact ⟨hJ, ⟨x, hKJ x hx⟩⟩
  have hP₁ : PiecewiseConstantWith f P₁ := by
    intro J hJ
    have hJ' : J ∈ P.intervals ∧ (J : Set ℝ).Nonempty := by
      simpa [P₁, Partition.remove_empty, Partition.mem_def] using hJ
    exact hP J hJ'.1
  have h_part : ∀ J ∈ P₁.intervals,
      ∃ R : Partition J, R.intervals = Finset.filter (fun K ↦ K ⊆ J) Q₁.intervals := by
    intro J hJ
    refine ⟨Partition.mk (Finset.filter (fun K ↦ K ⊆ J) Q₁.intervals) ?_ ?_, rfl⟩
    · intro x hx
      have hxI : x ∈ I := P₁.contains J hJ x hx
      obtain ⟨K, ⟨hK, hxK⟩, huniq⟩ := Q₁.exists_unique x hxI
      obtain ⟨J', hJ', hKJ'⟩ := hP₁Q₁ K hK
      have hxJ' : x ∈ J' := hKJ' x hxK
      have hJJ' : J' = J := (P₁.exists_unique x hxI).unique ⟨hJ', hxJ'⟩ ⟨hJ, hx⟩
      subst hJJ'
      apply ExistsUnique.intro K
      · simp [Finset.mem_filter, hK, hxK, hKJ']
      · intro K' ⟨hK', hxK'⟩
        rw [Finset.mem_filter] at hK'
        exact huniq K' ⟨hK'.1, hxK'⟩
    · intro K hK
      rw [Finset.mem_filter] at hK
      exact hK.2
  have h_sum_J : ∀ J ∈ P₁.intervals,
      ∑ K ∈ Finset.filter (fun K ↦ K ⊆ J) Q₁.intervals, constant_value_on f (K : Set ℝ) * α[K]ₗ =
        constant_value_on f (J : Set ℝ) * α[J]ₗ := by
    intro J hJ
    obtain ⟨R, hR⟩ := h_part J hJ
    have h_const : ∀ K ∈ Finset.filter (fun K ↦ K ⊆ J) Q₁.intervals,
        constant_value_on f (K : Set ℝ) = constant_value_on f (J : Set ℝ) := by
      intro K hK
      rw [Finset.mem_filter] at hK
      have hK_ne : (K : Set ℝ).Nonempty := by
        have := hK.1
        simp [Q₁] at this
        exact this.2
      apply ConstantOn.const_eq hK_ne
      intro x hx
      exact ConstantOn.eq (hP₁ J hJ) (hK.2 x hx)
    calc ∑ K ∈ Finset.filter (fun K ↦ K ⊆ J) Q₁.intervals, constant_value_on f (K : Set ℝ) * α[K]ₗ
        = ∑ K ∈ Finset.filter (fun K ↦ K ⊆ J) Q₁.intervals, constant_value_on f (J : Set ℝ) * α[K]ₗ := by
          apply Finset.sum_congr rfl
          intro K hK
          rw [h_const K hK]
      _ = constant_value_on f (J : Set ℝ) * ∑ K ∈ Finset.filter (fun K ↦ K ⊆ J) Q₁.intervals, α[K]ₗ := by
          rw [← Finset.mul_sum]
      _ = constant_value_on f (J : Set ℝ) * α[J]ₗ := by
          rw [← hR, Partition.sum_of_α_length R α]
  rw [RS_integ, RS_integ]
  rw [← Finset.sum_congr rfl h_sum_J]
  have h_biUnion : Q₁.intervals = P₁.intervals.biUnion (fun J ↦ Finset.filter (fun K ↦ K ⊆ J) Q₁.intervals) := by
    ext K
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hK
      obtain ⟨J, hJ, hKJ⟩ := hP₁Q₁ K hK
      exact ⟨J, hJ, hK, hKJ⟩
    · rintro ⟨J, _, hK, _⟩
      exact hK
  have h_disj : (P₁.intervals : Set BoundedInterval).PairwiseDisjoint
      (fun J ↦ Finset.filter (fun K ↦ K ⊆ J) Q₁.intervals) := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro K hK₁ hK₂
    rw [Finset.mem_filter] at hK₁ hK₂
    have hK_ne : (K : Set ℝ).Nonempty := by
      have := hK₁.1
      simp [Q₁] at this
      exact this.2
    obtain ⟨x, hx⟩ := hK_ne
    have hxI : x ∈ I := Q₁.contains K hK₁.1 x hx
    have h_eq := (P₁.exists_unique x hxI).unique ⟨hJ₁, hK₁.2 x hx⟩ ⟨hJ₂, hK₂.2 x hx⟩
    exact hne h_eq
  conv_rhs => rw [h_biUnion, Finset.sum_biUnion h_disj]

/-- Analogue of Proposition 11.2.13 -/
theorem PiecewiseConstantWith.RS_integ_eq {f:ℝ → ℝ} {I: BoundedInterval} {P P': Partition I}
  (hP: PiecewiseConstantWith f P) (hP': PiecewiseConstantWith f P') (α:ℝ → ℝ): RS_integ f P α = RS_integ f P' α := by
  -- [Exercise solution]
  calc RS_integ f P α
      = RS_integ f (P ⊔ P') α := RS_integ_eq_of_le (BoundedInterval.le_max P P').1 hP α
    _ = RS_integ f P' α := (RS_integ_eq_of_le (BoundedInterval.le_max P P').2 hP' α).symm

open Classical in
noncomputable abbrev PiecewiseConstantOn.RS_integ (f:ℝ → ℝ) (I: BoundedInterval) (α:ℝ → ℝ):
  ℝ := if h: PiecewiseConstantOn f I then PiecewiseConstantWith.RS_integ f h.choose α else 0

theorem PiecewiseConstantOn.RS_integ_def {f:ℝ → ℝ} {I: BoundedInterval} {P: Partition I}
  (h: PiecewiseConstantWith f P) (α:ℝ → ℝ) : RS_integ f I α = PiecewiseConstantWith.RS_integ f P α := by
  have h' : PiecewiseConstantOn f I := by use P
  simp [RS_integ, h']; exact PiecewiseConstantWith.RS_integ_eq h'.choose_spec h α

/-- {name}`α_length` non-negative when α monotone -/
theorem α_length_nonneg_of_monotone {α:ℝ → ℝ}  (hα: Monotone α) (I: BoundedInterval):
  0 ≤ α[I]ₗ := by
  -- [Exercise solution]
  cases I with
  | Icc a b =>
    simp only [α_length]
    split_ifs with hab
    · rcases eq_or_lt_of_le hab with rfl | hlt
      · have := jump_of_monotone a hα
        simp only [jump] at this
        exact this
      · have h1 := jump_of_monotone a hα
        have h2 := right_lim_le_left_lim_of_monotone hlt hα
        have h3 := jump_of_monotone b hα
        simp only [jump] at h1 h3
        linarith
    · exact le_rfl
  | Ico a b =>
    simp only [α_length]
    split_ifs with hab
    · rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have h1 := jump_of_monotone a hα
        have h2 := right_lim_le_left_lim_of_monotone hlt hα
        simp only [jump] at h1
        linarith
    · exact le_rfl
  | Ioc a b =>
    simp only [α_length]
    split_ifs with hab
    · rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have h2 := right_lim_le_left_lim_of_monotone hlt hα
        have h3 := jump_of_monotone b hα
        simp only [jump] at h3
        linarith
    · exact le_rfl
  | Ioo a b =>
    simp only [α_length]
    split_ifs with hab
    · have h2 := right_lim_le_left_lim_of_monotone hab hα
      linarith
    · exact le_rfl

/-- Analogue of Theorem 11.2.16 (a) (Laws of integration) / Exercise 11.8.3 -/
theorem PiecewiseConstantOn.RS_integ_add {f g: ℝ → ℝ} {I: BoundedInterval}
  (hf: PiecewiseConstantOn f I) (hg: PiecewiseConstantOn g I) {α:ℝ → ℝ} (hα: Monotone α):
  RS_integ (f + g) I α = RS_integ f I α + RS_integ g I α := by
  -- [Exercise solution]
  have _ := hα
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  set R := P ⊔ Q
  have hPR : PiecewiseConstantWith f R :=
    PiecewiseConstantWith.mono (BoundedInterval.le_max P Q).1 hP
  have hQR : PiecewiseConstantWith g R :=
    PiecewiseConstantWith.mono (BoundedInterval.le_max P Q).2 hQ
  have hfgR : PiecewiseConstantWith (f + g) R := by
    intro J hJ
    obtain ⟨c₁, hc₁⟩ := hPR J hJ
    obtain ⟨c₂, hc₂⟩ := hQR J hJ
    apply ConstantOn.of_const (c := c₁ + c₂)
    intro x hx
    have hfx : f x = c₁ := hc₁ ⟨x, hx⟩
    have hgx : g x = c₂ := hc₂ ⟨x, hx⟩
    change f x + g x = c₁ + c₂
    rw [hfx, hgx]
  rw [RS_integ_def hfgR α, RS_integ_def hPR α, RS_integ_def hQR α]
  simp only [PiecewiseConstantWith.RS_integ]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro J hJ
  by_cases hne : (J : Set ℝ).Nonempty
  · have hc : constant_value_on (f + g) (J : Set ℝ) =
        constant_value_on f (J : Set ℝ) + constant_value_on g (J : Set ℝ) := by
      apply ConstantOn.const_eq hne
      intro x hx
      change f x + g x = _
      rw [(hPR J hJ).eq hx, (hQR J hJ).eq hx]
    rw [hc, add_mul]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [α_length_of_empty α hne]
    ring

/-- Analogue of Theorem 11.2.16 (b) (Laws of integration) / Exercise 11.8.3 -/
theorem PiecewiseConstantOn.RS_integ_smul {f: ℝ → ℝ} {I: BoundedInterval} (c:ℝ)
  (hf: PiecewiseConstantOn f I) {α:ℝ → ℝ} (hα: Monotone α) :
  RS_integ (c • f) I α = c * RS_integ f I α
   := by
  -- [Exercise solution]
  have _ := hα
  obtain ⟨P, hP⟩ := hf
  have hcfP : PiecewiseConstantWith (c • f) P := by
    intro J hJ
    obtain ⟨d, hd⟩ := hP J hJ
    apply ConstantOn.of_const (c := c * d)
    intro x hx
    have hfx : f x = d := hd ⟨x, hx⟩
    change c * f x = c * d
    rw [hfx]
  rw [RS_integ_def hcfP α, RS_integ_def hP α]
  simp only [PiecewiseConstantWith.RS_integ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  by_cases hne : (J : Set ℝ).Nonempty
  · have hc : constant_value_on (c • f) (J : Set ℝ) = c * constant_value_on f (J : Set ℝ) := by
      apply ConstantOn.const_eq hne
      intro x hx
      change c * f x = _
      rw [(hP J hJ).eq hx]
    rw [hc, mul_assoc]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [α_length_of_empty α hne]
    ring

/-- Theorem 11.8.8 (c) (Laws of RS integration) / Exercise 11.8.3 -/
theorem PiecewiseConstantOn.RS_integ_sub {f g: ℝ → ℝ} {I: BoundedInterval}
  {α:ℝ → ℝ} (hα: Monotone α)
  (hf: PiecewiseConstantOn f I) (hg: PiecewiseConstantOn g I) :
  RS_integ (f - g) I α = RS_integ f I α - RS_integ g I α := by
  -- [Exercise solution]
  rw [sub_eq_add_neg]
  have hneg : -g = (-1 : ℝ) • g := by ext x; simp
  have hng : PiecewiseConstantOn (-g) I := by
    rw [hneg]
    exact hg.smul (-1)
  rw [RS_integ_add hf hng hα, hneg, RS_integ_smul (-1) hg hα]
  ring

/-- Theorem 11.8.8 (d) (Laws of RS integration) / Exercise 11.8.3 -/
theorem PiecewiseConstantOn.RS_integ_of_nonneg {f: ℝ → ℝ} {I: BoundedInterval}
  {α:ℝ → ℝ} (hα: Monotone α)
  (h: ∀ x ∈ I, 0 ≤ f x) (hf: PiecewiseConstantOn f I) :
  0 ≤ RS_integ f I α := by
  -- [Exercise solution]
  obtain ⟨P, hP⟩ := hf
  rw [RS_integ_def hP α]
  apply Finset.sum_nonneg
  intro J hJ
  by_cases hne : (J : Set ℝ).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hfx : constant_value_on f (J : Set ℝ) = f x := ((hP J hJ).eq hx).symm
    rw [hfx]
    have hxI : x ∈ I := P.contains J hJ x hx
    exact mul_nonneg (h x hxI) (α_length_nonneg_of_monotone hα J)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [α_length_of_empty α hne, mul_zero]

/-- Theorem 11.8.8 (e) (Laws of RS integration) / Exercise 11.8.3 -/
theorem PiecewiseConstantOn.RS_integ_mono {f g: ℝ → ℝ} {I: BoundedInterval}
  {α:ℝ → ℝ} (hα: Monotone α)
  (h: ∀ x ∈ I, f x ≤ g x) (hf: PiecewiseConstantOn f I) (hg: PiecewiseConstantOn g I) :
  RS_integ f I α ≤ RS_integ g I α := by
  -- [Exercise solution]
  have hsub : PiecewiseConstantOn (g - f) I := hg.sub hf
  have hnonneg : 0 ≤ RS_integ (g - f) I α := by
    apply RS_integ_of_nonneg hα _ hsub
    intro x hx
    simp only [Pi.sub_apply, sub_nonneg]
    exact h x hx
  rw [RS_integ_sub hα hg hf] at hnonneg
  linarith

/-- Theorem 11.8.8 (f) (Laws of RS integration) / Exercise 11.8.3 -/
theorem PiecewiseConstantOn.RS_integ_const (c: ℝ) (I: BoundedInterval) {α:ℝ → ℝ} (hα: Monotone α) :
  RS_integ (fun _ ↦ c) I α = c * α[I]ₗ := by
  -- [Exercise solution]
  have _ := hα
  have hP : PiecewiseConstantWith (fun _ : ℝ ↦ c) (⊥ : Partition I) := by
    intro J hJ
    simp only [Partition.mem_def, Partition.intervals_of_bot, Finset.mem_singleton] at hJ
    rw [hJ]
    exact ConstantOn.of_const' c (I : Set ℝ)
  rw [RS_integ_def hP α]
  simp only [PiecewiseConstantWith.RS_integ, Partition.intervals_of_bot, Finset.sum_singleton]
  by_cases hne : (I : Set ℝ).Nonempty
  · rw [ConstantOn.const_eq hne (fun _ _ ↦ rfl)]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [α_length_of_empty α hne, mul_zero, mul_zero]

/-- Theorem 11.8.8 (f') (Laws of RS integration) / Exercise 11.8.3 -/
theorem PiecewiseConstantOn.RS_integ_const' {f:ℝ → ℝ} {I: BoundedInterval}
  {α:ℝ → ℝ} (hα: Monotone α) (h: ConstantOn f I) :
  RS_integ f I α = (constant_value_on f I) * α[I]ₗ := by
  -- [Exercise solution]
  have _ := hα
  have hP : PiecewiseConstantWith f (⊥ : Partition I) := by
    intro J hJ
    simp only [Partition.mem_def, Partition.intervals_of_bot, Finset.mem_singleton] at hJ
    rw [hJ]
    exact h
  rw [RS_integ_def hP α]
  simp only [PiecewiseConstantWith.RS_integ, Partition.intervals_of_bot, Finset.sum_singleton]

private lemma extend_partition_exists {I J : BoundedInterval} (hIJ : I ⊆ J)
  (hIne : (I : Set ℝ).Nonempty) (P : Partition I) :
  ∃ L R : BoundedInterval,
    (L : Set ℝ) = {x ∈ (J : Set ℝ) | x < I.a ∨ (x = I.a ∧ x ∉ I)} ∧
    (R : Set ℝ) = {x ∈ (J : Set ℝ) | I.b < x ∨ (x = I.b ∧ x ∉ I)} ∧
    ∃ Q : Partition J, Q.intervals = insert L (insert R P.intervals) := by
  have hL_ord : Bornology.IsBounded {x ∈ (J : Set ℝ) | x < I.a ∨ (x = I.a ∧ x ∉ I)} ∧
      ({x ∈ (J : Set ℝ) | x < I.a ∨ (x = I.a ∧ x ∉ I)} : Set ℝ).OrdConnected := by
    constructor
    · exact (Bornology.IsBounded.of_boundedInterval J).subset (fun _ hx ↦ hx.1)
    · rw [Set.ordConnected_def]
      intro x hx y hy z hz
      have hJ_ord : (J : Set ℝ).OrdConnected :=
        ((BoundedInterval.ordConnected_iff _).mpr ⟨J, rfl⟩).2
      refine ⟨hJ_ord.out hx.1 hy.1 hz, ?_⟩
      rcases hy.2 with hya | ⟨hya, hyI⟩
      · left; exact lt_of_le_of_lt hz.2 hya
      · rcases lt_or_eq_of_le hz.2 with hzy | rfl
        · left; linarith
        · right; exact ⟨hya, hyI⟩
  obtain ⟨L, hL⟩ := (BoundedInterval.ordConnected_iff _).mp hL_ord
  have hR_ord : Bornology.IsBounded {x ∈ (J : Set ℝ) | I.b < x ∨ (x = I.b ∧ x ∉ I)} ∧
      ({x ∈ (J : Set ℝ) | I.b < x ∨ (x = I.b ∧ x ∉ I)} : Set ℝ).OrdConnected := by
    constructor
    · exact (Bornology.IsBounded.of_boundedInterval J).subset (fun _ hx ↦ hx.1)
    · rw [Set.ordConnected_def]
      intro x hx y hy z hz
      have hJ_ord : (J : Set ℝ).OrdConnected :=
        ((BoundedInterval.ordConnected_iff _).mpr ⟨J, rfl⟩).2
      refine ⟨hJ_ord.out hx.1 hy.1 hz, ?_⟩
      rcases hx.2 with hxb | ⟨hxb, hxI⟩
      · left; exact lt_of_lt_of_le hxb hz.1
      · rcases lt_or_eq_of_le hz.1 with hxz | rfl
        · left; linarith
        · right; exact ⟨hxb, hxI⟩
  obtain ⟨R, hR⟩ := (BoundedInterval.ordConnected_iff _).mp hR_ord
  have hLI_disj : ∀ x, x ∈ L → x ∉ I := by
    intro x hxL hxI
    rw [BoundedInterval.mem_iff, ← hL] at hxL
    have hcc := I.subset_Icc x hxI
    simp only [mem_iff, set_Icc, Set.mem_Icc] at hcc
    rcases hxL.2 with hxa | ⟨_, hnx⟩
    · linarith
    · exact hnx hxI
  have hRI_disj : ∀ x, x ∈ R → x ∉ I := by
    intro x hxR hxI
    rw [BoundedInterval.mem_iff, ← hR] at hxR
    have hcc := I.subset_Icc x hxI
    simp only [mem_iff, set_Icc, Set.mem_Icc] at hcc
    rcases hxR.2 with hxb | ⟨_, hnx⟩
    · linarith
    · exact hnx hxI
  have hLR_disj : ∀ x, x ∈ L → x ∉ R := by
    intro x hxL hxR
    rw [BoundedInterval.mem_iff, ← hL] at hxL
    rw [BoundedInterval.mem_iff, ← hR] at hxR
    obtain ⟨w, hw⟩ := hIne
    have hwcc := I.subset_Icc w hw
    simp only [mem_iff, set_Icc, Set.mem_Icc] at hwcc
    rcases hxL.2 with hxa | ⟨rfl, hnxI⟩ <;> rcases hxR.2 with hxb | ⟨hxb, hnxI'⟩
    · linarith
    · linarith
    · linarith
    · have hw_eq : w = I.a := by linarith
      subst hw_eq
      exact hnxI hw
  refine ⟨L, R, hL.symm, hR.symm, ?_⟩
  refine ⟨Partition.mk (insert L (insert R P.intervals)) ?_ ?_, rfl⟩
  · intro x hxJ
    by_cases hxI : x ∈ I
    · obtain ⟨K, ⟨hKP, hxK⟩, huniq⟩ := P.exists_unique x hxI
      refine ⟨K, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hKP), hxK⟩, ?_⟩
      intro K' ⟨hK', hxK'⟩
      simp only [Finset.mem_insert] at hK'
      rcases hK' with rfl | rfl | hK'P
      · exact False.elim (hLI_disj x hxK' hxI)
      · exact False.elim (hRI_disj x hxK' hxI)
      · exact huniq K' ⟨hK'P, hxK'⟩
    · have h_or : x ∈ L ∨ x ∈ R := by
        rcases lt_trichotomy x I.a with hlt | rfl | hgt
        · left; rw [mem_iff, ← hL]; exact ⟨hxJ, Or.inl hlt⟩
        · left; rw [mem_iff, ← hL]; exact ⟨hxJ, Or.inr ⟨rfl, hxI⟩⟩
        · rcases lt_trichotomy x I.b with hltb | rfl | hgtb
          · exact False.elim (hxI (I.Ioo_subset x (by simp [mem_iff, hgt, hltb])))
          · right; rw [mem_iff, ← hR]; exact ⟨hxJ, Or.inr ⟨rfl, hxI⟩⟩
          · right; rw [mem_iff, ← hR]; exact ⟨hxJ, Or.inl hgtb⟩
      rcases h_or with hxL | hxR
      · refine ⟨L, ⟨Finset.mem_insert_self L _, hxL⟩, ?_⟩
        intro K' ⟨hK', hxK'⟩
        simp only [Finset.mem_insert] at hK'
        rcases hK' with rfl | rfl | hK'P
        · rfl
        · exact False.elim (hLR_disj x hxL hxK')
        · exact False.elim (hLI_disj x hxL (P.contains K' hK'P x hxK'))
      · refine ⟨R, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self R _), hxR⟩, ?_⟩
        intro K' ⟨hK', hxK'⟩
        simp only [Finset.mem_insert] at hK'
        rcases hK' with rfl | rfl | hK'P
        · exact False.elim (hLR_disj x hxK' hxR)
        · rfl
        · exact False.elim (hRI_disj x hxR (P.contains K' hK'P x hxK'))
  · intro K hK x hxK
    simp only [Finset.mem_insert] at hK
    rcases hK with rfl | rfl | hKP
    · rw [mem_iff, ← hL] at hxK; exact hxK.1
    · rw [mem_iff, ← hR] at hxK; exact hxK.1
    · exact hIJ x (P.contains K hKP x hxK)

open Classical in
/-- Theorem 11.8.8 (g) (Laws of RS integration) / Exercise 11.8.3 -/
theorem PiecewiseConstantOn.RS_of_extend {I J: BoundedInterval} (hIJ: I ⊆ J)
  {f: ℝ → ℝ} (h: PiecewiseConstantOn f I) {α:ℝ → ℝ} (hα: Monotone α):
  PiecewiseConstantOn (fun x ↦ if x ∈ I then f x else 0) J := by
  -- [Exercise solution]
  have _ := hα
  by_cases hIne : (I : Set ℝ).Nonempty
  · obtain ⟨P, hP⟩ := h
    obtain ⟨L, R, hL, hR, Q, hQ⟩ := extend_partition_exists hIJ hIne P
    refine ⟨Q, ?_⟩
    intro K hK
    rw [Partition.mem_def, hQ] at hK
    simp only [Finset.mem_insert] at hK
    rcases hK with rfl | rfl | hKP
    · apply ConstantOn.of_const (c := 0)
      intro x hx
      have hxI : x ∉ I := by
        intro hxI
        rw [hL] at hx
        have hcc := I.subset_Icc x hxI
        simp only [mem_iff, set_Icc, Set.mem_Icc] at hcc
        rcases hx.2 with hxa | ⟨_, hnx⟩
        · linarith
        · exact hnx hxI
      simp [hxI]
    · apply ConstantOn.of_const (c := 0)
      intro x hx
      have hxI : x ∉ I := by
        intro hxI
        rw [hR] at hx
        have hcc := I.subset_Icc x hxI
        simp only [mem_iff, set_Icc, Set.mem_Icc] at hcc
        rcases hx.2 with hxb | ⟨_, hnx⟩
        · linarith
        · exact hnx hxI
      simp [hxI]
    · obtain ⟨c, hc⟩ := hP K hKP
      apply ConstantOn.of_const (c := c)
      intro x hx
      have hxI : x ∈ I := P.contains K hKP x hx
      simp [hxI]
      exact hc ⟨x, hx⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hIne
    have hconst : ConstantOn (fun x ↦ if x ∈ I then f x else 0) (J : Set ℝ) := by
      apply ConstantOn.of_const (c := 0)
      intro x _
      have hxI : x ∉ I := by
        intro hxI
        change x ∈ (I : Set ℝ) at hxI
        rw [hIne] at hxI
        exact hxI
      simp [hxI]
    exact hconst.piecewiseConstantOn

open Classical in
/-- Theorem 11.8.8 (g') (Laws of RS integration) / Exercise 11.8.3 -/
theorem PiecewiseConstantOn.RS_integ_of_extend {I J: BoundedInterval} (hIJ: I ⊆ J)
  {f: ℝ → ℝ} (h: PiecewiseConstantOn f I) {α:ℝ → ℝ} (hα: Monotone α):
  RS_integ (fun x ↦ if x ∈ I then f x else 0) J α = RS_integ f I α := by
  -- [Exercise solution]
  have _ := hα
  set F : ℝ → ℝ := fun x ↦ if x ∈ I then f x else 0
  by_cases hIne : (I : Set ℝ).Nonempty
  · obtain ⟨P, hP⟩ := h
    obtain ⟨L, R, hL, hR, Q, hQ⟩ := extend_partition_exists hIJ hIne P
    have hFQ : PiecewiseConstantWith F Q := by
      intro K hK
      rw [Partition.mem_def, hQ] at hK
      simp only [Finset.mem_insert] at hK
      rcases hK with rfl | rfl | hKP
      · apply ConstantOn.of_const (c := 0)
        intro x hx
        have hxI : x ∉ I := by
          intro hxI; rw [hL] at hx
          have hcc := I.subset_Icc x hxI
          simp only [mem_iff, set_Icc, Set.mem_Icc] at hcc
          rcases hx.2 with hxa | ⟨_, hnx⟩
          · linarith
          · exact hnx hxI
        simp [F, hxI]
      · apply ConstantOn.of_const (c := 0)
        intro x hx
        have hxI : x ∉ I := by
          intro hxI; rw [hR] at hx
          have hcc := I.subset_Icc x hxI
          simp only [mem_iff, set_Icc, Set.mem_Icc] at hcc
          rcases hx.2 with hxb | ⟨_, hnx⟩
          · linarith
          · exact hnx hxI
        simp [F, hxI]
      · obtain ⟨c, hc⟩ := hP K hKP
        apply ConstantOn.of_const (c := c)
        intro x hx
        have hxI : x ∈ I := P.contains K hKP x hx
        simp [F, hxI]
        exact hc ⟨x, hx⟩
    rw [RS_integ_def hFQ α, RS_integ_def hP α]
    simp only [PiecewiseConstantWith.RS_integ]
    have hsub : P.intervals ⊆ Q.intervals := by
      rw [hQ]
      intro K hK
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hK)
    rw [← Finset.sum_sdiff hsub]
    have h_diff_zero : ∑ K ∈ Q.intervals \ P.intervals, constant_value_on F (K : Set ℝ) * α[K]ₗ = 0 := by
      apply Finset.sum_eq_zero
      intro K hK
      rw [Finset.mem_sdiff] at hK
      have hKQ : K ∈ Q.intervals := hK.1
      have hKP : K ∉ P.intervals := hK.2
      rw [hQ] at hKQ
      simp only [Finset.mem_insert] at hKQ
      rcases hKQ with rfl | rfl | hKP'
      · by_cases hne : (K : Set ℝ).Nonempty
        · have hc : constant_value_on F (K : Set ℝ) = 0 := by
            apply ConstantOn.const_eq hne
            intro x hx
            have hxI : x ∉ I := by
              intro hxI; rw [hL] at hx
              have hcc := I.subset_Icc x hxI
              simp only [mem_iff, set_Icc, Set.mem_Icc] at hcc
              rcases hx.2 with hxa | ⟨_, hnx⟩
              · linarith
              · exact hnx hxI
            simp [F, hxI]
          rw [hc, zero_mul]
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          rw [α_length_of_empty α hne, mul_zero]
      · by_cases hne : (K : Set ℝ).Nonempty
        · have hc : constant_value_on F (K : Set ℝ) = 0 := by
            apply ConstantOn.const_eq hne
            intro x hx
            have hxI : x ∉ I := by
              intro hxI; rw [hR] at hx
              have hcc := I.subset_Icc x hxI
              simp only [mem_iff, set_Icc, Set.mem_Icc] at hcc
              rcases hx.2 with hxb | ⟨_, hnx⟩
              · linarith
              · exact hnx hxI
            simp [F, hxI]
          rw [hc, zero_mul]
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          rw [α_length_of_empty α hne, mul_zero]
      · exact False.elim (hKP hKP')
    rw [h_diff_zero, zero_add]
    apply Finset.sum_congr rfl
    intro K hK
    congr 1
    apply constant_value_on_congr
    intro x hx
    simp [F, P.contains K hK x hx]
  · rw [Set.not_nonempty_iff_eq_empty] at hIne
    have hF_zero : PiecewiseConstantWith F (⊥ : Partition J) := by
      intro K hK
      simp only [Partition.mem_def, Partition.intervals_of_bot, Finset.mem_singleton] at hK
      subst hK
      apply ConstantOn.of_const (c := 0)
      intro x _
      have hxI : x ∉ I := by
        intro hxI
        change x ∈ (I : Set ℝ) at hxI
        rw [hIne] at hxI
        exact hxI
      simp [F, hxI]
    rw [RS_integ_def hF_zero α]
    simp only [PiecewiseConstantWith.RS_integ, Partition.intervals_of_bot, Finset.sum_singleton]
    have hFJ_zero : constant_value_on F (J : Set ℝ) * α[J]ₗ = 0 := by
      by_cases hJne : (J : Set ℝ).Nonempty
      · have hc : constant_value_on F (J : Set ℝ) = 0 := by
          apply ConstantOn.const_eq hJne
          intro x _
          have hxI : x ∉ I := by
            intro hxI
            change x ∈ (I : Set ℝ) at hxI
            rw [hIne] at hxI
            exact hxI
          simp [F, hxI]
        rw [hc, zero_mul]
      · rw [Set.not_nonempty_iff_eq_empty] at hJne
        rw [α_length_of_empty α hJne, mul_zero]
    rw [hFJ_zero]
    obtain ⟨P, hP⟩ := h
    rw [RS_integ_def hP α]
    symm
    apply Finset.sum_eq_zero
    intro K hK
    have hK_empty : (K : Set ℝ) = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hxI : x ∈ (I : Set ℝ) := P.contains K hK x hx
      rw [hIne] at hxI
      exact hxI
    rw [α_length_of_empty α hK_empty, mul_zero]

/-- Theorem 11.8.8 (h) (Laws of RS integration) / Exercise 11.8.3 -/
theorem PiecewiseConstantOn.RS_integ_of_join {I J K: BoundedInterval} (hIJK: K.joins' I J)
  {f: ℝ → ℝ} (h: PiecewiseConstantOn f K) {α:ℝ → ℝ} (hα: Monotone α):
  RS_integ f K α = RS_integ f I α + RS_integ f J α := by
  -- [Exercise solution]
  classical
  have _ := hα
  obtain ⟨P, hP⟩ := h
  have hIK : I ⊆ K := by
    intro x hx
    rw [BoundedInterval.mem_iff, hIJK.1.2.1]
    exact Or.inl hx
  have hJK : J ⊆ K := by
    intro x hx
    rw [BoundedInterval.mem_iff, hIJK.1.2.1]
    exact Or.inr hx
  let P_I : Partition I := {
    intervals := P.intervals.image (fun M ↦ M ∩ I)
    exists_unique := fun x hxI ↦ by
      obtain ⟨M, ⟨hMP, hxM⟩, huniq⟩ := P.exists_unique x (hIK x hxI)
      refine ⟨M ∩ I, ⟨Finset.mem_image.mpr ⟨M, hMP, rfl⟩,
        (BoundedInterval.mem_inter M I x).mpr ⟨hxM, hxI⟩⟩, ?_⟩
      intro N ⟨hN, hxN⟩
      obtain ⟨M', hM'P, rfl⟩ := Finset.mem_image.mp hN
      have hxM' : x ∈ M' := ((BoundedInterval.mem_inter M' I x).mp hxN).1
      rw [huniq M' ⟨hM'P, hxM'⟩]
    contains := fun N hN x hxN ↦ by
      obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hN
      exact ((BoundedInterval.mem_inter M I x).mp hxN).2
  }
  let P_J : Partition J := {
    intervals := P.intervals.image (fun M ↦ M ∩ J)
    exists_unique := fun x hxJ ↦ by
      obtain ⟨M, ⟨hMP, hxM⟩, huniq⟩ := P.exists_unique x (hJK x hxJ)
      refine ⟨M ∩ J, ⟨Finset.mem_image.mpr ⟨M, hMP, rfl⟩,
        (BoundedInterval.mem_inter M J x).mpr ⟨hxM, hxJ⟩⟩, ?_⟩
      intro N ⟨hN, hxN⟩
      obtain ⟨M', hM'P, rfl⟩ := Finset.mem_image.mp hN
      have hxM' : x ∈ M' := ((BoundedInterval.mem_inter M' J x).mp hxN).1
      rw [huniq M' ⟨hM'P, hxM'⟩]
    contains := fun N hN x hxN ↦ by
      obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hN
      exact ((BoundedInterval.mem_inter M J x).mp hxN).2
  }
  have hPI : PiecewiseConstantWith f P_I := by
    intro N hN
    obtain ⟨M, hMP, rfl⟩ := Finset.mem_image.mp hN
    obtain ⟨c, hc⟩ := hP M hMP
    apply ConstantOn.of_const (c := c)
    intro x hx
    exact hc ⟨x, ((BoundedInterval.mem_inter M I x).mp hx).1⟩
  have hPJ : PiecewiseConstantWith f P_J := by
    intro N hN
    obtain ⟨M, hMP, rfl⟩ := Finset.mem_image.mp hN
    obtain ⟨c, hc⟩ := hP M hMP
    apply ConstantOn.of_const (c := c)
    intro x hx
    exact hc ⟨x, ((BoundedInterval.mem_inter M J x).mp hx).1⟩
  set P_I' := P_I.remove_empty
  set P_J' := P_J.remove_empty
  have hPI' : PiecewiseConstantWith f P_I' := by
    intro N hN
    have hN' : N ∈ P_I.intervals := (Finset.mem_filter.mp hN).1
    exact hPI N hN'
  have hPJ' : PiecewiseConstantWith f P_J' := by
    intro N hN
    have hN' : N ∈ P_J.intervals := (Finset.mem_filter.mp hN).1
    exact hPJ N hN'
  set Q : Partition K := P_I'.join P_J' hIJK.1
  have hQ : PiecewiseConstantWith f Q := by
    intro N hN
    simp only [Q, Partition.mem_def, Finset.mem_union] at hN
    rcases hN with hN | hN
    · exact hPI' N hN
    · exact hPJ' N hN
  have hdisj : Disjoint P_I'.intervals P_J'.intervals := by
    rw [Finset.disjoint_left]
    intro N hNI hNJ
    have hNI_ne : (N : Set ℝ).Nonempty := (Finset.mem_filter.mp hNI).2
    obtain ⟨x, hx⟩ := hNI_ne
    have hxI : x ∈ (I : Set ℝ) := P_I'.contains N hNI x hx
    have hxJ : x ∈ (J : Set ℝ) := P_J'.contains N hNJ x hx
    have hmem : x ∈ (I : Set ℝ) ∩ (J : Set ℝ) := ⟨hxI, hxJ⟩
    rw [hIJK.1.1] at hmem
    exact hmem
  rw [RS_integ_def hQ α, RS_integ_def hPI' α, RS_integ_def hPJ' α]
  simp only [PiecewiseConstantWith.RS_integ, Q]
  exact Finset.sum_union hdisj

/-- Analogue of Definition 11.3.2 (Upper and lower Riemann integrals ). -/
noncomputable abbrev upper_RS_integral (f:ℝ → ℝ) (I: BoundedInterval) (α: ℝ → ℝ): ℝ :=
  sInf ((PiecewiseConstantOn.RS_integ · I α) '' {g | MajorizesOn g f I ∧ PiecewiseConstantOn g I})

noncomputable abbrev lower_RS_integral (f:ℝ → ℝ) (I: BoundedInterval) (α: ℝ → ℝ): ℝ :=
  sSup ((PiecewiseConstantOn.RS_integ · I α) '' {g | MinorizesOn g f I ∧ PiecewiseConstantOn g I})

lemma RS_integral_bound_upper_of_bounded {f:ℝ → ℝ} {M:ℝ} {I: BoundedInterval}
  (h: ∀ x ∈ (I:Set ℝ), |f x| ≤ M) {α:ℝ → ℝ} (hα:Monotone α)
  : M * α[I]ₗ ∈ (PiecewiseConstantOn.RS_integ · I α) '' {g | MajorizesOn g f I ∧ PiecewiseConstantOn g I} := by
  simp; refine ⟨ fun _ ↦ M, ⟨ ⟨ ?_, ?_ ⟩, PiecewiseConstantOn.RS_integ_const M I hα ⟩ ⟩
  . grind [abs_le']
  exact (ConstantOn.of_const (c := M) (by simp)).piecewiseConstantOn


lemma RS_integral_bound_lower_of_bounded {f:ℝ → ℝ} {M:ℝ} {I: BoundedInterval} (h: ∀ x ∈ (I:Set ℝ), |f x| ≤ M) {α:ℝ → ℝ} (hα:Monotone α)
  : -M * α[I]ₗ ∈ (PiecewiseConstantOn.RS_integ · I α) '' {g | MinorizesOn g f I ∧ PiecewiseConstantOn g I} := by
  simp; refine ⟨ fun _ ↦ -M, ⟨ ⟨ ?_, ?_ ⟩, by convert PiecewiseConstantOn.RS_integ_const _ _ hα using 1; simp ⟩ ⟩
  . grind [abs_le']
  exact (ConstantOn.of_const (c := -M) (by simp)).piecewiseConstantOn


lemma RS_integral_bound_upper_nonempty {f:ℝ → ℝ} {I: BoundedInterval} (h: BddOn f I)
  {α:ℝ → ℝ} (hα: Monotone α) :
  ((PiecewiseConstantOn.RS_integ · I α) '' {g | MajorizesOn g f I ∧ PiecewiseConstantOn g I}).Nonempty := by
  obtain ⟨M, h⟩ := h; exact Set.nonempty_of_mem (RS_integral_bound_upper_of_bounded h hα)

lemma RS_integral_bound_lower_nonempty {f:ℝ → ℝ} {I: BoundedInterval} (h: BddOn f I)
  {α:ℝ → ℝ} (hα: Monotone α) :
  ((PiecewiseConstantOn.RS_integ · I α) '' {g | MinorizesOn g f I ∧ PiecewiseConstantOn g I}).Nonempty := by
  obtain ⟨M, h⟩ := h; exact Set.nonempty_of_mem (RS_integral_bound_lower_of_bounded h hα)

lemma RS_integral_bound_lower_le_upper {f:ℝ → ℝ} {I: BoundedInterval} {a b:ℝ}
  {α:ℝ → ℝ} (hα: Monotone α)
  (ha: a ∈ (PiecewiseConstantOn.RS_integ · I α) '' {g | MajorizesOn g f I ∧ PiecewiseConstantOn g I})
  (hb: b ∈ (PiecewiseConstantOn.RS_integ · I α) '' {g | MinorizesOn g f I ∧ PiecewiseConstantOn g I})
  : b ≤ a:= by
    have ⟨ g, ⟨ ⟨ hmaj, hgp⟩, hgi ⟩ ⟩ := ha
    have ⟨ h, ⟨ ⟨ hmin, hhp⟩, hhi ⟩ ⟩ := hb
    rw [←hgi, ←hhi]; apply hhp.RS_integ_mono hα _ hgp; intro _ hx; linarith [hmin _ hx, hmaj _ hx]

lemma RS_integral_bound_below {f:ℝ → ℝ} {I: BoundedInterval} (h: BddOn f I)
  {α:ℝ → ℝ} (hα: Monotone α) :
  BddBelow ((PiecewiseConstantOn.RS_integ · I α) ''
    {g | MajorizesOn g f I ∧ PiecewiseConstantOn g I}) := by
    rw [bddBelow_def]; use (RS_integral_bound_lower_nonempty h hα).some
    intro a ha; exact RS_integral_bound_lower_le_upper hα ha (RS_integral_bound_lower_nonempty h hα).some_mem

lemma RS_integral_bound_above {f:ℝ → ℝ} {I: BoundedInterval} (h: BddOn f I)
  {α:ℝ → ℝ} (hα: Monotone α):
  BddAbove ((PiecewiseConstantOn.RS_integ · I α) ''
    {g | MinorizesOn g f I ∧ PiecewiseConstantOn g I}) := by
    rw [bddAbove_def]; use (RS_integral_bound_upper_nonempty h hα).some
    intro b hb; exact RS_integral_bound_lower_le_upper hα (RS_integral_bound_upper_nonempty h hα).some_mem hb

lemma le_lower_RS_integral {f:ℝ → ℝ} {I: BoundedInterval} {M:ℝ} (h: ∀ x ∈ (I:Set ℝ), |f x| ≤ M)
  {α:ℝ → ℝ} (hα: Monotone α) :
  -M * α[I]ₗ ≤ lower_RS_integral f I α :=
  le_csSup (RS_integral_bound_above (BddOn.of_bounded h) hα) (RS_integral_bound_lower_of_bounded h hα)

lemma lower_RS_integral_le_upper {f:ℝ → ℝ} {I: BoundedInterval} (h: BddOn f I)
  {α:ℝ → ℝ} (hα: Monotone α) :
  lower_RS_integral f I α ≤ upper_RS_integral f I α := by
  apply csSup_le (RS_integral_bound_lower_nonempty h hα)
  intros
  apply le_csInf (RS_integral_bound_upper_nonempty h hα)
  intros; solve_by_elim [RS_integral_bound_lower_le_upper]

lemma RS_upper_integral_le {f:ℝ → ℝ} {I: BoundedInterval} {M:ℝ} (h: ∀ x ∈ (I:Set ℝ), |f x| ≤ M)
  {α:ℝ → ℝ} (hα: Monotone α) :
  upper_RS_integral f I α ≤ M * α[I]ₗ :=
  csInf_le (RS_integral_bound_below (.of_bounded h) hα) (RS_integral_bound_upper_of_bounded h hα)

lemma upper_RS_integral_le_integ {f g:ℝ → ℝ} {I: BoundedInterval} (hf: BddOn f I)
  (hfg: MajorizesOn g f I) (hg: PiecewiseConstantOn g I)
  {α:ℝ → ℝ} (hα: Monotone α) :
  upper_RS_integral f I α ≤ PiecewiseConstantOn.RS_integ g I α :=
  csInf_le (RS_integral_bound_below hf hα) ⟨ g, by simpa [hg] ⟩

lemma integ_le_lower_RS_integral {f h:ℝ → ℝ} {I: BoundedInterval} (hf: BddOn f I)
  (hfh: MinorizesOn h f I) (hg: PiecewiseConstantOn h I)
  {α:ℝ → ℝ} (hα: Monotone α) :
  PiecewiseConstantOn.RS_integ h I α ≤ lower_RS_integral f I α :=
  le_csSup (RS_integral_bound_above hf hα) ⟨ h, by simpa [hg] ⟩

lemma lt_of_gt_upper_RS_integral {f:ℝ → ℝ} {I: BoundedInterval} (hf: BddOn f I)
  {α: ℝ → ℝ} (hα: Monotone α) {X:ℝ} (hX: upper_RS_integral f I α < X ) :
  ∃ g, MajorizesOn g f I ∧ PiecewiseConstantOn g I ∧ PiecewiseConstantOn.RS_integ g I α < X := by
  have ⟨ Y, hY, hYX ⟩ := exists_lt_of_csInf_lt (RS_integral_bound_upper_nonempty hf hα) hX
  simp at hY; have ⟨ g, ⟨ hmaj, hgp ⟩, hgi ⟩ := hY; exact ⟨ g, hmaj, hgp, by rwa [hgi] ⟩

lemma gt_of_lt_lower_RS_integral {f:ℝ → ℝ} {I: BoundedInterval} (hf: BddOn f I)
  {α:ℝ → ℝ} (hα: Monotone α) {X:ℝ} (hX: X < lower_RS_integral f I α) :
  ∃ h, MinorizesOn h f I ∧ PiecewiseConstantOn h I ∧ X < PiecewiseConstantOn.RS_integ h I α := by
  have ⟨ Y, hY, hYX ⟩ := exists_lt_of_lt_csSup (RS_integral_bound_lower_nonempty hf hα) hX
  simp at hY; have ⟨ h, ⟨ hmin, hhp ⟩, hhi ⟩ := hY; exact ⟨ h, hmin, hhp, by rwa [hhi] ⟩

/-- Analogue of Definition 11.3.4 -/
noncomputable abbrev RS_integ (f:ℝ → ℝ) (I: BoundedInterval) (α:ℝ → ℝ) : ℝ := upper_RS_integral f I α

noncomputable abbrev RS_IntegrableOn (f:ℝ → ℝ) (I: BoundedInterval) (α: ℝ → ℝ) : Prop :=
  BddOn f I ∧ lower_RS_integral f I α = upper_RS_integral f I α

private theorem PiecewiseConstantOn.RS_integ_eq_integ (f:ℝ → ℝ) (I: BoundedInterval) :
  RS_integ f I (fun x ↦ x) = integ f I := by
  by_cases hf : PiecewiseConstantOn f I
  · obtain ⟨P, hP⟩ := hf
    rw [RS_integ_def hP, integ_def hP, PiecewiseConstantWith.RS_integ_eq_integ]
  · simp [RS_integ, integ, hf]

/-- Analogue of various components of Lemma 11.3.3 -/
theorem upper_RS_integral_eq_upper_integral (f:ℝ → ℝ) (I: BoundedInterval) :
  upper_RS_integral f I (fun x ↦ x) = upper_integral f I := by
  -- [Exercise solution]
  simp [upper_RS_integral, upper_integral, PiecewiseConstantOn.RS_integ_eq_integ]

theorem lower_RS_integral_eq_lower_integral (f:ℝ → ℝ) (I: BoundedInterval) :
  lower_RS_integral f I (fun x ↦ x) = lower_integral f I := by
  -- [Exercise solution]
  simp [lower_RS_integral, lower_integral, PiecewiseConstantOn.RS_integ_eq_integ]

theorem RS_integ_eq_integ (f:ℝ → ℝ) (I: BoundedInterval) :
  RS_integ f I (fun x ↦ x) = integ f I := by
  -- [Exercise solution]
  exact upper_RS_integral_eq_upper_integral f I

theorem RS_IntegrableOn_iff_IntegrableOn (f:ℝ → ℝ) (I: BoundedInterval) :
  RS_IntegrableOn f I (fun x ↦ x) ↔ IntegrableOn f I := by
  -- [Exercise solution]
  simp [RS_IntegrableOn, IntegrableOn, lower_RS_integral_eq_lower_integral,
    upper_RS_integral_eq_upper_integral]

/-- Exercise 11.8.4 -/
theorem RS_integ_of_uniform_cts {I: BoundedInterval} {f:ℝ → ℝ} (hf: UniformContinuousOn f I)
 {α:ℝ → ℝ} (hα: Monotone α):
  RS_IntegrableOn f I α := by
  -- [Exercise solution]
  classical
  have hfbound : BddOn f I := by
    rw [BddOn.iff']
    exact hf.of_bounded subset_rfl (Bornology.IsBounded.of_boundedInterval I)
  refine ⟨hfbound, ?_⟩
  by_cases hsing : |I|ₗ = 0
  · have hsub : Subsingleton (I : Set ℝ) := BoundedInterval.length_of_subsingleton.mpr hsing
    have hconst : ConstantOn f (I : Set ℝ) := ConstantOn.of_subsingleton
    have hpc : PiecewiseConstantOn f I := hconst.piecewiseConstantOn
    have h_upper := upper_RS_integral_le_integ hfbound (fun _ _ ↦ le_rfl) hpc hα
    have h_lower := integ_le_lower_RS_integral hfbound (fun _ _ ↦ le_rfl) hpc hα
    have h_le := lower_RS_integral_le_upper hfbound hα
    linarith
  simp [BoundedInterval.length] at hsing
  set a := I.a
  set b := I.b
  have hsing' : 0 < b - a := by linarith
  have h_eps : ∀ ε > 0, upper_RS_integral f I α - lower_RS_integral f I α ≤ ε * α[I]ₗ := by
    intro ε hε
    rw [UniformContinuousOn.iff] at hf
    obtain ⟨δ, hδ, hf⟩ := hf ε hε
    simp [Real.Close, Real.dist_eq] at hf
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    have hNpos : 0 < N := by
      have : 0 < (b - a) / δ := by positivity
      rify; order
    have hN' : (b - a) / N < δ := by rwa [div_lt_comm₀]; positivity
    have h_part : ∀ (n : ℕ) (_ : 0 < n) (J : BoundedInterval), J.a < J.b →
        ∃ P : Partition J, P.intervals.card = n ∧ ∀ K ∈ P.intervals, |K|ₗ = (J.b - J.a) / n := by
      intro n
      induction n with
      | zero => intro hn; omega
      | succ m ih =>
        intro _ J hJ
        by_cases hm : m = 0
        · subst hm
          use ⊥
          refine ⟨by simp, fun K hK ↦ ?_⟩
          simp at hK
          subst hK
          simp [BoundedInterval.length, le_of_lt hJ]
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
          set c := J.a + (J.b - J.a) / ((m : ℝ) + 1)
          have h_pos_denom : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hJc : J.a < c := by
            dsimp [c]
            have : 0 < (J.b - J.a) / ((m : ℝ) + 1) := div_pos (sub_pos.mpr hJ) h_pos_denom
            linarith
          have hcJ : c < J.b := by
            dsimp [c]
            have : (J.b - J.a) / ((m : ℝ) + 1) < J.b - J.a :=
              div_lt_self (sub_pos.mpr hJ) (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm_pos])
            linarith
          set L : BoundedInterval := match J with
            | Icc a _ => Ico a c
            | Ico a _ => Ico a c
            | Ioc a _ => Ioc a c
            | Ioo a _ => Ioo a c
          set R : BoundedInterval := match J with
            | Icc _ b => Icc c b
            | Ico _ b => Ico c b
            | Ioc _ b => Ioc c b
            | Ioo _ b => Ico c b
          have hjoin : J.joins L R := by
            cases J with
            | Icc _ _ => exact join_Ico_Icc (le_of_lt hJc) (le_of_lt hcJ)
            | Ico _ _ => exact join_Ico_Ico (le_of_lt hJc) (le_of_lt hcJ)
            | Ioc _ _ => exact join_Ioc_Ioc (le_of_lt hJc) (le_of_lt hcJ)
            | Ioo _ _ => exact join_Ioo_Ico hJc (le_of_lt hcJ)
          have hLa : L.a = J.a := by cases J <;> rfl
          have hLb : L.b = c := by cases J <;> rfl
          have hRa : R.a = c := by cases J <;> rfl
          have hRb : R.b = J.b := by cases J <;> rfl
          have hR : R.a < R.b := by rw [hRa, hRb]; exact hcJ
          have hR_len : (R.b - R.a) / m = (J.b - J.a) / ((m : ℝ) + 1) := by
            rw [hRa, hRb]; dsimp [c]; field_simp; ring
          have hL_len : |L|ₗ = (J.b - J.a) / ((m : ℝ) + 1) := by
            simp only [BoundedInterval.length, hLa, hLb]
            rw [max_eq_left (sub_nonneg.mpr (le_of_lt hJc))]
            dsimp [c]; ring
          obtain ⟨Q, hQcard, hQlen⟩ := ih hm_pos R hR
          refine ⟨(⊥ : Partition L).join Q hjoin, ?_, ?_⟩
          · have hL_notin : L ∉ Q.intervals := by
              intro hLQ
              have hmid_L : (L.a + L.b) / 2 ∈ L := by
                apply L.Ioo_subset
                simp only [mem_iff, set_Ioo, Set.mem_Ioo]
                rw [hLa, hLb]; constructor <;> linarith
              have hmid_R : (L.a + L.b) / 2 ∈ R := Q.contains L hLQ _ hmid_L
              have hmem : (L.a + L.b) / 2 ∈ (L : Set ℝ) ∩ (R : Set ℝ) := ⟨hmid_L, hmid_R⟩
              rw [hjoin.1] at hmem
              exact hmem
            simp only [Partition.intervals_of_bot]
            rw [Finset.singleton_union, Finset.card_insert_of_notMem hL_notin, hQcard]
          · intro K hK
            simp only [Partition.intervals_of_bot, Finset.singleton_union, Finset.mem_insert] at hK
            push_cast
            rcases hK with rfl | hKQ
            · exact hL_len
            · rw [hQlen K hKQ, hR_len]
    obtain ⟨P, _, hlength⟩ := h_part N hNpos I (by linarith)
    let g : ℝ → ℝ := fun x ↦
      if hp : ∃ J ∈ P.intervals, x ∈ J then sSup (f '' (hp.choose : Set ℝ)) else 0
    let h : ℝ → ℝ := fun x ↦
      if hp : ∃ J ∈ P.intervals, x ∈ J then sInf (f '' (hp.choose : Set ℝ)) else 0
    have hg_val : ∀ J ∈ P.intervals, ∀ x ∈ J, g x = sSup (f '' (J : Set ℝ)) := by
      intro J hJ x hxJ
      have hxI : x ∈ I := P.contains J hJ x hxJ
      dsimp only [g]
      split_ifs with h'
      · rw [(P.exists_unique x hxI).unique h'.choose_spec ⟨hJ, hxJ⟩]
      · exact False.elim (h' ⟨J, hJ, hxJ⟩)
    have hh_val : ∀ J ∈ P.intervals, ∀ x ∈ J, h x = sInf (f '' (J : Set ℝ)) := by
      intro J hJ x hxJ
      have hxI : x ∈ I := P.contains J hJ x hxJ
      dsimp only [h]
      split_ifs with h'
      · rw [(P.exists_unique x hxI).unique h'.choose_spec ⟨hJ, hxJ⟩]
      · exact False.elim (h' ⟨J, hJ, hxJ⟩)
    have hmaj : MajorizesOn g f I := by
      intro x hxI
      obtain ⟨J, ⟨hJ, hxJ⟩, _⟩ := P.exists_unique x hxI
      rw [hg_val J hJ x hxJ]
      apply le_csSup
      · obtain ⟨M, hM⟩ := hfbound
        use M
        rintro y ⟨z, hzJ, rfl⟩
        exact (abs_le.mp (hM z (P.contains J hJ z hzJ))).2
      · exact ⟨x, hxJ, rfl⟩
    have hmin : MinorizesOn h f I := by
      intro x hxI
      obtain ⟨J, ⟨hJ, hxJ⟩, _⟩ := P.exists_unique x hxI
      rw [hh_val J hJ x hxJ]
      apply csInf_le
      · obtain ⟨M, hM⟩ := hfbound
        use -M
        rintro y ⟨z, hzJ, rfl⟩
        exact (abs_le.mp (hM z (P.contains J hJ z hzJ))).1
      · exact ⟨x, hxJ, rfl⟩
    have hgP : PiecewiseConstantWith g P := by
      intro J hJ
      apply ConstantOn.of_const (c := sSup (f '' (J : Set ℝ)))
      exact hg_val J hJ
    have hhP : PiecewiseConstantWith h P := by
      intro J hJ
      apply ConstantOn.of_const (c := sInf (f '' (J : Set ℝ)))
      exact hh_val J hJ
    have hgon : PiecewiseConstantOn g I := ⟨P, hgP⟩
    have hhon : PiecewiseConstantOn h I := ⟨P, hhP⟩
    have hup_le := upper_RS_integral_le_integ hfbound hmaj hgon hα
    have hlow_ge := integ_le_lower_RS_integral hfbound hmin hhon hα
    rw [PiecewiseConstantOn.RS_integ_def hgP α] at hup_le
    rw [PiecewiseConstantOn.RS_integ_def hhP α] at hlow_ge
    have h_diff_sum : PiecewiseConstantWith.RS_integ g P α - PiecewiseConstantWith.RS_integ h P α =
        ∑ J ∈ P.intervals, (sSup (f '' (J : Set ℝ)) - sInf (f '' (J : Set ℝ))) * α[J]ₗ := by
      simp only [PiecewiseConstantWith.RS_integ]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro J hJ
      have hJne : (J : Set ℝ).Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        have hlen0 := BoundedInterval.length_of_empty hne
        rw [hlength J hJ] at hlen0
        linarith [show 0 < (b - a) / N by positivity]
      have hcg : constant_value_on g (J : Set ℝ) = sSup (f '' (J : Set ℝ)) :=
        ConstantOn.const_eq hJne (hg_val J hJ)
      have hch : constant_value_on h (J : Set ℝ) = sInf (f '' (J : Set ℝ)) :=
        ConstantOn.const_eq hJne (hh_val J hJ)
      rw [hcg, hch, sub_mul]
    have h_osc : ∀ J ∈ P.intervals,
        (sSup (f '' (J : Set ℝ)) - sInf (f '' (J : Set ℝ))) * α[J]ₗ ≤ ε * α[J]ₗ := by
      intro J hJ
      apply mul_le_mul_of_nonneg_right _ (α_length_nonneg_of_monotone hα J)
      have hJne : (J : Set ℝ).Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        have hlen0 := BoundedInterval.length_of_empty hne
        rw [hlength J hJ] at hlen0
        linarith [show 0 < (b - a) / N by positivity]
      have hclose : ∀ x ∈ J, ∀ y ∈ J, f x ≤ f y + ε := by
        intro x hx y hy
        have hxI : x ∈ I := P.contains J hJ x hx
        have hyI : y ∈ I := P.contains J hJ y hy
        have hdist : |x - y| ≤ δ := (BoundedInterval.dist_le_length hx hy).trans (by
          rw [hlength J hJ]; exact le_of_lt hN')
        have hfx_fy : |f x - f y| ≤ ε := hf y hyI x hxI hdist
        grind [abs_le']
      have hsup_le : ∀ y ∈ J, sSup (f '' (J : Set ℝ)) ≤ f y + ε := by
        intro y hy
        apply csSup_le (hJne.image f)
        rintro _ ⟨z, hz, rfl⟩
        exact hclose z hz y hy
      have hinf_ge : sSup (f '' (J : Set ℝ)) - ε ≤ sInf (f '' (J : Set ℝ)) := by
        apply le_csInf (hJne.image f)
        rintro _ ⟨y, hy, rfl⟩
        linarith [hsup_le y hy]
      linarith
    calc upper_RS_integral f I α - lower_RS_integral f I α
        ≤ PiecewiseConstantWith.RS_integ g P α - PiecewiseConstantWith.RS_integ h P α := by linarith
      _ = ∑ J ∈ P.intervals, (sSup (f '' (J : Set ℝ)) - sInf (f '' (J : Set ℝ))) * α[J]ₗ := h_diff_sum
      _ ≤ ∑ J ∈ P.intervals, ε * α[J]ₗ := Finset.sum_le_sum h_osc
      _ = ε * ∑ J ∈ P.intervals, α[J]ₗ := by rw [← Finset.mul_sum]
      _ = ε * α[I]ₗ := by rw [Partition.sum_of_α_length P α]
  have lower_le_upper := lower_RS_integral_le_upper hfbound hα
  by_cases hαI : 0 < α[I]ₗ
  · by_contra hne
    have hpos : 0 < upper_RS_integral f I α - lower_RS_integral f I α := by
      rcases lt_or_eq_of_le lower_le_upper with hlt | heq
      · linarith
      · exact False.elim (hne heq)
    set ε := (upper_RS_integral f I α - lower_RS_integral f I α) / (2 * α[I]ₗ)
    have hε_pos : 0 < ε := by positivity
    have hbound := h_eps ε hε_pos
    have hmul : ε * α[I]ₗ = (upper_RS_integral f I α - lower_RS_integral f I α) / 2 := by
      dsimp [ε]; field_simp
    linarith
  · have hαI_nonneg : 0 ≤ α[I]ₗ := α_length_nonneg_of_monotone hα I
    have hαI_zero : α[I]ₗ = 0 := by linarith
    have h1 := h_eps 1 zero_lt_one
    rw [hαI_zero, mul_zero] at h1
    linarith

/-- Exercise 11.8.5 -/
theorem RS_integ_with_sign (f:ℝ → ℝ) (hf: ContinuousOn f (.Icc (-1) 1)) : RS_IntegrableOn f (Icc (-1) 1) Real.sign ∧ RS_integ f (Icc (-1) 1) Real.sign = 2 * f 0 := by
  -- [Exercise solution]
  have hsign_mono : Monotone Real.sign := by
    intro x y hxy
    rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp [Real.sign_of_neg hx, Real.sign_of_neg hy]
    · simp [Real.sign_of_neg hx]
    · simp [Real.sign_of_neg hx, Real.sign_of_pos hy]
    · linarith
    · simp
    · simp [Real.sign_of_pos hy]
    · linarith
    · linarith
    · simp [Real.sign_of_pos hx, Real.sign_of_pos hy]
  have hint : RS_IntegrableOn f (Icc (-1) 1) Real.sign :=
    RS_integ_of_uniform_cts (UniformContinuousOn.of_continuousOn hf) hsign_mono
  refine ⟨hint, ?_⟩
  have hleft_lim : ∀ c ≤ 0, left_lim Real.sign c = -1 := by
    intro c hc
    apply left_lim_def
    rw [Convergesto.iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_neg : x < 0 := lt_of_lt_of_le hx hc
    exact (Real.sign_of_neg hx_neg).symm
  have hright_lim : ∀ c ≥ 0, right_lim Real.sign c = 1 := by
    intro c hc
    apply right_lim_def
    rw [Convergesto.iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_pos : 0 < x := lt_of_le_of_lt hc hx
    exact (Real.sign_of_pos hx_pos).symm
  have hlen1 : Real.sign[Ico (-1) 0]ₗ = 0 := by
    simp only [α_length, show (-1 : ℝ) ≤ 0 by norm_num, ↓reduceIte]
    rw [hleft_lim 0 (by norm_num), hleft_lim (-1) (by norm_num)]
    ring
  have hlen2 : Real.sign[Icc 0 0]ₗ = 2 := by
    simp only [α_length, le_rfl, ↓reduceIte]
    rw [hright_lim 0 (by norm_num), hleft_lim 0 (by norm_num)]
    ring
  have hlen3 : Real.sign[Ioc 0 1]ₗ = 0 := by
    simp only [α_length, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
    rw [hright_lim 1 (by norm_num), hright_lim 0 (by norm_num)]
    ring
  set P : Partition (Icc (-1) 1) :=
    ((⊥ : Partition (Ico (-1) 0)).join (⊥ : Partition (Icc 0 0))
      (join_Ico_Icc (by norm_num) (by norm_num))).join
      (⊥ : Partition (Ioc 0 1)) (join_Icc_Ioc (by norm_num) (by norm_num))
  have hP_intervals : P.intervals = {Ico (-1) 0, Icc 0 0, Ioc 0 1} := by
    ext J; simp [P]
  have hne12 : Ico (-1 : ℝ) 0 ≠ Icc 0 0 := by
    intro h
    have hmem : (0 : ℝ) ∈ (Ico (-1 : ℝ) 0 : Set ℝ) := by rw [h]; simp
    simp at hmem
  have hne13 : Ico (-1 : ℝ) 0 ≠ Ioc 0 1 := by
    intro h
    have hmem : (1 : ℝ) ∈ (Ico (-1 : ℝ) 0 : Set ℝ) := by rw [h]; simp
    simp at hmem
    norm_num at hmem
  have hne23 : Icc (0 : ℝ) 0 ≠ Ioc 0 1 := by
    intro h
    have hmem : (0 : ℝ) ∈ (Ioc (0 : ℝ) 1 : Set ℝ) := by rw [← h]; simp
    simp at hmem
  obtain ⟨M, hM⟩ := hint.1
  let g : ℝ → ℝ := fun x ↦ if x < 0 then M else if x = 0 then f 0 else M
  let h : ℝ → ℝ := fun x ↦ if x < 0 then -M else if x = 0 then f 0 else -M
  have hgP : PiecewiseConstantWith g P := by
    intro J hJ
    rw [Partition.mem_def, hP_intervals] at hJ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl | rfl
    · apply ConstantOn.of_const (c := M)
      intro x hx; simp only [set_Ico, Set.mem_Ico] at hx; simp [g, hx.2]
    · apply ConstantOn.of_const (c := f 0)
      intro x hx; simp only [set_Icc, Set.mem_Icc] at hx
      have hx0 : x = 0 := by linarith
      subst hx0; simp [g]
    · apply ConstantOn.of_const (c := M)
      intro x hx; simp only [set_Ioc, Set.mem_Ioc] at hx
      simp [g, show ¬ x < 0 by linarith, show x ≠ 0 by linarith]
  have hhP : PiecewiseConstantWith h P := by
    intro J hJ
    rw [Partition.mem_def, hP_intervals] at hJ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl | rfl
    · apply ConstantOn.of_const (c := -M)
      intro x hx; simp only [set_Ico, Set.mem_Ico] at hx; simp [h, hx.2]
    · apply ConstantOn.of_const (c := f 0)
      intro x hx; simp only [set_Icc, Set.mem_Icc] at hx
      have hx0 : x = 0 := by linarith
      subst hx0; simp [h]
    · apply ConstantOn.of_const (c := -M)
      intro x hx; simp only [set_Ioc, Set.mem_Ioc] at hx
      simp [h, show ¬ x < 0 by linarith, show x ≠ 0 by linarith]
  have hgmaj : MajorizesOn g f (Icc (-1) 1) := by
    intro x hx
    dsimp only [g]
    split_ifs with h1 h2
    · exact (abs_le.mp (hM x hx)).2
    · rw [h2]
    · exact (abs_le.mp (hM x hx)).2
  have hhmin : MinorizesOn h f (Icc (-1) 1) := by
    intro x hx
    dsimp only [h]
    split_ifs with h1 h2
    · exact (abs_le.mp (hM x hx)).1
    · rw [h2]
    · exact (abs_le.mp (hM x hx)).1
  have hup_le := upper_RS_integral_le_integ hint.1 hgmaj ⟨P, hgP⟩ hsign_mono
  have hlow_ge := integ_le_lower_RS_integral hint.1 hhmin ⟨P, hhP⟩ hsign_mono
  rw [PiecewiseConstantOn.RS_integ_def hgP Real.sign] at hup_le
  rw [PiecewiseConstantOn.RS_integ_def hhP Real.sign] at hlow_ge
  have hg_sum : PiecewiseConstantWith.RS_integ g P Real.sign = 2 * f 0 := by
    rw [PiecewiseConstantWith.RS_integ, hP_intervals]
    rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
      Finset.sum_singleton]
    have hc2 : constant_value_on g (Icc 0 0 : Set ℝ) = f 0 := by
      apply ConstantOn.const_eq ⟨0, by simp⟩
      intro x hx; simp only [set_Icc, Set.mem_Icc] at hx
      have hx0 : x = 0 := by linarith
      subst hx0; simp [g]
    rw [hlen1, hlen2, hlen3, hc2]
    ring
  have hh_sum : PiecewiseConstantWith.RS_integ h P Real.sign = 2 * f 0 := by
    rw [PiecewiseConstantWith.RS_integ, hP_intervals]
    rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
      Finset.sum_singleton]
    have hc2 : constant_value_on h (Icc 0 0 : Set ℝ) = f 0 := by
      apply ConstantOn.const_eq ⟨0, by simp⟩
      intro x hx; simp only [set_Icc, Set.mem_Icc] at hx
      have hx0 : x = 0 := by linarith
      subst hx0; simp [h]
    rw [hlen1, hlen2, hlen3, hc2]
    ring
  change RS_integ f (Icc (-1) 1) Real.sign ≤ PiecewiseConstantWith.RS_integ g P Real.sign at hup_le
  rw [hg_sum] at hup_le
  rw [hh_sum, hint.2] at hlow_ge
  change 2 * f 0 ≤ RS_integ f (Icc (-1) 1) Real.sign at hlow_ge
  linarith

/-- Analogue of Lemma 11.3.7 -/
theorem RS_integ_of_piecewise_const {f:ℝ → ℝ} {I: BoundedInterval} (hf: PiecewiseConstantOn f I)
  {α: ℝ → ℝ} (hα: Monotone α):
  RS_IntegrableOn f I α ∧ RS_integ f I α = PiecewiseConstantOn.RS_integ f I α := by
  -- [Exercise solution]
  have ⟨P, hP⟩ := hf
  have hbdd : BddOn f I := by
    use ∑ J ∈ P.intervals, |constant_value_on f (J : Set ℝ)|
    intro x hx
    obtain ⟨J, ⟨hJ, hxJ⟩, _⟩ := P.exists_unique x hx
    have hfx : f x = constant_value_on f (J : Set ℝ) := (hP J hJ).eq hxJ
    rw [hfx]
    exact Finset.single_le_sum (f := fun K : BoundedInterval ↦ |constant_value_on f (K : Set ℝ)|)
      (fun K _ ↦ abs_nonneg _) hJ
  have hmaj : MajorizesOn f f I := fun _ _ ↦ le_rfl
  have hmin : MinorizesOn f f I := fun _ _ ↦ le_rfl
  have h_upper : upper_RS_integral f I α ≤ PiecewiseConstantOn.RS_integ f I α :=
    upper_RS_integral_le_integ hbdd hmaj ⟨P, hP⟩ hα
  have h_lower : PiecewiseConstantOn.RS_integ f I α ≤ lower_RS_integral f I α :=
    integ_le_lower_RS_integral hbdd hmin ⟨P, hP⟩ hα
  have h_le : lower_RS_integral f I α ≤ upper_RS_integral f I α :=
    lower_RS_integral_le_upper hbdd hα
  have h_eq1 : lower_RS_integral f I α = upper_RS_integral f I α := by linarith
  have h_eq2 : RS_integ f I α = PiecewiseConstantOn.RS_integ f I α := by
    change upper_RS_integral f I α = PiecewiseConstantOn.RS_integ f I α
    linarith
  exact ⟨⟨hbdd, h_eq1⟩, h_eq2⟩

end Chapter11
