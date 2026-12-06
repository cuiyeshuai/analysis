import Mathlib.Tactic
import Analysis.Section_11_1

/-!
# Analysis I, Section 11.2: Piecewise constant functions

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Piecewise constant functions.
- The piecewise constant integral.

-/

namespace Chapter11
open BoundedInterval

/-- Definition 11.2.1 -/
abbrev Constant {X Y:Type} (f: X → Y) : Prop := ∃ c, ∀ x, f x = c

open Classical in
noncomputable abbrev constant_value {X Y:Type} [hY: Nonempty Y] (f:X → Y) : Y :=
  if h: Constant f then h.choose else hY.some

theorem Constant.eq {X Y:Type} {f: X → Y} [Nonempty Y] (h: Constant f) (x:X) :
  f x = constant_value f := by simp [constant_value, h]; apply h.choose_spec

theorem Constant.of_const {X Y:Type} {f:X → Y} {c:Y} (h: ∀ x, f x = c) :
  Constant f := by use c

theorem Constant.const_eq {X Y:Type} {f:X → Y} [hX: Nonempty X] [Nonempty Y] {c:Y} (h: ∀ x, f x = c) :
  constant_value f = c := by rw [←eq (of_const h) hX.some, h hX.some]

theorem Constant.of_subsingleton {X Y:Type} [hs: Subsingleton X] [hY: Nonempty Y] {f:X → Y} :
  Constant f := by
  by_cases h:Nonempty X
  . use f h.some; intros; congr; exact hs.elim _ h.some
  simp at h; exact ⟨ hY.some, h.elim ⟩

abbrev ConstantOn (f: ℝ → ℝ) (X: Set ℝ) : Prop := Constant (fun x : X ↦ f ↑x)

noncomputable abbrev constant_value_on (f:ℝ → ℝ) (X: Set ℝ) : ℝ := constant_value (fun x : X ↦ f ↑x)

theorem ConstantOn.eq {f: ℝ → ℝ} {X: Set ℝ} (h: ConstantOn f X) {x:ℝ} (hx: x ∈ X) :
  f x = constant_value_on f X := by
  convert Constant.eq h ⟨ _, hx ⟩

theorem ConstantOn.of_const {f:ℝ → ℝ} {X: Set ℝ} {c:ℝ} (h: ∀ x ∈ X, f x = c) :
  ConstantOn f X := ⟨ c, by grind ⟩

theorem ConstantOn.of_const' (c:ℝ) (X:Set ℝ): ConstantOn (fun _ ↦ c) X := of_const (c := c) (by simp)

theorem ConstantOn.const_eq {f:ℝ → ℝ} {X: Set ℝ} (hX: X.Nonempty) {c:ℝ} (h: ∀ x ∈ X, f x = c) :
  constant_value_on f X = c := by
    rw [←eq (of_const h) hX.some_mem, h _ hX.some_mem]

theorem ConstantOn.congr {f g: ℝ → ℝ} {X: Set ℝ} (h: ∀ x ∈ X, f x = g x) : ConstantOn f X ↔ ConstantOn g X := by
  simp_rw [ConstantOn, iff_iff_eq]; congr; grind

theorem ConstantOn.congr' {f g: ℝ → ℝ} {X: Set ℝ} (hf: ConstantOn f X) (h: ∀ x ∈ X, f x = g x) : ConstantOn g X := (congr h).mp hf

theorem ConstantOn.of_subsingleton {f: ℝ → ℝ} {X: Set ℝ} [Subsingleton X] :
  ConstantOn f X := Constant.of_subsingleton

theorem constant_value_on_congr {f g: ℝ → ℝ} {X: Set ℝ} (h: ∀ x ∈ X, f x = g x) :
  constant_value_on f X = constant_value_on g X := by
  simp [constant_value_on]; congr; grind

/-- Definition 11.2.3 (Piecewise constant functions I) -/
abbrev PiecewiseConstantWith (f:ℝ → ℝ) {I: BoundedInterval} (P: Partition I) : Prop := ∀ J ∈ P, ConstantOn f (J:Set ℝ)

theorem PiecewiseConstantWith.def (f:ℝ → ℝ) {I: BoundedInterval} {P: Partition I} :
  PiecewiseConstantWith f P ↔ ∀ J ∈ P, ∃ c, ∀ x ∈ J, f x = c := by
    simp [PiecewiseConstantWith, ConstantOn, Constant, mem_iff]

theorem PiecewiseConstantWith.congr {f g:ℝ → ℝ} {I: BoundedInterval} {P: Partition I}
  (h: ∀ x ∈ (I:Set ℝ), f x = g x) :
  PiecewiseConstantWith f P ↔ PiecewiseConstantWith g P := by
  simp [PiecewiseConstantWith]; peel with J hJ
  apply ConstantOn.congr; have := P.contains _ hJ; grind [subset_iff]

/-- Definition 11.2.5 (Piecewise constant functions I) -/
abbrev PiecewiseConstantOn (f:ℝ → ℝ) (I: BoundedInterval) : Prop := ∃ P : Partition I, PiecewiseConstantWith f P

theorem PiecewiseConstantOn.def (f:ℝ → ℝ) (I: BoundedInterval):
  PiecewiseConstantOn f I ↔ ∃ P : Partition I, ∀ J ∈ P, ConstantOn f (J:Set ℝ) := by rfl

theorem PiecewiseConstantOn.congr {f g: ℝ → ℝ} {I: BoundedInterval} (h: ∀ x ∈ (I:Set ℝ), f x = g x) :
  PiecewiseConstantOn f I ↔ PiecewiseConstantOn g I := by
  simp_rw [PiecewiseConstantOn, PiecewiseConstantWith.congr h]

theorem PiecewiseConstantOn.congr' {f g: ℝ → ℝ} {I: BoundedInterval} (hf: PiecewiseConstantOn f I) (h: ∀ x ∈ (I:Set ℝ), f x = g x) : PiecewiseConstantOn g I := (congr h).mp hf

/-- Example 11.2.4 / Example 11.2.6 -/
noncomputable abbrev f_11_2_4 : ℝ → ℝ := fun x ↦
  if x < 1 then 0 else  -- junk value
    if x < 3 then 7 else
      if x = 3 then 4 else
        if x < 6 then 5 else
          if x = 6 then 2 else
            0 -- junk value

example : PiecewiseConstantOn f_11_2_4 (Icc 1 6) := by
  -- [Exercise solution]
  use Partition.mk { Ico 1 3, Icc 3 3, Ioo 3 6, Icc 6 6} ?_ ?_
  . intro J hJ
    simp [Partition.mem_def] at hJ
    rcases hJ with rfl | rfl | rfl | rfl
    · apply ConstantOn.of_const (c := 7)
      intro x hx; simp at hx; obtain ⟨hx1, hx2⟩ := hx
      unfold f_11_2_4; split_ifs <;> first | rfl | linarith
    · apply ConstantOn.of_const (c := 4)
      intro x hx; simp at hx; subst hx; norm_num [f_11_2_4]
    · apply ConstantOn.of_const (c := 5)
      intro x hx; simp at hx; obtain ⟨hx1, hx2⟩ := hx
      unfold f_11_2_4; split_ifs <;> first | rfl | linarith
    · apply ConstantOn.of_const (c := 2)
      intro x hx; simp at hx; subst hx; norm_num [f_11_2_4]
  . intro x hx
    simp [mem_iff] at hx
    obtain ⟨hx1, hx6⟩ := hx
    by_cases h3 : x < 3
    · apply ExistsUnique.intro (Ico 1 3)
      · simp [mem_iff]; exact ⟨hx1, h3⟩
      · intro K ⟨hK, hxK⟩
        simp at hK
        rcases hK with rfl | rfl | rfl | rfl <;> simp [mem_iff] at hxK
        · rfl
        · linarith
        · obtain ⟨_, _⟩ := hxK; linarith
        · linarith
    · by_cases he3 : x = 3
      · subst he3
        apply ExistsUnique.intro (Icc 3 3)
        · simp [mem_iff]
        · intro K ⟨hK, hxK⟩
          simp at hK
          rcases hK with rfl | rfl | rfl | rfl <;> simp [mem_iff] at hxK
          rfl
      · by_cases h6 : x < 6
        · apply ExistsUnique.intro (Ioo 3 6)
          · simp [mem_iff]; exact ⟨lt_of_le_of_ne (not_lt.mp h3) (Ne.symm he3), h6⟩
          · intro K ⟨hK, hxK⟩
            simp at hK
            rcases hK with rfl | rfl | rfl | rfl <;> simp [mem_iff] at hxK
            · obtain ⟨_, _⟩ := hxK; linarith
            · exact absurd hxK he3
            · rfl
            · linarith
        · have he6 : x = 6 := le_antisymm hx6 (not_lt.mp h6)
          subst he6
          apply ExistsUnique.intro (Icc 6 6)
          · simp [mem_iff]
          · intro K ⟨hK, hxK⟩
            simp at hK
            rcases hK with rfl | rfl | rfl | rfl <;> simp [mem_iff] at hxK
            · norm_num at hxK
            · rfl
  · intro J hJ
    simp at hJ
    rcases hJ with rfl | rfl | rfl | rfl <;> intro x hx <;> simp [mem_iff] at hx ⊢ <;>
      constructor <;> linarith

example : PiecewiseConstantOn f_11_2_4 (Icc 1 6) := by
  -- [Exercise solution]
  use Partition.mk { Ico 1 2, Icc 2 2, Ioo 2 3, Icc 3 3, Ioo 3 5, Ico 5 6, Icc 6 6} ?_ ?_
  . intro J hJ
    simp [Partition.mem_def] at hJ
    rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply ConstantOn.of_const (c := 7)
      intro x hx; simp at hx; obtain ⟨hx1, hx2⟩ := hx
      unfold f_11_2_4; split_ifs <;> first | rfl | linarith
    · apply ConstantOn.of_const (c := 7)
      intro x hx; simp at hx; subst hx; norm_num [f_11_2_4]
    · apply ConstantOn.of_const (c := 7)
      intro x hx; simp at hx; obtain ⟨hx1, hx2⟩ := hx
      unfold f_11_2_4; split_ifs <;> first | rfl | linarith
    · apply ConstantOn.of_const (c := 4)
      intro x hx; simp at hx; subst hx; norm_num [f_11_2_4]
    · apply ConstantOn.of_const (c := 5)
      intro x hx; simp at hx; obtain ⟨hx1, hx2⟩ := hx
      unfold f_11_2_4; split_ifs <;> first | rfl | linarith
    · apply ConstantOn.of_const (c := 5)
      intro x hx; simp at hx; obtain ⟨hx1, hx2⟩ := hx
      unfold f_11_2_4; split_ifs <;> first | rfl | linarith
    · apply ConstantOn.of_const (c := 2)
      intro x hx; simp at hx; subst hx; norm_num [f_11_2_4]
  . intro x hx
    simp [mem_iff] at hx
    obtain ⟨hx1, hx6⟩ := hx
    by_cases h2 : x < 2
    · apply ExistsUnique.intro (Ico 1 2)
      · simp [mem_iff]; exact ⟨hx1, h2⟩
      · intro K ⟨hK, hxK⟩
        simp at hK; rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mem_iff] at hxK
        · rfl
        · linarith
        · obtain ⟨_, _⟩ := hxK; linarith
        · linarith
        · obtain ⟨_, _⟩ := hxK; linarith
        · obtain ⟨_, _⟩ := hxK; linarith
        · linarith
    · by_cases he2 : x = 2
      · subst he2
        apply ExistsUnique.intro (Icc 2 2)
        · simp [mem_iff]
        · intro K ⟨hK, hxK⟩
          simp at hK; rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mem_iff] at hxK
          · rfl
          · norm_num at hxK
          · norm_num at hxK
      · by_cases h3 : x < 3
        · apply ExistsUnique.intro (Ioo 2 3)
          · simp [mem_iff]; exact ⟨lt_of_le_of_ne (not_lt.mp h2) (Ne.symm he2), h3⟩
          · intro K ⟨hK, hxK⟩
            simp at hK; rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mem_iff] at hxK
            · obtain ⟨_, _⟩ := hxK; linarith
            · exact absurd hxK he2
            · rfl
            · linarith
            · obtain ⟨_, _⟩ := hxK; linarith
            · obtain ⟨_, _⟩ := hxK; linarith
            · linarith
        · by_cases he3 : x = 3
          · subst he3
            apply ExistsUnique.intro (Icc 3 3)
            · simp [mem_iff]
            · intro K ⟨hK, hxK⟩
              simp at hK; rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mem_iff] at hxK
              · norm_num at hxK
              · rfl
              · norm_num at hxK
          · by_cases h5 : x < 5
            · apply ExistsUnique.intro (Ioo 3 5)
              · simp [mem_iff]; exact ⟨lt_of_le_of_ne (not_lt.mp h3) (Ne.symm he3), h5⟩
              · intro K ⟨hK, hxK⟩
                simp at hK; rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mem_iff] at hxK
                · obtain ⟨_, _⟩ := hxK; linarith
                · linarith
                · obtain ⟨_, _⟩ := hxK; linarith
                · exact absurd hxK he3
                · rfl
                · obtain ⟨_, _⟩ := hxK; linarith
                · linarith
            · by_cases h6 : x < 6
              · apply ExistsUnique.intro (Ico 5 6)
                · simp [mem_iff]; exact ⟨not_lt.mp h5, h6⟩
                · intro K ⟨hK, hxK⟩
                  simp at hK; rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mem_iff] at hxK
                  · obtain ⟨_, _⟩ := hxK; linarith
                  · linarith
                  · obtain ⟨_, _⟩ := hxK; linarith
                  · linarith
                  · obtain ⟨_, _⟩ := hxK; linarith
                  · rfl
                  · linarith
              · have he6 : x = 6 := le_antisymm hx6 (not_lt.mp h6)
                subst he6
                apply ExistsUnique.intro (Icc 6 6)
                · simp [mem_iff]
                · intro K ⟨hK, hxK⟩
                  simp at hK; rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mem_iff] at hxK
                  · norm_num at hxK
                  · norm_num at hxK
                  · norm_num at hxK
                  · rfl
  . intro J hJ
    simp at hJ
    rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro x hx <;> simp [mem_iff] at hx ⊢ <;>
      constructor <;> linarith

/-- Example 11.2.6 -/
theorem ConstantOn.piecewiseConstantOn {f:ℝ → ℝ} {I: BoundedInterval} (h: ConstantOn f (I:Set ℝ)) :
  PiecewiseConstantOn f I := by
  -- [Exercise solution]
  use ⊥
  intro J hJ
  simp [Partition.mem_def] at hJ
  rw [hJ]
  exact h

/-- Lemma 11.2.7 / Exercise 11.2.1 -/
theorem PiecewiseConstantWith.mono {f:ℝ → ℝ} {I: BoundedInterval} {P P': Partition I} (hPP': P ≤ P')
  (hP: PiecewiseConstantWith f P) : PiecewiseConstantWith f P' := by
  -- [Exercise solution]
  intro J hJ
  obtain ⟨K, hK, hJK⟩ := hPP' J hJ
  obtain ⟨c, hc⟩ := hP K hK
  refine ⟨c, fun x ↦ hc ⟨x.1, hJK x.1 x.2⟩⟩

private theorem Partition.le_max_left {I : BoundedInterval} (P Q : Partition I) : P ≤ P ⊔ Q := by
  intro L hL
  change L ∈ Finset.image₂ (fun J K ↦ J ∩ K) P.intervals Q.intervals at hL
  rw [Finset.mem_image₂] at hL
  obtain ⟨J, hJ, K, _, rfl⟩ := hL
  refine ⟨J, hJ, fun x hx ↦ ?_⟩
  rw [BoundedInterval.mem_inter] at hx
  exact hx.1

private theorem Partition.le_max_right {I : BoundedInterval} (P Q : Partition I) : Q ≤ P ⊔ Q := by
  intro L hL
  change L ∈ Finset.image₂ (fun J K ↦ J ∩ K) P.intervals Q.intervals at hL
  rw [Finset.mem_image₂] at hL
  obtain ⟨J, _, K, hK, rfl⟩ := hL
  refine ⟨K, hK, fun x hx ↦ ?_⟩
  rw [BoundedInterval.mem_inter] at hx
  exact hx.2

private theorem PiecewiseConstantOn.binop {f g: ℝ → ℝ} {I: BoundedInterval} (op : ℝ → ℝ → ℝ)
  (hf: PiecewiseConstantOn f I) (hg: PiecewiseConstantOn g I) :
  PiecewiseConstantOn (fun x ↦ op (f x) (g x)) I := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  use P ⊔ Q
  have hf_max : PiecewiseConstantWith f (P ⊔ Q) :=
    PiecewiseConstantWith.mono (Partition.le_max_left P Q) hP
  have hg_max : PiecewiseConstantWith g (P ⊔ Q) :=
    PiecewiseConstantWith.mono (Partition.le_max_right P Q) hQ
  intro J hJ
  obtain ⟨c₁, hc₁⟩ := hf_max J hJ
  obtain ⟨c₂, hc₂⟩ := hg_max J hJ
  apply ConstantOn.of_const (c := op c₁ c₂)
  intro x hx
  have hfx : f x = c₁ := hc₁ ⟨x, hx⟩
  have hgx : g x = c₂ := hc₂ ⟨x, hx⟩
  rw [hfx, hgx]

/-- Lemma 11.2.8 / Exercise 11.2.2 (add). -/
theorem PiecewiseConstantOn.add {f g: ℝ → ℝ} {I: BoundedInterval}
  (hf: PiecewiseConstantOn f I) (hg: PiecewiseConstantOn g I) : PiecewiseConstantOn (f + g) I := by
  -- [Exercise solution]
  exact PiecewiseConstantOn.binop (· + ·) hf hg

/-- Lemma 11.2.8 / Exercise 11.2.2 (sub). -/
theorem PiecewiseConstantOn.sub {f g: ℝ → ℝ} {I: BoundedInterval}
  (hf: PiecewiseConstantOn f I) (hg: PiecewiseConstantOn g I) : PiecewiseConstantOn (f - g) I := by
  -- [Exercise solution]
  exact PiecewiseConstantOn.binop (· - ·) hf hg

/-- Lemma 11.2.8 / Exercise 11.2.2 (max). -/
theorem PiecewiseConstantOn.max {f g: ℝ → ℝ} {I: BoundedInterval}
  (hf: PiecewiseConstantOn f I) (hg: PiecewiseConstantOn g I) : PiecewiseConstantOn (max f g) I := by
  -- [Exercise solution]
  exact PiecewiseConstantOn.binop (fun (a b : ℝ) ↦ Max.max a b) hf hg

/-- Lemma 11.2.8 / Exercise 11.2.2 (min). -/
theorem PiecewiseConstantOn.min {f g: ℝ → ℝ} {I: BoundedInterval}
  (hf: PiecewiseConstantOn f I) (hg: PiecewiseConstantOn g I) : PiecewiseConstantOn (min f g) I := by
  -- [Exercise solution]
  exact PiecewiseConstantOn.binop (fun (a b : ℝ) ↦ Min.min a b) hf hg

/-- Lemma 11.2.8 / Exercise 11.2.2 (mul). -/
theorem PiecewiseConstantOn.mul {f g: ℝ → ℝ} {I: BoundedInterval}
  (hf: PiecewiseConstantOn f I) (hg: PiecewiseConstantOn g I) : PiecewiseConstantOn (f * g) I := by
  -- [Exercise solution]
  exact PiecewiseConstantOn.binop (· * ·) hf hg

/-- Lemma 11.2.8 / Exercise 11.2.2 (smul). -/
theorem PiecewiseConstantOn.smul {f: ℝ → ℝ} {I: BoundedInterval}
  (c:ℝ) (hf: PiecewiseConstantOn f I) : PiecewiseConstantOn (c • f) I := by
  -- [Exercise solution]
  obtain ⟨P, hP⟩ := hf
  use P
  intro J hJ
  obtain ⟨d, hd⟩ := hP J hJ
  apply ConstantOn.of_const (c := c * d)
  intro x hx
  have hfx : f x = d := hd ⟨x, hx⟩
  change c * f x = c * d
  rw [hfx]

/-- Lemma 11.2.8 / Exercise 11.2.2 (div). -/
theorem PiecewiseConstantOn.div {f g: ℝ → ℝ} {I: BoundedInterval}
  (hf: PiecewiseConstantOn f I) (hg: PiecewiseConstantOn g I) (hg_ne : ∀ x ∈ I.toSet, g x ≠ 0) :
  PiecewiseConstantOn (f / g) I := by
  -- [Exercise solution]
  have _ := hg_ne
  exact PiecewiseConstantOn.binop (· / ·) hf hg

/-- Definition 11.2.9 (Piecewise constant integral I). -/
noncomputable abbrev PiecewiseConstantWith.integ (f:ℝ → ℝ) {I: BoundedInterval} (P: Partition I)  :
  ℝ := ∑ J ∈ P.intervals, constant_value_on f (J:Set ℝ) * |J|ₗ

theorem PiecewiseConstantWith.integ_congr {f g:ℝ → ℝ} {I: BoundedInterval} {P: Partition I}
  (h: ∀ x ∈ (I:Set ℝ), f x = g x) : integ f P = integ g P := by
  apply Finset.sum_congr rfl; intro J hJ; congr 1; apply constant_value_on_congr
  have := P.contains _ hJ; grind [subset_iff]

/-- Example 11.2.12 -/
noncomputable abbrev f_11_2_12 : ℝ → ℝ := fun x ↦
    if x < 3 then 2 else
      if x = 3 then 4 else
        6

noncomputable abbrev P_11_2_12 : Partition (Icc 1 4) :=
  ((⊥: Partition (Ico 1 3)).join (⊥ : Partition (Icc 3 3))
  (join_Ico_Icc (by norm_num) (by norm_num) )).join
  (⊥: Partition (Ioc 3 4))
  (join_Icc_Ioc (by norm_num) (by norm_num))

private theorem pwc_11_2_12 : PiecewiseConstantWith f_11_2_12 P_11_2_12 := by
  intro J hJ
  simp [P_11_2_12, Partition.mem_def] at hJ
  rcases hJ with rfl | rfl | rfl
  · apply ConstantOn.of_const (c := 2)
    intro x hx; simp at hx; obtain ⟨hx1, hx2⟩ := hx; unfold f_11_2_12; split_ifs <;> rfl
  · apply ConstantOn.of_const (c := 4)
    intro x hx; simp at hx; subst hx; norm_num [f_11_2_12]
  · apply ConstantOn.of_const (c := 6)
    intro x hx; simp at hx; obtain ⟨hx1, hx2⟩ := hx; unfold f_11_2_12; split_ifs <;> first | rfl | linarith

private theorem integ_11_2_12 : PiecewiseConstantWith.integ f_11_2_12 P_11_2_12 = 10 := by
  have h_intervals : P_11_2_12.intervals = {Ico 1 3, Icc 3 3, Ioc 3 4} := by
    ext J; simp
  rw [PiecewiseConstantWith.integ, h_intervals]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  have h1 : constant_value_on f_11_2_12 (Ico 1 3 : Set ℝ) = 2 := by
    apply ConstantOn.const_eq ⟨1, by simp⟩
    intro x hx; simp at hx; obtain ⟨hx1, hx2⟩ := hx; unfold f_11_2_12; split_ifs <;> rfl
  have h2 : constant_value_on f_11_2_12 (Icc 3 3 : Set ℝ) = 4 := by
    apply ConstantOn.const_eq ⟨3, by simp⟩
    intro x hx; simp at hx; subst hx; norm_num [f_11_2_12]
  have h3 : constant_value_on f_11_2_12 (Ioc 3 4 : Set ℝ) = 6 := by
    apply ConstantOn.const_eq ⟨4, by simp; norm_num⟩
    intro x hx; simp at hx; obtain ⟨hx1, hx2⟩ := hx; unfold f_11_2_12; split_ifs <;> first | rfl | linarith
  rw [h1, h2, h3]
  norm_num

example : PiecewiseConstantWith f_11_2_12 P_11_2_12 := by
  -- [Exercise solution]
  exact pwc_11_2_12

example : PiecewiseConstantWith.integ f_11_2_12 P_11_2_12 = 10 := by
  -- [Exercise solution]
  exact integ_11_2_12

noncomputable abbrev P_11_2_12' : Partition (Icc 1 4) :=
  ((((⊥: Partition (Ico 1 2)).join (⊥ : Partition (Ico 2 3))
  (join_Ico_Ico (by norm_num) (by norm_num) )).join
  (⊥: Partition (Icc 3 3))
  (join_Ico_Icc (by norm_num) (by norm_num))).join
  (⊥: Partition (Ioc 3 4))
  (join_Icc_Ioc (by norm_num) (by norm_num))).add_empty

example : PiecewiseConstantWith f_11_2_12 P_11_2_12' := by
  -- [Exercise solution]
  intro J hJ
  simp [P_11_2_12', Partition.mem_def] at hJ
  rcases hJ with rfl | rfl | rfl | rfl | rfl
  · apply ConstantOn.of_const (c := 2)
    intro x hx; simp at hx; obtain ⟨hx1, hx2⟩ := hx; unfold f_11_2_12; split_ifs <;> first | rfl | linarith
  · apply ConstantOn.of_const (c := 2)
    intro x hx; simp at hx; obtain ⟨hx1, hx2⟩ := hx; unfold f_11_2_12; split_ifs <;> rfl
  · apply ConstantOn.of_const (c := 4)
    intro x hx; simp at hx; subst hx; norm_num [f_11_2_12]
  · apply ConstantOn.of_const (c := 6)
    intro x hx; simp at hx; obtain ⟨hx1, hx2⟩ := hx; unfold f_11_2_12; split_ifs <;> first | rfl | linarith
  · apply ConstantOn.of_const (c := 0)
    intro x hx; simp at hx

example : PiecewiseConstantWith.integ f_11_2_12 P_11_2_12' = 10 := by
  -- [Exercise solution]
  have h_intervals : P_11_2_12'.intervals = {Ico 1 2, Ico 2 3, Icc 3 3, Ioc 3 4, ∅} := by
    ext J; simp
  rw [PiecewiseConstantWith.integ, h_intervals]
  have h_empty : (∅ : BoundedInterval) = Ioo 0 0 := rfl
  rw [Finset.sum_insert (by simp [h_empty]), Finset.sum_insert (by simp [h_empty]),
      Finset.sum_insert (by simp [h_empty]), Finset.sum_insert (by simp [h_empty]),
      Finset.sum_singleton]
  have h1 : constant_value_on f_11_2_12 (Ico 1 2 : Set ℝ) = 2 := by
    apply ConstantOn.const_eq ⟨1, by simp⟩
    intro x hx; simp at hx; obtain ⟨hx1, hx2⟩ := hx; unfold f_11_2_12; split_ifs <;> first | rfl | linarith
  have h2 : constant_value_on f_11_2_12 (Ico 2 3 : Set ℝ) = 2 := by
    apply ConstantOn.const_eq ⟨2, by simp; norm_num⟩
    intro x hx; simp at hx; obtain ⟨hx1, hx2⟩ := hx; unfold f_11_2_12; split_ifs <;> rfl
  have h3 : constant_value_on f_11_2_12 (Icc 3 3 : Set ℝ) = 4 := by
    apply ConstantOn.const_eq ⟨3, by simp⟩
    intro x hx; simp at hx; subst hx; norm_num [f_11_2_12]
  have h4 : constant_value_on f_11_2_12 (Ioc 3 4 : Set ℝ) = 6 := by
    apply ConstantOn.const_eq ⟨4, by simp; norm_num⟩
    intro x hx; simp at hx; obtain ⟨hx1, hx2⟩ := hx; unfold f_11_2_12; split_ifs <;> first | rfl | linarith
  have h5 : |(∅ : BoundedInterval)|ₗ = 0 := by simp [h_empty]
  rw [h1, h2, h3, h4, h5]
  norm_num

private theorem BoundedInterval.length_eq_zero_of_empty {I : BoundedInterval} (hI : (I : Set ℝ) = ∅) :
  |I|ₗ = 0 := by
  cases I with
  | Ioo a b =>
    simp [BoundedInterval.length]; by_contra! h
    have hmem : (a + b) / 2 ∈ (Ioo a b : Set ℝ) := by simp; constructor <;> linarith
    rw [hI] at hmem; exact hmem
  | Icc a b =>
    simp [BoundedInterval.length]; by_contra! h
    have hmem : a ∈ (Icc a b : Set ℝ) := by simp; linarith
    rw [hI] at hmem; exact hmem
  | Ioc a b =>
    simp [BoundedInterval.length]; by_contra! h
    have hmem : b ∈ (Ioc a b : Set ℝ) := by simp; linarith
    rw [hI] at hmem; exact hmem
  | Ico a b =>
    simp [BoundedInterval.length]; by_contra! h
    have hmem : a ∈ (Ico a b : Set ℝ) := by simp; linarith
    rw [hI] at hmem; exact hmem

open Classical in
private theorem PiecewiseConstantWith.integ_remove_empty {f : ℝ → ℝ} {I : BoundedInterval} (P : Partition I) :
  integ f P = integ f P.remove_empty := by
  rw [integ, integ]
  change ∑ J ∈ P.intervals, constant_value_on f (J : Set ℝ) * |J|ₗ =
    ∑ J ∈ P.intervals.filter (fun (J : BoundedInterval) ↦ (J : Set ℝ).Nonempty),
      constant_value_on f (J : Set ℝ) * |J|ₗ
  rw [← Finset.sum_filter_add_sum_filter_not P.intervals (fun (J : BoundedInterval) ↦ (J : Set ℝ).Nonempty)]
  have h_zero : ∑ J ∈ P.intervals.filter (fun (J : BoundedInterval) ↦ ¬ (J : Set ℝ).Nonempty),
      constant_value_on f (J : Set ℝ) * |J|ₗ = 0 := by
    apply Finset.sum_eq_zero
    intro J hJ
    rw [Finset.mem_filter] at hJ
    rw [Set.not_nonempty_iff_eq_empty] at hJ
    rw [BoundedInterval.length_eq_zero_of_empty hJ.2, mul_zero]
  rw [h_zero, add_zero]

open Classical in
private theorem PiecewiseConstantWith.integ_eq_of_le {f : ℝ → ℝ} {I : BoundedInterval} {P Q : Partition I}
  (hPQ : P ≤ Q) (hP : PiecewiseConstantWith f P) : integ f P = integ f Q := by
  rw [integ_remove_empty P, integ_remove_empty Q]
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
      ∑ K ∈ Finset.filter (fun K ↦ K ⊆ J) Q₁.intervals, constant_value_on f (K : Set ℝ) * |K|ₗ =
        constant_value_on f (J : Set ℝ) * |J|ₗ := by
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
    calc ∑ K ∈ Finset.filter (fun K ↦ K ⊆ J) Q₁.intervals, constant_value_on f (K : Set ℝ) * |K|ₗ
        = ∑ K ∈ Finset.filter (fun K ↦ K ⊆ J) Q₁.intervals, constant_value_on f (J : Set ℝ) * |K|ₗ := by
          apply Finset.sum_congr rfl
          intro K hK
          rw [h_const K hK]
      _ = constant_value_on f (J : Set ℝ) * ∑ K ∈ Finset.filter (fun K ↦ K ⊆ J) Q₁.intervals, |K|ₗ := by
          rw [← Finset.mul_sum]
      _ = constant_value_on f (J : Set ℝ) * |J|ₗ := by
          rw [← hR, Partition.sum_of_length J R]
  rw [integ, integ]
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

/-- Proposition 11.2.13 (Piecewise constant integral is independent of partition) / Exercise 11.2.3 -/
theorem PiecewiseConstantWith.integ_eq {f:ℝ → ℝ} {I: BoundedInterval} {P P': Partition I}
  (hP: PiecewiseConstantWith f P) (hP': PiecewiseConstantWith f P') : integ f P = integ f P' := by
  -- [Exercise solution]
  calc integ f P
      = integ f (P ⊔ P') := integ_eq_of_le (Partition.le_max_left P P') hP
    _ = integ f P' := (integ_eq_of_le (Partition.le_max_right P P') hP').symm

open Classical in
/-- Definition 11.2.14 (Piecewise constant integral II)  -/
noncomputable abbrev PiecewiseConstantOn.integ (f:ℝ → ℝ) (I: BoundedInterval) :
  ℝ := if h: PiecewiseConstantOn f I then PiecewiseConstantWith.integ f h.choose else 0

noncomputable abbrev PiecewiseConstantOn.integ' {f:ℝ → ℝ} {I: BoundedInterval} (_:PiecewiseConstantOn f I) := integ f I

theorem PiecewiseConstantOn.integ_def {f:ℝ → ℝ} {I: BoundedInterval} {P: Partition I}
  (h: PiecewiseConstantWith f P) : integ f I = PiecewiseConstantWith.integ f P := by
  have h' : PiecewiseConstantOn f I := by use P
  simp [integ, h']; exact PiecewiseConstantWith.integ_eq h'.choose_spec h

theorem PiecewiseConstantOn.integ_congr {f g:ℝ → ℝ} {I: BoundedInterval}
  (h: ∀ x ∈ (I:Set ℝ), f x = g x) : integ f I = integ g I := by
  by_cases hf : PiecewiseConstantOn f I
  <;> (have hg := hf; rw [congr h] at hg; simp [integ, hf, hg])
  rw [PiecewiseConstantWith.integ_congr h, ←integ_def hg.choose_spec, ←integ_def]
  rw [←PiecewiseConstantWith.congr h]; exact hf.choose_spec

/-- Example 11.2.15 -/
example : PiecewiseConstantOn.integ f_11_2_12 (Icc 1 4) = 10 := by
  -- [Exercise solution]
  rw [PiecewiseConstantOn.integ_def pwc_11_2_12]
  exact integ_11_2_12

/-- Theorem 11.2.16 (a) (Laws of integration) / Exercise 11.2.4 -/
theorem PiecewiseConstantOn.integ_add {f g: ℝ → ℝ} {I: BoundedInterval}
  (hf: PiecewiseConstantOn f I) (hg: PiecewiseConstantOn g I) :
  integ (f + g) I = integ f I + integ g I := by
  -- [Exercise solution]
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  set R := P ⊔ Q
  have hRf : PiecewiseConstantWith f R := PiecewiseConstantWith.mono (Partition.le_max_left P Q) hP
  have hRg : PiecewiseConstantWith g R := PiecewiseConstantWith.mono (Partition.le_max_right P Q) hQ
  have hRfg : PiecewiseConstantWith (f + g) R := by
    intro J hJ
    obtain ⟨c₁, hc₁⟩ := hRf J hJ
    obtain ⟨c₂, hc₂⟩ := hRg J hJ
    apply ConstantOn.of_const (c := c₁ + c₂)
    intro x hx
    have hfx : f x = c₁ := hc₁ ⟨x, hx⟩
    have hgx : g x = c₂ := hc₂ ⟨x, hx⟩
    change f x + g x = c₁ + c₂
    rw [hfx, hgx]
  rw [integ_def hRfg, integ_def hRf, integ_def hRg]
  rw [PiecewiseConstantWith.integ, PiecewiseConstantWith.integ, PiecewiseConstantWith.integ]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro J _
  by_cases hJ_ne : (J : Set ℝ).Nonempty
  · have h_val : constant_value_on (f + g) (J : Set ℝ) =
        constant_value_on f (J : Set ℝ) + constant_value_on g (J : Set ℝ) := by
      apply ConstantOn.const_eq hJ_ne
      intro x hx
      change f x + g x = constant_value_on f (J : Set ℝ) + constant_value_on g (J : Set ℝ)
      rw [ConstantOn.eq (hRf J ‹_›) hx, ConstantOn.eq (hRg J ‹_›) hx]
    rw [h_val]
    ring
  · rw [Set.not_nonempty_iff_eq_empty] at hJ_ne
    rw [BoundedInterval.length_eq_zero_of_empty hJ_ne]
    ring

/-- Theorem 11.2.16 (b) (Laws of integration) / Exercise 11.2.4 -/
theorem PiecewiseConstantOn.integ_smul {f: ℝ → ℝ} {I: BoundedInterval} (c:ℝ) (hf: PiecewiseConstantOn f I) :
  integ (c • f) I = c * integ f I
   := by
  -- [Exercise solution]
  obtain ⟨P, hP⟩ := hf
  have hPc : PiecewiseConstantWith (c • f) P := by
    intro J hJ
    obtain ⟨d, hd⟩ := hP J hJ
    apply ConstantOn.of_const (c := c * d)
    intro x hx
    have hfx : f x = d := hd ⟨x, hx⟩
    change c * f x = c * d
    rw [hfx]
  rw [integ_def hPc, integ_def hP]
  rw [PiecewiseConstantWith.integ, PiecewiseConstantWith.integ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  by_cases hJ_ne : (J : Set ℝ).Nonempty
  · have h_val : constant_value_on (c • f) (J : Set ℝ) = c * constant_value_on f (J : Set ℝ) := by
      apply ConstantOn.const_eq hJ_ne
      intro x hx
      change c * f x = c * constant_value_on f (J : Set ℝ)
      rw [ConstantOn.eq (hP J hJ) hx]
    rw [h_val]
    ring
  · rw [Set.not_nonempty_iff_eq_empty] at hJ_ne
    rw [BoundedInterval.length_eq_zero_of_empty hJ_ne]
    ring

/-- Theorem 11.2.16 (c) (Laws of integration) / Exercise 11.2.4 -/
theorem PiecewiseConstantOn.integ_sub {f g: ℝ → ℝ} {I: BoundedInterval}
  (hf: PiecewiseConstantOn f I) (hg: PiecewiseConstantOn g I) :
  integ (f - g) I = integ f I - integ g I := by
  -- [Exercise solution]
  have h_eq : f - g = f + (-1 : ℝ) • g := by
    ext x; simp [sub_eq_add_neg]
  rw [h_eq, integ_add hf (hg.smul (-1)), integ_smul (-1) hg]
  ring

/-- Theorem 11.2.16 (d) (Laws of integration) / Exercise 11.2.4 -/
theorem PiecewiseConstantOn.integ_of_nonneg {f: ℝ → ℝ} {I: BoundedInterval} (h: ∀ x ∈ I, 0 ≤ f x)
  (hf: PiecewiseConstantOn f I) :
  0 ≤ integ f I := by
  -- [Exercise solution]
  obtain ⟨P, hP⟩ := hf
  rw [integ_def hP, PiecewiseConstantWith.integ]
  apply Finset.sum_nonneg
  intro J hJ
  by_cases hJ_ne : (J : Set ℝ).Nonempty
  · obtain ⟨x, hx⟩ := hJ_ne
    have hxI : x ∈ I := P.contains J hJ x hx
    have hc_nonneg : 0 ≤ constant_value_on f (J : Set ℝ) := by
      rw [← ConstantOn.eq (hP J hJ) hx]
      exact h x hxI
    exact mul_nonneg hc_nonneg (BoundedInterval.length_nonneg J)
  · rw [Set.not_nonempty_iff_eq_empty] at hJ_ne
    rw [BoundedInterval.length_eq_zero_of_empty hJ_ne, mul_zero]

/-- Theorem 11.2.16 (e) (Laws of integration) / Exercise 11.2.4 -/
theorem PiecewiseConstantOn.integ_mono {f g: ℝ → ℝ} {I: BoundedInterval} (h: ∀ x ∈ I, f x ≤ g x)
  (hf: PiecewiseConstantOn f I) (hg: PiecewiseConstantOn g I) :
  integ f I ≤ integ g I := by
  -- [Exercise solution]
  have h_nonneg : ∀ x ∈ I, 0 ≤ (g - f) x := fun x hx ↦ sub_nonneg.mpr (h x hx)
  have h_int : 0 ≤ integ (g - f) I := integ_of_nonneg h_nonneg (hg.sub hf)
  rw [integ_sub hg hf] at h_int
  linarith

/-- Theorem 11.2.16 (f') (Laws of integration) / Exercise 11.2.4 -/
-- Note: we prove integ_const via integ_const' below.
private theorem PiecewiseConstantOn.integ_const_aux {f : ℝ → ℝ} {I : BoundedInterval} (h : ConstantOn f I) :
  integ f I = (constant_value_on f I) * |I|ₗ := by
  have hbot : PiecewiseConstantWith f (⊥ : Partition I) := by
    intro J hJ
    simp [Partition.mem_def] at hJ
    rw [hJ]
    exact h
  rw [integ_def hbot, PiecewiseConstantWith.integ]
  simp

/-- Theorem 11.2.16 (f) (Laws of integration) / Exercise 11.2.4 -/
theorem PiecewiseConstantOn.integ_const (c: ℝ) (I: BoundedInterval) :
  integ (fun _ ↦ c) I = c * |I|ₗ := by
  -- [Exercise solution]
  rw [integ_const_aux (ConstantOn.of_const' c I)]
  by_cases hI : (I : Set ℝ).Nonempty
  · rw [ConstantOn.const_eq hI (fun _ _ ↦ rfl)]
  · rw [Set.not_nonempty_iff_eq_empty] at hI
    rw [BoundedInterval.length_eq_zero_of_empty hI, mul_zero, mul_zero]

/-- Theorem 11.2.16 (f') (Laws of integration) / Exercise 11.2.4 -/
theorem PiecewiseConstantOn.integ_const' {f:ℝ → ℝ} {I: BoundedInterval} (h: ConstantOn f I) :
  integ f I = (constant_value_on f I) * |I|ₗ := by
  -- [Exercise solution]
  exact integ_const_aux h

open Classical in
private structure ExtendedPartition {I J : BoundedInterval} (hIJ : I ⊆ J)
    (hI_ne : (I : Set ℝ).Nonempty) (P : Partition I) where
  L : BoundedInterval
  R : BoundedInterval
  P_ext : Partition J
  intervals_eq : P_ext.intervals = insert L (insert R P.remove_empty.intervals)
  L_disj_I : ∀ x, x ∈ L → x ∉ I
  R_disj_I : ∀ x, x ∈ R → x ∉ I
  L_not_mem : L ∉ P.remove_empty.intervals
  R_not_mem : R ∉ P.remove_empty.intervals

open Classical in
private noncomputable def makeExtendedPartition {I J : BoundedInterval} (hIJ : I ⊆ J)
    (hI_ne : (I : Set ℝ).Nonempty) (P : Partition I) : ExtendedPartition hIJ hI_ne P := by
  let L : BoundedInterval := if I.a ∈ I then J ∩ Ioo (J.a - 1) I.a else J ∩ Ioc (J.a - 1) I.a
  let R : BoundedInterval := if I.b ∈ I then J ∩ Ioo I.b (J.b + 1) else J ∩ Ico I.b (J.b + 1)
  have hL_sub : L ⊆ J := by
    intro x hx
    dsimp [L] at hx
    split_ifs at hx <;> exact (BoundedInterval.mem_inter _ _ _ |>.mp hx).1
  have hR_sub : R ⊆ J := by
    intro x hx
    dsimp [R] at hx
    split_ifs at hx <;> exact (BoundedInterval.mem_inter _ _ _ |>.mp hx).1
  have hL_disj_I : ∀ x, x ∈ L → x ∉ I := by
    intro x hxL hxI
    have hx_le := (I.subset_Icc x hxI)
    simp [mem_iff] at hx_le
    dsimp [L] at hxL
    split_ifs at hxL with ha
    · have hx2 := (BoundedInterval.mem_inter _ _ _ |>.mp hxL).2
      simp [mem_iff] at hx2
      linarith
    · have hx2 := (BoundedInterval.mem_inter _ _ _ |>.mp hxL).2
      simp [mem_iff] at hx2
      have hxa : x = I.a := le_antisymm hx2.2 hx_le.1
      subst hxa
      exact ha hxI
  have hR_disj_I : ∀ x, x ∈ R → x ∉ I := by
    intro x hxR hxI
    have hx_le := (I.subset_Icc x hxI)
    simp [mem_iff] at hx_le
    dsimp [R] at hxR
    split_ifs at hxR with hb
    · have hx2 := (BoundedInterval.mem_inter _ _ _ |>.mp hxR).2
      simp [mem_iff] at hx2
      linarith
    · have hx2 := (BoundedInterval.mem_inter _ _ _ |>.mp hxR).2
      simp [mem_iff] at hx2
      have hxb : x = I.b := le_antisymm hx_le.2 hx2.1
      subst hxb
      exact hb hxI
  have hL_disj_R : ∀ x, x ∈ L → x ∉ R := by
    intro x hxL hxR
    obtain ⟨y, hy⟩ := hI_ne
    have hy_le := I.subset_Icc y hy
    simp [mem_iff] at hy_le
    have hab : I.a ≤ I.b := le_trans hy_le.1 hy_le.2
    dsimp [L] at hxL
    dsimp [R] at hxR
    by_cases h_eq : I.a = I.b
    · have hy_a : y = I.a := by linarith
      have ha : I.a ∈ I := hy_a ▸ hy
      have hb : I.b ∈ I := (h_eq ▸ hy_a) ▸ hy
      simp only [ha, hb, ↓reduceIte] at hxL hxR
      have hxL' := (BoundedInterval.mem_inter _ _ _ |>.mp hxL).2
      have hxR' := (BoundedInterval.mem_inter _ _ _ |>.mp hxR).2
      simp [mem_iff] at hxL' hxR'
      linarith
    · have hab_lt : I.a < I.b := lt_of_le_of_ne hab h_eq
      have hxa : x ≤ I.a := by
        split_ifs at hxL with ha
        · have hxL' := (BoundedInterval.mem_inter _ _ _ |>.mp hxL).2
          simp [mem_iff] at hxL'; linarith
        · have hxL' := (BoundedInterval.mem_inter _ _ _ |>.mp hxL).2
          simp [mem_iff] at hxL'; linarith
      have hbx : I.b ≤ x := by
        split_ifs at hxR with hb
        · have hxR' := (BoundedInterval.mem_inter _ _ _ |>.mp hxR).2
          simp [mem_iff] at hxR'; linarith
        · have hxR' := (BoundedInterval.mem_inter _ _ _ |>.mp hxR).2
          simp [mem_iff] at hxR'; linarith
      linarith
  have h_cover : ∀ x ∈ J, x ∉ I → x ∈ L ∨ x ∈ R := by
    intro x hxJ hxI
    have hxJ_le := J.subset_Icc x hxJ
    simp [mem_iff] at hxJ_le
    have hx_not_Ioo : x ∉ Ioo I.a I.b := fun h ↦ hxI (I.Ioo_subset x h)
    simp [mem_iff] at hx_not_Ioo
    have h_split : x ≤ I.a ∨ I.b ≤ x := by
      by_contra! h
      exact absurd (hx_not_Ioo h.1) (not_le.mpr h.2)
    rcases h_split with hxa | hbx
    · left
      dsimp [L]
      split_ifs with ha
      · rw [BoundedInterval.mem_inter]
        refine ⟨hxJ, ?_⟩
        simp [mem_iff]
        refine ⟨by linarith, lt_of_le_of_ne hxa fun h_eq ↦ hxI (h_eq ▸ ha)⟩
      · rw [BoundedInterval.mem_inter]
        refine ⟨hxJ, ?_⟩
        simp [mem_iff]
        exact ⟨by linarith, hxa⟩
    · right
      dsimp [R]
      split_ifs with hb
      · rw [BoundedInterval.mem_inter]
        refine ⟨hxJ, ?_⟩
        simp [mem_iff]
        refine ⟨lt_of_le_of_ne hbx fun h_eq ↦ hxI (h_eq ▸ hb), by linarith⟩
      · rw [BoundedInterval.mem_inter]
        refine ⟨hxJ, ?_⟩
        simp [mem_iff]
        exact ⟨hbx, by linarith⟩
  let P₁ := P.remove_empty
  have hL_not_mem : L ∉ P₁.intervals := by
    intro hL
    have hL' : L ∈ P.intervals ∧ (L : Set ℝ).Nonempty := by
      simpa [P₁, Partition.remove_empty] using hL
    obtain ⟨x, hx⟩ := hL'.2
    exact hL_disj_I x hx (P.contains L hL'.1 x hx)
  have hR_not_mem : R ∉ P₁.intervals := by
    intro hR
    have hR' : R ∈ P.intervals ∧ (R : Set ℝ).Nonempty := by
      simpa [P₁, Partition.remove_empty] using hR
    obtain ⟨x, hx⟩ := hR'.2
    exact hR_disj_I x hx (P.contains R hR'.1 x hx)
  refine ⟨L, R, Partition.mk (insert L (insert R P₁.intervals)) ?_ ?_, rfl, hL_disj_I, hR_disj_I, hL_not_mem, hR_not_mem⟩
  · intro x hxJ
    by_cases hxI : x ∈ I
    · obtain ⟨K, ⟨hK, hxK⟩, huniq⟩ := P₁.exists_unique x hxI
      apply ExistsUnique.intro K
      · simp [hK, hxK]
      · intro K' ⟨hK', hxK'⟩
        simp at hK'
        rcases hK' with rfl | rfl | hK'
        · exact absurd hxI (hL_disj_I x hxK')
        · exact absurd hxI (hR_disj_I x hxK')
        · exact huniq K' ⟨hK', hxK'⟩
    · rcases h_cover x hxJ hxI with hxL | hxR
      · apply ExistsUnique.intro L
        · simp [hxL]
        · intro K' ⟨hK', hxK'⟩
          simp at hK'
          rcases hK' with rfl | rfl | hK'
          · rfl
          · exact absurd hxK' (hL_disj_R x hxL)
          · exact absurd (P₁.contains K' hK' x hxK') hxI
      · apply ExistsUnique.intro R
        · simp [hxR]
        · intro K' ⟨hK', hxK'⟩
          simp at hK'
          rcases hK' with rfl | rfl | hK'
          · exact absurd hxR (hL_disj_R x hxK')
          · rfl
          · exact absurd (P₁.contains K' hK' x hxK') hxI
  · intro K hK
    simp at hK
    rcases hK with rfl | rfl | hK
    · exact hL_sub
    · exact hR_sub
    · exact _root_.trans (P₁.contains K hK) hIJ

open Classical in
/-- Theorem 11.2.16 (g) (Laws of integration) / Exercise 11.2.4 -/
theorem PiecewiseConstantOn.of_extend {I J: BoundedInterval} (hIJ: I ⊆ J)
  {f: ℝ → ℝ} (h: PiecewiseConstantOn f I) :
  PiecewiseConstantOn (fun x ↦ if x ∈ I then f x else 0) J := by
  -- [Exercise solution]
  by_cases hI_ne : (I : Set ℝ).Nonempty
  · obtain ⟨P, hP⟩ := h
    let E := makeExtendedPartition hIJ hI_ne P
    use E.P_ext
    intro K hK
    change K ∈ E.P_ext.intervals at hK
    rw [E.intervals_eq] at hK
    simp at hK
    rcases hK with rfl | rfl | hK
    · apply ConstantOn.of_const (c := 0)
      intro x hx
      simp [E.L_disj_I x hx]
    · apply ConstantOn.of_const (c := 0)
      intro x hx
      simp [E.R_disj_I x hx]
    · obtain ⟨c, hc⟩ := hP K hK.1
      apply ConstantOn.of_const (c := c)
      intro x hx
      have hxI : x ∈ I := P.contains K hK.1 x hx
      simp [hxI]
      exact hc ⟨x, hx⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hI_ne
    apply ConstantOn.piecewiseConstantOn
    apply ConstantOn.of_const (c := 0)
    intro x _
    have hxI : x ∉ I := by
      rw [BoundedInterval.mem_iff, hI_ne]
      exact Set.notMem_empty x
    simp [hxI]

open Classical in
/-- Theorem 11.2.16 (g') (Laws of integration) / Exercise 11.2.4 -/
theorem PiecewiseConstantOn.integ_of_extend {I J: BoundedInterval} (hIJ: I ⊆ J)
  {f: ℝ → ℝ} (h: PiecewiseConstantOn f I) :
  integ (fun x ↦ if x ∈ I then f x else 0) J = integ f I := by
  -- [Exercise solution]
  let g : ℝ → ℝ := fun x ↦ if x ∈ I then f x else 0
  by_cases hI_ne : (I : Set ℝ).Nonempty
  · obtain ⟨P, hP⟩ := h
    let E := makeExtendedPartition hIJ hI_ne P
    have hg_pwc : PiecewiseConstantWith g E.P_ext := by
      intro K hK
      change K ∈ E.P_ext.intervals at hK
      rw [E.intervals_eq] at hK
      simp at hK
      rcases hK with rfl | rfl | hK
      · apply ConstantOn.of_const (c := 0)
        intro x hx; simp [g, E.L_disj_I x hx]
      · apply ConstantOn.of_const (c := 0)
        intro x hx; simp [g, E.R_disj_I x hx]
      · obtain ⟨c, hc⟩ := hP K hK.1
        apply ConstantOn.of_const (c := c)
        intro x hx
        have hxI : x ∈ I := P.contains K hK.1 x hx
        simp [g, hxI]
        exact hc ⟨x, hx⟩
    rw [integ_def hg_pwc, integ_def hP, PiecewiseConstantWith.integ_remove_empty P]
    rw [PiecewiseConstantWith.integ, PiecewiseConstantWith.integ, E.intervals_eq]
    have hL_term : constant_value_on g (E.L : Set ℝ) * |E.L|ₗ = 0 := by
      by_cases hL_ne : (E.L : Set ℝ).Nonempty
      · have hL0 : constant_value_on g (E.L : Set ℝ) = 0 := by
          apply ConstantOn.const_eq hL_ne
          intro x hx; simp [g, E.L_disj_I x hx]
        rw [hL0, zero_mul]
      · rw [Set.not_nonempty_iff_eq_empty] at hL_ne
        rw [BoundedInterval.length_eq_zero_of_empty hL_ne, mul_zero]
    have hR_term : constant_value_on g (E.R : Set ℝ) * |E.R|ₗ = 0 := by
      by_cases hR_ne : (E.R : Set ℝ).Nonempty
      · have hR0 : constant_value_on g (E.R : Set ℝ) = 0 := by
          apply ConstantOn.const_eq hR_ne
          intro x hx; simp [g, E.R_disj_I x hx]
        rw [hR0, zero_mul]
      · rw [Set.not_nonempty_iff_eq_empty] at hR_ne
        rw [BoundedInterval.length_eq_zero_of_empty hR_ne, mul_zero]
    have h_insert_R : ∑ K ∈ insert E.R P.remove_empty.intervals,
        constant_value_on g (K : Set ℝ) * |K|ₗ =
          ∑ K ∈ P.remove_empty.intervals, constant_value_on g (K : Set ℝ) * |K|ₗ := by
      rw [Finset.sum_insert E.R_not_mem, hR_term, zero_add]
    have h_insert_L : ∑ K ∈ insert E.L (insert E.R P.remove_empty.intervals),
        constant_value_on g (K : Set ℝ) * |K|ₗ =
          ∑ K ∈ insert E.R P.remove_empty.intervals, constant_value_on g (K : Set ℝ) * |K|ₗ := by
      by_cases hLR : E.L ∈ insert E.R P.remove_empty.intervals
      · rw [Finset.insert_eq_of_mem hLR]
      · rw [Finset.sum_insert hLR, hL_term, zero_add]
    rw [h_insert_L, h_insert_R]
    apply Finset.sum_congr rfl
    intro K hK
    congr 1
    apply constant_value_on_congr
    intro x hx
    have hxI : x ∈ I := P.remove_empty.contains K hK x hx
    simp [g, hxI]
  · rw [Set.not_nonempty_iff_eq_empty] at hI_ne
    have hg0 : ∀ x ∈ (J : Set ℝ), g x = 0 := by
      intro x _
      have hxI : x ∉ I := by rw [BoundedInterval.mem_iff, hI_ne]; exact Set.notMem_empty x
      simp [g, hxI]
    rw [integ_congr hg0, integ_const 0 J, zero_mul]
    obtain ⟨P, hP⟩ := h
    rw [integ_def hP, PiecewiseConstantWith.integ]
    symm
    apply Finset.sum_eq_zero
    intro K hK
    have hK_empty : (K : Set ℝ) = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hxI := P.contains K hK x hx
      rw [BoundedInterval.mem_iff, hI_ne] at hxI
      exact hxI
    rw [BoundedInterval.length_eq_zero_of_empty hK_empty, mul_zero]

private theorem PiecewiseConstantOn.of_subset {I K : BoundedInterval} (hIK : I ⊆ K)
  {f : ℝ → ℝ} (hf : PiecewiseConstantOn f K) : PiecewiseConstantOn f I := by
  obtain ⟨R, hR⟩ := hf
  use Partition.mk (R.intervals.image (fun L ↦ L ∩ I)) ?_ ?_
  · intro M hM
    simp [Partition.mem_def] at hM
    obtain ⟨L, hL, rfl⟩ := hM
    obtain ⟨c, hc⟩ := hR L hL
    apply ConstantOn.of_const (c := c)
    intro x hx
    rw [← BoundedInterval.mem_iff, BoundedInterval.mem_inter] at hx
    exact hc ⟨x, hx.1⟩
  · intro x hx
    obtain ⟨L, ⟨hL, hxL⟩, huniq⟩ := R.exists_unique x (hIK x hx)
    apply ExistsUnique.intro (L ∩ I)
    · simp only [Finset.mem_image, BoundedInterval.mem_inter]
      exact ⟨⟨L, hL, rfl⟩, hxL, hx⟩
    · intro M ⟨hM, hxM⟩
      simp only [Finset.mem_image] at hM
      obtain ⟨L', hL', rfl⟩ := hM
      rw [BoundedInterval.mem_inter] at hxM
      have hLL' : L' = L := huniq L' ⟨hL', hxM.1⟩
      rw [hLL']
  · intro M hM
    simp only [Finset.mem_image] at hM
    obtain ⟨L, _, rfl⟩ := hM
    intro x hx
    rw [BoundedInterval.mem_inter] at hx
    exact hx.2

/-- Theorem 11.2.16 (h) (Laws of integration) / Exercise 11.2.4 -/
theorem PiecewiseConstantOn.of_join {I J K: BoundedInterval} (hIJK: K.joins I J)
  (f: ℝ → ℝ) : PiecewiseConstantOn f K ↔ PiecewiseConstantOn f I ∧ PiecewiseConstantOn f J := by
  -- [Exercise solution]
  have hIK : I ⊆ K := fun x hx ↦ by simp [mem_iff, hIJK.2.1] at hx ⊢; exact Or.inl hx
  have hJK : J ⊆ K := fun x hx ↦ by simp [mem_iff, hIJK.2.1] at hx ⊢; exact Or.inr hx
  constructor
  · intro hfK
    exact ⟨of_subset hIK hfK, of_subset hJK hfK⟩
  · rintro ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩
    use P.join Q hIJK
    intro L hL
    simp [Partition.mem_def] at hL
    rcases hL with hLP | hLQ
    · exact hP L hLP
    · exact hQ L hLQ

/-- Theorem 11.2.16 (h') (Laws of integration) / Exercise 11.2.4 -/
theorem PiecewiseConstantOn.integ_of_join {I J K: BoundedInterval} (hIJK: K.joins I J)
  {f: ℝ → ℝ} (h: PiecewiseConstantOn f K) :
  integ f K = integ f I + integ f J := by
  -- [Exercise solution]
  classical
  obtain ⟨hfI, hfJ⟩ := (of_join hIJK f).mp h
  have hIK : I ⊆ K := fun x hx ↦ by simp [mem_iff, hIJK.2.1] at hx ⊢; exact Or.inl hx
  have hJK : J ⊆ K := fun x hx ↦ by simp [mem_iff, hIJK.2.1] at hx ⊢; exact Or.inr hx
  let gI : ℝ → ℝ := fun x ↦ if x ∈ I then f x else 0
  let gJ : ℝ → ℝ := fun x ↦ if x ∈ J then f x else 0
  have hgI : PiecewiseConstantOn gI K := of_extend hIK hfI
  have hgJ : PiecewiseConstantOn gJ K := of_extend hJK hfJ
  have h_congr : ∀ x ∈ (K : Set ℝ), f x = (gI + gJ) x := by
    intro x hx
    change f x = gI x + gJ x
    have hx_union : x ∈ (I : Set ℝ) ∨ x ∈ (J : Set ℝ) := by
      simpa [hIJK.2.1] using hx
    have hx_disj : ¬ (x ∈ (I : Set ℝ) ∧ x ∈ (J : Set ℝ)) := by
      intro ⟨hxI, hxJ⟩
      have h_empty : x ∈ (I : Set ℝ) ∩ (J : Set ℝ) := ⟨hxI, hxJ⟩
      rw [hIJK.1] at h_empty
      exact h_empty
    rcases hx_union with hxI | hxJ
    · have hxJ : x ∉ J := fun h ↦ hx_disj ⟨hxI, h⟩
      change x ∈ I at hxI
      simp [gI, gJ, hxI, hxJ]
    · have hxI : x ∉ I := fun h ↦ hx_disj ⟨h, hxJ⟩
      change x ∈ J at hxJ
      simp [gI, gJ, hxI, hxJ]
  rw [integ_congr h_congr, integ_add hgI hgJ, integ_of_extend hIK hfI, integ_of_extend hJK hfJ]

end Chapter11
