import Mathlib.Tactic
import Analysis.Section_9_6
import Analysis.Section_10_3
import Analysis.Section_11_9


/-!
# Analysis I, Section 11.10: Consequences of the fundamental theorems

I have attempted to make the translation as faithful a paraphrasing as possible of the
original text. When there is a choice between a more idiomatic Lean solution and a
more faithful translation, I have generally chosen the latter. In particular, there will
be places where the Lean code could be "golfed" to be more elegant and idiomatic, but I
have consciously avoided doing so.

Main constructions and results of this section:
- Integration by parts

-/

namespace Chapter11

open BoundedInterval Chapter9 Chapter10

/-- Proposition 11.10.1 (Integration by parts formula) / Exercise 11.10.1 -/
theorem integ_of_mul_deriv {a b:ℝ} (hab: a ≤ b) {F G: ℝ → ℝ}
  (hF: DifferentiableOn ℝ F (Icc a b)) (hG : DifferentiableOn ℝ G (Icc a b))
  (hF': IntegrableOn (derivWithin F (Icc a b)) (Icc a b))
  (hG': IntegrableOn (derivWithin G (Icc a b)) (Icc a b)) :
  integ (F * derivWithin G (Icc a b)) (Icc a b) = F b * G b - F a * G a -
    integ (G * derivWithin F (Icc a b)) (Icc a b) := by
  -- [Exercise solution]
  have hF_int : IntegrableOn F (Icc a b) := integ_of_cts hF.continuousOn
  have hG_int : IntegrableOn G (Icc a b) := integ_of_cts hG.continuousOn
  have hFG'_int : IntegrableOn (F * derivWithin G (Icc a b)) (Icc a b) :=
    integ_of_mul hF_int hG'
  have hGF'_int : IntegrableOn (G * derivWithin F (Icc a b)) (Icc a b) :=
    integ_of_mul hG_int hF'
  have hsum := hGF'_int.add hFG'_int
  have hFG_diff : DifferentiableOn ℝ (F * G) (Icc a b) := by
    intro x hx
    exact ((hF x hx).hasDerivWithinAt.of_mul (hG x hx).hasDerivWithinAt).differentiableWithinAt
  have hFG_anti : AntiderivOn (F * G)
      (G * derivWithin F (Icc a b) + F * derivWithin G (Icc a b)) (Icc a b) := by
    refine ⟨hFG_diff, ?_⟩
    intro x hx
    have hmul := (hF x hx).hasDerivWithinAt.of_mul (hG x hx).hasDerivWithinAt
    convert hmul using 1
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  have hftc := integ_eq_antideriv_sub hab hsum.1 hFG_anti
  rw [hsum.2] at hftc
  simp only [Pi.mul_apply] at hftc
  linarith

/-- Theorem 11.10.2.  Need to add continuity of α due to our conventions on {name}`α_length` -/
theorem PiecewiseConstantOn.RS_integ_eq_integ_of_mul_deriv
  {a b:ℝ} {α f:ℝ → ℝ}
  (hα_diff: DifferentiableOn ℝ α (Icc a b)) (hαcont: Continuous α)
  (hα': IntegrableOn (derivWithin α (Icc a b)) (Icc a b))
  (hf: PiecewiseConstantOn f (Icc a b)) :
  IntegrableOn (f * derivWithin α (Icc a b)) (Icc a b) ∧
  Chapter11.integ (f * derivWithin α (Icc a b)) (Icc a b) = RS_integ f (Icc a b) α := by
  -- This proof is adapted from the structure of the original text.
  set α' := derivWithin α (Icc a b)
  have hf_integ: IntegrableOn f (Icc a b) := (integ_of_piecewise_const hf).1
  observe hfα'_integ: IntegrableOn (f * α') (Icc a b)
  refine ⟨ hfα'_integ, ?_ ⟩
  obtain ⟨P, hP⟩ := hf
  rw [PiecewiseConstantOn.RS_integ_def hP α, hfα'_integ.split P]
  apply Finset.sum_congr rfl; intro J hJ
  calc
    _ = Chapter11.integ ((constant_value_on f (J:Set ℝ)) • α') J := by
      apply Chapter11.integ_congr; intro x hx
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; congr
      exact (hP J hJ).eq hx
    _ = constant_value_on f (J:Set ℝ) * Chapter11.integ α' J := ((hα'.mono' (P.contains _ hJ)).smul _).2
    _ = _ := by
      congr
      have hJsub (hJab : J.a ≤ J.b) : J ⊆ Ioo (J.a - 1) (J.b + 1) :=
        _root_.trans (subset_Icc J) (by simp [subset_iff, Set.Icc_subset_Ioo_iff hJab])
      obtain hJab | hJab := le_iff_eq_or_lt.mp (length_nonneg J)
      . rw [(integ_on_subsingleton hJab.symm).2]
        simp [le_iff_lt_or_eq] at hJab; obtain hJab | hJab := hJab
        . rw [α_length_of_empty _ (empty_of_lt hJab)]
        rw [α_length_of_cts _ _ _ (hJsub _) hαcont.continuousOn] <;> grind
      simp [length] at hJab
      rw [α_length_of_cts ?_ ?_ ?_ (hJsub ?_) hαcont.continuousOn ]
      . have : Icc J.a J.b ⊆ Icc a b := by
          have := closure_mono $ (subset_iff _ _).mp $ _root_.trans (Ioo_subset J) (P.contains _ hJ)
          simpa [closure_Ioo (show J.a ≠ J.b by linarith), subset_iff] using this
        calc
          _ = Chapter11.integ α' (Icc J.a J.b) := (hα'.mono' this).eq (subset_Icc J) rfl rfl
          _ = _ := by
            convert integ_eq_antideriv_sub (by order) (hα'.mono' this) _
            apply AntiderivOn.mono ⟨ hα_diff, _ ⟩ this
            intros; solve_by_elim [DifferentiableWithinAt.hasDerivWithinAt]
      all_goals linarith

/-- Corollary 11.10.3 -/
theorem RS_integ_eq_integ_of_mul_deriv
  {a b:ℝ} (hab: a < b) {α f:ℝ → ℝ} (hα: Monotone α)
  (hα_diff: DifferentiableOn ℝ α (Icc a b)) (hαcont: Continuous α)
  (hα': IntegrableOn (derivWithin α (Icc a b)) (Icc a b))
  (hf: RS_IntegrableOn f (Icc a b) α) :
  IntegrableOn (f * derivWithin α (Icc a b)) (Icc a b) ∧
  integ (f * derivWithin α (Icc a b)) (Icc a b) = RS_integ f (Icc a b) α := by
  -- This proof is adapted from the structure of the original text.
  set α' := derivWithin α (Icc a b)
  have hfα'_bound: BddOn (f * α') (Icc a b) := by
    have ⟨ M, hM ⟩ := hf.1; have ⟨ N, hN ⟩ := hα'.1
    use M * N; intro x hx; specialize hM _ hx; specialize hN _ hx
    simp [abs_mul]; gcongr; linarith [abs_nonneg (f x)]
  have hα'_nonneg : MajorizesOn α' 0 (Icc a b) := by
    intro x hx
    convert ge_iff_le.mp (derivative_of_monotone _ _ hα (hα_diff x hx))
    rw [←mem_closure_iff_clusterPt]
    simp at hx
    obtain h | h := le_iff_lt_or_eq.mp hx.1
    . apply closure_mono (s := .Ico a x) _
      . simp [closure_Ico (show a ≠ x by linarith), hx.1]
      intro _ _; simp_all; grind
    apply closure_mono (s := .Ioc x b) _
    . simp [closure_Ioc (show x ≠ b by linarith), hx.2]
    intro _ _; simp_all
  have h0 := hf.2
  have h1 : RS_integ f (Icc a b) α ≤ lower_integral (f * α') (Icc a b) := by
    apply le_of_forall_sub_le; intro ε hε
    have ⟨ h, hhminor, hhconst, hh ⟩ :=
      gt_of_lt_lower_RS_integral hf.1 hα (show RS_integ f (Icc a b) α - ε < lower_RS_integral f (Icc a b) α by linarith)
    have := hhconst.RS_integ_eq_integ_of_mul_deriv hα_diff hαcont hα'
    rw [←this.2] at hh
    replace : lower_integral (h * α') (Icc a b) = integ (h * α') (Icc a b) := this.1.2
    have why : lower_integral (h * α') (Icc a b) ≤ lower_integral (f * α') (Icc a b) := by
      -- [Exercise solution]
      have hhα'_bdd : BddOn (h * α') (Icc a b) :=
        (hhconst.RS_integ_eq_integ_of_mul_deriv hα_diff hαcont hα').1.1
      apply csSup_le (integral_bound_lower_nonempty hhα'_bdd)
      intro y hy
      obtain ⟨g, ⟨hg_min, hg_pc⟩, rfl⟩ := hy
      apply integ_le_lower_integral hfα'_bound _ hg_pc
      intro x hx
      have hgx : g x ≤ (h * α') x := hg_min x hx
      have hhx : h x ≤ f x := hhminor x hx
      have hα'x : 0 ≤ α' x := hα'_nonneg x hx
      simp only [Pi.mul_apply] at hgx ⊢
      exact le_trans hgx (mul_le_mul_of_nonneg_right hhx hα'x)
    linarith
  have h2 : upper_integral (f * α') (Icc a b) ≤ RS_integ f (Icc a b) α := by
    apply le_of_forall_pos_le_add; intro ε hε
    have ⟨ h, hhmajor, hhconst, hh ⟩ :=
      lt_of_gt_upper_RS_integral hf.1 hα (show upper_RS_integral f (Icc a b) α + ε > RS_integ f (Icc a b) α by linarith)
    have := hhconst.RS_integ_eq_integ_of_mul_deriv hα_diff hαcont hα'
    rw [←this.2] at hh
    have why : upper_integral (f * α') (Icc a b) ≤ upper_integral (h * α') (Icc a b) := by
      -- [Exercise solution]
      apply le_csInf (integral_bound_upper_nonempty this.1.1)
      intro y hy
      obtain ⟨g, ⟨hg_maj, hg_pc⟩, rfl⟩ := hy
      apply upper_integral_le_integ hfα'_bound _ hg_pc
      intro x hx
      have hgx : (h * α') x ≤ g x := hg_maj x hx
      have hhx : f x ≤ h x := hhmajor x hx
      have hα'x : 0 ≤ α' x := hα'_nonneg x hx
      simp only [Pi.mul_apply] at hgx ⊢
      exact le_trans (mul_le_mul_of_nonneg_right hhx hα'x) hgx
    linarith
  have h3 : lower_integral (f * α') (Icc a b) ≤
    upper_integral (f * α') (Icc a b) := lower_integral_le_upper hfα'_bound
  refine ⟨ ⟨ hfα'_bound, ?_ ⟩, ?_ ⟩ <;> linarith

/-- Lemma 11.10.5 / Exercise 11.10.2 -/
theorem PiecewiseConstantOn.RS_integ_of_comp {a b:ℝ} (hab: a < b) {φ f:ℝ → ℝ}
  (hφ_cont: Continuous φ) (hφ_mono: Monotone φ) (hf: PiecewiseConstantOn f (Icc (φ a) (φ b))) :
  PiecewiseConstantOn (f ∘ φ) (Icc a b) ∧ RS_integ (f ∘ φ) (Icc a b) φ =
    integ f (Icc (φ a) (φ b)) := by
  -- This proof is adapted from the structure of the original text.
  obtain ⟨P', hf⟩ := hf
  set P := P'.remove_empty
  replace hf : PiecewiseConstantWith f P := by
    intro J hJ; simp [P, Partition.mem_def] at hJ; exact hf J hJ.1
  rw [integ_def hf]
  unfold PiecewiseConstantWith.integ
  set φ_inv : P.intervals → Set ℝ := fun J ↦ { x:ℝ | x ∈ Set.Icc a b ∧ φ x ∈ (J:Set ℝ) }
  have hφ_inv_bounded (J: P.intervals) : Bornology.IsBounded (φ_inv J) := by
    apply Bornology.IsBounded.subset (Icc_bounded a b); intro _; aesop
  have hφ_inv_connected (J: P.intervals) : (φ_inv J).OrdConnected := by
    -- [Exercise solution]
    refine ⟨fun x hx y hy z hz ↦ ?_⟩
    have hJ_ord : (J.val : Set ℝ).OrdConnected :=
      ((BoundedInterval.ordConnected_iff (J.val : Set ℝ)).mpr ⟨J.val, rfl⟩).2
    refine ⟨⟨le_trans hx.1.1 hz.1, le_trans hz.2 hy.1.2⟩, ?_⟩
    exact hJ_ord.out hx.2 hy.2 ⟨hφ_mono hz.1, hφ_mono hz.2⟩
  set φ_inv' : P.intervals → BoundedInterval := fun J ↦ ((BoundedInterval.ordConnected_iff _).mp ⟨ hφ_inv_bounded J, hφ_inv_connected J ⟩).choose
  have hφ_inv' (J:P.intervals) : φ_inv J = φ_inv' J :=
    ((BoundedInterval.ordConnected_iff _).mp ⟨ hφ_inv_bounded J, hφ_inv_connected J ⟩).choose_spec
  have hφ_inv_nonempty (J:P.intervals) : (φ_inv J).Nonempty := by
    -- [Exercise solution]
    have hJ_ne : (J.val : Set ℝ).Nonempty := by
      classical
      exact (Finset.mem_filter.mp J.property).2
    obtain ⟨y₀, hy₀⟩ := hJ_ne
    have hy₀_ab : y₀ ∈ Set.Icc (φ a) (φ b) := by
      simpa [mem_iff] using P.contains J.val J.property y₀ hy₀
    obtain ⟨x₀, hx₀, hφx₀⟩ := intermediate_value_Icc hab.le hφ_cont.continuousOn hy₀_ab
    exact ⟨x₀, hx₀, hφx₀.symm ▸ hy₀⟩
  have hφ_inv_const {J:P.intervals} : ConstantOn (f ∘ φ) (φ_inv' J) ∧ constant_value_on (f ∘ φ) (φ_inv' J) = constant_value_on f J := by
    -- [Exercise solution]
    have hconst : ConstantOn (f ∘ φ) (φ_inv' J) := by
      apply ConstantOn.of_const (c := constant_value_on f (J.val : Set ℝ))
      intro x hx
      rw [← hφ_inv' J] at hx
      exact (hf J.val J.property).eq hx.2
    refine ⟨hconst, ?_⟩
    have hne : ((φ_inv' J : BoundedInterval) : Set ℝ).Nonempty := by
      rw [← hφ_inv' J]
      exact hφ_inv_nonempty J
    apply ConstantOn.const_eq hne
    intro x hx
    rw [← hφ_inv' J] at hx
    exact (hf J.val J.property).eq hx.2
  set Q : Partition (Icc a b) := {
    intervals := .image φ_inv' .univ
    exists_unique x := by
      -- [Exercise solution]
      intro hx
      have hx_ab : x ∈ Set.Icc a b := by simpa [mem_iff] using hx
      have hφx : φ x ∈ (Icc (φ a) (φ b) : Set ℝ) := by
        simp only [set_Icc, Set.mem_Icc]
        exact ⟨hφ_mono hx_ab.1, hφ_mono hx_ab.2⟩
      obtain ⟨J, ⟨hJ, hφxJ⟩, huniq⟩ := P.exists_unique (φ x) hφx
      refine ⟨φ_inv' ⟨J, hJ⟩, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
      · rw [mem_iff, ← hφ_inv' ⟨J, hJ⟩]
        exact ⟨hx_ab, hφxJ⟩
      · intro K ⟨hK, hxK⟩
        rw [Finset.mem_image] at hK
        obtain ⟨J', _, rfl⟩ := hK
        rw [mem_iff, ← hφ_inv' J'] at hxK
        have hJ'_eq : J'.val = J := huniq J'.val ⟨J'.property, hxK.2⟩
        have hsub_eq : J' = ⟨J, hJ⟩ := Subtype.ext hJ'_eq
        rw [hsub_eq]
    contains K hK := by
      -- [Exercise solution]
      rw [Finset.mem_image] at hK
      obtain ⟨J, _, rfl⟩ := hK
      intro x hx
      rw [mem_iff, ← hφ_inv' J] at hx
      simpa [mem_iff] using hx.1
  }
  have hfφ_piecewise : PiecewiseConstantWith (f ∘ φ) Q := by
    -- [Exercise solution]
    intro K hK
    simp only [Q, Partition.mem_def, Finset.mem_image, Finset.mem_univ, true_and] at hK
    obtain ⟨J, rfl⟩ := hK
    exact hφ_inv_const.1
  have hfφ_piecewise' : PiecewiseConstantOn (f ∘ φ) (Icc a b) := ⟨ Q, hfφ_piecewise ⟩
  refine ⟨ hfφ_piecewise' , ?_ ⟩
  rw [RS_integ_def hfφ_piecewise]
  unfold PiecewiseConstantWith.RS_integ
  rw [Finset.sum_image, ←Finset.sum_coe_sort (s := P.intervals)]
  . apply Finset.sum_congr rfl
    intro J _
    congr 1
    . exact hφ_inv_const.2
    -- [Exercise solution]
    set K := φ_inv' J
    have hK_eq : (K : Set ℝ) = φ_inv J := (hφ_inv' J).symm
    have hK_ne : (K : Set ℝ).Nonempty := hK_eq ▸ hφ_inv_nonempty J
    obtain ⟨x₀, hx₀K⟩ := hK_ne
    have hx₀_inv : x₀ ∈ φ_inv J := hK_eq ▸ hx₀K
    have hx₀_ab : x₀ ∈ Set.Icc a b := hx₀_inv.1
    have hφx₀J : φ x₀ ∈ (J.val : Set ℝ) := hx₀_inv.2
    have hK_ab : K.a ≤ K.b := by
      by_contra hlt
      have hempty := BoundedInterval.empty_of_lt (not_le.mp hlt)
      rw [hempty] at hx₀K
      exact hx₀K
    have hJ_ab : J.val.a ≤ J.val.b := by
      by_contra hlt
      have hempty := BoundedInterval.empty_of_lt (not_le.mp hlt)
      rw [hempty] at hφx₀J
      exact hφx₀J
    have hK_sub_Icc : ∀ x ∈ (K : Set ℝ), x ∈ Set.Icc K.a K.b := fun x hx ↦ by
      simpa [mem_iff] using K.subset_Icc x hx
    have hJ_sub_Icc : ∀ y ∈ (J.val : Set ℝ), y ∈ Set.Icc J.val.a J.val.b := fun y hy ↦ by
      simpa [mem_iff] using J.val.subset_Icc y hy
    have hx₀_K : x₀ ∈ Set.Icc K.a K.b := hK_sub_Icc x₀ hx₀K
    have hφx₀_J : φ x₀ ∈ Set.Icc J.val.a J.val.b := hJ_sub_Icc (φ x₀) hφx₀J
    have hKa_ge_a : a ≤ K.a := by
      by_contra hlt
      have hlt' : K.a < a := not_le.mp hlt
      rcases eq_or_lt_of_le hK_ab with heq | hKab_lt
      · have hx₀_eq : x₀ = K.a := le_antisymm (by linarith [hx₀_K.2]) hx₀_K.1
        linarith [hx₀_ab.1]
      · set z := (K.a + Min.min K.b a) / 2 with hz_def
        have hz_mem : z ∈ (Ioo K.a K.b : Set ℝ) := by
          simp only [set_Ioo, Set.mem_Ioo]
          constructor <;> linarith [lt_min hKab_lt hlt', min_le_left K.b a]
        have hzK : z ∈ (K : Set ℝ) := K.Ioo_subset z hz_mem
        have hz_inv : z ∈ φ_inv J := hK_eq ▸ hzK
        linarith [hz_inv.1.1, min_le_right K.b a]
    have hKb_le_b : K.b ≤ b := by
      by_contra hlt
      have hlt' : b < K.b := not_le.mp hlt
      rcases eq_or_lt_of_le hK_ab with heq | hKab_lt
      · have hx₀_eq : x₀ = K.b := le_antisymm hx₀_K.2 (by linarith [hx₀_K.1])
        linarith [hx₀_ab.2]
      · set z := (Max.max K.a b + K.b) / 2 with hz_def
        have hz_mem : z ∈ (Ioo K.a K.b : Set ℝ) := by
          simp only [set_Ioo, Set.mem_Ioo]
          constructor <;> linarith [max_lt hKab_lt hlt', le_max_left K.a b]
        have hzK : z ∈ (K : Set ℝ) := K.Ioo_subset z hz_mem
        have hz_inv : z ∈ φ_inv J := hK_eq ▸ hzK
        linarith [hz_inv.1.2, le_max_right K.a b]
    have hJa_ge : φ a ≤ J.val.a := by
      by_contra hlt
      have hlt' : J.val.a < φ a := not_le.mp hlt
      rcases eq_or_lt_of_le hJ_ab with heq | hJab_lt
      · have hφx₀_eq : φ x₀ = J.val.a := le_antisymm (by linarith [hφx₀_J.2]) hφx₀_J.1
        linarith [hφ_mono hx₀_ab.1]
      · set z := (J.val.a + Min.min J.val.b (φ a)) / 2 with hz_def
        have hz_mem : z ∈ (Ioo J.val.a J.val.b : Set ℝ) := by
          simp only [set_Ioo, Set.mem_Ioo]
          constructor <;> linarith [lt_min hJab_lt hlt', min_le_left J.val.b (φ a)]
        have hzJ : z ∈ (J.val : Set ℝ) := J.val.Ioo_subset z hz_mem
        have hz_ab : z ∈ Set.Icc (φ a) (φ b) := by
          simpa [mem_iff] using P.contains J.val J.property z hzJ
        linarith [hz_ab.1, min_le_right J.val.b (φ a)]
    have hJb_le : J.val.b ≤ φ b := by
      by_contra hlt
      have hlt' : φ b < J.val.b := not_le.mp hlt
      rcases eq_or_lt_of_le hJ_ab with heq | hJab_lt
      · have hφx₀_eq : φ x₀ = J.val.b := le_antisymm hφx₀_J.2 (by linarith [hφx₀_J.1])
        linarith [hφ_mono hx₀_ab.2]
      · set z := (Max.max J.val.a (φ b) + J.val.b) / 2 with hz_def
        have hz_mem : z ∈ (Ioo J.val.a J.val.b : Set ℝ) := by
          simp only [set_Ioo, Set.mem_Ioo]
          constructor <;> linarith [max_lt hJab_lt hlt', le_max_left J.val.a (φ b)]
        have hzJ : z ∈ (J.val : Set ℝ) := J.val.Ioo_subset z hz_mem
        have hz_ab : z ∈ Set.Icc (φ a) (φ b) := by
          simpa [mem_iff] using P.contains J.val J.property z hzJ
        linarith [hz_ab.2, le_max_right J.val.a (φ b)]
    have hφKa_eq : φ K.a = J.val.a := by
      apply le_antisymm
      · by_contra hgt
        have hgt' : J.val.a < φ K.a := not_le.mp hgt
        have hφKa_le : φ K.a ≤ J.val.b := le_trans (hφ_mono hx₀_K.1) hφx₀_J.2
        set y := (J.val.a + φ K.a) / 2 with hy_def
        have hyJ : y ∈ (J.val : Set ℝ) := by
          apply J.val.Ioo_subset
          simp only [mem_iff, set_Ioo, Set.mem_Ioo]
          constructor <;> linarith
        have hy_ab : y ∈ Set.Icc (φ a) (φ K.a) := ⟨by linarith, by linarith⟩
        obtain ⟨x, hx_mem, hφx⟩ := intermediate_value_Icc hKa_ge_a hφ_cont.continuousOn hy_ab
        have hx_lt_Ka : x < K.a := by
          by_contra hle
          have := hφ_mono (not_lt.mp hle)
          linarith
        have hx_inv : x ∈ φ_inv J := ⟨⟨hx_mem.1, le_trans hx_mem.2 (le_trans hK_ab hKb_le_b)⟩, hφx.symm ▸ hyJ⟩
        have hxK : x ∈ (K : Set ℝ) := hK_eq ▸ hx_inv
        linarith [(hK_sub_Icc x hxK).1]
      · by_contra hlt
        have hlt' : φ K.a < J.val.a := not_le.mp hlt
        rcases eq_or_lt_of_le hK_ab with heq | hKab_lt
        · have hx₀_eq : x₀ = K.a := le_antisymm (by linarith [hx₀_K.2]) hx₀_K.1
          rw [hx₀_eq] at hφx₀_J
          linarith [hφx₀_J.1]
        · obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt (J.val.a - φ K.a) (by linarith)
          set z := Min.min ((K.a + K.b) / 2) (K.a + δ / 2) with hz_def
          have hz_mem : z ∈ (Ioo K.a K.b : Set ℝ) := by
            simp only [set_Ioo, Set.mem_Ioo]
            constructor <;> linarith [lt_min (show K.a < (K.a + K.b) / 2 by linarith) (show K.a < K.a + δ / 2 by linarith),
              min_le_left ((K.a + K.b) / 2) (K.a + δ / 2)]
          have hzK : z ∈ (K : Set ℝ) := K.Ioo_subset z hz_mem
          have hz_inv : z ∈ φ_inv J := hK_eq ▸ hzK
          have hdist : dist z K.a < δ := by
            rw [Real.dist_eq, abs_of_pos (by simp only [set_Ioo, Set.mem_Ioo] at hz_mem; linarith)]
            linarith [min_le_right ((K.a + K.b) / 2) (K.a + δ / 2)]
          have hφz := hclose hdist
          rw [Real.dist_eq, abs_lt] at hφz
          linarith [(hJ_sub_Icc (φ z) hz_inv.2).1]
    have hφKb_eq : φ K.b = J.val.b := by
      apply le_antisymm
      · by_contra hgt
        have hgt' : J.val.b < φ K.b := not_le.mp hgt
        rcases eq_or_lt_of_le hK_ab with heq | hKab_lt
        · have hx₀_eq : x₀ = K.b := le_antisymm hx₀_K.2 (by linarith [hx₀_K.1])
          rw [hx₀_eq] at hφx₀_J
          linarith [hφx₀_J.2]
        · obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt (φ K.b - J.val.b) (by linarith)
          set z := Max.max ((K.a + K.b) / 2) (K.b - δ / 2) with hz_def
          have hz_mem : z ∈ (Ioo K.a K.b : Set ℝ) := by
            simp only [set_Ioo, Set.mem_Ioo]
            constructor <;> linarith [max_lt (show (K.a + K.b) / 2 < K.b by linarith) (show K.b - δ / 2 < K.b by linarith),
              le_max_left ((K.a + K.b) / 2) (K.b - δ / 2)]
          have hzK : z ∈ (K : Set ℝ) := K.Ioo_subset z hz_mem
          have hz_inv : z ∈ φ_inv J := hK_eq ▸ hzK
          have hdist : dist z K.b < δ := by
            rw [Real.dist_eq, abs_of_neg (by simp only [set_Ioo, Set.mem_Ioo] at hz_mem; linarith)]
            linarith [le_max_right ((K.a + K.b) / 2) (K.b - δ / 2)]
          have hφz := hclose hdist
          rw [Real.dist_eq, abs_lt] at hφz
          linarith [(hJ_sub_Icc (φ z) hz_inv.2).2]
      · by_contra hlt
        have hlt' : φ K.b < J.val.b := not_le.mp hlt
        have hφKb_ge : J.val.a ≤ φ K.b := le_trans hφx₀_J.1 (hφ_mono hx₀_K.2)
        set y := (φ K.b + J.val.b) / 2 with hy_def
        have hyJ : y ∈ (J.val : Set ℝ) := by
          apply J.val.Ioo_subset
          simp only [mem_iff, set_Ioo, Set.mem_Ioo]
          constructor <;> linarith
        have hy_ab : y ∈ Set.Icc (φ K.b) (φ b) := ⟨by linarith, by linarith⟩
        obtain ⟨x, hx_mem, hφx⟩ := intermediate_value_Icc hKb_le_b hφ_cont.continuousOn hy_ab
        have hx_gt_Kb : K.b < x := by
          by_contra hle
          have := hφ_mono (not_lt.mp hle)
          linarith
        have hx_inv : x ∈ φ_inv J := ⟨⟨le_trans hKa_ge_a (le_trans hK_ab hx_mem.1), hx_mem.2⟩, hφx.symm ▸ hyJ⟩
        have hxK : x ∈ (K : Set ℝ) := hK_eq ▸ hx_inv
        linarith [(hK_sub_Icc x hxK).2]
    have hK_len : φ[K]ₗ = φ K.b - φ K.a := by
      apply α_length_of_cts (a := K.a - 1) (b := K.b + 1) (by linarith) hK_ab (by linarith)
      · intro x hx
        have hx_Icc := hK_sub_Icc x (by simpa [mem_iff] using hx)
        simp only [mem_iff, set_Ioo, Set.mem_Ioo]
        constructor <;> linarith [hx_Icc.1, hx_Icc.2]
      · exact hφ_cont.continuousOn
    have hJ_len : |J.val|ₗ = J.val.b - J.val.a := by
      simp [BoundedInterval.length, max_eq_left (sub_nonneg.mpr hJ_ab)]
    rw [hK_len, hφKa_eq, hφKb_eq, hJ_len]
  intro J _ K _ hJK
  set x := (hφ_inv_nonempty J).some
  have h1 : x ∈ φ_inv J := (hφ_inv_nonempty J).some_mem
  have h2 : x ∈ φ_inv K := by rwa [hφ_inv' J, hJK, ←hφ_inv' K] at h1
  simp [φ_inv] at h1 h2
  have h3 : φ x ∈ Icc (φ a) (φ b) := by
    have := P.contains _ J.property
    simp only [subset_iff, mem_iff] at this ⊢
    exact this h1.2
  ext; apply (P.exists_unique _ h3).unique <;> simp [J.property, K.property, mem_iff, h1, h2]

/-- Proposition 11.10.6 (Change of variables formula II). -/
theorem RS_integ_of_comp {a b:ℝ} (hab: a < b) {φ f: ℝ → ℝ}
  (hφ_cont: Continuous φ) (hφ_mono: Monotone φ) (hf: IntegrableOn f (Icc (φ a) (φ b))) :
  RS_IntegrableOn (f ∘ φ) (Icc a b) φ ∧
  RS_integ (f ∘ φ) (Icc a b) φ = integ f (Icc (φ a) (φ b)) := by
  -- This proof is adapted from the structure of the original text.
  have hf_bdd := hf.1
  have hfφ_bdd : BddOn (f ∘ φ) (Icc a b) := by
    -- [Exercise solution]
    obtain ⟨M, hM⟩ := hf_bdd
    refine ⟨M, ?_⟩
    intro x hx
    have hx_ab : x ∈ Set.Icc a b := by simpa [mem_iff] using hx
    have hφx : φ x ∈ (Icc (φ a) (φ b) : Set ℝ) := by
      simp only [set_Icc, Set.mem_Icc]
      exact ⟨hφ_mono hx_ab.1, hφ_mono hx_ab.2⟩
    exact hM (φ x) hφx
  have heq : lower_integral f (Icc (φ a) (φ b)) = upper_integral f (Icc (φ a) (φ b)) := hf.2
  have hupper : upper_RS_integral (f ∘ φ) (Icc a b) φ ≤ upper_integral f (Icc (φ a) (φ b)) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨f_up, hf_upmajor, hf_upconst, hf_up⟩ := lt_of_gt_upper_integral hf.1 (show upper_integral f (Icc (φ a) (φ b)) + ε > integ f (Icc (φ a) (φ b)) by grind)
    have hpc := PiecewiseConstantOn.RS_integ_of_comp hab hφ_cont hφ_mono hf_upconst
    rw [←hpc.2] at hf_up
    have : MajorizesOn (f_up ∘ φ) (f ∘ φ) (Icc a b) := by intro _ _; simp at *; apply hf_upmajor; aesop
    linarith [upper_RS_integral_le_integ hfφ_bdd this hpc.1 hφ_mono]
  have hlower : lower_integral f (Icc (φ a) (φ b)) ≤ lower_RS_integral (f ∘ φ) (Icc a b) φ := by
    apply le_of_forall_sub_le
    intro ε hε
    obtain ⟨f_low, hf_lowminor, hf_lowconst, hf_low⟩ := gt_of_lt_lower_integral hf.1 (show lower_integral f (Icc (φ a) (φ b)) - ε < lower_integral f (Icc (φ a) (φ b)) by grind)
    have hpc := PiecewiseConstantOn.RS_integ_of_comp hab hφ_cont hφ_mono hf_lowconst
    rw [←hpc.2] at hf_low
    have : MinorizesOn (f_low ∘ φ) (f ∘ φ) (Icc a b) := by intro _ _; simp at *; apply hf_lowminor; aesop
    linarith [integ_le_lower_RS_integral hfφ_bdd this hpc.1 hφ_mono]
  have hle : lower_RS_integral (f ∘ φ) (Icc a b) φ ≤ upper_RS_integral (f ∘ φ) (Icc a b) φ :=
    lower_RS_integral_le_upper hfφ_bdd hφ_mono
  refine ⟨ ⟨ hfφ_bdd, ?_ ⟩, ?_ ⟩ <;> linarith

/-- Proposition 11.10.7 (Change of variables formula III). -/
theorem integ_of_comp {a b:ℝ} (hab: a < b) {φ f: ℝ → ℝ}
  (hφ_diff: DifferentiableOn ℝ φ (Icc a b))
  (hφ_cont: Continuous φ) (hφ_mono: Monotone φ)
  (hφ': IntegrableOn (derivWithin φ (Icc a b)) (Icc a b))
  (hf: IntegrableOn f (Icc (φ a) (φ b))) :
  IntegrableOn (f ∘ φ * derivWithin φ (Icc a b)) (Icc a b) ∧
  integ (f ∘ φ * derivWithin φ (Icc a b)) (Icc a b) =
    integ f (Icc (φ a) (φ b)) := by
 have h1 := RS_integ_of_comp hab hφ_cont hφ_mono hf
 have h2 := RS_integ_eq_integ_of_mul_deriv hab hφ_mono hφ_diff hφ_cont hφ' h1.1
 refine ⟨ h2.1, by aesop ⟩

/-- Exercise 11.10.3 -/
example {a b:ℝ} (hab: a < b) {f: ℝ → ℝ} (hf: IntegrableOn f (Icc a b)) :
  IntegrableOn (fun x ↦ f (-x)) (Icc (-b) (-a)) ∧
  integ (fun x ↦ f (-x)) (Icc (-b) (-a)) = integ f (Icc a b) := by
  -- [Exercise solution]
  have _ := hab
  let neg_int : BoundedInterval → BoundedInterval := fun J ↦ match J with
    | Ioo c d => Ioo (-d) (-c)
    | Icc c d => Icc (-d) (-c)
    | Ioc c d => Ico (-d) (-c)
    | Ico c d => Ioc (-d) (-c)
  have hneg_mem : ∀ (J : BoundedInterval) (x : ℝ), x ∈ (neg_int J : Set ℝ) ↔ -x ∈ (J : Set ℝ) := by
    intro J x
    cases J with
    | Ioo c d => simp [neg_int]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    | Icc c d => simp [neg_int]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    | Ioc c d => simp [neg_int]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    | Ico c d => simp [neg_int]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hneg_invol : ∀ J : BoundedInterval, neg_int (neg_int J) = J := by
    intro J
    cases J <;> simp [neg_int]
  have hneg_inj : Function.Injective neg_int := by
    intro J₁ J₂ h
    have := congrArg neg_int h
    simpa [hneg_invol] using this
  have hneg_len : ∀ J : BoundedInterval, |neg_int J|ₗ = |J|ₗ := by
    intro J
    cases J <;> simp [neg_int, BoundedInterval.length] <;> ring_nf
  have hpc_neg : ∀ {g : ℝ → ℝ}, PiecewiseConstantOn g (Icc a b) →
      ∃ hpc : PiecewiseConstantOn (fun x ↦ g (-x)) (Icc (-b) (-a)),
        PiecewiseConstantOn.integ (fun x ↦ g (-x)) (Icc (-b) (-a)) = PiecewiseConstantOn.integ g (Icc a b) := by
    intro g ⟨P, hP⟩
    let Q : Partition (Icc (-b) (-a)) := {
      intervals := P.intervals.image neg_int
      exists_unique x hx := by
        have hnx : -x ∈ (Icc a b : Set ℝ) := by
          simp only [mem_iff, set_Icc, Set.mem_Icc] at hx ⊢
          constructor <;> linarith
        obtain ⟨J, ⟨hJ, hnxJ⟩, huniq⟩ := P.exists_unique (-x) hnx
        refine ⟨neg_int J, ⟨Finset.mem_image_of_mem _ hJ, (hneg_mem J x).mpr hnxJ⟩, ?_⟩
        intro K ⟨hK, hxK⟩
        rw [Finset.mem_image] at hK
        obtain ⟨J', hJ', rfl⟩ := hK
        rw [mem_iff, hneg_mem] at hxK
        rw [huniq J' ⟨hJ', hxK⟩]
      contains K hK := by
        rw [Finset.mem_image] at hK
        obtain ⟨J, hJ, rfl⟩ := hK
        intro x hx
        rw [mem_iff, hneg_mem] at hx
        have hnx := P.contains J hJ (-x) hx
        simp only [mem_iff, set_Icc, Set.mem_Icc] at hnx ⊢
        constructor <;> linarith
    }
    have hQ : PiecewiseConstantWith (fun x ↦ g (-x)) Q := by
      intro K hK
      simp only [Q, Partition.mem_def, Finset.mem_image] at hK
      obtain ⟨J, hJ, rfl⟩ := hK
      obtain ⟨c, hc⟩ := hP J hJ
      apply ConstantOn.of_const (c := c)
      intro x hx
      rw [hneg_mem] at hx
      exact hc ⟨-x, hx⟩
    refine ⟨⟨Q, hQ⟩, ?_⟩
    rw [PiecewiseConstantOn.integ_def hQ, PiecewiseConstantOn.integ_def hP]
    simp only [PiecewiseConstantWith.integ, Q]
    rw [Finset.sum_image (fun J₁ _ J₂ _ h ↦ hneg_inj h)]
    apply Finset.sum_congr rfl
    intro J hJ
    rw [hneg_len J]
    by_cases hne : (J : Set ℝ).Nonempty
    · obtain ⟨y, hy⟩ := hne
      have hne' : (neg_int J : Set ℝ).Nonempty := ⟨-y, (hneg_mem J (-y)).mpr (by simpa using hy)⟩
      have hc : constant_value_on (fun x ↦ g (-x)) (neg_int J : Set ℝ) = constant_value_on g (J : Set ℝ) := by
        apply ConstantOn.const_eq hne'
        intro x hx
        rw [hneg_mem] at hx
        exact (hP J hJ).eq hx
      rw [hc]
    · rw [BoundedInterval.length_of_empty (Set.not_nonempty_iff_eq_empty.mp hne), mul_zero, mul_zero]
  set f' : ℝ → ℝ := fun x ↦ f (-x)
  have hf'_bdd : BddOn f' (Icc (-b) (-a)) := by
    obtain ⟨M, hM⟩ := hf.1
    refine ⟨M, ?_⟩
    intro x hx
    have hnx : -x ∈ (Icc a b : Set ℝ) := by
      simp only [set_Icc, Set.mem_Icc] at hx ⊢
      constructor <;> linarith
    exact hM (-x) hnx
  have hupper : upper_integral f' (Icc (-b) (-a)) ≤ integ f (Icc a b) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨g, hgmaj, hgconst, hgint⟩ :=
      lt_of_gt_upper_integral hf.1 (show upper_integral f (Icc a b) < integ f (Icc a b) + ε by unfold integ; linarith)
    obtain ⟨hg'const, hg'int⟩ := hpc_neg hgconst
    have hg'maj : MajorizesOn (fun x ↦ g (-x)) f' (Icc (-b) (-a)) := by
      intro x hx
      have hnx : -x ∈ (Icc a b : Set ℝ) := by
        simp only [set_Icc, Set.mem_Icc] at hx ⊢
        constructor <;> linarith
      exact hgmaj (-x) hnx
    have hle := upper_integral_le_integ hf'_bdd hg'maj hg'const
    change upper_integral f' (Icc (-b) (-a)) ≤ PiecewiseConstantOn.integ (fun x ↦ g (-x)) (Icc (-b) (-a)) at hle
    linarith
  have hlower : integ f (Icc a b) ≤ lower_integral f' (Icc (-b) (-a)) := by
    apply le_of_forall_sub_le
    intro ε hε
    obtain ⟨h, hhmin, hhconst, hhint⟩ :=
      gt_of_lt_lower_integral hf.1 (show integ f (Icc a b) - ε < lower_integral f (Icc a b) by unfold integ; linarith [hf.2])
    obtain ⟨hh'const, hh'int⟩ := hpc_neg hhconst
    have hh'min : MinorizesOn (fun x ↦ h (-x)) f' (Icc (-b) (-a)) := by
      intro x hx
      have hnx : -x ∈ (Icc a b : Set ℝ) := by
        simp only [set_Icc, Set.mem_Icc] at hx ⊢
        constructor <;> linarith
      exact hhmin (-x) hnx
    have hle := integ_le_lower_integral hf'_bdd hh'min hh'const
    change PiecewiseConstantOn.integ (fun x ↦ h (-x)) (Icc (-b) (-a)) ≤ lower_integral f' (Icc (-b) (-a)) at hle
    linarith
  have hlu := lower_integral_le_upper hf'_bdd
  refine ⟨⟨hf'_bdd, by linarith⟩, ?_⟩
  unfold integ
  linarith

/- Exercise 11.10.4: state and prove a version of `integ_of_comp` in which `φ` is `Antitone` rather than `Monotone`. -/

end Chapter11
