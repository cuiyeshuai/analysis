import Mathlib.Tactic
import Analysis.Section_9_3
import Analysis.Section_9_4


/-!
# Analysis I, Section 9.7: The intermediate value theorem

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text.  When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter.  In particular, there will be places where
the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- The intermediate value theorem.
-/

namespace Chapter9

/-- Theorem 9.7.1 (Intermediate value theorem) -/
theorem intermediate_value {a b:ℝ} (hab: a < b) {f:ℝ → ℝ} (hf: ContinuousOn f (.Icc a b)) {y:ℝ} (hy: y ∈ Set.Icc (f a) (f b) ∨ y ∈ Set.Icc (f b) (f a)) :
  ∃ c ∈ Set.Icc a b, f c = y := by
  -- This proof is written to follow the structure of the original text.
  obtain hy_left | hy_right := hy
  . by_cases hya : y = f a; use a; grind
    by_cases hyb : y = f b; use b; grind
    simp at hy_left
    replace hya : f a < y := by grind
    replace hyb : y < f b := by grind
    set E := {x | x ∈ Set.Icc a b ∧ f x < y}
    have hE : E ⊆ .Icc a b := fun x ⟨hx₁, hx₂⟩ ↦ hx₁
    have hE_bdd : BddAbove E := bddAbove_Icc.mono hE
    have hEa : a ∈ E := by simp [E, hya, le_of_lt hab]
    have hE_nonempty : E.Nonempty := by use a
    set c := sSup E
    have hc : c ∈ Set.Icc a b := by
      simp; constructor
      . solve_by_elim [le_csSup]
      convert csSup_le_csSup bddAbove_Icc hE_nonempty hE
      grind [csSup_Icc]
    use c, hc
    have hfc_upper : f c ≤ y := by
      have hxe (n:ℕ) : ∃ x ∈ E, c - 1/(n+1:ℝ) < x := by
        have : 1/(n+1:ℝ) > 0 := by positivity
        replace : c - 1/(n+1:ℝ) < sSup E := by linarith
        solve_by_elim [exists_lt_of_lt_csSup]
      set x := fun n ↦ (hxe n).choose
      have hx1 (n:ℕ) : x n ∈ E := (hxe n).choose_spec.1
      have hx2 (n:ℕ) : c - 1/(n+1:ℝ) < x n := (hxe n).choose_spec.2
      have : Filter.atTop.Tendsto x (nhds c) := by
        apply Filter.Tendsto.squeeze (g := fun j ↦ c - 1/(j+1:ℝ)) (h := fun j ↦ c) (f := x)
        . convert tendsto_one_div_add_atTop_nhds_zero_nat.const_sub c;simp
        . exact tendsto_const_nhds
        . exact fun n ↦ le_of_lt (hx2 n)
        exact fun n ↦ le_csSup hE_bdd (hx1 n)
      replace := this.comp_of_continuous (hf.continuousWithinAt hc) (fun n ↦ hE (hx1 n))
      have hfxny (n:ℕ) : f (x n) ≤ y := by specialize hx1 n; simp [E] at hx1; grind
      exact le_of_tendsto' this hfxny
    have hne : c < b := by grind
    have hfc_lower : y ≤ f c := by
      have : ∃ N:ℕ, ∀ n ≥ N, (c+1/(n+1:ℝ)) < b := by
        obtain ⟨N, hN⟩ := exists_nat_gt (1/(b-c))
        use N; intro n hn
        have hpos : 0 < b-c := by linarith
        have : 1/(n+1:ℝ) < b-c := by rw [one_div_lt] <;> (try positivity); apply hN.trans; norm_cast; linarith
        linarith
      obtain ⟨N, hN⟩ := this
      have hmem : ∀ n ≥ N, (c + 1/(n+1:ℝ)) ∈ Set.Icc a b := by
        intro n hn
        simp [-one_div, le_of_lt (hN n hn)]
        have : 1/(n+1:ℝ) > 0 := by positivity
        replace : c + 1/(n+1:ℝ) > c := by linarith
        grind
      have : ∀ n ≥ N, c + 1/(n+1:ℝ) ∉ E := by
        intro n _
        have : 1/(n+1:ℝ) > 0 := by positivity
        replace : c + 1/(n+1:ℝ) > c := by linarith
        solve_by_elim [notMem_of_csSup_lt]
      replace : ∀ n ≥ N, f (c + 1/(n+1:ℝ)) ≥ y := by
        intro n hn; specialize this n hn; contrapose! this
        simp [E]
        have := hmem n hn
        simp_all
      have hconv : Filter.atTop.Tendsto (fun n:ℕ ↦ c + 1/(n+1:ℝ)) (nhds c) := by
        convert tendsto_one_div_add_atTop_nhds_zero_nat.const_add c; simp
      replace hf := (hf.continuousWithinAt hc).tendsto
      rw [nhdsWithin.eq_1] at hf
      have hconv' : Filter.atTop.Tendsto (fun n:ℕ ↦ c + 1/(n+1:ℝ)) (.principal (.Icc a b)) := by
        simp [-one_div, -Set.mem_Icc]; use N
      replace hconv' := Filter.tendsto_inf.mpr ⟨ hconv, hconv' ⟩
      apply ge_of_tendsto (hf.comp hconv') _
      simp [-one_div]; use N
    linarith
  · -- [Exercise solution]
    by_cases hya : y = f a
    · use a
      exact ⟨⟨le_refl a, le_of_lt hab⟩, hya.symm⟩
    by_cases hyb : y = f b
    · use b
      exact ⟨⟨le_of_lt hab, le_refl b⟩, hyb.symm⟩
    simp only [Set.mem_Icc] at hy_right
    have hy_gt : f b < y := lt_of_le_of_ne hy_right.1 (Ne.symm hyb)
    have hy_lt : y < f a := lt_of_le_of_ne hy_right.2 hya
    set E := {x | x ∈ Set.Icc a b ∧ y < f x}
    have hE : E ⊆ .Icc a b := fun x ⟨hx₁, _⟩ ↦ hx₁
    have hE_bdd : BddAbove E := bddAbove_Icc.mono hE
    have hEa : a ∈ E := ⟨⟨le_refl a, le_of_lt hab⟩, hy_lt⟩
    have hE_nonempty : E.Nonempty := ⟨a, hEa⟩
    set c := sSup E
    have hc : c ∈ Set.Icc a b := by
      constructor
      · exact le_csSup hE_bdd hEa
      · exact csSup_le hE_nonempty (fun x hx ↦ (hE hx).2)
    use c, hc
    have hfc_lower : y ≤ f c := by
      have hxe (n : ℕ) : ∃ x ∈ E, c - 1 / (n + 1 : ℝ) < x := by
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        have hlt : c - 1 / (n + 1 : ℝ) < sSup E := by linarith
        exact exists_lt_of_lt_csSup hE_nonempty hlt
      set x := fun n ↦ (hxe n).choose
      have hx1 (n : ℕ) : x n ∈ E := (hxe n).choose_spec.1
      have hx2 (n : ℕ) : c - 1 / (n + 1 : ℝ) < x n := (hxe n).choose_spec.2
      have hconv : Filter.atTop.Tendsto x (nhds c) := by
        apply Filter.Tendsto.squeeze (g := fun j ↦ c - 1 / (j + 1 : ℝ)) (h := fun _ ↦ c) (f := x)
        · convert tendsto_one_div_add_atTop_nhds_zero_nat.const_sub c
          simp
        · exact tendsto_const_nhds
        · exact fun n ↦ le_of_lt (hx2 n)
        · exact fun n ↦ le_csSup hE_bdd (hx1 n)
      have hfx_conv := hconv.comp_of_continuous (hf.continuousWithinAt hc) (fun n ↦ hE (hx1 n))
      have hfxny (n : ℕ) : y ≤ f (x n) := le_of_lt (hx1 n).2
      exact ge_of_tendsto hfx_conv (Filter.Eventually.of_forall hfxny)
    have hne : c < b := by
      by_contra hcb
      have hcb_eq : c = b := le_antisymm hc.2 (not_lt.mp hcb)
      rw [hcb_eq] at hfc_lower
      linarith
    have hfc_upper : f c ≤ y := by
      have hN_exists : ∃ N : ℕ, ∀ n ≥ N, c + 1 / (n + 1 : ℝ) < b := by
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (b - c))
        use N
        intro n hn
        have hpos : 0 < b - c := by linarith
        have h1 : 1 / (n + 1 : ℝ) < b - c := by
          rw [one_div_lt (by positivity) hpos]
          apply hN.trans
          norm_cast
          linarith
        linarith
      obtain ⟨N, hN⟩ := hN_exists
      have hmem : ∀ n ≥ N, (c + 1 / (n + 1 : ℝ)) ∈ Set.Icc a b := by
        intro n hn
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        exact ⟨by linarith [hc.1], le_of_lt (hN n hn)⟩
      have hnotE : ∀ n ≥ N, c + 1 / (n + 1 : ℝ) ∉ E := by
        intro n _
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        have hgt : c < c + 1 / (n + 1 : ℝ) := by linarith
        exact notMem_of_csSup_lt hgt hE_bdd
      have hf_le : ∀ n ≥ N, f (c + 1 / (n + 1 : ℝ)) ≤ y := by
        intro n hn
        by_contra hlt
        push Not at hlt
        exact hnotE n hn ⟨hmem n hn, hlt⟩
      have hconv : Filter.atTop.Tendsto (fun n : ℕ ↦ c + 1 / (n + 1 : ℝ)) (nhds c) := by
        convert tendsto_one_div_add_atTop_nhds_zero_nat.const_add c
        simp
      have hfc_tendsto := (hf.continuousWithinAt hc).tendsto
      rw [nhdsWithin.eq_1] at hfc_tendsto
      have hconv' : Filter.atTop.Tendsto (fun n : ℕ ↦ c + 1 / (n + 1 : ℝ)) (.principal (.Icc a b)) := by
        rw [Filter.tendsto_principal]
        rw [Filter.eventually_atTop]
        exact ⟨N, hmem⟩
      have hconv_within := Filter.tendsto_inf.mpr ⟨hconv, hconv'⟩
      apply le_of_tendsto (hfc_tendsto.comp hconv_within)
      rw [Filter.eventually_atTop]
      exact ⟨N, hf_le⟩
    linarith

open Classical in
noncomputable abbrev f_9_7_1 : ℝ → ℝ := fun x ↦ if x ≤ 0 then -1 else 1

example : 0 ∈ Set.Icc (f_9_7_1 (-1)) (f_9_7_1 1) ∧ ¬ ∃ x ∈ Set.Icc (-1) 1, f_9_7_1 x = 0 := by
  -- [Exercise solution]
  constructor
  · have h1 : f_9_7_1 (-1) = -1 := by
      simp [f_9_7_1]
    have h2 : f_9_7_1 1 = 1 := by
      simp [f_9_7_1]
    rw [h1, h2]
    norm_num
  · rintro ⟨x, _, hx⟩
    by_cases hx0 : x ≤ 0
    · simp [f_9_7_1, hx0] at hx
    · simp [f_9_7_1, hx0] at hx

/-- Remark 9.7.2 -/
abbrev f_9_7_2 : ℝ → ℝ := fun x ↦ x^3 - x

example : f_9_7_2 (-2) = -6 := by
  -- [Exercise solution]
  norm_num [f_9_7_2]
example : f_9_7_2 2 = 6 := by
  -- [Exercise solution]
  norm_num [f_9_7_2]
example : f_9_7_2 (-1) = 0 := by
  -- [Exercise solution]
  norm_num [f_9_7_2]
example : f_9_7_2 0 = 0 := by
  -- [Exercise solution]
  norm_num [f_9_7_2]
example : f_9_7_2 1 = 0 := by
  -- [Exercise solution]
  norm_num [f_9_7_2]

/-- Remark 9.7.3 -/
example : ∃ x:ℝ, 0 ≤ x ∧ x ≤ 2 ∧ x^2 = 2 := by
  -- [Exercise solution]
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  have hf : ContinuousOn f (.Icc 0 2) := (continuous_pow 2).continuousOn
  have hy : (2 : ℝ) ∈ Set.Icc (f 0) (f 2) := by
    norm_num [f]
  obtain ⟨c, hc, hfc⟩ := intermediate_value (by norm_num : (0 : ℝ) < 2) hf (Or.inl hy)
  exact ⟨c, hc.1, hc.2, hfc⟩

/-- Corollary 9.7.4 (Images of continuous functions) / Exercise 9.7.1 -/
theorem continuous_image_Icc {a b:ℝ} (hab: a < b) {f:ℝ → ℝ} (hf: ContinuousOn f (.Icc a b)) {y:ℝ} (hy: sInf (f '' .Icc a b) ≤ y ∧ y ≤ sSup (f '' .Icc a b)) : ∃ c ∈ Set.Icc a b, f c = y := by
  -- [Exercise solution]
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr (le_of_lt hab)
  obtain ⟨xmin, hxmin, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  obtain ⟨xmax, hxmax, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf
  have hsInf : sInf (f '' .Icc a b) = f xmin := by
    apply IsLeast.csInf_eq
    exact ⟨⟨xmin, hxmin, rfl⟩, fun z ⟨x, hx, hzx⟩ ↦ hzx ▸ hmin hx⟩
  have hsSup : sSup (f '' .Icc a b) = f xmax := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨xmax, hxmax, rfl⟩, fun z ⟨x, hx, hzx⟩ ↦ hzx ▸ hmax hx⟩
  rw [hsInf, hsSup] at hy
  rcases lt_trichotomy xmin xmax with hlt | heq | hgt
  · have hsub : Set.Icc xmin xmax ⊆ Set.Icc a b := Set.Icc_subset_Icc hxmin.1 hxmax.2
    obtain ⟨c, hc, hfc⟩ := intermediate_value hlt (hf.mono hsub) (Or.inl hy)
    exact ⟨c, hsub hc, hfc⟩
  · subst heq
    have hfy : f xmin = y := le_antisymm hy.1 hy.2
    exact ⟨xmin, hxmin, hfy⟩
  · have hsub : Set.Icc xmax xmin ⊆ Set.Icc a b := Set.Icc_subset_Icc hxmax.1 hxmin.2
    obtain ⟨c, hc, hfc⟩ := intermediate_value hgt (hf.mono hsub) (Or.inr hy)
    exact ⟨c, hsub hc, hfc⟩

theorem continuous_image_Icc' {a b:ℝ} (hab: a < b) {f:ℝ → ℝ} (hf: ContinuousOn f (.Icc a b)) : f '' .Icc a b = .Icc (sInf (f '' .Icc a b)) (sSup (f '' .Icc a b)) := by
  -- [Exercise solution]
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr (le_of_lt hab)
  obtain ⟨xmin, hxmin, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  obtain ⟨xmax, hxmax, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf
  have hbdd_below : BddBelow (f '' .Icc a b) := by
    use f xmin
    rintro z ⟨x, hx, rfl⟩
    exact hmin hx
  have hbdd_above : BddAbove (f '' .Icc a b) := by
    use f xmax
    rintro z ⟨x, hx, rfl⟩
    exact hmax hx
  ext y
  constructor
  · intro hy
    exact ⟨csInf_le hbdd_below hy, le_csSup hbdd_above hy⟩
  · intro hy
    obtain ⟨c, hc, hfc⟩ := continuous_image_Icc hab hf hy
    exact ⟨c, hc, hfc⟩

/-- Exercise 9.7.2 -/
theorem exists_fixed_pt {f:ℝ → ℝ} (hf: ContinuousOn f (.Icc 0 1)) (hmap: f '' .Icc 0 1 ⊆ .Icc 0 1) : ∃ x ∈ Set.Icc 0 1, f x = x := by
  -- [Exercise solution]
  let g : ℝ → ℝ := fun x ↦ f x - x
  have hg : ContinuousOn g (.Icc 0 1) := hf.sub continuousOn_id
  have h0 : f 0 ∈ Set.Icc (0 : ℝ) 1 := hmap ⟨0, ⟨le_refl 0, zero_le_one⟩, rfl⟩
  have h1 : f 1 ∈ Set.Icc (0 : ℝ) 1 := hmap ⟨1, ⟨zero_le_one, le_refl 1⟩, rfl⟩
  have hg0 : 0 ≤ g 0 := by
    dsimp [g]
    linarith [h0.1]
  have hg1 : g 1 ≤ 0 := by
    dsimp [g]
    linarith [h1.2]
  have hy : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨hg1, hg0⟩
  obtain ⟨x, hx, hgx⟩ := intermediate_value (by norm_num : (0 : ℝ) < 1) hg (Or.inr hy)
  refine ⟨x, hx, ?_⟩
  dsimp [g] at hgx
  linarith

end Chapter9
