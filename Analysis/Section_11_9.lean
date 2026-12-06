import Mathlib.Tactic
import Mathlib.Topology.ContinuousOn
import Analysis.Section_7_3
import Analysis.Section_9_4
import Analysis.Section_9_8
import Analysis.Section_10_1
import Analysis.Section_10_2
import Analysis.Section_11_6
import Analysis.Section_11_8


/-!
# Analysis I, Section 11.9: The two fundamental theorems of calculus

I have attempted to make the translation as faithful a paraphrasing as possible of the
original text. When there is a choice between a more idiomatic Lean solution and a
more faithful translation, I have generally chosen the latter. In particular, there will
be places where the Lean code could be "golfed" to be more elegant and idiomatic, but I
have consciously avoided doing so.

Main constructions and results of this section:
- The fundamental theorems of calculus.
-/

namespace Chapter11
open Chapter9 Chapter10 BoundedInterval

/-- Theorem 11.9.1 (First Fundamental Theorem of Calculus). -/
theorem cts_of_integ {a b:ℝ} {f:ℝ → ℝ} (hf: IntegrableOn f (Icc a b)) :
  ContinuousOn (fun x => integ f (Icc a x)) (.Icc a b) := by
  -- This proof is written to follow the structure of the original text.
  set F : ℝ → ℝ := fun x => integ f (Icc a x)
  obtain ⟨M, hM⟩ := hf.1
  have {x y:ℝ} (hxy: x < y) (hx: x ∈ Set.Icc a b) (hy: y ∈ Set.Icc a b) : |F y - F x| ≤ M * (y - x) := by
    simp at hx hy
    have := ((hf.join (join_Icc_Ioc hy.1 hy.2)).1.join (join_Icc_Ioc hx.1 (le_of_lt hxy))).2
    simp [F, this.2, abs_le']
    constructor
    . convert this.1.mono (g := fun _ ↦ M) (IntegrableOn.const _ _).1 _
      . simp [IntegrableOn.const, le_of_lt hxy]
      intro z hz
      specialize hM z ?_
      . simp at *; grind
      grind [abs_le']
    rw [neg_le]
    convert (IntegrableOn.const _ _).1.mono (f := fun _ ↦ -M) this.1 _
    . simp [IntegrableOn.const, le_of_lt hxy]
    intro z hz
    specialize hM z ?_
    . simp at *; grind
    grind [abs_le']
  replace {x y:ℝ} (hx: x ∈ Set.Icc a b) (hy: y ∈ Set.Icc a b) :
    |F y - F x| ≤ M * |x-y| := by
    obtain h | rfl | h := lt_trichotomy x y
    . simp [abs_of_neg (show x-y < 0 by linarith), this h hx hy]
    . simp
    . simp [abs_of_pos (show 0 < x-y by linarith), abs_sub_comm, this h hy hx]
  replace : UniformContinuousOn F (.Icc a b) := by
    simp [Metric.uniformContinuousOn_iff, Real.dist_eq, -Set.mem_Icc]
    intro ε hε
    use (ε/(max M 1)), (by positivity)
    intro x hx y hy hxy
    calc
      _ = |F y - F x| := by rw [abs_sub_comm]
      _ ≤ M * |x-y| := this hx hy
      _ ≤ (max M 1) * |x-y| := by gcongr; apply le_max_left
      _ < (max M 1) * (ε / (max M 1)) := by gcongr
      _ = _ := by field_simp
  exact ContinuousOn.ofUniformContinuousOn F this

theorem deriv_of_integ {a b:ℝ} (hab: a < b) {f:ℝ → ℝ} (hf: IntegrableOn f (Icc a b))
  {x₀:ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hcts: ContinuousWithinAt f (Icc a b) x₀) :
  HasDerivWithinAt (fun x => integ f (Icc a x)) (f x₀) (.Icc a b) x₀ := by
  -- This proof is written to follow the structure of the original text.
  rw [HasDerivWithinAt.iff_approx_linear]
  simp [(ContinuousWithinAt.tfae _ f x₀).out 1 3] at hcts
  peel hcts with ε hε δ hδ hconv; intro y hy hyδ
  obtain hx₀y | rfl | hx₀y := lt_trichotomy x₀ y
  . have := ((hf.join (join_Icc_Ioc hy.1 hy.2)).1.join (join_Icc_Ioc hx₀.1 (le_of_lt hx₀y))).2
    simp [this.2, abs_le', abs_of_pos (show 0 < y - x₀ by linarith)]
    have h1 := this.1.mono (g := fun _ ↦ f x₀ + ε) (IntegrableOn.const _ _).1 ?_
    have h2 := (IntegrableOn.const _ _).1.mono (f := fun _ ↦ f x₀ - ε) this.1 ?_
    . simp [IntegrableOn.const, le_of_lt hx₀y] at h1 h2
      constructor
      . convert h1 using 1; ring
      . simp [←sub_nonneg] at *; convert h2 using 1; ring
    all_goals intro z hz; simp [abs_lt] at *; specialize hconv z ?_ ?_ ?_ ?_ <;> linarith
  . simp
  . -- [Exercise solution]
    have := ((hf.join (join_Icc_Ioc hx₀.1 hx₀.2)).1.join (join_Icc_Ioc hy.1 (le_of_lt hx₀y))).2
    simp [this.2, abs_le', abs_of_neg (show y - x₀ < 0 by linarith)]
    have h1 := this.1.mono (g := fun _ ↦ f x₀ + ε) (IntegrableOn.const _ _).1 ?_
    have h2 := (IntegrableOn.const _ _).1.mono (f := fun _ ↦ f x₀ - ε) this.1 ?_
    . simp only [IntegrableOn.const, length, BoundedInterval.a, BoundedInterval.b,
        max_eq_left (sub_nonneg.mpr hx₀y.le)] at h1 h2
      constructor <;> linarith
    all_goals intro z hz; simp [abs_lt] at *; specialize hconv z ?_ ?_ ?_ ?_ <;> linarith

/-- Example 11.9.2 -/
theorem IntegrableOn.of_f_9_8_5 : IntegrableOn f_9_8_5 (Icc 0 1) :=
  integ_of_monotone (StrictMonoOn.of_f_9_8_5.mono (by simp)).monotoneOn

noncomputable abbrev F_11_9_2 := fun x ↦ integ f_9_8_5 (Icc 0 x)

theorem ContinuousOn.of_F_11_9_2 : ContinuousOn F_11_9_2 (.Icc 0 1) := cts_of_integ IntegrableOn.of_f_9_8_5

theorem DifferentiableOn.of_F_11_9_2 {x:ℝ} (hx: ¬ ∃ r:ℚ, x = r) (hx': x ∈ Set.Icc 0 1) :
  DifferentiableWithinAt ℝ F_11_9_2 (.Icc 0 1) x := by
  have := deriv_of_integ (show 0 < 1 by norm_num) .of_f_9_8_5 hx' (ContinuousAt.of_f_9_8_5 hx).continuousWithinAt
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt] at this
  exact ⟨_, this⟩

/-- Exercise 11.9.1 -/
theorem DifferentiableOn.of_F_11_9_2' {q:ℚ} (hq: (q:ℝ) ∈ Set.Ioo 0 1) : ¬ DifferentiableWithinAt ℝ F_11_9_2 (.Icc 0 1) q := by
  -- [Exercise solution]
  intro hdiff
  rw [DifferentiableWithinAt.iff] at hdiff
  obtain ⟨L, hL⟩ := hdiff
  rw [HasDerivWithinAt.iff_approx_linear] at hL
  have hg_pos : 0 < g_9_8_5 q := zpow_pos (by norm_num) _
  obtain ⟨δ, hδ, happrox⟩ := hL (g_9_8_5 q / 3) (by positivity)
  have hq_mem : (q : ℝ) ∈ Set.Ioo 0 1 := hq
  simp only [Set.mem_Ioo] at hq_mem
  have hg_sum : Summable g_9_8_5 := by
    have hnat : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hnat' : Summable (fun n : ℕ ↦ g_9_8_5 (q_9_8_5 n)) := by
      refine hnat.congr fun n ↦ ?_
      simp [g_9_8_5, zpow_neg]
    exact (Equiv.summable_iff q_9_8_5).mp hnat'
  have hjump : ∀ z : ℝ, (q : ℝ) < z → f_9_8_5 q + g_9_8_5 q ≤ f_9_8_5 z := by
    intro z hqz
    have hfq_eq : f_9_8_5 q = ∑' r : ℚ, Set.indicator {r : ℚ | (r : ℝ) < q} g_9_8_5 r :=
      tsum_subtype {r : ℚ | (r : ℝ) < q} g_9_8_5
    have hfz_eq : f_9_8_5 z = ∑' r : ℚ, Set.indicator {r : ℚ | (r : ℝ) < z} g_9_8_5 r :=
      tsum_subtype {r : ℚ | (r : ℝ) < z} g_9_8_5
    have hgq_eq : g_9_8_5 q = ∑' r : ℚ, Set.indicator ({q} : Set ℚ) g_9_8_5 r := by
      rw [tsum_eq_single q (fun r hr ↦ Set.indicator_of_notMem hr _),
          Set.indicator_of_mem (Set.mem_singleton q)]
    rw [hfq_eq, hfz_eq, hgq_eq, ← Summable.tsum_add (hg_sum.indicator _) (hg_sum.indicator _)]
    apply Summable.tsum_le_tsum
    · intro r
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      by_cases hrq : r = q
      · subst hrq; simp [hqz]
      · by_cases hrl : (r : ℝ) < q
        · have hrz : (r : ℝ) < z := hrl.trans hqz
          simp [hrq, hrl, hrz]
        · by_cases hrz : (r : ℝ) < z <;> simp [hrq, hrl, hrz]
    · exact (hg_sum.indicator _).add (hg_sum.indicator _)
    · exact hg_sum.indicator _
  let y : ℝ := min 1 ((q : ℝ) + δ / 2)
  have hqy : (q : ℝ) < y := lt_min hq_mem.2 (by linarith)
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, min_le_left _ _⟩
  have hy_dist : |y - (q : ℝ)| < δ := by
    rw [abs_of_pos (sub_pos.mpr hqy)]
    linarith [min_le_right (1 : ℝ) ((q : ℝ) + δ / 2)]
  have hy_approx := happrox y hy_mem hy_dist
  have hy_join := ((IntegrableOn.of_f_9_8_5.join (join_Icc_Ioc hy_mem.1 hy_mem.2)).1.join
    (join_Icc_Ioc hq_mem.1.le hqy.le)).2
  have hy_int_ge : (f_9_8_5 q + g_9_8_5 q) * (y - q) ≤ integ f_9_8_5 (Ioc (q : ℝ) y) := by
    have hconst := (IntegrableOn.const (f_9_8_5 q + g_9_8_5 q) (Ioc (q : ℝ) y)).1.mono hy_join.1 ?_
    · simp only [IntegrableOn.const, BoundedInterval.length, max_eq_left (sub_nonneg.mpr hqy.le)] at hconst
      exact hconst
    · intro z hz
      simp only [set_Ioc, Set.mem_Ioc] at hz
      exact hjump z hz.1
  have hy_sub : F_11_9_2 y - F_11_9_2 q = integ f_9_8_5 (Ioc (q : ℝ) y) := by
    dsimp [F_11_9_2]; linarith [hy_join.2]
  have hy_ub : F_11_9_2 y - F_11_9_2 q ≤ (L + g_9_8_5 q / 3) * (y - q) := by
    have h1 := (abs_le.mp hy_approx).2
    rw [abs_of_pos (sub_pos.mpr hqy)] at h1
    linarith
  have h_right : f_9_8_5 q + g_9_8_5 q ≤ L + g_9_8_5 q / 3 := by
    have hpos : 0 < y - q := sub_pos.mpr hqy
    nlinarith
  let x : ℝ := max 0 ((q : ℝ) - δ / 2)
  have hxq : x < (q : ℝ) := max_lt hq_mem.1 (by linarith)
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, by linarith⟩
  have hx_dist : |x - (q : ℝ)| < δ := by
    rw [abs_of_neg (sub_neg.mpr hxq)]
    linarith [le_max_right (0 : ℝ) ((q : ℝ) - δ / 2)]
  have hx_approx := happrox x hx_mem hx_dist
  have hx_join := ((IntegrableOn.of_f_9_8_5.join (join_Icc_Ioc hq_mem.1.le hq_mem.2.le)).1.join
    (join_Icc_Ioc hx_mem.1 hxq.le)).2
  have hx_int_le : integ f_9_8_5 (Ioc x (q : ℝ)) ≤ f_9_8_5 q * (q - x) := by
    have hconst := hx_join.1.mono (g := fun _ ↦ f_9_8_5 q) (IntegrableOn.const (f_9_8_5 q) (Ioc x (q : ℝ))).1 ?_
    · simp only [IntegrableOn.const, BoundedInterval.length, max_eq_left (sub_nonneg.mpr hxq.le)] at hconst
      exact hconst
    · intro z hz
      simp only [set_Ioc, Set.mem_Ioc] at hz
      exact StrictMonoOn.of_f_9_8_5.monotoneOn (Set.mem_univ z) (Set.mem_univ (q : ℝ)) hz.2
  have hx_sub : F_11_9_2 q - F_11_9_2 x = integ f_9_8_5 (Ioc x (q : ℝ)) := by
    dsimp [F_11_9_2]; linarith [hx_join.2]
  have hx_lb : (L - g_9_8_5 q / 3) * (q - x) ≤ F_11_9_2 q - F_11_9_2 x := by
    have h1 := (abs_le.mp hx_approx).2
    rw [abs_of_neg (sub_neg.mpr hxq)] at h1
    linarith
  have h_left : L - g_9_8_5 q / 3 ≤ f_9_8_5 q := by
    have hpos : 0 < (q : ℝ) - x := sub_pos.mpr hxq
    nlinarith
  linarith

/-- Definition 11.9.3.  We drop the requirement that x be a limit point as this makes
    the Lean arguments slightly cleaner -/
abbrev AntiderivOn (F f: ℝ → ℝ) (I: BoundedInterval) :=
  DifferentiableOn ℝ F I ∧ ∀ x ∈ I, HasDerivWithinAt F (f x) I x

theorem AntiderivOn.mono {F f: ℝ → ℝ} {I J: BoundedInterval}
  (h: AntiderivOn F f I) (hIJ: J ⊆ I) : AntiderivOn F f J :=
  ⟨ h.1.mono hIJ, by intro x hx; rw [subset_iff] at hIJ; exact (h.2 x (hIJ hx)).mono hIJ ⟩

/-- Theorem 11.9.4 (Second Fundamental Theorem of Calculus) -/
theorem integ_eq_antideriv_sub {a b:ℝ} (h:a ≤ b) {f F: ℝ → ℝ}
  (hf: IntegrableOn f (Icc a b)) (hF: AntiderivOn F f (Icc a b)) :
  integ f (Icc a b) = F b - F a := by
  -- This proof is written to follow the structure of the original text.
  obtain h | h := lt_or_eq_of_le h
  . have hF_cts : ContinuousOn F (.Icc a b) := by
      intro x hx; exact ContinuousWithinAt.of_differentiableWithinAt (hF.1 x hx)
    -- for technical reasons we need to extend F by constant outside of Icc a b
    let F' : ℝ → ℝ := fun x ↦ F (max (min x b) a)

    have hFF' {x:ℝ} (hx: x ∈ Set.Icc a b) : F' x = F x := by simp_all [F']

    have hF'_cts : ContinuousOn F' (Ioo (a-1) (b+1)) := by
      convert (hF_cts.comp_continuous (f := fun x ↦ max (min x b) a) (by fun_prop) ?_).continuousOn using 1
      . rfl
      intros; simp [le_of_lt h]

    have hupper (P: Partition (Icc a b)) : upper_riemann_sum f P ≥ F b - F a := by
      have := P.sum_of_α_length F'
      calc
        _ ≥ ∑ J ∈ P.intervals, F'[J]ₗ := by
          apply Finset.sum_le_sum
          intro J hJ; by_cases hJ_empty : (J:Set ℝ) = ∅
          . simp [α_length_of_empty _ hJ_empty, length_of_empty hJ_empty]
          obtain hJab | hJab := le_or_gt J.b J.a
          . push Not at hJ_empty; obtain ⟨x, hx⟩ := hJ_empty
            cases J with
            | Ioo _ _ => simp at hx; linarith
            | Ioc _ _ => simp at hx; linarith
            | Ico _ _ => simp at hx; linarith
            | Icc c d =>
              simp at hx
              simp [show c = d by linarith]
              have hnhds: (Ioo (a-1) (b+1):Set ℝ) ∈ nhds d := by
                apply P.contains at hJ
                simp [subset_iff] at hJ
                rw [Set.Icc_subset_Icc_iff (by linarith)] at hJ
                apply Ioo_mem_nhds <;> linarith
              rw [α_length_of_pt, jump_of_continuous hnhds (hF'_cts _ (mem_of_mem_nhds hnhds))]
          set c := J.a
          set d := J.b
          apply P.contains at hJ
          have hJ' : Icc a b ⊆ Ioo (a-1/2) (b+1/2) := by apply Set.Icc_subset_Ioo <;> linarith
          apply _root_.trans (_root_.trans (Ioo_subset J) hJ) at hJ'
          simp [subset_iff] at hJ'
          rw [Set.Ioo_subset_Ioo_iff hJab] at hJ'
          have hJ'' : Icc a b ⊆ Ioo (a-1) (b+1) := by apply Set.Icc_subset_Ioo <;> linarith
          apply _root_.trans hJ at hJ''
          rw [α_length_of_cts _ (le_of_lt hJab) _ hJ'' hF'_cts] <;> try linarith
          have := HasDerivWithinAt.mean_value hJab (hF'_cts.mono ?_) ?_
          . obtain ⟨e, he, hmean⟩ := this
            have : HasDerivWithinAt F' (f e) (.Ioo c d) e := by
              apply _root_.trans (Ioo_subset J) at hJ
              simp [subset_iff] at hJ
              apply ((hF.2 e (hJ he)).mono hJ).congr (f := F)
              all_goals grind
            replace := derivative_unique ?_ this hmean
            . calc
                _ = F' d - F' c := rfl
                _ = (d - c) * f e := by
                  rw [this]; have : d-c > 0 := by linarith
                  field_simp
                _ = f e * |J|ₗ := by simp [mul_comm, length]; left; rw [max_eq_left (by linarith)]
                _ ≤ _ := by
                  gcongr; apply le_csSup
                  . rw [bddAbove_def]
                    obtain ⟨M, hM⟩ := hf.1; use M
                    simp [abs_le', -Set.mem_Icc] at hM ⊢
                    intro x hx; rw [subset_iff] at hJ; specialize hM x (hJ hx); linarith
                  simp; use e; simp; exact ((subset_iff _ _).mp (Ioo_subset J)) he
            rw [←mem_closure_iff_clusterPt]
            apply closure_mono (s := .Ioo e d)
            . intro _ _; simp at *; refine ⟨ ⟨ ?_, ?_ ⟩, ?_ ⟩ <;> linarith
            simp at he; rw [closure_Ioo (by linarith)]; simp; linarith
          . simp; rw [Set.Icc_subset_Ioo_iff (le_of_lt hJab)]; grind
          apply _root_.trans (Ioo_subset J) at hJ
          rw [subset_iff] at hJ
          apply (hF.1.mono _).congr
          . intro x hx
            have : x ∈ Set.Icc a b := hJ hx
            grind
          exact hJ
        _ = F'[Icc a b]ₗ := P.sum_of_α_length F'
        _ = F' b - F' a := by
          apply α_length_of_cts _ _ _ _ hF'_cts <;> try linarith
          intro _ _; simp [mem_iff] at *; grind
        _ = _ := by congr 1 <;> apply hFF' <;> grind
    have hlower (P: Partition (Icc a b)) : lower_riemann_sum f P ≤ F b - F a := by
      -- [Exercise solution]
      calc
        _ ≤ ∑ J ∈ P.intervals, F'[J]ₗ := by
          apply Finset.sum_le_sum
          intro J hJ; by_cases hJ_empty : (J:Set ℝ) = ∅
          . simp [α_length_of_empty _ hJ_empty, length_of_empty hJ_empty]
          obtain hJab | hJab := le_or_gt J.b J.a
          . push Not at hJ_empty; obtain ⟨x, hx⟩ := hJ_empty
            cases J with
            | Ioo _ _ => simp at hx; linarith
            | Ioc _ _ => simp at hx; linarith
            | Ico _ _ => simp at hx; linarith
            | Icc c d =>
              simp at hx
              simp [show c = d by linarith]
              have hnhds: (Ioo (a-1) (b+1):Set ℝ) ∈ nhds d := by
                apply P.contains at hJ
                simp [subset_iff] at hJ
                rw [Set.Icc_subset_Icc_iff (by linarith)] at hJ
                apply Ioo_mem_nhds <;> linarith
              rw [α_length_of_pt, jump_of_continuous hnhds (hF'_cts _ (mem_of_mem_nhds hnhds))]
          set c := J.a
          set d := J.b
          apply P.contains at hJ
          have hJ' : Icc a b ⊆ Ioo (a-1/2) (b+1/2) := by apply Set.Icc_subset_Ioo <;> linarith
          apply _root_.trans (_root_.trans (Ioo_subset J) hJ) at hJ'
          simp [subset_iff] at hJ'
          rw [Set.Ioo_subset_Ioo_iff hJab] at hJ'
          have hJ'' : Icc a b ⊆ Ioo (a-1) (b+1) := by apply Set.Icc_subset_Ioo <;> linarith
          apply _root_.trans hJ at hJ''
          rw [α_length_of_cts _ (le_of_lt hJab) _ hJ'' hF'_cts] <;> try linarith
          have := HasDerivWithinAt.mean_value hJab (hF'_cts.mono ?_) ?_
          . obtain ⟨e, he, hmean⟩ := this
            have : HasDerivWithinAt F' (f e) (.Ioo c d) e := by
              apply _root_.trans (Ioo_subset J) at hJ
              simp [subset_iff] at hJ
              apply ((hF.2 e (hJ he)).mono hJ).congr (f := F)
              all_goals grind
            replace := derivative_unique ?_ this hmean
            . calc
                _ ≤ f e * |J|ₗ := by
                  gcongr; apply csInf_le
                  . rw [bddBelow_def]
                    obtain ⟨M, hM⟩ := hf.1; use -M
                    simp [abs_le', -Set.mem_Icc] at hM ⊢
                    intro x hx; rw [subset_iff] at hJ; specialize hM x (hJ hx); linarith
                  simp; use e; simp; exact ((subset_iff _ _).mp (Ioo_subset J)) he
                _ = (d - c) * f e := by simp [mul_comm, length]; left; rw [max_eq_left (by linarith)]
                _ = F' d - F' c := by
                  rw [this]; have : d-c > 0 := by linarith
                  field_simp
            rw [←mem_closure_iff_clusterPt]
            apply closure_mono (s := .Ioo e d)
            . intro _ _; simp at *; refine ⟨ ⟨ ?_, ?_ ⟩, ?_ ⟩ <;> linarith
            simp at he; rw [closure_Ioo (by linarith)]; simp; linarith
          . simp; rw [Set.Icc_subset_Ioo_iff (le_of_lt hJab)]; grind
          apply _root_.trans (Ioo_subset J) at hJ
          rw [subset_iff] at hJ
          apply (hF.1.mono _).congr
          . intro x hx
            have : x ∈ Set.Icc a b := hJ hx
            grind
          exact hJ
        _ = F'[Icc a b]ₗ := P.sum_of_α_length F'
        _ = F' b - F' a := by
          apply α_length_of_cts _ _ _ _ hF'_cts <;> try linarith
          intro _ _; simp [mem_iff] at *; grind
        _ = _ := by congr 1 <;> apply hFF' <;> grind
    replace hupper : upper_integral f (Icc a b) ≥ F b - F a := by
      rw [upper_integ_eq_inf_upper_sum hf.1]; apply le_csInf <;> simp [Set.range_nonempty]
      grind
    replace hlower : lower_integral f (Icc a b) ≤ F b - F a := by
      rw [lower_integ_eq_sup_lower_sum hf.1]; apply csSup_le <;> simp [Set.range_nonempty]
      grind
    linarith [hf.2]
  simp [h]; exact (integ_on_subsingleton (by simp [length])).2


open Real

noncomputable abbrev F_11_9 : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x^2 * sin (1 / x^3)

example : Differentiable ℝ F_11_9 := by
  -- [Exercise solution]
  intro x
  by_cases hx : x = 0
  · subst hx
    have h0 : HasDerivWithinAt F_11_9 0 .univ 0 := by
      rw [HasDerivWithinAt.iff_approx_linear]
      intro ε hε
      refine ⟨ε, hε, ?_⟩
      intro y _ hy
      by_cases hy0 : y = 0
      · subst hy0; simp
      · simp only [F_11_9, hy0, ↓reduceIte, sub_zero, zero_mul, abs_mul]
        have hsin : |sin (1 / y ^ 3)| ≤ 1 := abs_sin_le_one _
        calc |y ^ 2| * |sin (1 / y ^ 3)|
            ≤ |y ^ 2| * 1 := mul_le_mul_of_nonneg_left hsin (abs_nonneg _)
          _ = |y| * |y| := by rw [mul_one, abs_pow, sq]
          _ ≤ ε * |y| := by
            rw [sub_zero] at hy
            exact mul_le_mul_of_nonneg_right hy.le (abs_nonneg y)
    exact (h0.hasDerivAt Filter.univ_mem).differentiableAt
  · have hdiff : DifferentiableAt ℝ (fun y : ℝ ↦ y ^ 2 * sin (1 / y ^ 3)) x := by
      apply DifferentiableAt.mul (differentiableAt_pow 2)
      apply DifferentiableAt.sin
      exact (differentiableAt_const 1).div (differentiableAt_pow 3) (pow_ne_zero 3 hx)
    refine hdiff.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp [F_11_9, hy]

example : ¬ BddOn (deriv F_11_9) (.Icc (-1) 1) := by
  -- [Exercise solution]
  have hderiv_ne : ∀ x : ℝ, x ≠ 0 →
      deriv F_11_9 x = 2 * x * sin (1 / x ^ 3) - 3 / x ^ 2 * cos (1 / x ^ 3) := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 / y ^ 3) ((0 * x ^ 3 - 1 * (3 * x ^ (3 - 1))) / (x ^ 3) ^ 2) x :=
      (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_pow 3 x) (pow_ne_zero 3 hx)
    have h3 : HasDerivAt (fun y : ℝ ↦ sin (1 / y ^ 3))
        (cos (1 / x ^ 3) * ((0 * x ^ 3 - 1 * (3 * x ^ (3 - 1))) / (x ^ 3) ^ 2)) x :=
      h2.sin
    have hmul := h1.mul h3
    have hF : HasDerivAt F_11_9
        (2 * x ^ (2 - 1) * sin (1 / x ^ 3) +
          x ^ 2 * (cos (1 / x ^ 3) * ((0 * x ^ 3 - 1 * (3 * x ^ (3 - 1))) / (x ^ 3) ^ 2))) x := by
      refine hmul.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      simp [F_11_9, hy]
    rw [hF.deriv]
    field_simp
    ring
  rintro ⟨M, hM⟩
  set M' := max M 1
  have hM'_ge : 1 ≤ M' := le_max_right M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one hM'_ge
  obtain ⟨n, hn⟩ := exists_nat_gt (M' ^ 3)
  have hn_pos : (0 : ℝ) < n := lt_trans (pow_pos hM'_pos 3) hn
  have hpi_gt : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hbase_pos : 0 < 2 * Real.pi * (n : ℝ) := by positivity
  set x : ℝ := (2 * Real.pi * (n : ℝ)) ^ (-(1 / 3 : ℝ))
  have hx_pos : 0 < x := rpow_pos_of_pos hbase_pos _
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx_cube : x ^ 3 = (2 * Real.pi * (n : ℝ))⁻¹ := by
    calc x ^ 3 = ((2 * Real.pi * (n : ℝ)) ^ (-(1 / 3 : ℝ))) ^ (3 : ℝ) := by norm_cast
      _ = (2 * Real.pi * (n : ℝ)) ^ (-(1 / 3 : ℝ) * 3) := by rw [← rpow_mul hbase_pos.le]
      _ = (2 * Real.pi * (n : ℝ)) ^ (-1 : ℝ) := by norm_num
      _ = (2 * Real.pi * (n : ℝ))⁻¹ := rpow_neg_one _
  have hbase_gt : M' ^ 3 < 2 * Real.pi * (n : ℝ) := by
    calc M' ^ 3 < (n : ℝ) := hn
      _ = 1 * (n : ℝ) := (one_mul _).symm
      _ < (2 * Real.pi) * (n : ℝ) := mul_lt_mul_of_pos_right hpi_gt hn_pos
  have hx_lt_inv : x < 1 / M' := by
    by_contra hle
    push Not at hle
    have hpow : (1 / M') ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hle 3
    rw [hx_cube, one_div_pow, one_div] at hpow
    have hinv : 2 * Real.pi * (n : ℝ) ≤ M' ^ 3 := by
      rwa [inv_le_inv₀ (pow_pos hM'_pos 3) hbase_pos] at hpow
    linarith
  have hx_lt_one : x < 1 := lt_of_lt_of_le hx_lt_inv (div_le_one_of_le₀ hM'_ge hM'_pos.le)
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hx_lt_one.le⟩
  have harg : 1 / x ^ 3 = (n : ℝ) * (2 * Real.pi) := by
    rw [hx_cube, one_div, inv_inv]
    ring
  have hsin : sin (1 / x ^ 3) = 0 := by
    rw [harg]
    simpa using Real.sin_add_int_mul_two_pi 0 n
  have hcos : cos (1 / x ^ 3) = 1 := by
    rw [harg]
    simp
  have hbound := hM x hx_mem
  rw [hderiv_ne x hx_ne, hsin, hcos, mul_zero, zero_sub, mul_one, abs_neg,
      abs_of_pos (div_pos (by norm_num) (sq_pos_of_pos hx_pos))] at hbound
  have hinv_x : M' < 1 / x := by
    rw [lt_div_iff₀ hx_pos]
    linarith [(lt_div_iff₀ hM'_pos).mp hx_lt_inv]
  have hsq : M' ^ 2 < 1 / x ^ 2 := by
    rw [← one_div_pow]
    exact pow_lt_pow_left₀ hinv_x hM'_pos.le (by norm_num)
  have hM'_sq : M' ≤ M' ^ 2 := by nlinarith
  rw [show 3 / x ^ 2 = 3 * (1 / x ^ 2) by ring] at hbound
  linarith [le_max_left M 1]

example : AntiderivOn F_11_9 (deriv F_11_9) (Icc (-1) 1) := by
  -- [Exercise solution]
  have hdiff : Differentiable ℝ F_11_9 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have h0 : HasDerivWithinAt F_11_9 0 .univ 0 := by
        rw [HasDerivWithinAt.iff_approx_linear]
        intro ε hε
        refine ⟨ε, hε, ?_⟩
        intro y _ hy
        by_cases hy0 : y = 0
        · subst hy0; simp
        · simp only [F_11_9, hy0, ↓reduceIte, sub_zero, zero_mul, abs_mul]
          have hsin : |sin (1 / y ^ 3)| ≤ 1 := abs_sin_le_one _
          calc |y ^ 2| * |sin (1 / y ^ 3)|
              ≤ |y ^ 2| * 1 := mul_le_mul_of_nonneg_left hsin (abs_nonneg _)
            _ = |y| * |y| := by rw [mul_one, abs_pow, sq]
            _ ≤ ε * |y| := by
              rw [sub_zero] at hy
              exact mul_le_mul_of_nonneg_right hy.le (abs_nonneg y)
      exact (h0.hasDerivAt Filter.univ_mem).differentiableAt
    · have hd : DifferentiableAt ℝ (fun y : ℝ ↦ y ^ 2 * sin (1 / y ^ 3)) x := by
        apply DifferentiableAt.mul (differentiableAt_pow 2)
        apply DifferentiableAt.sin
        exact (differentiableAt_const 1).div (differentiableAt_pow 3) (pow_ne_zero 3 hx)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      simp [F_11_9, hy]
  refine ⟨fun x _ ↦ (hdiff x).differentiableWithinAt, fun x _ ↦ (hdiff x).hasDerivAt.hasDerivWithinAt⟩

/-- Lemma 11.9.5 / Exercise 11.9.2 -/
theorem antideriv_eq_antideriv_add_const {I:BoundedInterval} {f F G : ℝ → ℝ}
  (hfF: AntiderivOn F f I) (hfG: AntiderivOn G f I) :
   ∃ C, ∀ x ∈ (I:Set ℝ), F x = G x + C := by
  -- [Exercise solution]
  by_cases hI : (I : Set ℝ) = ∅
  · use 0
    intro x hx
    rw [hI] at hx
    exact False.elim hx
  push Not at hI
  obtain ⟨x₀, hx₀⟩ := hI
  use F x₀ - G x₀
  let H : ℝ → ℝ := F - G
  have hH_const : ∀ u ∈ (I : Set ℝ), ∀ v ∈ (I : Set ℝ), u < v → H u = H v := by
    intro u hu v hv huv
    have hsub : Set.Icc u v ⊆ (I : Set ℝ) := by
      intro z hz
      cases I <;> simp only [set_Icc, set_Ico, set_Ioc, set_Ioo, Set.mem_Icc,
        Set.mem_Ico, Set.mem_Ioc, Set.mem_Ioo] at hu hv hz ⊢ <;> constructor <;> linarith
    have hH_diff : DifferentiableOn ℝ H (.Icc u v) :=
      (hfF.1.sub hfG.1).mono hsub
    have hH_cont : ContinuousOn H (.Icc u v) := hH_diff.continuousOn
    have hH_deriv : DifferentiableOn ℝ H (.Ioo u v) := hH_diff.mono Set.Ioo_subset_Icc_self
    obtain ⟨c, hc, hc_mv⟩ := HasDerivWithinAt.mean_value huv hH_cont hH_deriv
    have hcI : c ∈ (I : Set ℝ) := hsub (Set.Ioo_subset_Icc_self hc)
    have hc_zero : HasDerivWithinAt H 0 (.Ioo u v) c := by
      have hFc := (hfF.2 c hcI).mono (Set.Ioo_subset_Icc_self.trans hsub)
      have hGc := (hfG.2 c hcI).mono (Set.Ioo_subset_Icc_self.trans hsub)
      simpa [H] using hFc.sub hGc
    have hclust : ClusterPt c (.principal (.Ioo u v \ {c})) := by
      rw [← mem_closure_iff_clusterPt]
      apply closure_mono (s := .Ioo c v)
      · intro z hz
        simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_singleton_iff] at hz hc ⊢
        exact ⟨⟨lt_trans hc.1 hz.1, hz.2⟩, hz.1.ne'⟩
      · simp only [Set.mem_Ioo] at hc
        rw [closure_Ioo hc.2.ne]
        exact ⟨le_rfl, hc.2.le⟩
    have huniq := derivative_unique hclust hc_mv hc_zero
    have huv_ne : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
    have hdiff_zero : H v - H u = 0 := by
      rw [div_eq_zero_iff] at huniq
      exact huniq.resolve_right huv_ne
    linarith
  intro x hx
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have h := hH_const x hx x₀ hx₀ hlt
    dsimp [H] at h
    linarith
  · ring
  · have h := hH_const x₀ hx₀ x hx hgt
    dsimp [H] at h
    linarith

/-- Exercise 11.9.3 -/
example {a b x₀:ℝ} (hab: a < b) (hx₀: x₀ ∈ Ioo a b) {f: ℝ → ℝ} (hf: MonotoneOn f (Icc a b)) :
  DifferentiableWithinAt ℝ (fun x => integ f (Icc a x)) (Icc a b) x₀ ↔
  ContinuousWithinAt f (Icc a b) x₀ := by
  -- [Exercise solution]
  have hf_int : IntegrableOn f (Icc a b) := integ_of_monotone hf
  simp only [mem_iff, set_Ioo, Set.mem_Ioo] at hx₀
  have hx₀_Icc : x₀ ∈ Set.Icc a b := ⟨hx₀.1.le, hx₀.2.le⟩
  constructor
  · intro hdiff
    rw [DifferentiableWithinAt.iff] at hdiff
    obtain ⟨L, hL⟩ := hdiff
    rw [HasDerivWithinAt.iff_approx_linear] at hL
    simp only [(ContinuousWithinAt.tfae (Icc a b) f x₀).out 1 3]
    intro ε hε
    obtain ⟨δ₁, hδ₁, happrox⟩ := hL (ε / 5) (by positivity)
    set δ := min (δ₁ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2))
    have hδ : 0 < δ := by
      refine lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have h_integ_diff : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
        integ f (Icc a v) - integ f (Icc a u) = integ f (Ioc u v) ∧
        f u * (v - u) ≤ integ f (Ioc u v) ∧
        integ f (Ioc u v) ≤ f v * (v - u) := by
      intro u v hau huv hvb
      have hjoin := ((hf_int.join (join_Icc_Ioc (hau.trans huv) hvb)).1.join
        (join_Icc_Ioc hau huv)).2
      have hlo := (IntegrableOn.const (f u) (Ioc u v)).1.mono hjoin.1 (fun z hz ↦ by
        simp only [set_Ioc, Set.mem_Ioc] at hz
        exact hf ⟨hau, huv.trans hvb⟩ ⟨hau.trans hz.1.le, hz.2.trans hvb⟩ hz.1.le)
      have hhi := hjoin.1.mono (g := fun _ ↦ f v) (IntegrableOn.const (f v) (Ioc u v)).1 (fun z hz ↦ by
        simp only [set_Ioc, Set.mem_Ioc] at hz
        exact hf ⟨hau.trans hz.1.le, hz.2.trans hvb⟩ ⟨hau.trans huv, hvb⟩ hz.2)
      simp only [IntegrableOn.const, BoundedInterval.length, max_eq_left (sub_nonneg.mpr huv)] at hlo hhi
      exact ⟨by linarith [hjoin.2], hlo, hhi⟩
    have hL_le_fx₀ : L - ε / 5 ≤ f x₀ := by
      set u := x₀ - δ
      have hau : a ≤ u := by linarith [min_le_right (δ₁ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2)), min_le_left ((x₀ - a) / 2) ((b - x₀) / 2)]
      have hux₀ : u < x₀ := by linarith
      have hu_mem : u ∈ Set.Icc a b := ⟨hau, by linarith⟩
      have hu_dist : |u - x₀| < δ₁ := by
        rw [abs_of_neg (sub_neg.mpr hux₀)]
        linarith [min_le_left (δ₁ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2))]
      have h_ap := (abs_le.mp (happrox u hu_mem hu_dist)).2
      rw [abs_of_neg (sub_neg.mpr hux₀)] at h_ap
      obtain ⟨heq, _, hhi⟩ := h_integ_diff u x₀ hau hux₀.le hx₀.2.le
      have hpos : 0 < x₀ - u := sub_pos.mpr hux₀
      nlinarith
    have hfx₀_le_L : f x₀ ≤ L + ε / 5 := by
      set v := x₀ + δ
      have hvb : v ≤ b := by linarith [min_le_right (δ₁ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2)), min_le_right ((x₀ - a) / 2) ((b - x₀) / 2)]
      have hx₀v : x₀ < v := by linarith
      have hv_mem : v ∈ Set.Icc a b := ⟨by linarith, hvb⟩
      have hv_dist : |v - x₀| < δ₁ := by
        rw [abs_of_pos (sub_pos.mpr hx₀v)]
        linarith [min_le_left (δ₁ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2))]
      have h_ap := (abs_le.mp (happrox v hv_mem hv_dist)).2
      rw [abs_of_pos (sub_pos.mpr hx₀v)] at h_ap
      obtain ⟨heq, hlo, _⟩ := h_integ_diff x₀ v hx₀.1.le hx₀v.le hvb
      have hpos : 0 < v - x₀ := sub_pos.mpr hx₀v
      nlinarith
    refine ⟨δ, hδ, ?_⟩
    intro x hx hxd
    rcases lt_trichotomy x x₀ with hlt | rfl | hgt
    · set y := 2 * x - x₀
      have hxd' : x₀ - x < δ := by
        rw [abs_of_neg (sub_neg.mpr hlt)] at hxd
        linarith
      have hay : a ≤ y := by
        have := min_le_right (δ₁ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2))
        have := min_le_left ((x₀ - a) / 2) ((b - x₀) / 2)
        linarith
      have hyx : y < x := by linarith
      have hy_mem : y ∈ Set.Icc a b := ⟨hay, by linarith⟩
      have hy_dist : |y - x₀| < δ₁ := by
        rw [abs_of_neg (by linarith)]
        linarith [min_le_left (δ₁ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2))]
      have hx_dist : |x - x₀| < δ₁ := lt_of_lt_of_le hxd (le_trans (min_le_left _ _) (by linarith))
      have h_apy := (abs_le.mp (happrox y hy_mem hy_dist)).2
      have h_apx := (abs_le.mp (happrox x hx hx_dist)).1
      rw [abs_of_neg (by linarith)] at h_apy
      rw [abs_of_neg (sub_neg.mpr hlt)] at h_apx
      obtain ⟨heq, _, hhi⟩ := h_integ_diff y x hay hyx.le hx.2
      have hFx_Fy : integ f (Icc a x) - integ f (Icc a y) ≥ (L - 3 * (ε / 5)) * (x₀ - x) := by
        linarith
      have hpos : 0 < x₀ - x := sub_pos.mpr hlt
      have hfx_lb : L - 3 * (ε / 5) ≤ f x := by nlinarith
      have hmono : f x ≤ f x₀ := hf hx hx₀_Icc hlt.le
      rw [abs_of_nonpos (sub_nonpos.mpr hmono)]
      linarith
    · simpa using hε
    · set y := 2 * x - x₀
      have hxd' : x - x₀ < δ := by
        rw [abs_of_pos (sub_pos.mpr hgt)] at hxd
        linarith
      have hyb : y ≤ b := by
        have := min_le_right (δ₁ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2))
        have := min_le_right ((x₀ - a) / 2) ((b - x₀) / 2)
        linarith
      have hxy : x < y := by linarith
      have hy_mem : y ∈ Set.Icc a b := ⟨by linarith, hyb⟩
      have hy_dist : |y - x₀| < δ₁ := by
        rw [abs_of_pos (by linarith)]
        linarith [min_le_left (δ₁ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2))]
      have hx_dist : |x - x₀| < δ₁ := lt_of_lt_of_le hxd (le_trans (min_le_left _ _) (by linarith))
      have h_apy := (abs_le.mp (happrox y hy_mem hy_dist)).2
      have h_apx := (abs_le.mp (happrox x hx hx_dist)).1
      rw [abs_of_pos (by linarith)] at h_apy
      rw [abs_of_pos (sub_pos.mpr hgt)] at h_apx
      obtain ⟨heq, hlo, _⟩ := h_integ_diff x y hx.1 hxy.le hyb
      have hFy_Fx : integ f (Icc a y) - integ f (Icc a x) ≤ (L + 3 * (ε / 5)) * (x - x₀) := by
        linarith
      have hpos : 0 < x - x₀ := sub_pos.mpr hgt
      have hfx_ub : f x ≤ L + 3 * (ε / 5) := by nlinarith
      have hmono : f x₀ ≤ f x := hf hx₀_Icc hx hgt.le
      rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
      linarith
  · intro hcts
    exact (deriv_of_integ hab hf_int hx₀_Icc hcts).differentiableWithinAt

end Chapter11

/-- Exercise 11.6.5, moved to Section 11.9 -/
theorem Chapter7.Series.converges_qseries' (p:ℝ) : (mk' (m := 1) fun n ↦ 1 / (n:ℝ) ^ p : Series).converges ↔ (p>1) := by
  -- [Exercise solution]
  by_cases hp : 0 < p
  · exact converges_qseries p hp
  · push Not at hp
    constructor
    · intro hconv
      set s := (mk' (m := 1) fun n ↦ 1 / (n:ℝ) ^ p : Series)
      have hs_nonneg : s.nonneg := by
        intro n
        dsimp [s]
        split_ifs <;> positivity
      obtain ⟨M, hM⟩ := (converges_of_nonneg_iff hs_nonneg).mp hconv
      obtain ⟨N, hN⟩ := exists_nat_gt (max M 0)
      have hN_pos : 0 < (N : ℝ) := lt_of_le_of_lt (le_max_right M 0) hN
      have hsum_ge : (N : ℝ) ≤ s.partial (N : ℤ) := by
        have hlen : (N : ℝ) = ∑ _ ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
          simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
          rw [show (N : ℤ) + 1 - 1 = (N : ℤ) by ring, Int.toNat_natCast]
        rw [hlen]
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [show s.seq k = 1 / (k : ℝ) ^ p from eval_mk' _ hk.1]
        have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        have hrpow : (k : ℝ) ^ p ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le hk_ge hp
        have hrpow_pos : 0 < (k : ℝ) ^ p := Real.rpow_pos_of_pos (by linarith) p
        exact (one_le_div hrpow_pos).mpr hrpow
      linarith [hM (N : ℤ), le_max_left M 0]
    · intro hp1
      linarith

theorem Chapter7.Series.converges_qseries'' (p:ℝ) : (mk' (m := 1) fun n ↦ 1 / (n:ℝ) ^ p : Series).absConverges ↔ (p>1) := by
  -- [Exercise solution]
  set s := (mk' (m := 1) fun n ↦ 1 / (n:ℝ) ^ p : Series)
  have habs_eq : s.abs = s := by
    ext n
    · rfl
    · by_cases hn : 1 ≤ n
      · rw [Series.abs, eval_mk' _ hn, eval_mk' _ hn, abs_of_nonneg (by positivity)]
      · rw [Series.abs, (mk' (m := s.m) fun n ↦ |s.seq n|).vanish n (by simpa using hn),
            s.vanish n (by simpa using hn)]
  rw [Series.absConverges, habs_eq]
  exact converges_qseries' p
