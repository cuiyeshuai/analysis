import Mathlib.Tactic
import Analysis.Section_9_9
import Analysis.Section_11_4

/-!
# Analysis I, Section 11.5: Riemann integrability of continuous functions

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Riemann integrability of uniformly continuous functions.
- Riemann integrability of bounded continuous functions.

-/

namespace Chapter11
open BoundedInterval
open Chapter9

/-- Theorem 11.5.1 -/
theorem integ_of_uniform_cts {I: BoundedInterval} {f:ℝ → ℝ} (hf: UniformContinuousOn f I) :
  IntegrableOn f I := by
  -- This proof is written to follow the structure of the original text.
  have hfbound : BddOn f I := by
    rw [BddOn.iff']; exact hf.of_bounded subset_rfl (Bornology.IsBounded.of_boundedInterval I)
  refine ⟨ hfbound, ?_ ⟩
  by_cases hsing : |I|ₗ = 0
  . exact (integ_on_subsingleton hsing).1.2
  simp [length] at hsing
  set a := I.a
  set b := I.b
  have hsing' : 0 < b-a := by linarith
  have (ε:ℝ) (hε: ε > 0) : upper_integral f I - lower_integral f I ≤ ε * (b-a) := by
    rw [UniformContinuousOn.iff] at hf
    obtain ⟨δ, hδ, hf⟩ := hf ε hε; simp [Real.Close, Real.dist_eq] at hf
    obtain ⟨N, hN⟩ := exists_nat_gt ((b-a)/δ)
    have hNpos : 0 < N := by
      have : 0 < (b-a)/δ := by positivity
      rify; order
    have hN' : (b-a)/N < δ := by rwa [div_lt_comm₀] <;> positivity
    have : ∃ P: Partition I, P.intervals.card = N ∧ ∀ J ∈ P.intervals, |J|ₗ = (b-a) / N := by
      -- [Exercise solution]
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
            have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
            have hJc : J.a < c := by
              dsimp [c]
              have : 0 < (J.b - J.a) / ((m : ℝ) + 1) := div_pos (sub_pos.mpr hJ) h_pos_denom
              linarith
            have hcJ : c < J.b := by
              dsimp [c]
              have : (J.b - J.a) / ((m : ℝ) + 1) < J.b - J.a :=
                div_lt_self (sub_pos.mpr hJ) (by linarith)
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
              rw [hRa, hRb]
              dsimp [c]
              field_simp
              ring
            have hL_len : |L|ₗ = (J.b - J.a) / ((m : ℝ) + 1) := by
              simp only [BoundedInterval.length, hLa, hLb]
              rw [max_eq_left (sub_nonneg.mpr (le_of_lt hJc))]
              dsimp [c]
              ring
            obtain ⟨Q, hQcard, hQlen⟩ := ih hm_pos R hR
            refine ⟨(⊥ : Partition L).join Q hjoin, ?_, ?_⟩
            · have hL_notin : L ∉ Q.intervals := by
                intro hLQ
                have hmid_L : (L.a + L.b) / 2 ∈ L := by
                  apply L.Ioo_subset
                  simp only [mem_iff, set_Ioo, Set.mem_Ioo]
                  rw [hLa, hLb]
                  constructor <;> linarith
                have hmid_R : (L.a + L.b) / 2 ∈ R := Q.contains L hLQ _ hmid_L
                have hmem : (L.a + L.b) / 2 ∈ (L : Set ℝ) ∩ (R : Set ℝ) := ⟨hmid_L, hmid_R⟩
                rw [hjoin.1] at hmem
                exact hmem
              simp only [Partition.intervals_of_bot]
              rw [Finset.singleton_union, Finset.card_insert_of_notMem hL_notin, hQcard]
            · intro K hK
              simp only [Partition.intervals_of_bot,
                Finset.singleton_union, Finset.mem_insert] at hK
              push_cast
              rcases hK with rfl | hKQ
              · exact hL_len
              · rw [hQlen K hKQ, hR_len]
      exact h_part N hNpos I (by linarith)
    obtain ⟨P, hcard, hlength⟩ := this
    calc
      _ ≤ ∑ J ∈ P.intervals, (sSup (f '' J) - sInf (f '' J)) * |J|ₗ := by
        have h1 := upper_integ_le_upper_sum hfbound P
        have h2 := lower_integ_ge_lower_sum hfbound P
        simp [sub_mul, upper_riemann_sum, lower_riemann_sum] at *
        linarith
      _ ≤ ∑ J ∈ P.intervals, ε * |J|ₗ := by
        apply Finset.sum_le_sum; intro J hJ; gcongr
        have {x y:ℝ} (hx: x ∈ J) (hy: y ∈ J) : f x ≤ f y + ε := by
          have : J ⊆ I := P.contains _ hJ
          have : |f x - f y| ≤ ε := by
            apply hf y _ x _ _ <;> try solve_by_elim
            apply (BoundedInterval.dist_le_length hx hy).trans; grind
          grind [abs_le']
        have hJnon : (f '' J).Nonempty := by
          simp; by_contra! h
          replace h : Subsingleton (J:Set ℝ) := by simp [h]
          simp only [length_of_subsingleton, hlength J hJ] at h
          linarith [show 0 < (b-a) / N by positivity]
        replace (y:ℝ) (hy:y ∈ J) : sSup (f '' J) ≤ f y + ε := by
          apply csSup_le hJnon; rintro _ ⟨z, hz, rfl⟩; exact this hz hy
        replace : sSup (f '' J) - ε ≤ sInf (f '' J) := by
          apply le_csInf hJnon; grind [mem_iff]
        linarith
      _ = ∑ J ∈ P.intervals, ε * (b-a)/N := by grind [Finset.sum_congr]
      _ = _ := by simp [hcard]; field_simp
  have lower_le_upper : 0 ≤ upper_integral f I - lower_integral f I := by linarith [lower_integral_le_upper hfbound]
  obtain h | h := le_iff_lt_or_eq.mp lower_le_upper
  . set ε := (upper_integral f I - lower_integral f I)/(2*(b-a))
    replace : upper_integral f I - lower_integral f I ≤ (upper_integral f I - lower_integral f I)/2 := by
      convert this ε (by positivity) using 1; grind
    linarith
  linarith

/-- Corollary 11.5.2 -/
theorem integ_of_cts {a b:ℝ} {f:ℝ → ℝ} (hf: ContinuousOn f (Icc a b)) :
  IntegrableOn f (Icc a b) := integ_of_uniform_cts (UniformContinuousOn.of_continuousOn hf)

/-- Corollary 11.5.2 (sharpness) (a) -/
example : ¬ ContinuousOn (fun x:ℝ ↦ 1/x) (Icc 0 1) := by
  -- [Exercise solution]
  intro hcont
  rw [Metric.continuousOn_iff] at hcont
  obtain ⟨δ, hδ, hclose⟩ := hcont 0 (by simp) 1 (by norm_num)
  set y : ℝ := min (δ / 2) (1 / 2)
  have hy_pos : 0 < y := lt_min (by positivity) (by norm_num)
  have hy_le1 : y ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hy_mem : y ∈ (Icc 0 1 : Set ℝ) := ⟨le_of_lt hy_pos, hy_le1⟩
  have hy_dist : dist y 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hval := hclose y hy_mem hy_dist
  have hy_le_half : y ≤ 1 / 2 := min_le_right _ _
  have hinv_ge : 2 ≤ 1 / y := by
    rw [le_div_iff₀ hy_pos]
    linarith
  rw [Real.dist_eq, div_zero, sub_zero, abs_of_pos (by positivity)] at hval
  linarith

/-- Corollary 11.5.2 (sharpness) (b) -/
example : ¬ IntegrableOn (fun x:ℝ ↦ 1/x) (Icc 0 1) := by
  -- [Exercise solution]
  intro hint
  obtain ⟨M, hM⟩ := hint.1
  set x : ℝ := 1 / (max M 0 + 1)
  have hden_pos : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
  have hx_pos : 0 < x := by positivity
  have hx_le1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_one hden_pos]
    linarith [le_max_right M 0]
  have hx_mem : x ∈ (Icc 0 1 : Set ℝ) := ⟨le_of_lt hx_pos, hx_le1⟩
  have hbound := hM x hx_mem
  have hval : |1 / x| = max M 0 + 1 := by
    dsimp [x]
    rw [one_div_one_div, abs_of_pos hden_pos]
  rw [hval] at hbound
  linarith [le_max_left M 0]

open PiecewiseConstantOn ConstantOn in
set_option maxHeartbeats 300000 in
/-- Proposition 11.5.3 -/
theorem integ_of_bdd_cts {I: BoundedInterval} {f:ℝ → ℝ} (hbound: BddOn f I)
  (hf: ContinuousOn f I) : IntegrableOn f I := by
  -- This proof is written to follow the structure of the original text.
  by_cases hsing : |I|ₗ = 0
  . exact (integ_on_subsingleton hsing).1
  have hI : (I:Set ℝ).Nonempty := by by_contra!; rw [←BoundedInterval.length_of_subsingleton] at hsing; simp_all
  simp at hsing
  set a := I.a
  set b := I.b
  have lower_le_upper := lower_integral_le_upper hbound
  have ⟨ M, hM ⟩ := hbound
  have hMpos : 0 ≤ M := (abs_nonneg _).trans (hM hI.some hI.some_mem)
  have (ε:ℝ) (hε: ε > 0) : upper_integral f I - lower_integral f I ≤ (4*M+2) * ε := by
    wlog hε' : ε < (b-a)/2
    . specialize this _ _ _ _ _ _ hM _ ((b-a)/3) _ _
        <;> first | assumption | linarith | apply this.trans; gcongr; linarith
    set I' := Icc (a+ε) (b-ε)
    set Ileft : BoundedInterval := match I with
    | Icc _ _ => Ico a (a + ε)
    | Ico _ _ => Ico a (a + ε)
    | Ioc _ _ => Ioo a (a + ε)
    | Ioo _ _ => Ioo a (a + ε)
    set Iright : BoundedInterval := match I with
    | Icc _ _ => Ioc (b - ε) b
    | Ico _ _ => Ioo (b - ε) b
    | Ioc _ _ => Ioc (b - ε) b
    | Ioo _ _ => Ioo (b - ε) b
    set Ileft' : BoundedInterval := match I with
    | Icc _ _ => Icc a (b - ε)
    | Ico _ _ => Icc a (b - ε)
    | Ioc _ _ => Ioc a (b - ε)
    | Ioo _ _ => Ioc a (b - ε)
    have Ileftlen : |Ileft|ₗ = ε := by cases I <;> simp [Ileft, length, le_of_lt hε]
    have Irightlen : |Iright|ₗ = ε := by cases I <;> simp [Iright, length, le_of_lt hε]
    have hjoin1 : Ileft'.joins Ileft I' := by
      cases I
      case Icc _ _ => apply join_Ico_Icc <;> linarith
      case Ico _ _ => apply join_Ico_Icc <;> linarith
      case Ioc _ _ => apply join_Ioo_Icc <;> linarith
      case Ioo _ _ => apply join_Ioo_Icc <;> linarith
    have hjoin2: I.joins Ileft' Iright := by
      cases I
      case Icc _ _ => apply join_Icc_Ioc <;> linarith
      case Ico _ _ => apply join_Icc_Ioo <;> linarith
      case Ioc _ _ => apply join_Ioc_Ioc <;> linarith
      case Ioo _ _ => apply join_Ioc_Ioo <;> linarith
    have hf' : IntegrableOn f I' := by
      apply integ_of_cts $ ContinuousOn.mono hf $ subset_trans _ $ (subset_iff _ _).mp $ Ioo_subset I
      intro _; simp; grind
    obtain ⟨h, hhmin, hhconst, hhint⟩ := lt_of_gt_upper_integral hf'.1 (show upper_integral f I' < integ f I' + ε by linarith [hf'.2])
    classical
    set h' : ℝ → ℝ := fun x ↦ if x ∈ I' then h x else M
    have h'const_left (x:ℝ) (hx: x ∈ Ileft) : h' x = M := by
      replace hjoin1 := Set.eq_empty_iff_forall_notMem.mp hjoin1.1 x
      simp_all [h',mem_iff]
    have h'const_right (x:ℝ) (hx: x ∈ Iright) : h' x = M := by
      replace hjoin2 := Set.eq_empty_iff_forall_notMem.mp hjoin2.1 x
      replace hjoin1 := congrArg (x ∈ ·) hjoin1.2.1
      simp_all [h',mem_iff]
    have h'const : PiecewiseConstantOn h' I := by
      rw [of_join hjoin2, of_join hjoin1]; constructor
      . constructor
        . apply_rules [piecewiseConstantOn, of_const]
        . apply hhconst.congr'; grind [mem_iff]
      apply_rules [piecewiseConstantOn, of_const]
    have h'maj : MajorizesOn h' f I := by
      intro x _; by_cases hxI': x ∈ I' <;> simp [h', hxI']; solve_by_elim; grind [abs_le']
    observe h'maj : upper_integral f I ≤ h'const.integ'
    have h'integ1 := h'const.integ_of_join hjoin2
    have h'integ2 := ((of_join hjoin2 _).mp h'const).1.integ_of_join hjoin1
    have h'integ3 : PiecewiseConstantOn.integ h' Ileft = M * ε := by
      rw [PiecewiseConstantOn.integ_congr h'const_left, integ_const, Ileftlen]
    have h'integ4 : PiecewiseConstantOn.integ h' Iright = M * ε := by
      rw [PiecewiseConstantOn.integ_congr h'const_right, integ_const, Irightlen]
    have h'integ5 : PiecewiseConstantOn.integ h' I' = PiecewiseConstantOn.integ h I' := by
      apply PiecewiseConstantOn.integ_congr; grind [mem_iff]
    obtain ⟨g, hgmin, hgconst, hgint⟩ := gt_of_lt_lower_integral hf'.1 (show integ f I' - ε < lower_integral f I' by linarith [hf'.2])
    set g' : ℝ → ℝ := fun x ↦ if x ∈ I' then g x else -M
    have g'const_left (x:ℝ) (hx: x ∈ Ileft) : g' x = -M := by
      replace hjoin1 := Set.eq_empty_iff_forall_notMem.mp hjoin1.1 x
      simp_all [g', mem_iff]
    have g'const_right (x:ℝ) (hx: x ∈ Iright) : g' x = -M := by
      replace hjoin2 := Set.eq_empty_iff_forall_notMem.mp hjoin2.1 x
      replace hjoin1 := congrArg (x ∈ ·) hjoin1.2.1
      simp_all [g', mem_iff]
    have g'const : PiecewiseConstantOn g' I := by
      rw [of_join hjoin2, of_join hjoin1]; constructor
      . constructor
        . apply_rules [piecewiseConstantOn, of_const]
        . apply hgconst.congr'; grind [mem_iff]
      apply_rules [piecewiseConstantOn, of_const]
    have g'maj : MinorizesOn g' f I := by
      intro x _; by_cases hxI': x ∈ I' <;> simp [g', hxI']; solve_by_elim; grind [abs_le']
    observe g'maj : g'const.integ' ≤ lower_integral f I
    have g'integ1 := g'const.integ_of_join hjoin2
    have g'integ2 := ((of_join hjoin2 _).mp g'const).1.integ_of_join hjoin1
    have g'integ3 : PiecewiseConstantOn.integ g' Ileft = -M * ε := by
      rw [PiecewiseConstantOn.integ_congr g'const_left, integ_const, Ileftlen]
    have g'integ4 : PiecewiseConstantOn.integ g' Iright = -M * ε := by
      rw [PiecewiseConstantOn.integ_congr g'const_right, integ_const, Irightlen]
    have g'integ5 : PiecewiseConstantOn.integ g' I' = PiecewiseConstantOn.integ g I' := by
      apply PiecewiseConstantOn.integ_congr; grind [mem_iff]
    linarith
  exact ⟨ hbound, by linarith [nonneg_of_le_const_mul_eps this] ⟩

/-- Definition 11.5.4 -/
abbrev PiecewiseContinuousOn (f:ℝ → ℝ) (I:BoundedInterval) : Prop :=
  ∃ P: Partition I, ∀ J ∈ P.intervals, ContinuousOn f J

/-- Example 11.5.5 -/
noncomputable abbrev f_11_5_5 : ℝ → ℝ := fun x ↦
  if x < 2 then x^2
  else if x = 2 then 7
  else x^3

/-- Example 11.5.5 (a) -/
example : ¬ ContinuousOn f_11_5_5 (Icc 1 3) := by
  -- [Exercise solution]
  intro hcont
  rw [Metric.continuousOn_iff] at hcont
  obtain ⟨δ, hδ, hclose⟩ := hcont 2 (by simp; norm_num) 1 (by norm_num)
  set y : ℝ := 2 - min (δ / 2) (1 / 2)
  have hmin_pos : 0 < min (δ / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
  have hmin_le : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hy_mem : y ∈ (Icc 1 3 : Set ℝ) := by
    simp only [set_Icc, Set.mem_Icc]
    dsimp [y]
    constructor <;> linarith
  have hy_lt2 : y < 2 := by dsimp [y]; linarith
  have hy_dist : dist y 2 < δ := by
    rw [Real.dist_eq, show y - 2 = -min (δ / 2) (1 / 2) by dsimp [y]; ring,
      abs_neg, abs_of_pos hmin_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hval := hclose y hy_mem hy_dist
  have hfy : f_11_5_5 y = y ^ 2 := by simp [f_11_5_5, hy_lt2]
  have hf2 : f_11_5_5 2 = 7 := by simp [f_11_5_5]
  rw [Real.dist_eq, hfy, hf2] at hval
  have hy2_lt4 : y ^ 2 < 4 := by
    have hy1 : 1 ≤ y := hy_mem.1
    nlinarith
  rw [abs_of_neg (by linarith)] at hval
  linarith

/-- Example 11.5.5 (b) -/
example : ContinuousOn f_11_5_5 (Ico 1 2) := by
  -- [Exercise solution]
  apply (continuous_pow 2).continuousOn.congr
  intro x hx
  simp only [set_Ico, Set.mem_Ico] at hx
  simp [f_11_5_5, hx.2]

/-- Example 11.5.5 (c) -/
example : ContinuousOn f_11_5_5 (Icc 2 2) := by
  -- [Exercise solution]
  apply (continuousOn_const (c := (7 : ℝ))).congr
  intro x hx
  simp only [set_Icc, Set.mem_Icc] at hx
  have hx2 : x = 2 := by linarith
  subst hx2
  simp [f_11_5_5]

/-- Example 11.5.5 (d) -/
example : ContinuousOn f_11_5_5 (Ioc 2 3) := by
  -- [Exercise solution]
  apply (continuous_pow 3).continuousOn.congr
  intro x hx
  simp only [set_Ioc, Set.mem_Ioc] at hx
  have hnot_lt : ¬ x < 2 := by linarith
  have hne : x ≠ 2 := by linarith
  simp [f_11_5_5, hnot_lt, hne]

/-- Example 11.5.5 (e) -/
example : PiecewiseContinuousOn f_11_5_5 (Icc 1 3) := by
  -- [Exercise solution]
  set P1 : Partition (Ico 1 2) := ⊥
  set P2 : Partition (Icc 1 2) := P1.join (⊥ : Partition (Icc 2 2)) (join_Ico_Icc (by norm_num) (by norm_num))
  set P : Partition (Icc 1 3) := P2.join (⊥ : Partition (Ioc 2 3)) (join_Icc_Ioc (by norm_num) (by norm_num))
  use P
  intro J hJ
  simp only [P, P2, P1, Partition.intervals_of_bot,
    Finset.mem_union, Finset.mem_singleton] at hJ
  rcases hJ with (rfl | rfl) | rfl
  · apply (continuous_pow 2).continuousOn.congr
    intro x hx
    simp only [set_Ico, Set.mem_Ico] at hx
    simp [f_11_5_5, hx.2]
  · apply (continuousOn_const (c := (7 : ℝ))).congr
    intro x hx
    simp only [set_Icc, Set.mem_Icc] at hx
    have hx2 : x = 2 := by linarith
    subst hx2
    simp [f_11_5_5]
  · apply (continuous_pow 3).continuousOn.congr
    intro x hx
    simp only [set_Ioc, Set.mem_Ioc] at hx
    have hnot_lt : ¬ x < 2 := by linarith
    have hne : x ≠ 2 := by linarith
    simp [f_11_5_5, hnot_lt, hne]

/-- Proposition 11.5.6 / Exercise 11.5.1 -/
theorem integ_of_bdd_piecewise_cts {I: BoundedInterval} {f:ℝ → ℝ}
  (hbound: BddOn f I) (hf: PiecewiseContinuousOn f I) : IntegrableOn f I := by
  -- [Exercise solution]
  classical
  obtain ⟨P, hP⟩ := hf
  obtain ⟨M, hM⟩ := hbound
  let g : BoundedInterval → ℝ → ℝ := fun J x ↦ if x ∈ J then f x else 0
  have hg : ∀ J ∈ P.intervals, IntegrableOn (g J) I := by
    intro J hJ
    have hJI : J ⊆ I := P.contains J hJ
    have hJbdd : BddOn f J := ⟨M, fun x hx ↦ hM x (hJI x hx)⟩
    have hJint : IntegrableOn f J := integ_of_bdd_cts hJbdd (hP J hJ)
    exact IntegrableOn.of_extend hJI hJint
  have hsum : ∀ s : Finset BoundedInterval, (∀ J ∈ s, IntegrableOn (g J) I) →
      IntegrableOn (∑ J ∈ s, g J) I := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (IntegrableOn.const 0 I).1
    | @insert J s hJ ih =>
      rw [Finset.sum_insert hJ]
      have hgJ : IntegrableOn (g J) I := hs J (Finset.mem_insert_self J s)
      have hgs : IntegrableOn (∑ K ∈ s, g K) I :=
        ih (fun K hK ↦ hs K (Finset.mem_insert_of_mem hK))
      exact (hgJ.add hgs).1
  have hsumP : IntegrableOn (∑ J ∈ P.intervals, g J) I := hsum P.intervals hg
  have heq : Set.EqOn f (∑ J ∈ P.intervals, g J) I := by
    intro x hx
    obtain ⟨J₀, ⟨hJ₀_mem, hxJ₀⟩, huniq⟩ := P.exists_unique x hx
    simp only [Finset.sum_apply, g]
    rw [Finset.sum_eq_single J₀]
    · simp [hxJ₀]
    · intro J hJ hne
      have hxnJ : x ∉ J := fun hxJ ↦ hne (huniq J ⟨hJ, hxJ⟩)
      simp [hxnJ]
    · intro habs
      exact absurd hJ₀_mem habs
  refine ⟨⟨M, hM⟩, ?_⟩
  rw [lower_integral_congr heq, upper_integral_congr heq]
  exact hsumP.2

/-- Exercise 11.5.2 -/
theorem integ_zero {a b:ℝ} (hab: a < b) (f: ℝ → ℝ) (hf: ContinuousOn f (Icc a b))
  (hnonneg: MajorizesOn f (fun _ ↦ 0) (Icc a b)) (hinteg : integ f (Icc a b) = 0) :
  ∀ x ∈ Icc a b, f x = 0 := by
  -- [Exercise solution]
  classical
  intro x₀ hx₀
  by_contra hne
  have hx₀_nonneg : 0 ≤ f x₀ := hnonneg x₀ hx₀
  have hx₀_pos : 0 < f x₀ := lt_of_le_of_ne hx₀_nonneg (Ne.symm hne)
  have hf_int : IntegrableOn f (Icc a b) := integ_of_cts hf
  rw [Metric.continuousOn_iff] at hf
  obtain ⟨δ, hδ, hclose⟩ := hf x₀ hx₀ (f x₀ / 2) (half_pos hx₀_pos)
  set c : ℝ := max a (x₀ - δ / 2)
  set d : ℝ := min b (x₀ + δ / 2)
  have hx₀_mem : a ≤ x₀ ∧ x₀ ≤ b := by
    simp only [mem_iff, set_Icc, Set.mem_Icc] at hx₀
    exact hx₀
  have hcd : c < d := by
    dsimp [c, d]
    simp only [max_lt_iff, lt_min_iff]
    refine ⟨⟨hab, ?_⟩, ?_, ?_⟩ <;> linarith
  have hsub : Icc c d ⊆ Icc a b := by
    intro y hy
    simp only [mem_iff, set_Icc, Set.mem_Icc] at hy ⊢
    constructor
    · exact le_trans (le_max_left a (x₀ - δ / 2)) hy.1
    · exact le_trans hy.2 (min_le_left b (x₀ + δ / 2))
  set g : ℝ → ℝ := fun y ↦ if y ∈ Icc c d then f x₀ / 2 else 0
  have hg_int : IntegrableOn g (Icc a b) :=
    IntegrableOn.of_extend hsub (IntegrableOn.const (f x₀ / 2) (Icc c d)).1
  have hg_integ : integ g (Icc a b) = (f x₀ / 2) * |Icc c d|ₗ := by
    rw [IntegrableOn.of_extend' hsub (IntegrableOn.const (f x₀ / 2) (Icc c d)).1]
    exact (IntegrableOn.const (f x₀ / 2) (Icc c d)).2
  have hmaj : MajorizesOn f g (Icc a b) := by
    intro y hy
    dsimp [g]
    split_ifs with hycd
    · have hy_dist : dist y x₀ < δ := by
        simp only [mem_iff, set_Icc, Set.mem_Icc] at hycd
        have hc_ge : x₀ - δ / 2 ≤ c := le_max_right _ _
        have hd_le : d ≤ x₀ + δ / 2 := min_le_right _ _
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hval := hclose y hy hy_dist
      rw [Real.dist_eq, abs_lt] at hval
      linarith
    · exact hnonneg y hy
  have hle : integ g (Icc a b) ≤ integ f (Icc a b) := IntegrableOn.mono hg_int hf_int hmaj
  have hlen_pos : 0 < |Icc c d|ₗ := by
    simp only [BoundedInterval.length, lt_max_iff]
    left
    linarith
  have hpos : 0 < (f x₀ / 2) * |Icc c d|ₗ := mul_pos (half_pos hx₀_pos) hlen_pos
  linarith

end Chapter11
