import Mathlib.Tactic
import Analysis.Section_9_6
import Analysis.Section_11_3

/-!
# Analysis I, Section 11.4: Basic properties of the Riemann integral

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Basic properties of the Riemann integral.

-/

namespace Chapter11
open Chapter9

private lemma le_zero_of_le_const_mul_eps {x C:ℝ} (h: ∀ ε>0, x ≤ C * ε) : x ≤ 0 := by
  by_cases hC: C > 0
  · by_contra! hpos
    have h1 := h (x / (2 * C)) (by positivity)
    have h2 : C * (x / (2 * C)) = x / 2 := by field_simp
    linarith
  · have h1 := h 1 zero_lt_one
    nlinarith

/-- Theorem 11.4.1(a) / Exercise 11.4.1 -/
theorem IntegrableOn.add {I: BoundedInterval} {f g:ℝ → ℝ} (hf: IntegrableOn f I) (hg: IntegrableOn g I) :
  IntegrableOn (f + g) I ∧ integ (f + g) I = integ f I + integ g I := by
  -- [Exercise solution]
  have hbdd : BddOn (f + g) I := BddOn.add f g I hf.1 hg.1
  have hupper : upper_integral (f + g) I ≤ integ f I + integ g I := by
    suffices h : upper_integral (f + g) I - (integ f I + integ g I) ≤ 0 by linarith
    apply le_zero_of_le_const_mul_eps (C := 2)
    intro ε hε
    obtain ⟨f'', hf''maj, hf''const, hf''int⟩ := lt_of_gt_upper_integral hf.1
      (show upper_integral f I < integ f I + ε by unfold integ; linarith)
    obtain ⟨g'', hg''maj, hg''const, hg''int⟩ := lt_of_gt_upper_integral hg.1
      (show upper_integral g I < integ g I + ε by unfold integ; linarith)
    have hfg''_const : PiecewiseConstantOn (f'' + g'') I := hf''const.add hg''const
    have hfg''_maj : MajorizesOn (f'' + g'') (f + g) I := by
      intro x hx
      exact add_le_add (hf''maj x hx) (hg''maj x hx)
    have hle := upper_integral_le_integ hbdd hfg''_maj hfg''_const
    have hinteg : hfg''_const.integ' = PiecewiseConstantOn.integ f'' I + PiecewiseConstantOn.integ g'' I :=
      PiecewiseConstantOn.integ_add hf''const hg''const
    linarith
  have hlower : integ f I + integ g I ≤ lower_integral (f + g) I := by
    suffices h : (integ f I + integ g I) - lower_integral (f + g) I ≤ 0 by linarith
    apply le_zero_of_le_const_mul_eps (C := 2)
    intro ε hε
    obtain ⟨f', hf'min, hf'const, hf'int⟩ := gt_of_lt_lower_integral hf.1
      (show integ f I - ε < lower_integral f I by unfold integ; linarith [hf.2])
    obtain ⟨g', hg'min, hg'const, hg'int⟩ := gt_of_lt_lower_integral hg.1
      (show integ g I - ε < lower_integral g I by unfold integ; linarith [hg.2])
    have hfg'_const : PiecewiseConstantOn (f' + g') I := hf'const.add hg'const
    have hfg'_min : MinorizesOn (f' + g') (f + g) I := by
      intro x hx
      exact add_le_add (hf'min x hx) (hg'min x hx)
    have hle := integ_le_lower_integral hbdd hfg'_min hfg'_const
    have hinteg : hfg'_const.integ' = PiecewiseConstantOn.integ f' I + PiecewiseConstantOn.integ g' I :=
      PiecewiseConstantOn.integ_add hf'const hg'const
    linarith
  have hlu : lower_integral (f + g) I ≤ upper_integral (f + g) I := lower_integral_le_upper hbdd
  refine ⟨⟨hbdd, by linarith⟩, ?_⟩
  unfold integ
  linarith

/-- Theorem 11.4.1(b) / Exercise 11.4.1 -/
theorem IntegrableOn.smul {I: BoundedInterval} (c:ℝ) {f:ℝ → ℝ} (hf: IntegrableOn f I) :
  IntegrableOn (c • f) I ∧ integ (c • f) I = c * integ f I := by
  -- [Exercise solution]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · obtain ⟨M, hM⟩ := hf.1
    have hbdd : BddOn (c • f) I := by
      use (-c) * M
      intro x hx
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_neg hc]
      exact mul_le_mul_of_nonneg_left (hM x hx) (by linarith)
    have hupper : upper_integral (c • f) I ≤ c * integ f I := by
      suffices h : upper_integral (c • f) I - c * integ f I ≤ 0 by linarith
      apply le_zero_of_le_const_mul_eps (C := -c)
      intro ε hε
      obtain ⟨f', hf'min, hf'const, hf'int⟩ := gt_of_lt_lower_integral hf.1
        (show integ f I - ε < lower_integral f I by unfold integ; linarith [hf.2])
      have hcf'_const : PiecewiseConstantOn (c • f') I := hf'const.smul c
      have hcf'_maj : MajorizesOn (c • f') (c • f) I := by
        intro x hx
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonpos_left (hf'min x hx) (le_of_lt hc)
      have hle := upper_integral_le_integ hbdd hcf'_maj hcf'_const
      have hinteg : hcf'_const.integ' = c * PiecewiseConstantOn.integ f' I :=
        PiecewiseConstantOn.integ_smul c hf'const
      have hmul : c * PiecewiseConstantOn.integ f' I < c * (integ f I - ε) :=
        mul_lt_mul_of_neg_left hf'int hc
      linarith
    have hlower : c * integ f I ≤ lower_integral (c • f) I := by
      suffices h : c * integ f I - lower_integral (c • f) I ≤ 0 by linarith
      apply le_zero_of_le_const_mul_eps (C := -c)
      intro ε hε
      obtain ⟨f'', hf''maj, hf''const, hf''int⟩ := lt_of_gt_upper_integral hf.1
        (show upper_integral f I < integ f I + ε by unfold integ; linarith)
      have hcf''_const : PiecewiseConstantOn (c • f'') I := hf''const.smul c
      have hcf''_min : MinorizesOn (c • f'') (c • f) I := by
        intro x hx
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonpos_left (hf''maj x hx) (le_of_lt hc)
      have hle := integ_le_lower_integral hbdd hcf''_min hcf''_const
      have hinteg : hcf''_const.integ' = c * PiecewiseConstantOn.integ f'' I :=
        PiecewiseConstantOn.integ_smul c hf''const
      have hmul : c * (integ f I + ε) < c * PiecewiseConstantOn.integ f'' I :=
        mul_lt_mul_of_neg_left hf''int hc
      linarith
    have hlu := lower_integral_le_upper hbdd
    refine ⟨⟨hbdd, by linarith⟩, ?_⟩
    unfold integ
    linarith
  · have hzero : (0 : ℝ) • f = fun _ ↦ 0 := by ext x; simp
    rw [hzero, zero_mul]
    have hpc : PiecewiseConstantOn (fun _ : ℝ ↦ (0 : ℝ)) I :=
      (ConstantOn.of_const' 0 I).piecewiseConstantOn
    have hint := integ_of_piecewise_const hpc
    change IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) I ∧
      integ (fun _ : ℝ ↦ (0 : ℝ)) I = PiecewiseConstantOn.integ (fun _ : ℝ ↦ (0 : ℝ)) I at hint
    rw [PiecewiseConstantOn.integ_const 0 I, zero_mul] at hint
    exact hint
  · obtain ⟨M, hM⟩ := hf.1
    have hbdd : BddOn (c • f) I := by
      use c * M
      intro x hx
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (hM x hx) (le_of_lt hc)
    have hupper : upper_integral (c • f) I ≤ c * integ f I := by
      suffices h : upper_integral (c • f) I - c * integ f I ≤ 0 by linarith
      apply le_zero_of_le_const_mul_eps (C := c)
      intro ε hε
      obtain ⟨f'', hf''maj, hf''const, hf''int⟩ := lt_of_gt_upper_integral hf.1
        (show upper_integral f I < integ f I + ε by unfold integ; linarith)
      have hcf''_const : PiecewiseConstantOn (c • f'') I := hf''const.smul c
      have hcf''_maj : MajorizesOn (c • f'') (c • f) I := by
        intro x hx
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hf''maj x hx) (le_of_lt hc)
      have hle := upper_integral_le_integ hbdd hcf''_maj hcf''_const
      have hinteg : hcf''_const.integ' = c * PiecewiseConstantOn.integ f'' I :=
        PiecewiseConstantOn.integ_smul c hf''const
      have hmul : c * PiecewiseConstantOn.integ f'' I < c * (integ f I + ε) :=
        mul_lt_mul_of_pos_left hf''int hc
      linarith
    have hlower : c * integ f I ≤ lower_integral (c • f) I := by
      suffices h : c * integ f I - lower_integral (c • f) I ≤ 0 by linarith
      apply le_zero_of_le_const_mul_eps (C := c)
      intro ε hε
      obtain ⟨f', hf'min, hf'const, hf'int⟩ := gt_of_lt_lower_integral hf.1
        (show integ f I - ε < lower_integral f I by unfold integ; linarith [hf.2])
      have hcf'_const : PiecewiseConstantOn (c • f') I := hf'const.smul c
      have hcf'_min : MinorizesOn (c • f') (c • f) I := by
        intro x hx
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hf'min x hx) (le_of_lt hc)
      have hle := integ_le_lower_integral hbdd hcf'_min hcf'_const
      have hinteg : hcf'_const.integ' = c * PiecewiseConstantOn.integ f' I :=
        PiecewiseConstantOn.integ_smul c hf'const
      have hmul : c * (integ f I - ε) < c * PiecewiseConstantOn.integ f' I :=
        mul_lt_mul_of_pos_left hf'int hc
      linarith
    have hlu := lower_integral_le_upper hbdd
    refine ⟨⟨hbdd, by linarith⟩, ?_⟩
    unfold integ
    linarith

theorem IntegrableOn.neg {I: BoundedInterval} {f:ℝ → ℝ} (hf: IntegrableOn f I) :
  IntegrableOn (-f) I ∧ integ (-f) I = -integ f I := by have := IntegrableOn.smul (-1) hf; aesop

/-- Theorem 11.4.1(c) / Exercise 11.4.1 -/
theorem IntegrableOn.sub {I: BoundedInterval} {f g:ℝ → ℝ} (hf: IntegrableOn f I) (hg: IntegrableOn g I) :
  IntegrableOn (f - g) I ∧ integ (f - g) I = integ f I - integ g I := by
  -- [Exercise solution]
  rw [sub_eq_add_neg]
  have hneg := hg.neg
  have hadd := hf.add hneg.1
  rw [hneg.2, ← sub_eq_add_neg] at hadd
  exact hadd

/-- Theorem 11.4.1(d) / Exercise 11.4.1 -/
theorem IntegrableOn.nonneg {I: BoundedInterval} {f:ℝ → ℝ} (hf: IntegrableOn f I) (hf_nonneg: ∀ x ∈ I, 0 ≤ f x) :
  0 ≤ integ f I := by
  -- [Exercise solution]
  have hzero_pc : PiecewiseConstantOn (fun _ : ℝ ↦ (0 : ℝ)) I :=
    (ConstantOn.of_const' 0 I).piecewiseConstantOn
  have hzero_min : MinorizesOn (fun _ : ℝ ↦ (0 : ℝ)) f I := by
    intro x hx
    exact hf_nonneg x hx
  have hle := integ_le_lower_integral hf.1 hzero_min hzero_pc
  have hint0 : hzero_pc.integ' = 0 := by
    change PiecewiseConstantOn.integ (fun _ : ℝ ↦ (0 : ℝ)) I = 0
    rw [PiecewiseConstantOn.integ_const 0 I, zero_mul]
  rw [hint0, hf.2] at hle
  exact hle

/-- Theorem 11.4.1(e) / Exercise 11.4.1 -/
theorem IntegrableOn.mono {I: BoundedInterval} {f g:ℝ → ℝ} (hf: IntegrableOn f I) (hg: IntegrableOn g I)
  (h: MajorizesOn g f I) :
  integ f I ≤ integ g I := by
  -- [Exercise solution]
  have hsub := hg.sub hf
  have hnonneg : 0 ≤ integ (g - f) I := by
    apply IntegrableOn.nonneg hsub.1
    intro x hx
    simp only [Pi.sub_apply, sub_nonneg]
    exact h x hx
  rw [hsub.2] at hnonneg
  linarith

/-- Theorem 11.4.1(f) / Exercise 11.4.1 -/
theorem IntegrableOn.const (c:ℝ) (I: BoundedInterval) :
  IntegrableOn (fun _ ↦ c) I ∧ integ (fun _ ↦ c) I = c * |I|ₗ := by
  -- [Exercise solution]
  have hpc : PiecewiseConstantOn (fun _ : ℝ ↦ c) I :=
    (ConstantOn.of_const' c I).piecewiseConstantOn
  have hint := integ_of_piecewise_const hpc
  change IntegrableOn (fun _ : ℝ ↦ c) I ∧
    integ (fun _ : ℝ ↦ c) I = PiecewiseConstantOn.integ (fun _ : ℝ ↦ c) I at hint
  rw [PiecewiseConstantOn.integ_const c I] at hint
  exact hint

/-- Theorem 11.4.1(f') / Exercise 11.4.1 -/
theorem IntegrableOn.const' {I: BoundedInterval} {f:ℝ → ℝ} (hf: ConstantOn f I) :
  IntegrableOn f I ∧ integ f I = (constant_value_on f I) * |I|ₗ := by
  -- [Exercise solution]
  have hint := integ_of_piecewise_const hf.piecewiseConstantOn
  change IntegrableOn f I ∧ integ f I = PiecewiseConstantOn.integ f I at hint
  rw [PiecewiseConstantOn.integ_const' hf] at hint
  exact hint


open Classical in
/-- Theorem 11.4.1(g) / Exercise 11.4.1 -/
theorem IntegrableOn.of_extend {I J: BoundedInterval} (hIJ: I ⊆ J)
  {f: ℝ → ℝ} (h: IntegrableOn f I) :
  IntegrableOn (fun x ↦ if x ∈ I then f x else 0) J := by
  -- [Exercise solution]
  set F : ℝ → ℝ := fun x ↦ if x ∈ I then f x else 0
  obtain ⟨M, hM⟩ := h.1
  have hbdd : BddOn F J := by
    use max M 0
    intro x _
    dsimp only [F]
    split_ifs with hx
    · exact le_trans (hM x hx) (le_max_left M 0)
    · rw [abs_zero]
      exact le_max_right M 0
  have hdiff : upper_integral F J - lower_integral F J ≤ 0 := by
    apply le_zero_of_le_const_mul_eps (C := 2)
    intro ε hε
    obtain ⟨f', hf'min, hf'const, hf'int⟩ := gt_of_lt_lower_integral h.1
      (show integ f I - ε < lower_integral f I by unfold integ; linarith [h.2])
    obtain ⟨f'', hf''maj, hf''const, hf''int⟩ := lt_of_gt_upper_integral h.1
      (show upper_integral f I < integ f I + ε by unfold integ; linarith)
    set F' : ℝ → ℝ := fun x ↦ if x ∈ I then f' x else 0
    set F'' : ℝ → ℝ := fun x ↦ if x ∈ I then f'' x else 0
    have hF'const : PiecewiseConstantOn F' J := PiecewiseConstantOn.of_extend hIJ hf'const
    have hF''const : PiecewiseConstantOn F'' J := PiecewiseConstantOn.of_extend hIJ hf''const
    have hF'min : MinorizesOn F' F J := by
      intro x _
      dsimp only [F', F]
      split_ifs with hx
      · exact hf'min x hx
      · exact le_rfl
    have hF''maj : MajorizesOn F'' F J := by
      intro x _
      dsimp only [F'', F]
      split_ifs with hx
      · exact hf''maj x hx
      · exact le_rfl
    have hupper_le := upper_integral_le_integ hbdd hF''maj hF''const
    have hlower_ge := integ_le_lower_integral hbdd hF'min hF'const
    have hintF' : hF'const.integ' = PiecewiseConstantOn.integ f' I :=
      PiecewiseConstantOn.integ_of_extend hIJ hf'const
    have hintF'' : hF''const.integ' = PiecewiseConstantOn.integ f'' I :=
      PiecewiseConstantOn.integ_of_extend hIJ hf''const
    linarith
  have hlu := lower_integral_le_upper hbdd
  exact ⟨hbdd, by linarith⟩

open Classical in
/-- Theorem 11.4.1(g') / Exercise 11.4.1 -/
theorem IntegrableOn.of_extend' {I J: BoundedInterval} (hIJ: I ⊆ J)
  {f: ℝ → ℝ} (h: IntegrableOn f I) :
  integ (fun x ↦ if x ∈ I then f x else 0) J = integ f I := by
  -- [Exercise solution]
  set F : ℝ → ℝ := fun x ↦ if x ∈ I then f x else 0
  have hF := IntegrableOn.of_extend hIJ h
  have hupper : integ F J - integ f I ≤ 0 := by
    apply le_zero_of_le_const_mul_eps (C := 1)
    intro ε hε
    obtain ⟨f'', hf''maj, hf''const, hf''int⟩ := lt_of_gt_upper_integral h.1
      (show upper_integral f I < integ f I + ε by unfold integ; linarith)
    set F'' : ℝ → ℝ := fun x ↦ if x ∈ I then f'' x else 0
    have hF''const : PiecewiseConstantOn F'' J := PiecewiseConstantOn.of_extend hIJ hf''const
    have hF''maj : MajorizesOn F'' F J := by
      intro x _
      dsimp only [F'', F]
      split_ifs with hx
      · exact hf''maj x hx
      · exact le_rfl
    have hupper_le := upper_integral_le_integ hF.1 hF''maj hF''const
    have hintF'' : hF''const.integ' = PiecewiseConstantOn.integ f'' I :=
      PiecewiseConstantOn.integ_of_extend hIJ hf''const
    unfold integ at hupper_le ⊢
    linarith
  have hlower : integ f I - integ F J ≤ 0 := by
    apply le_zero_of_le_const_mul_eps (C := 1)
    intro ε hε
    obtain ⟨f', hf'min, hf'const, hf'int⟩ := gt_of_lt_lower_integral h.1
      (show integ f I - ε < lower_integral f I by unfold integ; linarith [h.2])
    set F' : ℝ → ℝ := fun x ↦ if x ∈ I then f' x else 0
    have hF'const : PiecewiseConstantOn F' J := PiecewiseConstantOn.of_extend hIJ hf'const
    have hF'min : MinorizesOn F' F J := by
      intro x _
      dsimp only [F', F]
      split_ifs with hx
      · exact hf'min x hx
      · exact le_rfl
    have hlower_ge := integ_le_lower_integral hF.1 hF'min hF'const
    have hintF' : hF'const.integ' = PiecewiseConstantOn.integ f' I :=
      PiecewiseConstantOn.integ_of_extend hIJ hf'const
    unfold integ
    linarith [hF.2]
  linarith

/-- Theorem 11.4.1 (h) (Laws of integration) / Exercise 11.4.1 -/
theorem IntegrableOn.join {I J K: BoundedInterval} (hIJK: K.joins I J)
  {f: ℝ → ℝ} (h: IntegrableOn f K) :
  IntegrableOn f I ∧ IntegrableOn f J ∧ integ f K = integ f I + integ f J := by
  -- [Exercise solution]
  have hIK : I ⊆ K := by
    intro x hx
    rw [BoundedInterval.mem_iff, hIJK.2.1]
    exact Or.inl hx
  have hJK : J ⊆ K := by
    intro x hx
    rw [BoundedInterval.mem_iff, hIJK.2.1]
    exact Or.inr hx
  obtain ⟨M, hM⟩ := h.1
  have hIbdd : BddOn f I := ⟨M, fun x hx ↦ hM x (hIK x hx)⟩
  have hJbdd : BddOn f J := ⟨M, fun x hx ↦ hM x (hJK x hx)⟩
  have hsum_diff : (upper_integral f I - lower_integral f I) + (upper_integral f J - lower_integral f J) ≤ 0 := by
    apply le_zero_of_le_const_mul_eps (C := 2)
    intro ε hε
    obtain ⟨g', hg'min, hg'const, hg'int⟩ := gt_of_lt_lower_integral h.1
      (show integ f K - ε < lower_integral f K by unfold integ; linarith [h.2])
    obtain ⟨g'', hg''maj, hg''const, hg''int⟩ := lt_of_gt_upper_integral h.1
      (show upper_integral f K < integ f K + ε by unfold integ; linarith)
    have hg'_ij := (PiecewiseConstantOn.of_join hIJK g').mp hg'const
    have hg''_ij := (PiecewiseConstantOn.of_join hIJK g'').mp hg''const
    have hg'min_I : MinorizesOn g' f I := fun x hx ↦ hg'min x (hIK x hx)
    have hg'min_J : MinorizesOn g' f J := fun x hx ↦ hg'min x (hJK x hx)
    have hg''maj_I : MajorizesOn g'' f I := fun x hx ↦ hg''maj x (hIK x hx)
    have hg''maj_J : MajorizesOn g'' f J := fun x hx ↦ hg''maj x (hJK x hx)
    have hIu := upper_integral_le_integ hIbdd hg''maj_I hg''_ij.1
    have hIl := integ_le_lower_integral hIbdd hg'min_I hg'_ij.1
    have hJu := upper_integral_le_integ hJbdd hg''maj_J hg''_ij.2
    have hJl := integ_le_lower_integral hJbdd hg'min_J hg'_ij.2
    have hjoin' : PiecewiseConstantOn.integ g' K =
        PiecewiseConstantOn.integ g' I + PiecewiseConstantOn.integ g' J :=
      PiecewiseConstantOn.integ_of_join hIJK hg'const
    have hjoin'' : PiecewiseConstantOn.integ g'' K =
        PiecewiseConstantOn.integ g'' I + PiecewiseConstantOn.integ g'' J :=
      PiecewiseConstantOn.integ_of_join hIJK hg''const
    change upper_integral f I ≤ PiecewiseConstantOn.integ g'' I at hIu
    change PiecewiseConstantOn.integ g' I ≤ lower_integral f I at hIl
    change upper_integral f J ≤ PiecewiseConstantOn.integ g'' J at hJu
    change PiecewiseConstantOn.integ g' J ≤ lower_integral f J at hJl
    linarith
  have hIlu := lower_integral_le_upper hIbdd
  have hJlu := lower_integral_le_upper hJbdd
  have hI : IntegrableOn f I := ⟨hIbdd, by linarith⟩
  have hJ : IntegrableOn f J := ⟨hJbdd, by linarith⟩
  refine ⟨hI, hJ, ?_⟩
  classical
  set fI : ℝ → ℝ := fun x ↦ if x ∈ I then f x else 0
  set fJ : ℝ → ℝ := fun x ↦ if x ∈ J then f x else 0
  have hfI := IntegrableOn.of_extend hIK hI
  have hfJ := IntegrableOn.of_extend hJK hJ
  have hadd := hfI.add hfJ
  have heq_f : Set.EqOn f (fI + fJ) K := by
    intro x hx
    simp only [Pi.add_apply, fI, fJ]
    have hx' : x ∈ (I : Set ℝ) ∪ (J : Set ℝ) := by rwa [← hIJK.2.1]
    rcases hx' with hxI | hxJ
    · have hxnJ : x ∉ J := by
        intro hxJ
        have hmem : x ∈ (I : Set ℝ) ∩ (J : Set ℝ) := ⟨hxI, hxJ⟩
        rw [hIJK.1] at hmem
        exact hmem
      simp [BoundedInterval.mem_iff, hxI, hxnJ]
    · have hxnI : x ∉ I := by
        intro hxI
        have hmem : x ∈ (I : Set ℝ) ∩ (J : Set ℝ) := ⟨hxI, hxJ⟩
        rw [hIJK.1] at hmem
        exact hmem
      simp [BoundedInterval.mem_iff, hxJ, hxnI]
  rw [integ_congr heq_f, hadd.2, IntegrableOn.of_extend' hIK hI, IntegrableOn.of_extend' hJK hJ]

open BoundedInterval in
private lemma BoundedInterval.Ioo_subset_Icc_endpoints {I J : BoundedInterval} (hIJ : J ⊆ I)
    (hJ : J.a < J.b) : I.a ≤ J.a ∧ J.b ≤ I.b := by
  have hsub : ∀ x ∈ Set.Ioo J.a J.b, x ∈ Set.Icc I.a I.b := by
    intro x hx
    exact I.subset_Icc x (hIJ x (J.Ioo_subset x hx))
  constructor
  · by_contra! hlt
    have hx : (J.a + min J.b I.a) / 2 ∈ Set.Ioo J.a J.b := by
      constructor <;> linarith [lt_min hJ hlt, min_le_left J.b I.a]
    have hx' := hsub _ hx
    linarith [hx'.1, min_le_right J.b I.a]
  · by_contra! hlt
    have hx : (max J.a I.b + J.b) / 2 ∈ Set.Ioo J.a J.b := by
      constructor <;> linarith [max_lt hJ hlt, le_max_left J.a I.b]
    have hx' := hsub _ hx
    linarith [hx'.2, le_max_right J.a I.b]

open BoundedInterval in
private lemma BoundedInterval.exists_join_left {I J : BoundedInterval} (hIJ : J ⊆ I)
    (hJ : J.a < J.b) :
    ∃ L M : BoundedInterval, I.joins L M ∧ J ⊆ M ∧ M.a = J.a ∧ (J.a ∈ M ↔ J.a ∈ J) := by
  obtain ⟨hac, hdb⟩ := BoundedInterval.Ioo_subset_Icc_endpoints hIJ hJ
  have hcb : J.a < I.b := lt_of_lt_of_le hJ hdb
  by_cases haJ : J.a ∈ J
  · have haI : J.a ∈ I := hIJ J.a haJ
    cases I with
    | Ioo a b =>
      simp only [mem_iff, set_Ioo, Set.mem_Ioo] at haI
      refine ⟨Ioo a J.a, Ico J.a b, join_Ioo_Ico haI.1 (le_of_lt hcb), ?_, rfl, ?_⟩
      · intro x hx
        have hxI := hIJ x hx
        simp only [mem_iff, set_Ioo, Set.mem_Ioo] at hxI
        have hxJ := J.subset_Icc x hx
        simp only [mem_iff, set_Icc, Set.mem_Icc] at hxJ
        exact ⟨hxJ.1, hxI.2⟩
      · simp [mem_iff, haJ, hcb]
    | Icc a b =>
      refine ⟨Ico a J.a, Icc J.a b, join_Ico_Icc hac (le_of_lt hcb), ?_, rfl, ?_⟩
      · intro x hx
        have hxI := hIJ x hx
        simp only [mem_iff, set_Icc, Set.mem_Icc] at hxI
        have hxJ := J.subset_Icc x hx
        simp only [mem_iff, set_Icc, Set.mem_Icc] at hxJ
        exact ⟨hxJ.1, hxI.2⟩
      · simp [mem_iff, haJ, le_of_lt hcb]
    | Ioc a b =>
      simp only [mem_iff, set_Ioc, Set.mem_Ioc] at haI
      refine ⟨Ioo a J.a, Icc J.a b, join_Ioo_Icc haI.1 (le_of_lt hcb), ?_, rfl, ?_⟩
      · intro x hx
        have hxI := hIJ x hx
        simp only [mem_iff, set_Ioc, Set.mem_Ioc] at hxI
        have hxJ := J.subset_Icc x hx
        simp only [mem_iff, set_Icc, Set.mem_Icc] at hxJ
        exact ⟨hxJ.1, hxI.2⟩
      · simp [mem_iff, haJ, le_of_lt hcb]
    | Ico a b =>
      refine ⟨Ico a J.a, Ico J.a b, join_Ico_Ico hac (le_of_lt hcb), ?_, rfl, ?_⟩
      · intro x hx
        have hxI := hIJ x hx
        simp only [mem_iff, set_Ico, Set.mem_Ico] at hxI
        have hxJ := J.subset_Icc x hx
        simp only [mem_iff, set_Icc, Set.mem_Icc] at hxJ
        exact ⟨hxJ.1, hxI.2⟩
      · simp [mem_iff, haJ, hcb]
  · cases I with
    | Ioo a b =>
      refine ⟨Ioc a J.a, Ioo J.a b, join_Ioc_Ioo hac hcb, ?_, rfl, ?_⟩
      · intro x hx
        have hxI := hIJ x hx
        simp only [mem_iff, set_Ioo, Set.mem_Ioo] at hxI ⊢
        have hxJ := J.subset_Icc x hx
        simp only [mem_iff, set_Icc, Set.mem_Icc] at hxJ
        have hne : x ≠ J.a := fun h ↦ haJ (h ▸ hx)
        exact ⟨lt_of_le_of_ne hxJ.1 hne.symm, hxI.2⟩
      · simp [mem_iff, haJ]
    | Icc a b =>
      refine ⟨Icc a J.a, Ioc J.a b, join_Icc_Ioc hac (le_of_lt hcb), ?_, rfl, ?_⟩
      · intro x hx
        have hxI := hIJ x hx
        simp only [mem_iff, set_Icc, Set.mem_Icc] at hxI
        simp only [mem_iff, set_Ioc, Set.mem_Ioc]
        have hxJ := J.subset_Icc x hx
        simp only [mem_iff, set_Icc, Set.mem_Icc] at hxJ
        have hne : x ≠ J.a := fun h ↦ haJ (h ▸ hx)
        exact ⟨lt_of_le_of_ne hxJ.1 hne.symm, hxI.2⟩
      · simp [mem_iff, haJ]
    | Ioc a b =>
      refine ⟨Ioc a J.a, Ioc J.a b, join_Ioc_Ioc hac (le_of_lt hcb), ?_, rfl, ?_⟩
      · intro x hx
        have hxI := hIJ x hx
        simp only [mem_iff, set_Ioc, Set.mem_Ioc] at hxI ⊢
        have hxJ := J.subset_Icc x hx
        simp only [mem_iff, set_Icc, Set.mem_Icc] at hxJ
        have hne : x ≠ J.a := fun h ↦ haJ (h ▸ hx)
        exact ⟨lt_of_le_of_ne hxJ.1 hne.symm, hxI.2⟩
      · simp [mem_iff, haJ]
    | Ico a b =>
      refine ⟨Icc a J.a, Ioo J.a b, join_Icc_Ioo hac hcb, ?_, rfl, ?_⟩
      · intro x hx
        have hxI := hIJ x hx
        simp only [mem_iff, set_Ico, Set.mem_Ico] at hxI
        simp only [mem_iff, set_Ioo, Set.mem_Ioo]
        have hxJ := J.subset_Icc x hx
        simp only [mem_iff, set_Icc, Set.mem_Icc] at hxJ
        have hne : x ≠ J.a := fun h ↦ haJ (h ▸ hx)
        exact ⟨lt_of_le_of_ne hxJ.1 hne.symm, hxI.2⟩
      · simp [mem_iff, haJ]

open BoundedInterval in
private lemma BoundedInterval.exists_join_right {M J : BoundedInterval} (hJM : J ⊆ M)
    (hJ : J.a < J.b) (ha : M.a = J.a) (ha_mem : J.a ∈ M ↔ J.a ∈ J) :
    ∃ R : BoundedInterval, M.joins J R := by
  have hdb := (BoundedInterval.Ioo_subset_Icc_endpoints hJM hJ).2
  cases M with
  | Ioo a b =>
    cases J with
    | Ioo c d =>
      obtain rfl : a = c := ha
      exact ⟨Ico d b, join_Ioo_Ico hJ hdb⟩
    | Icc c d =>
      obtain rfl : a = c := ha
      exfalso
      have haJ : a ∈ Icc a d := ⟨le_refl a, le_of_lt hJ⟩
      have haM := ha_mem.mpr haJ
      simp [mem_iff] at haM
    | Ioc c d =>
      obtain rfl : a = c := ha
      have hd : d ∈ Ioc a d := ⟨hJ, le_refl d⟩
      have hdM := hJM d hd
      simp only [mem_iff, set_Ioo, Set.mem_Ioo] at hdM
      exact ⟨Ioo d b, join_Ioc_Ioo (le_of_lt hJ) hdM.2⟩
    | Ico c d =>
      obtain rfl : a = c := ha
      exfalso
      have haJ : a ∈ Ico a d := ⟨le_refl a, hJ⟩
      have haM := ha_mem.mpr haJ
      simp [mem_iff] at haM
  | Icc a b =>
    cases J with
    | Ioo c d =>
      obtain rfl : a = c := ha
      exfalso
      have hab : a < b := lt_of_lt_of_le hJ hdb
      have haM : a ∈ Icc a b := ⟨le_refl a, le_of_lt hab⟩
      have haJ := ha_mem.mp haM
      simp [mem_iff] at haJ
    | Icc c d =>
      obtain rfl : a = c := ha
      exact ⟨Ioc d b, join_Icc_Ioc (le_of_lt hJ) hdb⟩
    | Ioc c d =>
      obtain rfl : a = c := ha
      exfalso
      have hab : a < b := lt_of_lt_of_le hJ hdb
      have haM : a ∈ Icc a b := ⟨le_refl a, le_of_lt hab⟩
      have haJ := ha_mem.mp haM
      simp [mem_iff] at haJ
    | Ico c d =>
      obtain rfl : a = c := ha
      exact ⟨Icc d b, join_Ico_Icc (le_of_lt hJ) hdb⟩
  | Ioc a b =>
    cases J with
    | Ioo c d =>
      obtain rfl : a = c := ha
      exact ⟨Icc d b, join_Ioo_Icc hJ hdb⟩
    | Icc c d =>
      obtain rfl : a = c := ha
      exfalso
      have haJ : a ∈ Icc a d := ⟨le_refl a, le_of_lt hJ⟩
      have haM := ha_mem.mpr haJ
      simp [mem_iff] at haM
    | Ioc c d =>
      obtain rfl : a = c := ha
      exact ⟨Ioc d b, join_Ioc_Ioc (le_of_lt hJ) hdb⟩
    | Ico c d =>
      obtain rfl : a = c := ha
      exfalso
      have haJ : a ∈ Ico a d := ⟨le_refl a, hJ⟩
      have haM := ha_mem.mpr haJ
      simp [mem_iff] at haM
  | Ico a b =>
    cases J with
    | Ioo c d =>
      obtain rfl : a = c := ha
      exfalso
      have hab : a < b := lt_of_lt_of_le hJ hdb
      have haM : a ∈ Ico a b := ⟨le_refl a, hab⟩
      have haJ := ha_mem.mp haM
      simp [mem_iff] at haJ
    | Icc c d =>
      obtain rfl : a = c := ha
      have hd : d ∈ Icc a d := ⟨le_of_lt hJ, le_refl d⟩
      have hdM := hJM d hd
      simp only [mem_iff, set_Ico, Set.mem_Ico] at hdM
      exact ⟨Ioo d b, join_Icc_Ioo (le_of_lt hJ) hdM.2⟩
    | Ioc c d =>
      obtain rfl : a = c := ha
      exfalso
      have hab : a < b := lt_of_lt_of_le hJ hdb
      have haM : a ∈ Ico a b := ⟨le_refl a, hab⟩
      have haJ := ha_mem.mp haM
      simp [mem_iff] at haJ
    | Ico c d =>
      obtain rfl : a = c := ha
      exact ⟨Ico d b, join_Ico_Ico (le_of_lt hJ) hdb⟩

private lemma BoundedInterval.exists_joins_of_subset {I J : BoundedInterval} (hIJ : J ⊆ I)
    (hJ : J.a < J.b) :
    ∃ L M R : BoundedInterval, I.joins L M ∧ M.joins J R := by
  obtain ⟨L, M, hLM, hJM, ha, ha_mem⟩ := BoundedInterval.exists_join_left hIJ hJ
  obtain ⟨R, hJR⟩ := BoundedInterval.exists_join_right hJM hJ ha ha_mem
  exact ⟨L, M, R, hLM, hJR⟩

/-- A variant of Theorem 11.4.1(h) that will be useful in later sections. -/
theorem IntegrableOn.mono' {I J: BoundedInterval} (hIJ: J ⊆ I)
  {f: ℝ → ℝ} (h: IntegrableOn f I) : IntegrableOn f J := by
  -- [Exercise solution]
  by_cases hJ : J.a < J.b
  · obtain ⟨L, M, R, hLM, hJR⟩ := BoundedInterval.exists_joins_of_subset hIJ hJ
    have hM : IntegrableOn f M := (h.join hLM).2.1
    exact (hM.join hJR).1
  · have hlen : |J|ₗ = 0 := by
      simp only [BoundedInterval.length, max_eq_right_iff]
      linarith
    exact (integ_on_subsingleton hlen).1

/-- A further variant of Theorem 11.4.1(h) that will be useful in later sections. -/
theorem IntegrableOn.eq {I J: BoundedInterval} (hIJ: J ⊆ I)
  (ha: J.a = I.a) (hb: J.b = I.b)
  {f: ℝ → ℝ} (h: IntegrableOn f I) : integ f J = integ f I := by
  -- [Exercise solution]
  by_cases hJ : J.a < J.b
  · obtain ⟨L, M, R, hLM, hJR⟩ := BoundedInterval.exists_joins_of_subset hIJ hJ
    have hM := h.join hLM
    have hJR_int := hM.2.1.join hJR
    have hlen_eq : |I|ₗ = |J|ₗ := by
      simp only [BoundedInterval.length, ha, hb]
    have hlenL : |L|ₗ = 0 := by
      have := hLM.2.2
      have := hJR.2.2
      have hL0 := BoundedInterval.length_nonneg L
      have hR0 := BoundedInterval.length_nonneg R
      linarith
    have hlenR : |R|ₗ = 0 := by
      have := hLM.2.2
      have := hJR.2.2
      have hL0 := BoundedInterval.length_nonneg L
      have hR0 := BoundedInterval.length_nonneg R
      linarith
    have hintL := (integ_on_subsingleton (f := f) hlenL).2
    have hintR := (integ_on_subsingleton (f := f) hlenR).2
    linarith [hM.2.2, hJR_int.2.2]
  · have hlenJ : |J|ₗ = 0 := by
      simp only [BoundedInterval.length, max_eq_right_iff]
      linarith
    have hlenI : |I|ₗ = 0 := by
      simp only [BoundedInterval.length, ← ha, ← hb, max_eq_right_iff]
      linarith
    rw [(integ_on_subsingleton hlenJ).2, (integ_on_subsingleton hlenI).2]

/-- A handy little lemma for "epsilon of room" type arguments -/
lemma nonneg_of_le_const_mul_eps {x C:ℝ} (h: ∀ ε>0, x ≤ C * ε) : x ≤ 0 := by
  by_cases hC: C > 0
  . by_contra!
    specialize h (x/(2*C)) (by positivity); convert_to x ≤ x/2 at h; grind
    linarith
  specialize h 1 ?_ <;> grind

/-- Theorem 11.4.3 (Max and min preserve integrability). -/
theorem IntegrableOn.max {I: BoundedInterval} {f g:ℝ → ℝ} (hf: IntegrableOn f I) (hg: IntegrableOn g I) :
  IntegrableOn (f ⊔ g) I  := by
  -- This proof is written to follow the structure of the original text.
  unfold IntegrableOn at hf hg
  have hmax_bound : BddOn (f ⊔ g) I := by
    obtain ⟨M, hM⟩ := hf.1; obtain ⟨M', hM'⟩ := hg.1
    use M ⊔ M'; peel hM with x hx hM; specialize hM' _ hx
    simp only [Pi.sup_apply]
    exact abs_max_le_max_abs_abs.trans (sup_le_sup hM hM')
  have lower_le_upper : 0 ≤ upper_integral (f ⊔ g) I - lower_integral (f ⊔ g) I := by linarith [lower_integral_le_upper hmax_bound]
  have (ε:ℝ) (hε: 0 < ε) : upper_integral (f ⊔ g) I - lower_integral (f ⊔ g) I ≤ 4*ε := by
    obtain ⟨f', hf'min, hf'const, hf'int⟩ := gt_of_lt_lower_integral hf.1 (show integ f I - ε < lower_integral f I
    by unfold integ; linarith [hf.2])
    obtain ⟨g', hg'min, hg'const, hg'int⟩ := gt_of_lt_lower_integral hg.1 (show integ g I - ε < lower_integral g I by unfold integ; linarith [hg.2])
    obtain ⟨f'', hf''max, hf''const, hf''int⟩ := lt_of_gt_upper_integral hf.1 (show upper_integral f I < integ f I + ε by unfold integ; linarith)
    obtain ⟨g'', hg''max, hg''const, hg''int⟩ := lt_of_gt_upper_integral hg.1 (show upper_integral g I < integ g I + ε by unfold integ; linarith)
    set h := (f'' - f') + (g'' - g')
    have hf'_integ := integ_of_piecewise_const hf'const
    have hg'_integ := integ_of_piecewise_const hg'const
    have hf''_integ := integ_of_piecewise_const hf''const
    have hg''_integ := integ_of_piecewise_const hg''const
    have hf''f'_integ := hf''_integ.1.sub hf'_integ.1
    have hg''g'_integ := hg''_integ.1.sub hg'_integ.1
    have hh_IntegrableOn.eq := hf''f'_integ.1.add hg''g'_integ.1
    have hinteg_le : integ h I ≤ 4 * ε := by linarith
    have hf''g''_const := hf''const.max hg''const
    have hf''g''_maj : MajorizesOn (f'' ⊔ g'') (f ⊔ g) I := by
      -- [Exercise solution]
      intro x hx
      exact sup_le_sup (hf''max x hx) (hg''max x hx)
    have hf'g'_const := hf'const.max hg'const
    have hf'g'_maj : MinorizesOn (f' ⊔ g') (f ⊔ g) I := by
      -- [Exercise solution]
      intro x hx
      exact sup_le_sup (hf'min x hx) (hg'min x hx)
    have hff'g''_ge := upper_integral_le_integ hmax_bound hf''g''_maj hf''g''_const
    have hf'g'_le := integ_le_lower_integral hmax_bound hf'g'_maj hf'g'_const
    have : MinorizesOn (f'' ⊔ g'') (f' ⊔ g' + h) I := by
      peel hf'min with x hx hf'min; specialize hg'min _ hx; specialize hf''max _ hx; specialize hg''max _ hx
      simp [h]; constructor <;> linarith [le_max_left (f' x) (g' x), le_max_right (f' x) (g' x)]
    have hf'g'_integ := integ_of_piecewise_const hf'g'_const
    have hf''g''_integ := integ_of_piecewise_const hf''g''_const
    have hf'g'h_integ := hf'g'_integ.1.add hh_IntegrableOn.eq.1
    rw [MinorizesOn.iff] at this
    linarith [hf''g''_integ.1.mono hf'g'h_integ.1 this]
  exact ⟨ hmax_bound, by linarith [nonneg_of_le_const_mul_eps this] ⟩



/-- Theorem 11.4.5 / Exercise 11.4.3.  The objective here is to create a shorter proof than the one above. -/
theorem IntegrableOn.min {I: BoundedInterval} {f g:ℝ → ℝ} (hf: IntegrableOn f I) (hg: IntegrableOn g I) :
  IntegrableOn (f ⊓ g) I  := by
  -- [Exercise solution]
  convert (hf.neg.1.max hg.neg.1).neg.1 using 1
  ext x
  simp only [Pi.inf_apply, Pi.neg_apply, Pi.sup_apply, min_def, max_def]
  split_ifs <;> linarith

/-- Corollary 11.4.4 -/
theorem IntegrableOn.abs {I: BoundedInterval} {f:ℝ → ℝ} (hf: IntegrableOn f I) :
  IntegrableOn (abs f) I := by
  have := (IntegrableOn.const 0 I).1
  convert ((hf.max this).sub (hf.min this)).1 using 1
  ext x; obtain h | h := (show f x ≤ 0 ∨ f x ≥ 0 by grind) <;> simp [h]

/-- Theorem 11.4.5 (Products preserve Riemann integrability).
It is convenient to first establish the non-negative case. -/
theorem integ_of_mul_nonneg {I: BoundedInterval} {f g:ℝ → ℝ} (hf: IntegrableOn f I) (hg: IntegrableOn g I)
  (hf_nonneg: MajorizesOn f 0 I) (hg_nonneg: MajorizesOn g 0 I) :
  IntegrableOn (f * g) I := by
  -- This proof is written to follow the structure of the original text.
  by_cases hI : (I:Set ℝ).Nonempty
  swap
  . apply (integ_on_subsingleton _).1
    rw [←BoundedInterval.length_of_subsingleton]
    simp_all [Set.not_nonempty_iff_eq_empty]
  unfold IntegrableOn at hf hg
  obtain ⟨M₁, hM₁⟩ := hf.1
  obtain ⟨M₂, hM₂⟩ := hg.1
  have hM₁pos : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ hI.some hI.some_mem)
  have hM₂pos : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ hI.some hI.some_mem)
  have hmul_bound : BddOn (f * g) I := by
    use M₁ * M₂; peel hM₁ with x hx hM₁; specialize hM₂ _ hx
    simp [abs_mul]; apply mul_le_mul hM₁ hM₂ <;> positivity
  have lower_le_upper : 0 ≤ upper_integral (f * g) I - lower_integral (f * g) I := by
    linarith [lower_integral_le_upper hmul_bound]
  have (ε:ℝ) (hε: 0 < ε) : upper_integral (f * g) I - lower_integral (f * g) I ≤ 2*(M₁+M₂)*ε := by
    have : ∃ f', MinorizesOn f' f I ∧ PiecewiseConstantOn f' I ∧ integ f I - ε < PiecewiseConstantOn.integ f' I ∧ MajorizesOn f' 0 I := by
      obtain ⟨f', hf'min, hf'const, hf'int⟩ := gt_of_lt_lower_integral hf.1 (show integ f I - ε < lower_integral f I by linarith)
      use max f' 0
      have hzero := (ConstantOn.of_const' 0 I).piecewiseConstantOn
      constructor
      . peel hf_nonneg with x hx _; specialize hf'min _ hx; aesop
      constructor
      . exact hf'const.max hzero
      constructor
      . apply lt_of_lt_of_le hf'int (hf'const.integ_mono _ (hf'const.max hzero)); simp
      intro _; simp
    obtain ⟨f', hf'min, hf'const, hf'int, hf'_nonneg⟩ := this
    have : ∃ g', MinorizesOn g' g I ∧ PiecewiseConstantOn g' I ∧ integ g I - ε < PiecewiseConstantOn.integ g' I ∧ MajorizesOn g' 0 I := by
      obtain ⟨ g', hg'min, hg'const, hg'int ⟩ := gt_of_lt_lower_integral hg.1 (show integ g I - ε < lower_integral g I by linarith)
      use max g' 0
      have hzero := (ConstantOn.of_const' 0 I).piecewiseConstantOn
      constructor
      . peel hg_nonneg with x hx _; specialize hg'min _ hx; aesop
      constructor
      . exact hg'const.max hzero
      constructor
      . apply lt_of_lt_of_le hg'int (hg'const.integ_mono _ (hg'const.max hzero)); simp
      intro _; simp
    obtain ⟨g', hg'min, hg'const, hg'int, hg'_nonneg⟩ := this
    have : ∃ f'', MajorizesOn f'' f I ∧ PiecewiseConstantOn f'' I ∧ PiecewiseConstantOn.integ f'' I < integ f I + ε ∧ MinorizesOn f'' (fun _ ↦ M₁) I := by
      obtain ⟨ f'', hf''maj, hf''const, hf''int ⟩ := lt_of_gt_upper_integral hf.1 (show upper_integral f I < integ f I + ε  by linarith)
      use min f'' (fun _ ↦ M₁)
      have hM₁_piece := (ConstantOn.of_const' M₁ I).piecewiseConstantOn
      constructor
      . peel hM₁ with x hx hM₁; rw [abs_le'] at hM₁
        simp [hf''maj _ hx, hM₁.1]
      constructor
      . exact hf''const.min hM₁_piece
      constructor
      . apply lt_of_le_of_lt ((hf''const.min hM₁_piece).integ_mono _ hf''const) hf''int
        simp
      intro _; simp
    obtain ⟨f'', hf''maj, hf''const, hf''int, hf''bound⟩ := this
    have : ∃ g'', MajorizesOn g'' g I ∧ PiecewiseConstantOn g'' I ∧ PiecewiseConstantOn.integ g'' I < integ g I + ε ∧ MinorizesOn g'' (fun _ ↦ M₂) I := by
      obtain ⟨ g'', hg''maj, hg''const, hg''int ⟩ := lt_of_gt_upper_integral hg.1 (show upper_integral g I < integ g I + ε by linarith)
      use min g'' (fun _ ↦ M₂)
      have hM₂_piece := (ConstantOn.of_const' M₂ I).piecewiseConstantOn
      constructor
      . peel hM₂ with x hx hM₂; rw [abs_le'] at hM₂
        simp [hg''maj _ hx, hM₂.1]
      constructor
      . exact hg''const.min hM₂_piece
      constructor
      . apply lt_of_le_of_lt ((hg''const.min hM₂_piece).integ_mono _ hg''const) hg''int
        simp
      intro _ _; simp
    obtain ⟨g'', hg''maj, hg''const, hg''int, hg''bound⟩ := this
    have hf'g'_const := hf'const.mul hg'const
    have hf'g'_maj : MinorizesOn (f' * g') (f * g) I := by
      peel hf'min with x hx hf'min; specialize hg'min _ hx;
      specialize hf'_nonneg _ hx; specialize hg'_nonneg _ hx
      simp at *; apply mul_le_mul hf'min hg'min <;> grind
    have hf''g''_const := hf''const.mul hg''const
    have hf''g''_maj : MajorizesOn (f'' * g'') (f * g) I := by
      peel hf''maj with x hx hf''maj; specialize hg''maj _ hx
      specialize hg_nonneg _ hx; specialize hf_nonneg _ hx
      simp at *; apply mul_le_mul hf''maj hg''maj <;> grind
    have hupper_le := upper_integral_le_integ hmul_bound hf''g''_maj hf''g''_const
    have hlower_ge := integ_le_lower_integral hmul_bound hf'g'_maj hf'g'_const
    have hh_const := hf''g''_const.sub hf'g'_const
    have hh_integ := hf''g''_const.integ_sub hf'g'_const
    have hhmin : MinorizesOn (f'' * g'' - f' * g') (M₁ • (g''-g') + M₂ • (f''-f')) I := by
      intro x hx
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        _ = (f'' x) * (g'' x - g' x) + (g' x) * (f'' x - f' x) := by ring
        _ ≤ _ := by gcongr <;> grind
    have hg''g'_const := hg''const.sub hg'const
    have hg''g'_integ := hg''const.integ_sub hg'const
    have hM₁g''g'_const := hg''g'_const.smul M₁
    have hM₁g''g_integ := hg''g'_const.integ_smul M₁
    have hf''f'_const := hf''const.sub hf'const
    have hf''f_integ := hf''const.integ_sub hf'const
    have hM₂f''f'_const := hf''f'_const.smul M₂
    have hM₂f''f_integ := hf''f'_const.integ_smul M₂
    have hsum_const := hM₁g''g'_const.add hM₂f''f'_const
    have hsum_integ := hM₁g''g'_const.integ_add hM₂f''f'_const
    have hsum_bound := hh_const.integ_mono hhmin hsum_const
    calc
      _ ≤ M₁ * PiecewiseConstantOn.integ (g'' - g') I + M₂ * PiecewiseConstantOn.integ (f'' - f') I := by linarith
      _ ≤ M₁ * (2*ε) + M₂ * (2*ε) := by gcongr <;> linarith
      _ = _ := by ring
  exact ⟨ hmul_bound, by linarith [nonneg_of_le_const_mul_eps this] ⟩


theorem integ_of_mul {I: BoundedInterval} {f g:ℝ → ℝ} (hf: IntegrableOn f I) (hg: IntegrableOn g I) :
  IntegrableOn (f * g) I := by
  -- This proof is written to follow the structure of the original text.
  set fplus := max f (fun _ ↦ 0)
  set fminus := -min f (fun _ ↦ 0)
  set gplus := max g (fun _ ↦ 0)
  set gminus := -min g (fun _ ↦ 0)
  have := (IntegrableOn.const 0 I).1
  observe hfplus_integ : IntegrableOn fplus I
  observe hgplus_integ : IntegrableOn gplus I
  have hfminus_integ : IntegrableOn fminus I := (hf.min this).neg.1
  have hgminus_integ : IntegrableOn gminus I := (hg.min this).neg.1
  have hfplus_nonneg : MajorizesOn fplus 0 I := by intro _; simp [fplus]
  have hfminus_nonneg : MajorizesOn fminus 0 I := by intro _; simp [fminus]
  have hgplus_nonneg : MajorizesOn gplus 0 I := by intro _; simp [gplus]
  have hgminus_nonneg : MajorizesOn gminus 0 I := by intro _; simp [gminus]
  have hfplusgplus := integ_of_mul_nonneg hfplus_integ hgplus_integ hfplus_nonneg hgplus_nonneg
  have hfplusgminus := integ_of_mul_nonneg hfplus_integ hgminus_integ hfplus_nonneg hgminus_nonneg
  have hfminusgplus := integ_of_mul_nonneg hfminus_integ hgplus_integ hfminus_nonneg hgplus_nonneg
  have hfminusgminus := integ_of_mul_nonneg hfminus_integ hgminus_integ hfminus_nonneg hgminus_nonneg
  rw [show f = fplus - fminus by ext; simp [fplus, fminus],
      show g = gplus - gminus by ext; simp [gplus, gminus]]
  ring_nf
  convert ((hfplusgplus.add (hfplusgminus.neg.1.sub hfminusgplus).1).1.add hfminusgminus).1 using 2
  ext x; simp [fplus, gplus]; ring
open BoundedInterval

private lemma IntegrableOn.sum {I: BoundedInterval} (s: Finset BoundedInterval)
    (g: BoundedInterval → ℝ → ℝ) (hg: ∀ J ∈ s, IntegrableOn (g J) I) :
    IntegrableOn (∑ J ∈ s, g J) I ∧ integ (∑ J ∈ s, g J) I = ∑ J ∈ s, integ (g J) I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := IntegrableOn.const 0 I
    rw [zero_mul] at h0
    exact h0
  | @insert J s hJ ih =>
    have hgJ : IntegrableOn (g J) I := hg J (Finset.mem_insert_self J s)
    have hgs : ∀ K ∈ s, IntegrableOn (g K) I := fun K hK ↦ hg K (Finset.mem_insert_of_mem hK)
    obtain ⟨ih_int, ih_eq⟩ := ih hgs
    rw [Finset.sum_insert hJ, Finset.sum_insert hJ]
    have hadd := hgJ.add ih_int
    rw [ih_eq] at hadd
    exact hadd

/-- Exercise 11.4.2 -/
theorem IntegrableOn.split {I: BoundedInterval} {f: ℝ → ℝ} (hf: IntegrableOn f I) (P: Partition I) :
  integ f I = ∑ J ∈ P.intervals, integ f J := by
  -- [Exercise solution]
  classical
  let g : BoundedInterval → ℝ → ℝ := fun J x ↦ if x ∈ J then f x else 0
  have hg : ∀ J ∈ P.intervals, IntegrableOn (g J) I := by
    intro J hJ
    have hJI := P.contains J hJ
    exact IntegrableOn.of_extend hJI (hf.mono' hJI)
  have hsum := IntegrableOn.sum P.intervals g hg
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
  rw [integ_congr heq, hsum.2]
  apply Finset.sum_congr rfl
  intro J hJ
  have hJI := P.contains J hJ
  exact IntegrableOn.of_extend' hJI (hf.mono' hJI)

end Chapter11
