import Analysis.MeasureTheory.Section_1_3_3

/-!
# Introduction to Measure Theory, Section 1.3.4: Absolute integrability

A companion to (the introduction to) Section 1.3.4 of the book "An introduction to Measure Theory".

-/

-- It is probably possible to unify the real and complex theory here using the `RCLike` class in Mathlib, but we will adopt the more pedestrian approach of duplicating definitions in the real and complex cases.

/-- Definition 1.3.17 -/

def UnsignedAbsolutelyIntegrable {d:ℕ} (f: EuclideanSpace' d → EReal) : Prop := UnsignedMeasurable f ∧ UnsignedLebesgueIntegral f < ⊤

def ComplexAbsolutelyIntegrable {d:ℕ} (f: EuclideanSpace' d → ℂ) : Prop := ComplexMeasurable f ∧ UnsignedLebesgueIntegral (EReal.abs_fun f) < ⊤

def RealAbsolutelyIntegrable {d:ℕ} (f: EuclideanSpace' d → ℝ) : Prop := RealMeasurable f ∧ UnsignedLebesgueIntegral (EReal.abs_fun f) < ⊤

lemma ComplexAbsolutelyIntegrable.abs {d:ℕ} (f: EuclideanSpace' d → ℂ) (hf: ComplexAbsolutelyIntegrable f) : UnsignedAbsolutelyIntegrable (EReal.abs_fun f) := by
  constructor
  · -- UnsignedMeasurable (EReal.abs_fun f)
    constructor
    · -- Unsigned: ∀ x, EReal.abs_fun f x ≥ 0
      intro x
      simp only [EReal.abs_fun]
      exact EReal.coe_nonneg.mpr (norm_nonneg _)
    · -- Exists approximating unsigned simple functions
      obtain ⟨g, hg_simple, hg_conv⟩ := hf.1
      use fun n => EReal.abs_fun (g n)
      constructor
      · intro n; exact (hg_simple n).abs
      · intro x
        simp only [EReal.abs_fun]
        exact (continuous_coe_real_ereal.comp continuous_norm).continuousAt.tendsto.comp (hg_conv x)
  · exact hf.2

lemma RealAbsolutelyIntegrable.abs {d:ℕ} (f: EuclideanSpace' d → ℝ) (hf: RealAbsolutelyIntegrable f) : UnsignedAbsolutelyIntegrable (EReal.abs_fun f) := by
  constructor
  · -- UnsignedMeasurable (EReal.abs_fun f)
    constructor
    · intro x
      simp only [EReal.abs_fun]
      exact EReal.coe_nonneg.mpr (norm_nonneg _)
    · obtain ⟨g, hg_simple, hg_conv⟩ := hf.1
      use fun n => EReal.abs_fun (g n)
      constructor
      · intro n; exact (hg_simple n).abs
      · intro x
        simp only [EReal.abs_fun]
        exact (continuous_coe_real_ereal.comp continuous_norm).continuousAt.tendsto.comp (hg_conv x)
  · exact hf.2



lemma RealAbsolutelyIntegrable.iff {d:ℕ} (f: EuclideanSpace' d → ℝ) : RealAbsolutelyIntegrable f ↔ ComplexAbsolutelyIntegrable (fun x ↦ (f x:ℂ)) := by
  constructor
  · intro ⟨hf_meas, hf_integ⟩
    constructor
    · exact RealMeasurable.iff.mp hf_meas
    · convert hf_integ using 2
      funext x
      simp only [EReal.abs_fun]
      congr 1
      rw [Complex.norm_real, Real.norm_eq_abs]
  · intro ⟨hf_meas, hf_integ⟩
    constructor
    · exact RealMeasurable.iff.mpr hf_meas
    · convert hf_integ using 2
      funext x
      simp only [EReal.abs_fun]
      congr 1
      rw [Complex.norm_real, Real.norm_eq_abs]

lemma ComplexAbsolutelyIntegrable.re {d:ℕ} (f: EuclideanSpace' d → ℂ) (hf: ComplexAbsolutelyIntegrable f) : RealAbsolutelyIntegrable (Complex.re_fun f) := by
  have h_re_meas : RealMeasurable (Complex.re_fun f) := ComplexMeasurable.iff.mp hf.1 |>.1
  constructor
  · exact h_re_meas
  · have h_le : ∀ x, EReal.abs_fun (Complex.re_fun f) x ≤ EReal.abs_fun f x := fun x => by
      simp only [EReal.abs_fun, Complex.re_fun]
      apply EReal.coe_le_coe_iff.mpr
      rw [Real.norm_eq_abs]
      exact Complex.abs_re_le_norm (f x)
    -- Build UnsignedMeasurable for |Re(f)| directly from RealMeasurable (re_fun f)
    have h_re_abs_meas : UnsignedMeasurable (EReal.abs_fun (Complex.re_fun f)) := by
      constructor
      · intro x; simp only [EReal.abs_fun]; exact EReal.coe_nonneg.mpr (norm_nonneg _)
      · obtain ⟨g, hg_simple, hg_conv⟩ := h_re_meas
        use fun n => EReal.abs_fun (g n)
        constructor
        · intro n; exact (hg_simple n).abs
        · intro x
          simp only [EReal.abs_fun, Complex.re_fun]
          exact (continuous_coe_real_ereal.comp continuous_norm).continuousAt.tendsto.comp (hg_conv x)
    have h_mono : UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun f)) ≤
                  UnsignedLebesgueIntegral (EReal.abs_fun f) := by
      apply LowerUnsignedLebesgueIntegral.mono
      · exact h_re_abs_meas
      · exact hf.abs.1
      · exact AlmostAlways.ofAlways h_le
    exact lt_of_le_of_lt h_mono hf.2

lemma ComplexAbsolutelyIntegrable.im {d:ℕ} (f: EuclideanSpace' d → ℂ) (hf: ComplexAbsolutelyIntegrable f) : RealAbsolutelyIntegrable (Complex.im_fun f) := by
  have h_im_meas : RealMeasurable (Complex.im_fun f) := ComplexMeasurable.iff.mp hf.1 |>.2
  constructor
  · exact h_im_meas
  · have h_le : ∀ x, EReal.abs_fun (Complex.im_fun f) x ≤ EReal.abs_fun f x := fun x => by
      simp only [EReal.abs_fun, Complex.im_fun]
      apply EReal.coe_le_coe_iff.mpr
      rw [Real.norm_eq_abs]
      exact Complex.abs_im_le_norm (f x)
    -- Build UnsignedMeasurable for |Im(f)| directly from RealMeasurable (im_fun f)
    have h_im_abs_meas : UnsignedMeasurable (EReal.abs_fun (Complex.im_fun f)) := by
      constructor
      · intro x; simp only [EReal.abs_fun]; exact EReal.coe_nonneg.mpr (norm_nonneg _)
      · obtain ⟨g, hg_simple, hg_conv⟩ := h_im_meas
        use fun n => EReal.abs_fun (g n)
        constructor
        · intro n; exact (hg_simple n).abs
        · intro x
          simp only [EReal.abs_fun, Complex.im_fun]
          exact (continuous_coe_real_ereal.comp continuous_norm).continuousAt.tendsto.comp (hg_conv x)
    have h_mono : UnsignedLebesgueIntegral (EReal.abs_fun (Complex.im_fun f)) ≤
                  UnsignedLebesgueIntegral (EReal.abs_fun f) := by
      apply LowerUnsignedLebesgueIntegral.mono
      · exact h_im_abs_meas
      · exact hf.abs.1
      · exact AlmostAlways.ofAlways h_le
    exact lt_of_le_of_lt h_mono hf.2

lemma ComplexAbsolutelyIntegrable.iff {d:ℕ} (f: EuclideanSpace' d → ℂ) : ComplexAbsolutelyIntegrable f ↔ RealAbsolutelyIntegrable (Complex.re_fun f) ∧ RealAbsolutelyIntegrable (Complex.im_fun f) := by
  constructor
  · intro hf
    exact ⟨ComplexAbsolutelyIntegrable.re f hf, ComplexAbsolutelyIntegrable.im f hf⟩
  · intro ⟨hre, him⟩
    constructor
    · exact ComplexMeasurable.iff.mpr ⟨hre.1, him.1⟩
    · -- Use |f| ≤ |Re(f)| + |Im(f)| to bound the integral
      have h_bound : ∀ x, EReal.abs_fun f x ≤
          (EReal.abs_fun (Complex.re_fun f) + EReal.abs_fun (Complex.im_fun f)) x := fun x => by
        simp only [EReal.abs_fun, Complex.re_fun, Complex.im_fun, Pi.add_apply]
        apply EReal.coe_le_coe_iff.mpr
        calc ‖f x‖ = Real.sqrt ((f x).re^2 + (f x).im^2) := Complex.norm_eq_sqrt_sq_add_sq (f x)
          _ ≤ |((f x).re)| + |(f x).im| := by
            have h1 : (f x).re^2 + (f x).im^2 ≤ (|(f x).re| + |(f x).im|)^2 := by
              have h_cross : 0 ≤ 2 * |(f x).re| * |(f x).im| := by positivity
              calc (f x).re^2 + (f x).im^2
                  ≤ (f x).re^2 + 2 * |(f x).re| * |(f x).im| + (f x).im^2 := by linarith
                _ = |(f x).re|^2 + 2 * |(f x).re| * |(f x).im| + |(f x).im|^2 := by rw [sq_abs, sq_abs]
                _ = (|(f x).re| + |(f x).im|)^2 := by ring
            have h2 : 0 ≤ |(f x).re| + |(f x).im| := by positivity
            calc Real.sqrt ((f x).re^2 + (f x).im^2)
                ≤ Real.sqrt ((|(f x).re| + |(f x).im|)^2) := Real.sqrt_le_sqrt h1
              _ = |(f x).re| + |(f x).im| := Real.sqrt_sq h2
          _ = ‖(f x).re‖ + ‖(f x).im‖ := by rw [Real.norm_eq_abs, Real.norm_eq_abs]
      -- Apply monotonicity and additivity of integral
      have h_mono : UnsignedLebesgueIntegral (EReal.abs_fun f) ≤
                    UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun f) +
                                              EReal.abs_fun (Complex.im_fun f)) := by
        apply LowerUnsignedLebesgueIntegral.mono
        · constructor
          · intro x; simp only [EReal.abs_fun]; exact EReal.coe_nonneg.mpr (norm_nonneg _)
          · obtain ⟨g, hg_simple, hg_conv⟩ := ComplexMeasurable.iff.mpr ⟨hre.1, him.1⟩
            use fun n => EReal.abs_fun (g n)
            constructor
            · intro n; exact (hg_simple n).abs
            · intro x
              simp only [EReal.abs_fun]
              exact (continuous_coe_real_ereal.comp continuous_norm).continuousAt.tendsto.comp (hg_conv x)
        · exact hre.abs.1.add him.abs.1
        · exact AlmostAlways.ofAlways h_bound
      -- UnsignedLebesgueIntegral is defined as LowerUnsignedLebesgueIntegral
      have h_add : UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun f) +
                                             EReal.abs_fun (Complex.im_fun f)) =
                   UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun f)) +
                   UnsignedLebesgueIntegral (EReal.abs_fun (Complex.im_fun f)) := by
        exact LowerUnsignedLebesgueIntegral.add hre.abs.1 him.abs.1
          (UnsignedMeasurable.add hre.abs.1 him.abs.1)
      rw [h_add] at h_mono
      calc UnsignedLebesgueIntegral (EReal.abs_fun f)
          ≤ UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun f)) +
            UnsignedLebesgueIntegral (EReal.abs_fun (Complex.im_fun f)) := h_mono
        _ < ⊤ := EReal.add_lt_top (lt_top_iff_ne_top.mp hre.2) (lt_top_iff_ne_top.mp him.2)

noncomputable def UnsignedAbsolutelyIntegrable.integ {d:ℕ} (f: EuclideanSpace' d → EReal) (_: UnsignedAbsolutelyIntegrable f) : ℝ := (UnsignedLebesgueIntegral f).toReal

noncomputable def ComplexAbsolutelyIntegrable.norm {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexAbsolutelyIntegrable f) : ℝ := hf.abs.integ

noncomputable def RealAbsolutelyIntegrable.norm {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealAbsolutelyIntegrable f) : ℝ := hf.abs.integ


lemma RealMeasurable.measurable_pos {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealMeasurable f) : UnsignedMeasurable (EReal.pos_fun f) := by
  constructor
  · -- Unsigned: ∀ x, EReal.pos_fun f x ≥ 0
    intro x
    simp only [EReal.pos_fun]
    exact EReal.coe_nonneg.mpr (le_max_right _ _)
  · -- Exists approximating unsigned simple functions
    obtain ⟨g, hg_simple, hg_conv⟩ := hf
    use fun n => EReal.pos_fun (g n)
    constructor
    · intro n; exact (hg_simple n).pos
    · intro x
      simp only [EReal.pos_fun]
      have hcont : Continuous (fun y : ℝ => (max y 0).toEReal) :=
        continuous_coe_real_ereal.comp (continuous_max.comp (continuous_id.prodMk continuous_const))
      exact hcont.continuousAt.tendsto.comp (hg_conv x)

lemma RealMeasurable.measurable_neg {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealMeasurable f) : UnsignedMeasurable (EReal.neg_fun f) := by
  constructor
  · -- Unsigned: ∀ x, EReal.neg_fun f x ≥ 0
    intro x
    simp only [EReal.neg_fun]
    exact EReal.coe_nonneg.mpr (le_max_right _ _)
  · -- Exists approximating unsigned simple functions
    obtain ⟨g, hg_simple, hg_conv⟩ := hf
    use fun n => EReal.neg_fun (g n)
    constructor
    · intro n; exact (hg_simple n).neg
    · intro x
      simp only [EReal.neg_fun]
      have hcont : Continuous (fun y : ℝ => (max (-y) 0).toEReal) :=
        continuous_coe_real_ereal.comp (continuous_max.comp (continuous_neg.prodMk continuous_const))
      exact hcont.continuousAt.tendsto.comp (hg_conv x)

lemma RealAbsolutelyIntegrable.pos {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealAbsolutelyIntegrable f) : UnsignedAbsolutelyIntegrable (EReal.pos_fun f) := by
  constructor
  · exact hf.1.measurable_pos
  · -- UnsignedLebesgueIntegral (pos_fun f) ≤ UnsignedLebesgueIntegral (abs_fun f) < ⊤
    have h_le : ∀ x, EReal.pos_fun f x ≤ EReal.abs_fun f x := fun x => by
      simp only [EReal.pos_fun, EReal.abs_fun]
      apply EReal.coe_le_coe_iff.mpr
      rw [Real.norm_eq_abs, max_le_iff]
      exact ⟨le_abs_self _, abs_nonneg _⟩
    have h_mono : UnsignedLebesgueIntegral (EReal.pos_fun f) ≤ UnsignedLebesgueIntegral (EReal.abs_fun f) := by
      apply LowerUnsignedLebesgueIntegral.mono
      · exact hf.1.measurable_pos
      · exact hf.abs.1
      · exact AlmostAlways.ofAlways h_le
    exact lt_of_le_of_lt h_mono hf.2

lemma RealAbsolutelyIntegrable.neg {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealAbsolutelyIntegrable f) : UnsignedAbsolutelyIntegrable (EReal.neg_fun f) := by
  constructor
  · exact hf.1.measurable_neg
  · -- UnsignedLebesgueIntegral (neg_fun f) ≤ UnsignedLebesgueIntegral (abs_fun f) < ⊤
    have h_le : ∀ x, EReal.neg_fun f x ≤ EReal.abs_fun f x := fun x => by
      simp only [EReal.neg_fun, EReal.abs_fun]
      apply EReal.coe_le_coe_iff.mpr
      rw [Real.norm_eq_abs, max_le_iff]
      exact ⟨neg_le_abs _, abs_nonneg _⟩
    have h_mono : UnsignedLebesgueIntegral (EReal.neg_fun f) ≤ UnsignedLebesgueIntegral (EReal.abs_fun f) := by
      apply LowerUnsignedLebesgueIntegral.mono
      · exact hf.1.measurable_neg
      · exact hf.abs.1
      · exact AlmostAlways.ofAlways h_le
    exact lt_of_le_of_lt h_mono hf.2

noncomputable def RealAbsolutelyIntegrable.integ {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealAbsolutelyIntegrable f) : ℝ := hf.pos.integ - hf.neg.integ

noncomputable def ComplexAbsolutelyIntegrable.integ {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexAbsolutelyIntegrable f) : ℂ := hf.re.integ + Complex.I * hf.im.integ

open Classical in
noncomputable def RealLebesgueIntegral {d:ℕ} (f: EuclideanSpace' d → ℝ) : ℝ  := if hf: RealAbsolutelyIntegrable f then hf.integ else 0

open Classical in
noncomputable def ComplexLebesgueIntegral {d:ℕ} (f: EuclideanSpace' d → ℂ) : ℂ  := if hf: ComplexAbsolutelyIntegrable f then hf.integ else 0

lemma RealSimpleFunction.absolutelyIntegrable_iff' {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealSimpleFunction f) : hf.AbsolutelyIntegrable ↔ RealAbsolutelyIntegrable f := by
  constructor
  · -- Forward: hf.AbsolutelyIntegrable → RealAbsolutelyIntegrable f
    intro hfi
    constructor
    · -- RealMeasurable f: use constant sequence
      exact ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩
    · -- UnsignedLebesgueIntegral (EReal.abs_fun f) < ⊤
      rw [UnsignedLebesgueIntegral, LowerUnsignedLebesgueIntegral.eq_simpleIntegral hf.abs]
      exact hfi
  · -- Backward: RealAbsolutelyIntegrable f → hf.AbsolutelyIntegrable
    intro ⟨_, hf_integ⟩
    rw [RealSimpleFunction.AbsolutelyIntegrable, ← LowerUnsignedLebesgueIntegral.eq_simpleIntegral hf.abs]
    exact hf_integ

lemma ComplexSimpleFunction.absolutelyIntegrable_iff' {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexSimpleFunction f) : hf.AbsolutelyIntegrable ↔ ComplexAbsolutelyIntegrable f := by
  constructor
  · -- Forward: hf.AbsolutelyIntegrable → ComplexAbsolutelyIntegrable f
    intro hfi
    constructor
    · -- ComplexMeasurable f: use constant sequence
      exact ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩
    · -- UnsignedLebesgueIntegral (EReal.abs_fun f) < ⊤
      rw [UnsignedLebesgueIntegral, LowerUnsignedLebesgueIntegral.eq_simpleIntegral hf.abs]
      exact hfi
  · -- Backward: ComplexAbsolutelyIntegrable f → hf.AbsolutelyIntegrable
    intro ⟨_, hf_integ⟩
    rw [ComplexSimpleFunction.AbsolutelyIntegrable, ← LowerUnsignedLebesgueIntegral.eq_simpleIntegral hf.abs]
    exact hf_integ

lemma RealSimpleFunction.AbsolutelyIntegrable.integ_eq {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealSimpleFunction f) (hfi: hf.AbsolutelyIntegrable) : hf.integ = (hf.absolutelyIntegrable_iff'.mp hfi).integ := by
  -- hf.integ = (hf.pos).integ.toReal - (hf.neg).integ.toReal
  -- (hf.absolutelyIntegrable_iff'.mp hfi).integ = (UnsignedLebesgueIntegral (pos_fun f)).toReal - (UnsignedLebesgueIntegral (neg_fun f)).toReal
  simp only [RealSimpleFunction.integ, RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ]
  congr 1
  · -- (hf.pos).integ.toReal = (UnsignedLebesgueIntegral (pos_fun f)).toReal
    rw [UnsignedLebesgueIntegral, LowerUnsignedLebesgueIntegral.eq_simpleIntegral hf.pos]
  · -- (hf.neg).integ.toReal = (UnsignedLebesgueIntegral (neg_fun f)).toReal
    rw [UnsignedLebesgueIntegral, LowerUnsignedLebesgueIntegral.eq_simpleIntegral hf.neg]

lemma ComplexSimpleFunction.AbsolutelyIntegrable.integ_eq {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexSimpleFunction f) (hfi: hf.AbsolutelyIntegrable) : hf.integ = (hf.absolutelyIntegrable_iff'.mp hfi).integ := by
  -- Both sides are defined as re.integ + I * im.integ
  simp only [ComplexSimpleFunction.integ, ComplexAbsolutelyIntegrable.integ]
  -- The key is that the re and im of the complex absolutely integrable give the same integral as the real simple function integrals
  have hf_re : RealSimpleFunction (Complex.re_fun f) := ComplexSimpleFunction.re hf
  have hf_im : RealSimpleFunction (Complex.im_fun f) := ComplexSimpleFunction.im hf
  congr 1
  · -- hf.re.integ = (hf.absolutelyIntegrable_iff'.mp hfi).re.integ
    have hre_fi : hf_re.AbsolutelyIntegrable := by
      rw [RealSimpleFunction.AbsolutelyIntegrable]
      have h := ComplexAbsolutelyIntegrable.re f (hf.absolutelyIntegrable_iff'.mp hfi)
      rw [RealAbsolutelyIntegrable, UnsignedLebesgueIntegral, LowerUnsignedLebesgueIntegral.eq_simpleIntegral hf_re.abs] at h
      exact h.2
    have heq := RealSimpleFunction.AbsolutelyIntegrable.integ_eq hf_re hre_fi
    simp only [heq]
  · -- hf.im.integ = (hf.absolutelyIntegrable_iff'.mp hfi).im.integ
    have him_fi : hf_im.AbsolutelyIntegrable := by
      rw [RealSimpleFunction.AbsolutelyIntegrable]
      have h := ComplexAbsolutelyIntegrable.im f (hf.absolutelyIntegrable_iff'.mp hfi)
      rw [RealAbsolutelyIntegrable, UnsignedLebesgueIntegral, LowerUnsignedLebesgueIntegral.eq_simpleIntegral hf_im.abs] at h
      exact h.2
    have heq := RealSimpleFunction.AbsolutelyIntegrable.integ_eq hf_im him_fi
    simp only [heq]

theorem RealAbsolutelyIntegrable.add {d:ℕ} {f g: EuclideanSpace' d → ℝ} (hf: RealAbsolutelyIntegrable f) (hg: RealAbsolutelyIntegrable g) : RealAbsolutelyIntegrable (f + g) := by
  constructor
  · exact RealMeasurable.add hf.1 hg.1
  · -- Show ∫ |f + g| ≤ ∫ |f| + ∫ |g| < ∞
    have h_le : ∀ x, EReal.abs_fun (f + g) x ≤ (EReal.abs_fun f + EReal.abs_fun g) x := fun x => by
      simp only [EReal.abs_fun, Pi.add_apply]
      rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (norm_add_le (f x) (g x))
    have hf_abs := RealAbsolutelyIntegrable.abs f hf
    have hg_abs := RealAbsolutelyIntegrable.abs g hg
    have hfg_abs_meas : UnsignedMeasurable (EReal.abs_fun (f + g)) := by
      constructor
      · intro x; simp only [EReal.abs_fun]; exact EReal.coe_nonneg.mpr (norm_nonneg _)
      · obtain ⟨gf, hgf_simple, hgf_conv⟩ := hf.1
        obtain ⟨gg, hgg_simple, hgg_conv⟩ := hg.1
        use fun n => EReal.abs_fun (gf n + gg n)
        constructor
        · intro n; exact (RealSimpleFunction.add (hgf_simple n) (hgg_simple n)).abs
        · intro x
          simp only [EReal.abs_fun]
          have hcont : Continuous (fun y : ℝ => ‖y‖.toEReal) :=
            continuous_coe_real_ereal.comp continuous_norm
          have hconv : Filter.Tendsto (fun n => gf n x + gg n x) Filter.atTop (nhds (f x + g x)) :=
            Filter.Tendsto.add (hgf_conv x) (hgg_conv x)
          exact hcont.continuousAt.tendsto.comp hconv
    have h_mono : UnsignedLebesgueIntegral (EReal.abs_fun (f + g)) ≤
                  UnsignedLebesgueIntegral (EReal.abs_fun f + EReal.abs_fun g) := by
      apply LowerUnsignedLebesgueIntegral.mono hfg_abs_meas (UnsignedMeasurable.add hf_abs.1 hg_abs.1)
      exact AlmostAlways.ofAlways h_le
    have h_add : UnsignedLebesgueIntegral (EReal.abs_fun f + EReal.abs_fun g) =
                 UnsignedLebesgueIntegral (EReal.abs_fun f) + UnsignedLebesgueIntegral (EReal.abs_fun g) := by
      apply LowerUnsignedLebesgueIntegral.add hf_abs.1 hg_abs.1 (UnsignedMeasurable.add hf_abs.1 hg_abs.1)
    calc UnsignedLebesgueIntegral (EReal.abs_fun (f + g))
        ≤ UnsignedLebesgueIntegral (EReal.abs_fun f) + UnsignedLebesgueIntegral (EReal.abs_fun g) := by
          rw [← h_add]; exact h_mono
      _ < ⊤ := EReal.add_lt_top hf.2.ne_top hg.2.ne_top

theorem ComplexAbsolutelyIntegrable.add {d:ℕ} {f g: EuclideanSpace' d → ℂ} (hf: ComplexAbsolutelyIntegrable f) (hg: ComplexAbsolutelyIntegrable g) : ComplexAbsolutelyIntegrable (f + g) := by
  constructor
  · exact ComplexMeasurable.add hf.1 hg.1
  · have h_le : ∀ x, EReal.abs_fun (f + g) x ≤ (EReal.abs_fun f + EReal.abs_fun g) x := fun x => by
      simp only [EReal.abs_fun, Pi.add_apply]
      rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (norm_add_le (f x) (g x))
    have hf_abs := ComplexAbsolutelyIntegrable.abs f hf
    have hg_abs := ComplexAbsolutelyIntegrable.abs g hg
    have hfg_abs_meas : UnsignedMeasurable (EReal.abs_fun (f + g)) := by
      constructor
      · intro x; simp only [EReal.abs_fun]; exact EReal.coe_nonneg.mpr (norm_nonneg _)
      · obtain ⟨gf, hgf_simple, hgf_conv⟩ := hf.1
        obtain ⟨gg, hgg_simple, hgg_conv⟩ := hg.1
        use fun n => EReal.abs_fun (gf n + gg n)
        constructor
        · intro n; exact (ComplexSimpleFunction.add (hgf_simple n) (hgg_simple n)).abs
        · intro x
          simp only [EReal.abs_fun]
          have hcont : Continuous (fun y : ℂ => ‖y‖.toEReal) :=
            continuous_coe_real_ereal.comp continuous_norm
          have hconv : Filter.Tendsto (fun n => gf n x + gg n x) Filter.atTop (nhds (f x + g x)) :=
            Filter.Tendsto.add (hgf_conv x) (hgg_conv x)
          exact hcont.continuousAt.tendsto.comp hconv
    have h_mono : UnsignedLebesgueIntegral (EReal.abs_fun (f + g)) ≤
                  UnsignedLebesgueIntegral (EReal.abs_fun f + EReal.abs_fun g) := by
      apply LowerUnsignedLebesgueIntegral.mono hfg_abs_meas (UnsignedMeasurable.add hf_abs.1 hg_abs.1)
      exact AlmostAlways.ofAlways h_le
    have h_add : UnsignedLebesgueIntegral (EReal.abs_fun f + EReal.abs_fun g) =
                 UnsignedLebesgueIntegral (EReal.abs_fun f) + UnsignedLebesgueIntegral (EReal.abs_fun g) := by
      apply LowerUnsignedLebesgueIntegral.add hf_abs.1 hg_abs.1 (UnsignedMeasurable.add hf_abs.1 hg_abs.1)
    calc UnsignedLebesgueIntegral (EReal.abs_fun (f + g))
        ≤ UnsignedLebesgueIntegral (EReal.abs_fun f) + UnsignedLebesgueIntegral (EReal.abs_fun g) := by
          rw [← h_add]; exact h_mono
      _ < ⊤ := EReal.add_lt_top hf.2.ne_top hg.2.ne_top

theorem RealAbsolutelyIntegrable.sub {d:ℕ} {f g: EuclideanSpace' d → ℝ} (hf: RealAbsolutelyIntegrable f) (hg: RealAbsolutelyIntegrable g) : RealAbsolutelyIntegrable (f - g) := by
  constructor
  · exact RealMeasurable.sub hf.1 hg.1
  · have h_le : ∀ x, EReal.abs_fun (f - g) x ≤ (EReal.abs_fun f + EReal.abs_fun g) x := fun x => by
      simp only [EReal.abs_fun, Pi.sub_apply, Pi.add_apply]
      rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (norm_sub_le (f x) (g x))
    have hf_abs := RealAbsolutelyIntegrable.abs f hf
    have hg_abs := RealAbsolutelyIntegrable.abs g hg
    have hfg_abs_meas : UnsignedMeasurable (EReal.abs_fun (f - g)) := by
      constructor
      · intro x; simp only [EReal.abs_fun]; exact EReal.coe_nonneg.mpr (norm_nonneg _)
      · obtain ⟨gf, hgf_simple, hgf_conv⟩ := hf.1
        obtain ⟨gg, hgg_simple, hgg_conv⟩ := hg.1
        use fun n => EReal.abs_fun (gf n - gg n)
        constructor
        · intro n
          have hsub : RealSimpleFunction (gf n - gg n) := by
            have heq : gf n - gg n = gf n + (-1 : ℝ) • gg n := by
              funext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [heq]
            exact RealSimpleFunction.add (hgf_simple n) ((hgg_simple n).smul (-1))
          exact hsub.abs
        · intro x
          simp only [EReal.abs_fun]
          have hcont : Continuous (fun y : ℝ => ‖y‖.toEReal) :=
            continuous_coe_real_ereal.comp continuous_norm
          have hconv : Filter.Tendsto (fun n => gf n x - gg n x) Filter.atTop (nhds (f x - g x)) :=
            Filter.Tendsto.sub (hgf_conv x) (hgg_conv x)
          exact hcont.continuousAt.tendsto.comp hconv
    have h_mono : UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) ≤
                  UnsignedLebesgueIntegral (EReal.abs_fun f + EReal.abs_fun g) := by
      apply LowerUnsignedLebesgueIntegral.mono hfg_abs_meas (UnsignedMeasurable.add hf_abs.1 hg_abs.1)
      exact AlmostAlways.ofAlways h_le
    have h_add : UnsignedLebesgueIntegral (EReal.abs_fun f + EReal.abs_fun g) =
                 UnsignedLebesgueIntegral (EReal.abs_fun f) + UnsignedLebesgueIntegral (EReal.abs_fun g) := by
      apply LowerUnsignedLebesgueIntegral.add hf_abs.1 hg_abs.1 (UnsignedMeasurable.add hf_abs.1 hg_abs.1)
    calc UnsignedLebesgueIntegral (EReal.abs_fun (f - g))
        ≤ UnsignedLebesgueIntegral (EReal.abs_fun f) + UnsignedLebesgueIntegral (EReal.abs_fun g) := by
          rw [← h_add]; exact h_mono
      _ < ⊤ := EReal.add_lt_top hf.2.ne_top hg.2.ne_top

theorem ComplexAbsolutelyIntegrable.sub {d:ℕ} {f g: EuclideanSpace' d → ℂ} (hf: ComplexAbsolutelyIntegrable f) (hg: ComplexAbsolutelyIntegrable g) : ComplexAbsolutelyIntegrable (f - g) := by
  constructor
  · exact ComplexMeasurable.sub hf.1 hg.1
  · have h_le : ∀ x, EReal.abs_fun (f - g) x ≤ (EReal.abs_fun f + EReal.abs_fun g) x := fun x => by
      simp only [EReal.abs_fun, Pi.sub_apply, Pi.add_apply]
      rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (norm_sub_le (f x) (g x))
    have hf_abs := ComplexAbsolutelyIntegrable.abs f hf
    have hg_abs := ComplexAbsolutelyIntegrable.abs g hg
    have hfg_abs_meas : UnsignedMeasurable (EReal.abs_fun (f - g)) := by
      constructor
      · intro x; simp only [EReal.abs_fun]; exact EReal.coe_nonneg.mpr (norm_nonneg _)
      · obtain ⟨gf, hgf_simple, hgf_conv⟩ := hf.1
        obtain ⟨gg, hgg_simple, hgg_conv⟩ := hg.1
        use fun n => EReal.abs_fun (gf n - gg n)
        constructor
        · intro n
          have hsub : ComplexSimpleFunction (gf n - gg n) := by
            have heq : gf n - gg n = gf n + (-1 : ℂ) • gg n := by
              funext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [heq]
            exact ComplexSimpleFunction.add (hgf_simple n) ((hgg_simple n).smul (-1))
          exact hsub.abs
        · intro x
          simp only [EReal.abs_fun]
          have hcont : Continuous (fun y : ℂ => ‖y‖.toEReal) :=
            continuous_coe_real_ereal.comp continuous_norm
          have hconv : Filter.Tendsto (fun n => gf n x - gg n x) Filter.atTop (nhds (f x - g x)) :=
            Filter.Tendsto.sub (hgf_conv x) (hgg_conv x)
          exact hcont.continuousAt.tendsto.comp hconv
    have h_mono : UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) ≤
                  UnsignedLebesgueIntegral (EReal.abs_fun f + EReal.abs_fun g) := by
      apply LowerUnsignedLebesgueIntegral.mono hfg_abs_meas (UnsignedMeasurable.add hf_abs.1 hg_abs.1)
      exact AlmostAlways.ofAlways h_le
    have h_add : UnsignedLebesgueIntegral (EReal.abs_fun f + EReal.abs_fun g) =
                 UnsignedLebesgueIntegral (EReal.abs_fun f) + UnsignedLebesgueIntegral (EReal.abs_fun g) := by
      apply LowerUnsignedLebesgueIntegral.add hf_abs.1 hg_abs.1 (UnsignedMeasurable.add hf_abs.1 hg_abs.1)
    calc UnsignedLebesgueIntegral (EReal.abs_fun (f - g))
        ≤ UnsignedLebesgueIntegral (EReal.abs_fun f) + UnsignedLebesgueIntegral (EReal.abs_fun g) := by
          rw [← h_add]; exact h_mono
      _ < ⊤ := EReal.add_lt_top hf.2.ne_top hg.2.ne_top

theorem RealAbsolutelyIntegrable.smul {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealAbsolutelyIntegrable f) (c:ℝ) : RealAbsolutelyIntegrable (c • f) := by
  constructor
  · -- RealMeasurable (c • f)
    obtain ⟨g, hg_simple, hg_conv⟩ := hf.1
    use fun n => c • g n
    constructor
    · intro n; exact (hg_simple n).smul c
    · intro x
      have hconv : Filter.Tendsto (fun n => g n x) Filter.atTop (nhds (f x)) := hg_conv x
      have hsmul_conv : Filter.Tendsto (fun n => c • g n x) Filter.atTop (nhds (c • f x)) := by
        simp only [smul_eq_mul]
        exact hconv.const_mul c
      simp only [Pi.smul_apply]
      exact hsmul_conv
  · -- UnsignedLebesgueIntegral (EReal.abs_fun (c • f)) < ⊤
    have h_eq : ∀ x, EReal.abs_fun (c • f) x = ‖c‖.toEReal * EReal.abs_fun f x := fun x => by
      simp only [EReal.abs_fun, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
      rw [EReal.coe_mul]
    have hf_abs := RealAbsolutelyIntegrable.abs f hf
    have h_smul_eq : EReal.abs_fun (c • f) = (fun x => ‖c‖.toEReal * EReal.abs_fun f x) := by
      funext x; exact h_eq x
    rw [h_smul_eq]
    have h_scale : UnsignedLebesgueIntegral (fun x => ‖c‖.toEReal * EReal.abs_fun f x) =
                   ‖c‖.toEReal * UnsignedLebesgueIntegral (EReal.abs_fun f) := by
      have h_eq' : (fun x => ‖c‖.toEReal * EReal.abs_fun f x) = (‖c‖.toEReal : EReal) • EReal.abs_fun f := by
        funext x; simp only [Pi.smul_apply, smul_eq_mul]
      rw [h_eq', UnsignedLebesgueIntegral]
      have h_hom := LowerUnsignedLebesgueIntegral.hom hf_abs.1 (norm_nonneg c)
      exact h_hom
    rw [h_scale]
    by_cases hc : c = 0
    · simp only [hc, norm_zero]
      rw [show (0 : ℝ).toEReal = 0 by rfl, zero_mul]
      exact EReal.coe_lt_top 0
    · have hc_pos : ‖c‖ > 0 := norm_pos_iff.mpr hc
      have h_ne_top : ‖c‖.toEReal * UnsignedLebesgueIntegral (EReal.abs_fun f) ≠ ⊤ := by
        rw [EReal.mul_ne_top]
        refine ⟨?_, ?_, ?_, ?_⟩
        · left; exact EReal.coe_ne_bot ‖c‖
        · left; exact le_of_lt (EReal.coe_pos.mpr hc_pos)
        · left; exact EReal.coe_ne_top ‖c‖
        · right; exact hf.2.ne_top
      exact Ne.lt_top h_ne_top

theorem ComplexAbsolutelyIntegrable.smul {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexAbsolutelyIntegrable f) (c:ℂ) : ComplexAbsolutelyIntegrable (c • f) := by
  constructor
  · -- ComplexMeasurable (c • f)
    obtain ⟨g, hg_simple, hg_conv⟩ := hf.1
    use fun n => c • g n
    constructor
    · intro n; exact (hg_simple n).smul c
    · intro x
      have hconv : Filter.Tendsto (fun n => g n x) Filter.atTop (nhds (f x)) := hg_conv x
      have hsmul_conv : Filter.Tendsto (fun n => c • g n x) Filter.atTop (nhds (c • f x)) := by
        simp only [smul_eq_mul]
        exact hconv.const_mul c
      simp only [Pi.smul_apply]
      exact hsmul_conv
  · -- UnsignedLebesgueIntegral (EReal.abs_fun (c • f)) < ⊤
    have h_eq : ∀ x, EReal.abs_fun (c • f) x = ‖c‖.toEReal * EReal.abs_fun f x := fun x => by
      simp only [EReal.abs_fun, Pi.smul_apply, smul_eq_mul, norm_mul]
      rw [EReal.coe_mul]
    have hf_abs := ComplexAbsolutelyIntegrable.abs f hf
    have h_smul_eq : EReal.abs_fun (c • f) = (fun x => ‖c‖.toEReal * EReal.abs_fun f x) := by
      funext x; exact h_eq x
    rw [h_smul_eq]
    have h_scale : UnsignedLebesgueIntegral (fun x => ‖c‖.toEReal * EReal.abs_fun f x) =
                   ‖c‖.toEReal * UnsignedLebesgueIntegral (EReal.abs_fun f) := by
      have h_eq' : (fun x => ‖c‖.toEReal * EReal.abs_fun f x) = (‖c‖.toEReal : EReal) • EReal.abs_fun f := by
        funext x; simp only [Pi.smul_apply, smul_eq_mul]
      rw [h_eq', UnsignedLebesgueIntegral]
      have h_hom := LowerUnsignedLebesgueIntegral.hom hf_abs.1 (norm_nonneg c)
      exact h_hom
    rw [h_scale]
    by_cases hc : c = 0
    · simp only [hc, norm_zero]
      rw [show (0 : ℝ).toEReal = 0 by rfl, zero_mul]
      exact EReal.coe_lt_top 0
    · have hc_pos : ‖c‖ > 0 := norm_pos_iff.mpr hc
      have h_ne_top : ‖c‖.toEReal * UnsignedLebesgueIntegral (EReal.abs_fun f) ≠ ⊤ := by
        rw [EReal.mul_ne_top]
        refine ⟨?_, ?_, ?_, ?_⟩
        · left; exact EReal.coe_ne_bot ‖c‖
        · left; exact le_of_lt (EReal.coe_pos.mpr hc_pos)
        · left; exact EReal.coe_ne_top ‖c‖
        · right; exact hf.2.ne_top
      exact Ne.lt_top h_ne_top

theorem RealAbsolutelyIntegrable.of_neg {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealAbsolutelyIntegrable f) : RealAbsolutelyIntegrable (-f) := by
  have h : -f = (-1 : ℝ) • f := by funext x; simp [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  rw [h]
  exact hf.smul (-1)

theorem ComplexAbsolutelyIntegrable.of_neg {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexAbsolutelyIntegrable f) : ComplexAbsolutelyIntegrable (-f) := by
  have h : -f = (-1 : ℂ) • f := by funext x; simp [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  rw [h]
  exact hf.smul (-1)

theorem ComplexAbsolutelyIntegrable.conj {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexAbsolutelyIntegrable f) : ComplexAbsolutelyIntegrable (Complex.conj_fun f) := by
  constructor
  · -- ComplexMeasurable (Complex.conj_fun f)
    obtain ⟨g, hg_simple, hg_conv⟩ := hf.1
    use fun n => Complex.conj_fun (g n)
    constructor
    · intro n; exact (hg_simple n).conj
    · intro x
      simp only [Complex.conj_fun]
      have hconv : Filter.Tendsto (fun n => g n x) Filter.atTop (nhds (f x)) := hg_conv x
      exact (RCLike.continuous_conj.tendsto (f x)).comp hconv
  · -- UnsignedLebesgueIntegral (EReal.abs_fun (Complex.conj_fun f)) < ⊤
    have h_eq : EReal.abs_fun (Complex.conj_fun f) = EReal.abs_fun f := by
      funext x
      simp only [EReal.abs_fun, Complex.conj_fun, RCLike.norm_conj]
    rw [h_eq]
    exact hf.2

@[ext]
structure PreL1 (d:ℕ) where
  f : EuclideanSpace' d → ℂ
  integrable : ComplexAbsolutelyIntegrable f

noncomputable def PreL1.norm {d:ℕ} {X:Type*} [RCLike X] (f: EuclideanSpace' d → X) := UnsignedLebesgueIntegral (EReal.abs_fun f)

def ComplexAbsolutelyIntegrable.to_PreL1 {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexAbsolutelyIntegrable f) : PreL1 d := ⟨ f, hf ⟩

def PreL1.conj {d:ℕ} (F: PreL1 d) : PreL1 d := ⟨ Complex.conj_fun F.f, F.integrable.conj ⟩

lemma ComplexAbsolutelyIntegrable.zero {d:ℕ} : ComplexAbsolutelyIntegrable (0 : EuclideanSpace' d → ℂ) := by
  constructor
  · -- ComplexMeasurable 0
    use fun _ => 0
    constructor
    · intro n
      use 0, fun _ => 0, fun _ => ∅
      constructor
      · intro i; exact Fin.elim0 i
      · funext x; simp only [Pi.zero_apply, Finset.univ_eq_empty, Finset.sum_empty]
    · intro x; exact tendsto_const_nhds
  · -- UnsignedLebesgueIntegral (EReal.abs_fun 0) < ⊤
    have h_zero : EReal.abs_fun (0 : EuclideanSpace' d → ℂ) = 0 := by
      funext x; simp only [EReal.abs_fun, Pi.zero_apply, norm_zero]; rfl
    rw [h_zero, UnsignedLebesgueIntegral]
    -- Show that 0 is an unsigned simple function
    have h_simple : UnsignedSimpleFunction (0 : EuclideanSpace' d → EReal) := by
      use 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i
      constructor
      · intro i; exact Fin.elim0 i
      · funext x; simp only [Pi.zero_apply, Finset.univ_eq_empty, Finset.sum_empty]
    rw [LowerUnsignedLebesgueIntegral.eq_simpleIntegral h_simple]
    -- The integral of the zero simple function is < ⊤
    -- Key: h_simple.integ ≤ ∑ i, c_i * measure(E_i) where c_i are bounded
    -- For the zero function, each term in any representation contributes 0
    simp only [UnsignedSimpleFunction.integ]
    -- The sum is over Fin (choose ...) which is some natural number
    -- Show it's < ⊤ by showing sum ≤ some finite bound
    apply lt_of_le_of_lt _ (EReal.coe_lt_top (0:ℝ))
    rw [EReal.coe_zero]
    have hcond := h_simple.choose_spec.choose_spec.choose_spec.1
    have hf_eq := h_simple.choose_spec.choose_spec.choose_spec.2
    apply Finset.sum_nonpos
    intro i _
    by_cases hci : h_simple.choose_spec.choose i = 0
    · rw [hci, zero_mul]
    · -- c i > 0, need to show E i is empty
      have hci_pos : h_simple.choose_spec.choose i > 0 := lt_of_le_of_ne (hcond i).2 (Ne.symm hci)
      have hE_empty : h_simple.choose_spec.choose_spec.choose i = ∅ := by
        by_contra hne
        have hne' := Set.nonempty_iff_ne_empty.mpr hne
        obtain ⟨x, hx⟩ := hne'
        have h1 : (0 : EuclideanSpace' d → EReal) x = 0 := rfl
        rw [hf_eq] at h1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
        have h_nonneg : ∀ j, h_simple.choose_spec.choose j * EReal.indicator (h_simple.choose_spec.choose_spec.choose j) x ≥ 0 := fun j => by
          apply mul_nonneg (hcond j).2
          by_cases hjx : x ∈ h_simple.choose_spec.choose_spec.choose j
          · simp [EReal.indicator_of_mem hjx]
          · simp [EReal.indicator_of_notMem hjx]
        have h_all_zero : ∀ j ∈ Finset.univ, h_simple.choose_spec.choose j * EReal.indicator (h_simple.choose_spec.choose_spec.choose j) x = 0 :=
          Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h_nonneg j) |>.mp h1
        have h_term_i_zero := h_all_zero i (Finset.mem_univ i)
        simp only [EReal.indicator_of_mem hx, mul_one] at h_term_i_zero
        exact (ne_of_gt hci_pos) h_term_i_zero
      rw [hE_empty, Lebesgue_measure.empty, mul_zero]

-- Helper lemma: the norm of zero is zero
lemma ComplexAbsolutelyIntegrable.norm_zero {d:ℕ} : (ComplexAbsolutelyIntegrable.zero (d:=d)).norm = 0 := by
  simp only [ComplexAbsolutelyIntegrable.norm, UnsignedAbsolutelyIntegrable.integ]
  have h_abs_zero : EReal.abs_fun (0 : EuclideanSpace' d → ℂ) = 0 := by
    funext x; simp only [EReal.abs_fun, Pi.zero_apply]; norm_cast
  have h_simple : UnsignedSimpleFunction (0 : EuclideanSpace' d → EReal) := by
    use 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i
    constructor
    · intro i; exact Fin.elim0 i
    · funext x; simp only [Pi.zero_apply, Finset.univ_eq_empty, Finset.sum_empty]
  calc (UnsignedLebesgueIntegral (EReal.abs_fun 0)).toReal
      = (LowerUnsignedLebesgueIntegral (EReal.abs_fun 0)).toReal := rfl
    _ = (LowerUnsignedLebesgueIntegral 0).toReal := by rw [h_abs_zero]
    _ = h_simple.integ.toReal := by rw [LowerUnsignedLebesgueIntegral.eq_simpleIntegral h_simple]
    _ = 0 := by
        -- h_simple.integ is a sum over Fin (h_simple.choose) = Fin k for some k
        -- For the zero function, each term is 0
        simp only [UnsignedSimpleFunction.integ]
        have hcond := h_simple.choose_spec.choose_spec.choose_spec.1
        have hf_eq := h_simple.choose_spec.choose_spec.choose_spec.2
        have h_sum_zero : ∑ i, h_simple.choose_spec.choose i * Lebesgue_measure (h_simple.choose_spec.choose_spec.choose i) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          by_cases hci : h_simple.choose_spec.choose i = 0
          · rw [hci, zero_mul]
          · have hci_pos : h_simple.choose_spec.choose i > 0 := lt_of_le_of_ne (hcond i).2 (Ne.symm hci)
            have hE_empty : h_simple.choose_spec.choose_spec.choose i = ∅ := by
              by_contra hne
              have hne' := Set.nonempty_iff_ne_empty.mpr hne
              obtain ⟨x, hx⟩ := hne'
              have h1 : (0 : EuclideanSpace' d → EReal) x = 0 := rfl
              rw [hf_eq] at h1
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
              have h_nonneg : ∀ j, h_simple.choose_spec.choose j * EReal.indicator (h_simple.choose_spec.choose_spec.choose j) x ≥ 0 := fun j => by
                apply mul_nonneg (hcond j).2
                simp only [EReal.indicator, Real.EReal_fun]
                exact EReal.coe_nonneg.mpr (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
              have h_all_zero : ∀ j ∈ Finset.univ, h_simple.choose_spec.choose j * EReal.indicator (h_simple.choose_spec.choose_spec.choose j) x = 0 :=
                Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h_nonneg j) |>.mp h1
              have h_term_i_zero := h_all_zero i (Finset.mem_univ i)
              simp only [EReal.indicator_of_mem hx, mul_one] at h_term_i_zero
              exact (ne_of_gt hci_pos) h_term_i_zero
            rw [hE_empty, Lebesgue_measure.empty, mul_zero]
        simp only [h_sum_zero, EReal.toReal_zero]

instance PreL1.inst_AddZeroClass {d:ℕ} : AddZeroClass (PreL1 d) := {
  zero := ⟨ 0, ComplexAbsolutelyIntegrable.zero ⟩
  add F G := ⟨ F.f + G.f, F.integrable.add G.integrable ⟩
  zero_add := fun F => by
    apply PreL1.ext
    funext x
    -- Goal: (0 + F).f x = F.f x
    -- (0 + F).f = (⟨0, _⟩ + F).f = (0 : EuclideanSpace' d → ℂ) + F.f
    -- So goal is: (0 + F.f) x = F.f x, i.e., 0 x + F.f x = F.f x
    show (0 : EuclideanSpace' d → ℂ) x + F.f x = F.f x
    simp only [Pi.zero_apply, zero_add]
  add_zero := fun F => by
    apply PreL1.ext
    funext x
    show F.f x + (0 : EuclideanSpace' d → ℂ) x = F.f x
    simp only [Pi.zero_apply, add_zero]
}

instance PreL1.inst_addCommMonoid {d:ℕ} : AddCommMonoid (PreL1 d) := {
  add_assoc := fun F G H => by
    apply PreL1.ext
    funext x
    show (F.f + G.f) x + H.f x = F.f x + (G.f + H.f) x
    simp only [Pi.add_apply, add_assoc]
  add_comm := fun F G => by
    apply PreL1.ext
    funext x
    show F.f x + G.f x = G.f x + F.f x
    ring
  nsmul := nsmulRec
}

instance PreL1.inst_Neg {d:ℕ} : Neg (PreL1 d) := {
  neg F := ⟨ -F.f, F.integrable.of_neg ⟩
}

instance PreL1.inst_Sub {d:ℕ} : Sub (PreL1 d) := {
  sub F G := ⟨ F.f - G.f, F.integrable.sub G.integrable ⟩
}

instance PreL1.inst_module {d:ℕ} : Module ℂ (PreL1 d) := {
  smul c F := ⟨ c • F.f, F.integrable.smul c ⟩
  zero_smul := fun F => by
    apply PreL1.ext
    funext x
    show (0 : ℂ) • F.f x = (0 : EuclideanSpace' d → ℂ) x
    simp only [zero_smul, Pi.zero_apply]
  smul_zero := fun c => by
    apply PreL1.ext
    funext x
    show c • (0 : EuclideanSpace' d → ℂ) x = (0 : EuclideanSpace' d → ℂ) x
    simp only [Pi.zero_apply, smul_zero]
  one_smul := fun F => by
    apply PreL1.ext
    funext x
    show (1 : ℂ) • F.f x = F.f x
    simp only [one_smul]
  mul_smul := fun a b F => by
    apply PreL1.ext
    funext x
    show (a * b) • F.f x = a • (b • F.f x)
    simp only [mul_smul]
  smul_add := fun c F G => by
    apply PreL1.ext
    funext x
    show c • (F.f + G.f) x = (c • F.f + c • G.f) x
    simp only [Pi.add_apply, Pi.smul_apply, smul_add]
  add_smul := fun a b F => by
    apply PreL1.ext
    funext x
    show (a + b) • F.f x = (a • F.f + b • F.f) x
    simp only [Pi.add_apply, Pi.smul_apply, add_smul]
}

-- Helper: integral of the zero simple function is zero
lemma UnsignedSimpleFunction.integ_zero {d:ℕ} :
    let h_simple : UnsignedSimpleFunction (0 : EuclideanSpace' d → EReal) := by
      use 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i
      exact ⟨fun i => Fin.elim0 i, by funext x; simp [Finset.univ_eq_empty]⟩
    h_simple.integ = 0 := by
  -- Use integral_eq with k=0 to compute the integral
  have h_simple : UnsignedSimpleFunction (0 : EuclideanSpace' d → EReal) := by
    use 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i
    exact ⟨fun i => Fin.elim0 i, by funext x; simp [Finset.univ_eq_empty]⟩
  have heq : (0 : EuclideanSpace' d → EReal) = ∑ i : Fin 0, ((Fin.elim0 i : EReal) • (EReal.indicator (Fin.elim0 i : Set (EuclideanSpace' d)))) := by
    funext x; simp [Finset.univ_eq_empty]
  have hmes : ∀ i : Fin 0, LebesgueMeasurable (Fin.elim0 i : Set (EuclideanSpace' d)) := fun i => Fin.elim0 i
  have hnonneg : ∀ i : Fin 0, (Fin.elim0 i : EReal) ≥ 0 := fun i => Fin.elim0 i
  have h_integ := UnsignedSimpleFunction.integral_eq h_simple hmes hnonneg heq
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at h_integ
  exact h_integ

-- Helper: integral of unsigned measurable function is nonnegative
lemma UnsignedLebesgueIntegral.nonneg {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) :
    0 ≤ UnsignedLebesgueIntegral f := by
  simp only [UnsignedLebesgueIntegral, LowerUnsignedLebesgueIntegral]
  apply le_csSup_of_le ⟨⊤, fun _ _ => le_top⟩ _ (le_refl 0)
  use 0
  have h_simple : UnsignedSimpleFunction (0 : EuclideanSpace' d → EReal) := by
    use 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i
    exact ⟨fun i => Fin.elim0 i, by funext x; simp [Finset.univ_eq_empty]⟩
  use h_simple; intro x
  constructor
  · simp only [Pi.zero_apply]; exact hf.1 x
  · have : h_simple.integ = 0 := UnsignedSimpleFunction.integ_zero
    rw [this]

noncomputable instance PreL1.inst_seminormedAddCommGroup {d:ℕ} : SeminormedAddCommGroup (PreL1 d) := {
  norm F := F.integrable.norm
  neg F := ⟨ -F.f, F.integrable.of_neg ⟩
  zsmul := zsmulRec
  neg_add_cancel := fun F => by
    apply PreL1.ext
    funext x
    show (-F.f + F.f) x = (0 : EuclideanSpace' d → ℂ) x
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, neg_add_cancel]
  dist_self := fun F => by
    -- dist F F = ‖-F + F‖ where (-F + F).f = -F.f + F.f
    -- The goal after simp has { f := -F.f, ... } + F which is syntactically different from -F + F
    -- We use convert to bridge the gap
    suffices h : ComplexAbsolutelyIntegrable.zero.norm = 0 from by
      convert h using 2
      funext x
      show (-F.f + F.f) x = (0 : EuclideanSpace' d → ℂ) x
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, neg_add_cancel]
    exact ComplexAbsolutelyIntegrable.norm_zero
  dist_comm := fun F G => by
    -- dist F G = ‖-F+G‖, dist G F = ‖-G+F‖
    simp only [ComplexAbsolutelyIntegrable.norm, UnsignedAbsolutelyIntegrable.integ]
    congr 1; congr 1; funext x; simp only [EReal.abs_fun]; congr 1
    show ‖(-F.f + G.f) x‖ = ‖(-G.f + F.f) x‖
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [show -F.f x + G.f x = -(F.f x - G.f x) from by ring,
        show -G.f x + F.f x = -(G.f x - F.f x) from by ring,
        norm_neg, norm_neg, norm_sub_rev]
  dist_triangle := fun F G H => by
    -- dist F H ≤ dist F G + dist G H
    -- All use ‖-X + Y‖ form. We need to avoid simp expanding things.
    -- The norm of a PreL1 P is P.integrable.norm = (UnsignedLebesgueIntegral (EReal.abs_fun P.f)).toReal
    -- dist X Y = ‖-X + Y‖ = (-X + Y).integrable.norm
    -- Let's set up abbreviations that will definitionally match the goal
    let FH : PreL1 d := -F + H
    let FG : PreL1 d := -F + G
    let GH : PreL1 d := -G + H
    -- The goal is: FH.integrable.norm ≤ FG.integrable.norm + GH.integrable.norm
    show FH.integrable.norm ≤ FG.integrable.norm + GH.integrable.norm
    simp only [ComplexAbsolutelyIntegrable.norm, UnsignedAbsolutelyIntegrable.integ]
    have h_eq : FH.f = FG.f + GH.f := by
      show (-F.f + H.f) = (-F.f + G.f) + (-G.f + H.f)
      funext x; simp only [Pi.add_apply, Pi.neg_apply]; ring
    have h_le : ∀ x, EReal.abs_fun FH.f x ≤ (EReal.abs_fun FG.f + EReal.abs_fun GH.f) x := fun x => by
      rw [h_eq]; simp only [EReal.abs_fun, Pi.add_apply]
      rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (norm_add_le (FG.f x) (GH.f x))
    have hfg_abs := FG.integrable.abs
    have hgh_abs := GH.integrable.abs
    have hfh_abs := FH.integrable.abs
    have h_mono : UnsignedLebesgueIntegral (EReal.abs_fun FH.f) ≤
                  UnsignedLebesgueIntegral (EReal.abs_fun FG.f + EReal.abs_fun GH.f) := by
      apply LowerUnsignedLebesgueIntegral.mono hfh_abs.1 (UnsignedMeasurable.add hfg_abs.1 hgh_abs.1)
      exact AlmostAlways.ofAlways h_le
    have h_add : UnsignedLebesgueIntegral (EReal.abs_fun FG.f + EReal.abs_fun GH.f) =
                 UnsignedLebesgueIntegral (EReal.abs_fun FG.f) + UnsignedLebesgueIntegral (EReal.abs_fun GH.f) := by
      apply LowerUnsignedLebesgueIntegral.add hfg_abs.1 hgh_abs.1 (UnsignedMeasurable.add hfg_abs.1 hgh_abs.1)
    have h_ineq : UnsignedLebesgueIntegral (EReal.abs_fun FH.f) ≤
                  UnsignedLebesgueIntegral (EReal.abs_fun FG.f) + UnsignedLebesgueIntegral (EReal.abs_fun GH.f) := by
      rw [← h_add]; exact h_mono
    have h_finite_fh : UnsignedLebesgueIntegral (EReal.abs_fun FH.f) < ⊤ := hfh_abs.2
    have h_finite_fg : UnsignedLebesgueIntegral (EReal.abs_fun FG.f) < ⊤ := hfg_abs.2
    have h_finite_gh : UnsignedLebesgueIntegral (EReal.abs_fun GH.f) < ⊤ := hgh_abs.2
    have h_nonneg_fh : UnsignedLebesgueIntegral (EReal.abs_fun FH.f) ≠ ⊥ := by
      exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hfh_abs.1))
    have h_nonneg_fg : UnsignedLebesgueIntegral (EReal.abs_fun FG.f) ≠ ⊥ := by
      exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hfg_abs.1))
    have h_nonneg_gh : UnsignedLebesgueIntegral (EReal.abs_fun GH.f) ≠ ⊥ := by
      exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hgh_abs.1))
    have h_sum_ne_top : UnsignedLebesgueIntegral (EReal.abs_fun FG.f) + UnsignedLebesgueIntegral (EReal.abs_fun GH.f) ≠ ⊤ :=
      (EReal.add_lt_top h_finite_fg.ne_top h_finite_gh.ne_top).ne_top
    rw [← EReal.toReal_add h_finite_fg.ne_top h_nonneg_fg h_finite_gh.ne_top h_nonneg_gh]
    exact EReal.toReal_le_toReal h_ineq h_nonneg_fh h_sum_ne_top
}

instance PreL1.inst_normedSpace {d:ℕ} : NormedSpace ℂ (PreL1 d) := {
  norm_smul_le := fun a F => by
    -- Goal: ‖a • F‖ ≤ ‖a‖ * ‖F‖
    -- ‖F‖ = F.integrable.norm for PreL1
    show (a • F).integrable.norm ≤ ‖a‖ * F.integrable.norm
    simp only [ComplexAbsolutelyIntegrable.norm, UnsignedAbsolutelyIntegrable.integ]
    -- Key fact: EReal.abs_fun (a • F.f) x = ‖a‖ * EReal.abs_fun F.f x
    have h_eq : ∀ x, EReal.abs_fun (a • F).f x = ‖a‖.toEReal * EReal.abs_fun F.f x := fun x => by
      simp only [EReal.abs_fun]
      -- Show ‖(a • F).f x‖ = ‖a‖ * ‖F.f x‖
      show (‖(a • F).f x‖ : EReal) = ‖a‖.toEReal * ‖F.f x‖.toEReal
      rw [show (a • F).f x = a * F.f x from rfl, norm_mul, EReal.coe_mul]
    have hf_abs := ComplexAbsolutelyIntegrable.abs F.f F.integrable
    have h_smul_eq : EReal.abs_fun (a • F).f = (fun x => ‖a‖.toEReal * EReal.abs_fun F.f x) := by
      funext x; exact h_eq x
    rw [h_smul_eq]
    have h_scale : UnsignedLebesgueIntegral (fun x => ‖a‖.toEReal * EReal.abs_fun F.f x) =
                   ‖a‖.toEReal * UnsignedLebesgueIntegral (EReal.abs_fun F.f) := by
      have h_eq' : (fun x => ‖a‖.toEReal * EReal.abs_fun F.f x) = (‖a‖.toEReal : EReal) • EReal.abs_fun F.f := by
        funext x; simp only [Pi.smul_apply, smul_eq_mul]
      rw [h_eq', UnsignedLebesgueIntegral]
      exact LowerUnsignedLebesgueIntegral.hom hf_abs.1 (norm_nonneg a)
    rw [h_scale]
    -- Now we have: (‖a‖.toEReal * UnsignedLebesgueIntegral (EReal.abs_fun F.f)).toReal ≤ ‖a‖ * (UnsignedLebesgueIntegral (EReal.abs_fun F.f)).toReal
    -- We actually have equality
    have h_finite : UnsignedLebesgueIntegral (EReal.abs_fun F.f) < ⊤ := hf_abs.2
    have h_nonneg : 0 ≤ UnsignedLebesgueIntegral (EReal.abs_fun F.f) := UnsignedLebesgueIntegral.nonneg hf_abs.1
    have h_ne_bot : UnsignedLebesgueIntegral (EReal.abs_fun F.f) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero h_nonneg)
    rw [EReal.toReal_mul]
    simp only [EReal.toReal_coe, le_refl]
}

theorem PreL1.dist_eq {d:ℕ} (F G: PreL1 d) : dist F G = ‖F-G‖ :=
  dist_eq_norm F G

noncomputable abbrev L1 (d:ℕ) := SeparationQuotient (PreL1 d)

@[coe]
noncomputable def PreL1.toL1 {d:ℕ} (F: PreL1 d) : L1 d := SeparationQuotient.mk F

noncomputable instance PreL1.inst_coeL1 {d:ℕ} : Coe (PreL1 d) (L1 d) := ⟨ PreL1.toL1 ⟩

noncomputable def ComplexAbsolutelyIntegrable.toL1 {d:ℕ} {f:EuclideanSpace' d → ℂ} (hf: ComplexAbsolutelyIntegrable f) : L1 d := SeparationQuotient.mk hf.to_PreL1

theorem L1.dist_eq {d:ℕ} (f g: EuclideanSpace' d → ℂ) (hf: ComplexAbsolutelyIntegrable f) (hg: ComplexAbsolutelyIntegrable g) : dist hf.toL1 hg.toL1 = (hf.sub hg).norm := by
  simp only [ComplexAbsolutelyIntegrable.toL1]
  rw [SeparationQuotient.dist_mk, dist_eq_norm]
  simp only [ComplexAbsolutelyIntegrable.norm, UnsignedAbsolutelyIntegrable.integ, Norm.norm]; rfl

theorem L1.dist_eq_zero {d:ℕ} (f g: EuclideanSpace' d → ℂ) (hf: ComplexAbsolutelyIntegrable f) (hg: ComplexAbsolutelyIntegrable g) : dist hf.toL1 hg.toL1 = 0 ↔ AlmostEverywhereEqual f g := by
  rw [L1.dist_eq]
  simp only [ComplexAbsolutelyIntegrable.norm, UnsignedAbsolutelyIntegrable.integ]
  rw [EReal.toReal_eq_zero_iff]
  -- Eliminate ⊤ and ⊥ cases
  have h_finite : UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) < ⊤ := (hf.sub hg).2
  have h_nonneg : UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) ≥ 0 :=
    UnsignedLebesgueIntegral.nonneg (hf.sub hg).abs.1
  have h_ne_top : UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) ≠ ⊤ := ne_of_lt h_finite
  have h_ne_bot : UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) ≠ ⊥ := by
    intro h_eq_bot
    rw [h_eq_bot] at h_nonneg
    exact not_le.mpr EReal.bot_lt_zero h_nonneg
  simp only [h_ne_top, h_ne_bot, or_false]
  -- Now goal: UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) = 0 ↔ AlmostEverywhereEqual f g
  have h_meas : UnsignedMeasurable (EReal.abs_fun (f - g)) := (hf.sub hg).abs.1
  rw [show UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) = h_meas.integ from rfl]
  rw [UnsignedLebesgueIntegral.eq_zero_aeZero h_meas]
  -- Goal: AlmostAlways (fun x ↦ EReal.abs_fun (f - g) x = 0) ↔ AlmostEverywhereEqual f g
  unfold AlmostEverywhereEqual AlmostAlways
  -- Goal: IsNull {x | ¬EReal.abs_fun (f - g) x = 0} ↔ IsNull {x | ¬f x = g x}
  -- Show the sets are equal
  have h_sets_eq : {x | ¬EReal.abs_fun (f - g) x = 0} = {x | ¬f x = g x} := by
    ext x
    simp only [Set.mem_ofPred_eq, EReal.abs_fun]
    -- Goal: ¬‖(f - g) x‖.toEReal = 0 ↔ ¬f x = g x
    constructor
    · intro h hfg
      apply h
      simp only [Pi.sub_apply, hfg, sub_self, norm_zero, EReal.coe_zero]
    · intro h heq
      apply h
      have h_norm_zero : ‖(f - g) x‖ = 0 := by
        have : (‖(f - g) x‖ : EReal) = 0 := heq
        exact EReal.coe_eq_zero.mp this
      exact sub_eq_zero.mp (norm_eq_zero.mp h_norm_zero)
  rw [h_sets_eq]

private lemma real_integ_smul_aux {d:ℕ} {f: EuclideanSpace' d → ℝ}
    (hf: RealAbsolutelyIntegrable f) (c: ℝ) : (hf.smul c).integ = c * hf.integ := by
  simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ, UnsignedLebesgueIntegral]
  by_cases hc : 0 ≤ c
  · have hpos : EReal.pos_fun (c • f) = (c : EReal) • EReal.pos_fun f := by
      funext x; simp only [EReal.pos_fun, Pi.smul_apply, smul_eq_mul]
      congr 1; rw [← mul_zero c, ← mul_max_of_nonneg (f x) 0 hc, mul_zero]
    have hneg : EReal.neg_fun (c • f) = (c : EReal) • EReal.neg_fun f := by
      funext x; simp only [EReal.neg_fun, Pi.smul_apply, smul_eq_mul]
      congr 1; rw [show -(c * f x) = c * (-f x) by ring, ← mul_zero c, ← mul_max_of_nonneg (-f x) 0 hc, mul_zero]
    rw [hpos, hneg, LowerUnsignedLebesgueIntegral.hom hf.pos.1 hc, LowerUnsignedLebesgueIntegral.hom hf.neg.1 hc,
      EReal.toReal_mul, EReal.toReal_mul, EReal.toReal_coe]
    ring
  · push Not at hc
    have hnc : 0 ≤ -c := neg_nonneg.mpr (le_of_lt hc)
    have hpos : EReal.pos_fun (c • f) = ((-c : ℝ) : EReal) • EReal.neg_fun f := by
      funext x; simp only [EReal.pos_fun, EReal.neg_fun, Pi.smul_apply, smul_eq_mul]
      congr 1; rw [show c * f x = (-c) * (-f x) by ring, ← mul_zero (-c), ← mul_max_of_nonneg (-f x) 0 hnc, mul_zero]
    have hneg : EReal.neg_fun (c • f) = ((-c : ℝ) : EReal) • EReal.pos_fun f := by
      funext x; simp only [EReal.pos_fun, EReal.neg_fun, Pi.smul_apply, smul_eq_mul]
      congr 1; rw [show -(c * f x) = (-c) * f x by ring, ← mul_zero (-c), ← mul_max_of_nonneg (f x) 0 hnc, mul_zero]
    rw [hpos, hneg, LowerUnsignedLebesgueIntegral.hom hf.neg.1 hnc, LowerUnsignedLebesgueIntegral.hom hf.pos.1 hnc,
      EReal.toReal_mul, EReal.toReal_mul, EReal.toReal_coe]
    ring

private lemma real_integ_add_aux {d:ℕ} {f g: EuclideanSpace' d → ℝ}
    (hf: RealAbsolutelyIntegrable f) (hg: RealAbsolutelyIntegrable g) :
    (hf.add hg).integ = hf.integ + hg.integ := by
  simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ]
  have hid : EReal.pos_fun (f + g) + EReal.neg_fun f + EReal.neg_fun g =
      EReal.pos_fun f + EReal.pos_fun g + EReal.neg_fun (f + g) := by
    funext x
    simp only [EReal.pos_fun, EReal.neg_fun, Pi.add_apply, ← EReal.coe_add]
    congr 1
    have hsplit : ∀ r : ℝ, max r 0 - max (-r) 0 = r := fun r => by
      rcases le_total r 0 with hr | hr <;>
        simp [hr, neg_nonneg.mpr, neg_nonpos.mpr]
    linarith [hsplit (f x + g x), hsplit (f x), hsplit (g x)]
  have hpos_fg := (hf.add hg).pos.1
  have hneg_fg := (hf.add hg).neg.1
  have hpos_f := hf.pos.1
  have hneg_f := hf.neg.1
  have hpos_g := hg.pos.1
  have hneg_g := hg.neg.1
  have hpos_fg_nt := (hf.add hg).pos.2.ne_top
  have hneg_fg_nt := (hf.add hg).neg.2.ne_top
  have hpos_f_nt := hf.pos.2.ne_top
  have hneg_f_nt := hf.neg.2.ne_top
  have hpos_g_nt := hg.pos.2.ne_top
  have hneg_g_nt := hg.neg.2.ne_top
  have hpos_fg_nb := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hpos_fg))
  have hneg_fg_nb := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hneg_fg))
  have hpos_f_nb := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hpos_f))
  have hneg_f_nb := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hneg_f))
  have hpos_g_nb := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hpos_g))
  have hneg_g_nb := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hneg_g))
  simp only [UnsignedLebesgueIntegral] at *
  have hl1 := LowerUnsignedLebesgueIntegral.add hpos_fg hneg_f (UnsignedMeasurable.add hpos_fg hneg_f)
  have hl2 := LowerUnsignedLebesgueIntegral.add (UnsignedMeasurable.add hpos_fg hneg_f) hneg_g
    (UnsignedMeasurable.add (UnsignedMeasurable.add hpos_fg hneg_f) hneg_g)
  have hr1 := LowerUnsignedLebesgueIntegral.add hpos_f hpos_g (UnsignedMeasurable.add hpos_f hpos_g)
  have hr2 := LowerUnsignedLebesgueIntegral.add (UnsignedMeasurable.add hpos_f hpos_g) hneg_fg
    (UnsignedMeasurable.add (UnsignedMeasurable.add hpos_f hpos_g) hneg_fg)
  have heq : LowerUnsignedLebesgueIntegral (EReal.pos_fun (f + g)) +
      LowerUnsignedLebesgueIntegral (EReal.neg_fun f) +
      LowerUnsignedLebesgueIntegral (EReal.neg_fun g) =
      LowerUnsignedLebesgueIntegral (EReal.pos_fun f) +
      LowerUnsignedLebesgueIntegral (EReal.pos_fun g) +
      LowerUnsignedLebesgueIntegral (EReal.neg_fun (f + g)) := by
    rw [← hl1, ← hl2, ← hr1, ← hr2, hid]
  have h1 := congrArg EReal.toReal heq
  rw [EReal.toReal_add (EReal.add_ne_top hpos_fg_nt hneg_f_nt)
      (EReal.add_ne_bot_iff.mpr ⟨hpos_fg_nb, hneg_f_nb⟩) hneg_g_nt hneg_g_nb,
    EReal.toReal_add hpos_fg_nt hpos_fg_nb hneg_f_nt hneg_f_nb,
    EReal.toReal_add (EReal.add_ne_top hpos_f_nt hpos_g_nt)
      (EReal.add_ne_bot_iff.mpr ⟨hpos_f_nb, hpos_g_nb⟩) hneg_fg_nt hneg_fg_nb,
    EReal.toReal_add hpos_f_nt hpos_f_nb hpos_g_nt hpos_g_nb] at h1
  linarith

private lemma complex_integ_add_aux {d:ℕ} {f g: EuclideanSpace' d → ℂ}
    (hf: ComplexAbsolutelyIntegrable f) (hg: ComplexAbsolutelyIntegrable g) :
    (hf.add hg).integ = hf.integ + hg.integ := by
  simp only [ComplexAbsolutelyIntegrable.integ]
  have hre : (hf.add hg).re.integ = (hf.re.add hg.re).integ := by
    simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ]
    have hfun : Complex.re_fun (f + g) = Complex.re_fun f + Complex.re_fun g := by
      funext x; simp [Complex.re_fun]
    rw [hfun]
  have him : (hf.add hg).im.integ = (hf.im.add hg.im).integ := by
    simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ]
    have hfun : Complex.im_fun (f + g) = Complex.im_fun f + Complex.im_fun g := by
      funext x; simp [Complex.im_fun]
    rw [hfun]
  rw [hre, him, real_integ_add_aux hf.re hg.re, real_integ_add_aux hf.im hg.im]
  push_cast
  ring

private lemma complex_integ_smul_aux {d:ℕ} {f: EuclideanSpace' d → ℂ}
    (hf: ComplexAbsolutelyIntegrable f) (c: ℂ) : (hf.smul c).integ = c * hf.integ := by
  simp only [ComplexAbsolutelyIntegrable.integ]
  have h_re_fun : Complex.re_fun (c • f) = c.re • Complex.re_fun f + (-c.im) • Complex.im_fun f := by
    funext x
    simp only [Complex.re_fun, Complex.im_fun, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.mul_re]
    ring
  have h_im_fun : Complex.im_fun (c • f) = c.re • Complex.im_fun f + c.im • Complex.re_fun f := by
    funext x
    simp only [Complex.re_fun, Complex.im_fun, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.mul_im]
  have h_re_integ : (hf.smul c).re.integ = ((hf.re.smul c.re).add (hf.im.smul (-c.im))).integ := by
    simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ, h_re_fun]
  have h_im_integ : (hf.smul c).im.integ = ((hf.im.smul c.re).add (hf.re.smul c.im)).integ := by
    simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ, h_im_fun]
  rw [h_re_integ, h_im_integ,
    real_integ_add_aux (hf.re.smul c.re) (hf.im.smul (-c.im)),
    real_integ_add_aux (hf.im.smul c.re) (hf.re.smul c.im),
    real_integ_smul_aux hf.re c.re, real_integ_smul_aux hf.im (-c.im),
    real_integ_smul_aux hf.im c.re, real_integ_smul_aux hf.re c.im]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_re, Complex.mul_re]
    ring

/-- Exercise 1.3.19 (Integration is linear) -/
noncomputable def L1.integ {d:ℕ} : L1 d →ₗ[ℂ] ℂ := {
  -- [Exercise solution]
  toFun := Quotient.lift (fun F ↦ F.integrable.integ) (by
    -- [Exercise solution]
    intro F G hFG
    have hmk : (F : L1 d) = (G : L1 d) := Quotient.sound hFG
    have hdist : dist F.integrable.toL1 G.integrable.toL1 = 0 := by
      change dist (F : L1 d) (G : L1 d) = 0
      rw [hmk, dist_self]
    have hae : AlmostEverywhereEqual F.f G.f :=
      (L1.dist_eq_zero F.f G.f F.integrable G.integrable).mp hdist
    have hae_re : AlmostEverywhereEqual (Complex.re_fun F.f) (Complex.re_fun G.f) :=
      AlmostAlways.mp hae fun x hx => by simp [Complex.re_fun, hx]
    have hae_im : AlmostEverywhereEqual (Complex.im_fun F.f) (Complex.im_fun G.f) :=
      AlmostAlways.mp hae fun x hx => by simp [Complex.im_fun, hx]
    have hpos_re : UnsignedLebesgueIntegral (EReal.pos_fun (Complex.re_fun F.f)) =
        UnsignedLebesgueIntegral (EReal.pos_fun (Complex.re_fun G.f)) :=
      LowerUnsignedLebesgueIntegral.integral_eq_integral_of_aeEqual F.integrable.re.pos.1
        G.integrable.re.pos.1 (AlmostAlways.mp hae_re fun x hx => by simp [EReal.pos_fun, hx])
    have hneg_re : UnsignedLebesgueIntegral (EReal.neg_fun (Complex.re_fun F.f)) =
        UnsignedLebesgueIntegral (EReal.neg_fun (Complex.re_fun G.f)) :=
      LowerUnsignedLebesgueIntegral.integral_eq_integral_of_aeEqual F.integrable.re.neg.1
        G.integrable.re.neg.1 (AlmostAlways.mp hae_re fun x hx => by simp [EReal.neg_fun, hx])
    have hpos_im : UnsignedLebesgueIntegral (EReal.pos_fun (Complex.im_fun F.f)) =
        UnsignedLebesgueIntegral (EReal.pos_fun (Complex.im_fun G.f)) :=
      LowerUnsignedLebesgueIntegral.integral_eq_integral_of_aeEqual F.integrable.im.pos.1
        G.integrable.im.pos.1 (AlmostAlways.mp hae_im fun x hx => by simp [EReal.pos_fun, hx])
    have hneg_im : UnsignedLebesgueIntegral (EReal.neg_fun (Complex.im_fun F.f)) =
        UnsignedLebesgueIntegral (EReal.neg_fun (Complex.im_fun G.f)) :=
      LowerUnsignedLebesgueIntegral.integral_eq_integral_of_aeEqual F.integrable.im.neg.1
        G.integrable.im.neg.1 (AlmostAlways.mp hae_im fun x hx => by simp [EReal.neg_fun, hx])
    simp only [ComplexAbsolutelyIntegrable.integ, RealAbsolutelyIntegrable.integ,
      UnsignedAbsolutelyIntegrable.integ, hpos_re, hneg_re, hpos_im, hneg_im])
  map_smul' := by
    -- [Exercise solution]
    intro c x
    induction x using Quotient.inductionOn with
    | h F =>
      change Quotient.lift (fun G ↦ G.integrable.integ) _ (SeparationQuotient.mk (c • F)) =
        c * F.integrable.integ
      change (c • F).integrable.integ = c * F.integrable.integ
      exact complex_integ_smul_aux F.integrable c
  map_add' := by
    -- [Exercise solution]
    intro x y
    induction x using Quotient.inductionOn with
    | h F =>
      induction y using Quotient.inductionOn with
      | h G =>
        change (F + G).integrable.integ = F.integrable.integ + G.integrable.integ
        exact complex_integ_add_aux F.integrable G.integrable
}

noncomputable def L1.conj {d:ℕ} : L1 d → L1 d := Quotient.lift (fun F ↦ (F.conj : L1 d)) (by
  -- [Exercise solution]
  intro F G hFG
  have hmk : (F : L1 d) = (G : L1 d) := Quotient.sound hFG
  have hdist : dist F.integrable.toL1 G.integrable.toL1 = 0 := by
    change dist (F : L1 d) (G : L1 d) = 0
    rw [hmk, dist_self]
  have hae : AlmostEverywhereEqual F.f G.f :=
    (L1.dist_eq_zero F.f G.f F.integrable G.integrable).mp hdist
  have hae_conj : AlmostEverywhereEqual F.conj.f G.conj.f :=
    AlmostAlways.mp hae fun x hx => by simp [PreL1.conj, Complex.conj_fun, hx]
  have hdist_conj : dist F.conj.integrable.toL1 G.conj.integrable.toL1 = 0 :=
    (L1.dist_eq_zero F.conj.f G.conj.f F.conj.integrable G.conj.integrable).mpr hae_conj
  exact _root_.dist_eq_zero.mp hdist_conj)

theorem L1.integ_conj {d:ℕ} (F: L1 d) : L1.integ (L1.conj F) = starRingEnd ℂ (L1.integ F) := by
  -- [Exercise solution]
  induction F using Quotient.inductionOn with
  | h F =>
    change F.conj.integrable.integ = starRingEnd ℂ F.integrable.integ
    simp only [ComplexAbsolutelyIntegrable.integ]
    have hre : F.conj.integrable.re.integ = F.integrable.re.integ := by
      simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ]
      have hfun : Complex.re_fun F.conj.f = Complex.re_fun F.f := by
        funext x; simp [PreL1.conj, Complex.conj_fun, Complex.re_fun]
      rw [hfun]
    have him : F.conj.integrable.im.integ = -F.integrable.im.integ := by
      have hfun : Complex.im_fun F.conj.f = (-1 : ℝ) • Complex.im_fun F.f := by
        funext x; simp [PreL1.conj, Complex.conj_fun, Complex.im_fun]
      have heq : F.conj.integrable.im.integ = (F.integrable.im.smul (-1)).integ := by
        simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ, hfun]
      rw [heq, real_integ_smul_aux F.integrable.im (-1)]
      ring
    rw [hre, him]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.conj_re]
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.conj_im]
      ring

open Pointwise in
private lemma lebMeasurable_preimage_add {d:ℕ} {E: Set (EuclideanSpace' d)}
    (hE: LebesgueMeasurable E) (a: EuclideanSpace' d) :
    LebesgueMeasurable ((fun x ↦ x + a) ⁻¹' E) := by
  have h_eq : (fun x ↦ x + a) ⁻¹' E = E + ({-a} : Set (EuclideanSpace' d)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_add, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨x + a, hx, -a, rfl, by simp⟩
    · rintro ⟨y, hy, _, rfl, rfl⟩
      simpa using hy
  rw [h_eq]
  exact (LebesgueMeasurable.translate E (-a)).mp hE

private lemma realSimple_trans {d:ℕ} {g: EuclideanSpace' d → ℝ}
    (hg: RealSimpleFunction g) (a: EuclideanSpace' d) :
    RealSimpleFunction (fun x ↦ g (x + a)) := by
  obtain ⟨k, c, E, hE, hg_eq⟩ := hg
  refine ⟨k, c, fun i ↦ (fun x ↦ x + a) ⁻¹' E i, fun i ↦ lebMeasurable_preimage_add (hE i) a, ?_⟩
  funext x
  have hx := congr_fun hg_eq (x + a)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.indicator'] at hx ⊢
  rw [hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

/-- Exercise 1.3.20(i) (Translation invariance). -/
theorem RealAbsolutelyIntegrable.trans {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealAbsolutelyIntegrable f) (a: EuclideanSpace' d) : RealAbsolutelyIntegrable (fun x ↦ f (x + a)) := by
  -- [Exercise solution]
  constructor
  · obtain ⟨g, hg_simple, hg_conv⟩ := hf.1
    exact ⟨fun n x ↦ g n (x + a), fun n => realSimple_trans (hg_simple n) a, fun x => hg_conv (x + a)⟩
  · have h_eq : EReal.abs_fun (fun x ↦ f (x + a)) = fun x ↦ EReal.abs_fun f (x + a) := rfl
    rw [h_eq, UnsignedLebesgueIntegral.trans hf.abs.1 a]
    exact hf.2

theorem RealAbsolutelyIntegrable.integ_trans {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealAbsolutelyIntegrable f) (a: EuclideanSpace' d) : (hf.trans a).integ = hf.integ  := by
  -- [Exercise solution]
  simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ]
  have hpos : EReal.pos_fun (fun x ↦ f (x + a)) = fun x ↦ EReal.pos_fun f (x + a) := rfl
  have hneg : EReal.neg_fun (fun x ↦ f (x + a)) = fun x ↦ EReal.neg_fun f (x + a) := rfl
  rw [hpos, hneg, UnsignedLebesgueIntegral.trans hf.pos.1 a,
    UnsignedLebesgueIntegral.trans hf.neg.1 a]
  rfl

theorem ComplexAbsolutelyIntegrable.trans {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexAbsolutelyIntegrable f) (a: EuclideanSpace' d) : ComplexAbsolutelyIntegrable (fun x ↦ f (x + a)) := by
  -- [Exercise solution]
  rw [ComplexAbsolutelyIntegrable.iff]
  exact ⟨hf.re.trans a, hf.im.trans a⟩

theorem ComplexAbsolutelyIntegrable.integ_trans {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexAbsolutelyIntegrable f) (a: EuclideanSpace' d) : (hf.trans a).integ = hf.integ  := by
  -- [Exercise solution]
  simp only [ComplexAbsolutelyIntegrable.integ]
  have hre : (hf.trans a).re.integ = (hf.re.trans a).integ := by
    simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ]; rfl
  have him : (hf.trans a).im.integ = (hf.im.trans a).integ := by
    simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ]; rfl
  rw [hre, him, hf.re.integ_trans a, hf.im.integ_trans a]

private lemma lebMeasurable_preimage_linear {d:ℕ} {E: Set (EuclideanSpace' d)}
    (hE: LebesgueMeasurable E) {A: EuclideanSpace' d →ₗ[ℝ] EuclideanSpace' d} (hA: A.det ≠ 0) :
    LebesgueMeasurable (A ⁻¹' E) := by
  let T : EuclideanSpace' d ≃ₗ[ℝ] EuclideanSpace' d := LinearMap.equivOfDetNeZero A hA
  have h_eq : A ⁻¹' E = T.symm '' E := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx
      refine ⟨A x, hx, ?_⟩
      change T.symm (T x) = x
      exact T.symm_apply_apply x
    · rintro ⟨y, hy, rfl⟩
      change T (T.symm y) ∈ E
      rwa [T.apply_symm_apply]
  rw [h_eq]
  exact LebesgueMeasurable.linear T.symm hE

private lemma realSimple_comp_linear {d:ℕ} {g: EuclideanSpace' d → ℝ}
    (hg: RealSimpleFunction g) {A: EuclideanSpace' d →ₗ[ℝ] EuclideanSpace' d} (hA: A.det ≠ 0) :
    RealSimpleFunction (fun x ↦ g (A x)) := by
  obtain ⟨k, c, E, hE, hg_eq⟩ := hg
  refine ⟨k, c, fun i ↦ A ⁻¹' E i, fun i ↦ lebMeasurable_preimage_linear (hE i) hA, ?_⟩
  funext x
  have hx := congr_fun hg_eq (A x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.indicator'] at hx ⊢
  rw [hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

/-- Exercise 1.3.20(ii) (Linear change of variables). -/
theorem RealAbsolutelyIntegrable.comp_linear {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealAbsolutelyIntegrable f) {A: EuclideanSpace' d →ₗ[ℝ] EuclideanSpace' d} (hA: A.det ≠ 0) :
    RealAbsolutelyIntegrable (fun x ↦ f (A x)) := by
  -- [Exercise solution]
  constructor
  · obtain ⟨g, hg_simple, hg_conv⟩ := hf.1
    exact ⟨fun n x ↦ g n (A x), fun n => realSimple_comp_linear (hg_simple n) hA, fun x => hg_conv (A x)⟩
  · have h_eq : EReal.abs_fun (fun x ↦ f (A x)) = fun x ↦ EReal.abs_fun f (A x) := rfl
    rw [h_eq, UnsignedLebesgueIntegral.comp_linear hf.abs.1 A hA]
    by_cases h0 : hf.abs.1.integ = ⊤
    · exact absurd h0 hf.2.ne_top
    · have hdet_pos : 0 < |A.det|⁻¹ := inv_pos.mpr (abs_pos.mpr hA)
      have hdet_nt : ((|A.det|⁻¹ : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
      have hdet_nb : ((|A.det|⁻¹ : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
      have h_ne_top : ((|A.det|⁻¹ : ℝ) : EReal) * hf.abs.1.integ ≠ ⊤ := by
        rw [EReal.mul_ne_top]
        exact ⟨Or.inl hdet_nb, Or.inl (EReal.coe_nonneg.mpr (le_of_lt hdet_pos)),
          Or.inl hdet_nt, Or.inr h0⟩
      exact Ne.lt_top h_ne_top

theorem RealAbsolutelyIntegrable.integ_comp_linear {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealAbsolutelyIntegrable f) {A: EuclideanSpace' d →ₗ[ℝ] EuclideanSpace' d} (hA: A.det ≠ 0) :
    (hf.comp_linear hA).integ = |A.det|⁻¹ * hf.integ := by
  -- [Exercise solution]
  simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ]
  have hpos : EReal.pos_fun (fun x ↦ f (A x)) = fun x ↦ EReal.pos_fun f (A x) := rfl
  have hneg : EReal.neg_fun (fun x ↦ f (A x)) = fun x ↦ EReal.neg_fun f (A x) := rfl
  rw [hpos, hneg, UnsignedLebesgueIntegral.comp_linear hf.pos.1 A hA,
    UnsignedLebesgueIntegral.comp_linear hf.neg.1 A hA]
  change (((|A.det|⁻¹ : ℝ) : EReal) * hf.pos.1.integ).toReal - (((|A.det|⁻¹ : ℝ) : EReal) * hf.neg.1.integ).toReal =
    |A.det|⁻¹ * ((hf.pos.1.integ).toReal - (hf.neg.1.integ).toReal)
  rw [EReal.toReal_mul, EReal.toReal_mul, EReal.toReal_coe]
  ring

theorem ComplexAbsolutelyIntegrable.comp_linear {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexAbsolutelyIntegrable f) {A: EuclideanSpace' d →ₗ[ℝ] EuclideanSpace' d} (hA: A.det ≠ 0) :
    ComplexAbsolutelyIntegrable (fun x ↦ f (A x)) := by
  -- [Exercise solution]
  rw [ComplexAbsolutelyIntegrable.iff]
  exact ⟨hf.re.comp_linear hA, hf.im.comp_linear hA⟩

theorem ComplexAbsolutelyIntegrable.integ_comp_linear {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf: ComplexAbsolutelyIntegrable f) {A: EuclideanSpace' d →ₗ[ℝ] EuclideanSpace' d} (hA: A.det ≠ 0) :
    (hf.comp_linear hA).integ = |A.det|⁻¹ * hf.integ := by
  -- [Exercise solution]
  simp only [ComplexAbsolutelyIntegrable.integ]
  have hre : (hf.comp_linear hA).re.integ = (hf.re.comp_linear hA).integ := by
    simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ]; rfl
  have him : (hf.comp_linear hA).im.integ = (hf.im.comp_linear hA).integ := by
    simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ]; rfl
  rw [hre, him, hf.re.integ_comp_linear hA, hf.im.integ_comp_linear hA]
  push_cast
  ring

private lemma realMeasurable_abs {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf: RealMeasurable f) :
    UnsignedMeasurable (EReal.abs_fun f) := by
  constructor
  · intro x; simp only [EReal.abs_fun]; exact EReal.coe_nonneg.mpr (norm_nonneg _)
  · obtain ⟨g, hg_simple, hg_conv⟩ := hf
    refine ⟨fun n => EReal.abs_fun (g n), fun n => (hg_simple n).abs, fun x => ?_⟩
    simp only [EReal.abs_fun]
    exact (continuous_coe_real_ereal.comp continuous_norm).continuousAt.tendsto.comp (hg_conv x)

private lemma riemannIntegrableOn_posPart {I: BoundedInterval} {f: ℝ → ℝ}
    (hf: RiemannIntegrableOn f I) :
    RiemannIntegrableOn (fun x ↦ max (f x) 0) I := by
  obtain ⟨M, hM⟩ := RiemannIntegrable.bounded hf
  have hbound : ∃ M', ∀ x ∈ I.toSet, |max (f x) 0| ≤ M' := by
    refine ⟨max M 0, fun x hx => ?_⟩
    have hxM : |f x| ≤ M := hM x hx
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (le_abs_self _) (le_trans hxM (le_max_left M 0))) (le_max_right _ _)
  rw [JordanMeasurable.iff_integrable hf.1 hf.2.1 hbound]
  let Z : Box 2 := ⟨fun i => if i = 0 then I else BoundedInterval.Icc 0 0⟩
  have hZ_mem : ∀ p : EuclideanSpace' 2, p ∈ Z.toSet ↔ p 0 ∈ I.toSet ∧ p 1 = 0 := fun p => by
    simp only [Box.mem_toSet, Z]
    constructor
    · intro h
      have h0 : p 0 ∈ I.toSet := by simpa using h 0
      have h1 : p 1 ∈ (BoundedInterval.Icc (0 : ℝ) 0).toSet := by simpa using h 1
      simp only [BoundedInterval.set_Icc, Set.mem_Icc] at h1
      exact ⟨h0, le_antisymm h1.2 h1.1⟩
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · simpa using h0
      · simp [h1]
  have hZ_jm : JordanMeasurable Z.toSet := (IsElementary.box Z).jordanMeasurable
  constructor
  · have h_eq : { p : EuclideanSpace' 2 | p 0 ∈ I.toSet ∧ 0 ≤ p 1 ∧ p 1 ≤ max (f (p 0)) 0 } =
        { p : EuclideanSpace' 2 | p 0 ∈ I.toSet ∧ 0 ≤ p 1 ∧ p 1 ≤ f (p 0) } ∪ Z.toSet := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union, hZ_mem]
      constructor
      · rintro ⟨hp0, hp1_nn, hp1_le⟩
        rcases le_or_gt 0 (f (p 0)) with hf_nn | hf_neg
        · left; exact ⟨hp0, hp1_nn, by rwa [max_eq_left hf_nn] at hp1_le⟩
        · right; rw [max_eq_right (le_of_lt hf_neg)] at hp1_le
          exact ⟨hp0, le_antisymm hp1_le hp1_nn⟩
      · rintro (⟨hp0, hp1_nn, hp1_le⟩ | ⟨hp0, hp1_eq⟩)
        · exact ⟨hp0, hp1_nn, le_trans hp1_le (le_max_left _ _)⟩
        · exact ⟨hp0, hp1_eq ▸ le_rfl, hp1_eq ▸ le_max_right _ _⟩
    rw [h_eq]
    exact hf.measurable_upper.union hZ_jm
  · have h_eq : { p : EuclideanSpace' 2 | p 0 ∈ I.toSet ∧ max (f (p 0)) 0 ≤ p 1 ∧ p 1 ≤ 0 } =
        { p : EuclideanSpace' 2 | p 0 ∈ I.toSet ∧ f (p 0) ≤ p 1 ∧ p 1 ≤ 0 } ∩ Z.toSet := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hZ_mem]
      constructor
      · rintro ⟨hp0, hp1_ge, hp1_le⟩
        have hp1_eq : p 1 = 0 := le_antisymm hp1_le (le_trans (le_max_right (f (p 0)) 0) hp1_ge)
        exact ⟨⟨hp0, le_trans (le_max_left _ _) hp1_ge, hp1_le⟩, hp0, hp1_eq⟩
      · rintro ⟨⟨_, hf_le, _⟩, hp0, hp1_eq⟩
        rw [hp1_eq] at hf_le ⊢
        exact ⟨hp0, max_le hf_le le_rfl, le_rfl⟩
    rw [h_eq]
    exact hf.measurable_lower.inter hZ_jm

/-- Exercise 1.3.20(iii) (Compatibility with the Riemann integral). -/
theorem RiemannIntegrableOn.realAbsolutelyIntegrable {I: BoundedInterval} {f: ℝ → ℝ} (hf: RiemannIntegrableOn f I) : RealAbsolutelyIntegrable ((fun x ↦ (f x) * (I.toSet.indicator' x)) ∘ EuclideanSpace'.equiv_Real) := by
  -- [Exercise solution]
  have hmeas : RealMeasurable ((fun x ↦ (f x) * (I.toSet.indicator' x)) ∘ EuclideanSpace'.equiv_Real) := by
    classical
    have h_eq : (fun x ↦ f x * I.toSet.indicator' x) = (fun x ↦ if x ∈ I.toSet then f x else 0) := by
      ext x
      by_cases hx : x ∈ I.toSet
      · rw [Set.indicator'_of_mem hx, mul_one]
        simp only [hx, ↓reduceIte]
      · rw [Set.indicator'_of_notMem hx, mul_zero]
        simp only [hx, ↓reduceIte]
    rw [h_eq]
    exact RealMeasurable.riemann_integrable hf
  refine ⟨hmeas, ?_⟩
  obtain ⟨M, hM⟩ := RiemannIntegrable.bounded hf
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  let B : Set (EuclideanSpace' 1) := (I : Box 1).toSet
  have hB_elem : IsElementary B := IsElementary.box (I : Box 1)
  have hB_meas : LebesgueMeasurable B := IsElementary.measurable hB_elem
  have hB_mem : ∀ x : EuclideanSpace' 1, x ∈ B ↔ EuclideanSpace'.equiv_Real x ∈ I.toSet := fun x => by
    simp only [B, BoundedInterval.coe_of_box, Set.mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩
      simpa using hr
    · intro hx
      exact ⟨EuclideanSpace'.equiv_Real x, hx, EuclideanSpace'.equiv_Real.symm_apply_apply x⟩
  let bound : EuclideanSpace' 1 → EReal := (M' : EReal) • EReal.indicator B
  have hbound_simple : UnsignedSimpleFunction bound :=
    (UnsignedSimpleFunction.indicator hB_meas).smul (EReal.coe_nonneg.mpr hM'_nn)
  have h_le : ∀ x, EReal.abs_fun ((fun y ↦ f y * I.toSet.indicator' y) ∘ EuclideanSpace'.equiv_Real) x ≤
      bound x := fun x => by
    simp only [EReal.abs_fun, Function.comp_apply, bound, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ B
    · have hxI : EuclideanSpace'.equiv_Real x ∈ I.toSet := (hB_mem x).mp hx
      rw [EReal.indicator_of_mem hx, mul_one]
      apply EReal.coe_le_coe_iff.mpr
      rw [Set.indicator'_of_mem hxI, mul_one, Real.norm_eq_abs]
      exact le_trans (hM _ hxI) (le_max_left M 0)
    · have hxI : EuclideanSpace'.equiv_Real x ∉ I.toSet := fun h => hx ((hB_mem x).mpr h)
      rw [EReal.indicator_of_notMem hx, mul_zero, Set.indicator'_of_notMem hxI, mul_zero, norm_zero,
        EReal.coe_zero]
  have h_mono : UnsignedLebesgueIntegral
      (EReal.abs_fun ((fun y ↦ f y * I.toSet.indicator' y) ∘ EuclideanSpace'.equiv_Real)) ≤
      UnsignedLebesgueIntegral bound :=
    LowerUnsignedLebesgueIntegral.mono (realMeasurable_abs hmeas) hbound_simple.unsignedMeasurable
      (AlmostAlways.ofAlways h_le)
  have h_bound_val : UnsignedLebesgueIntegral bound = (M' : EReal) * Lebesgue_measure B := by
    dsimp only [bound]
    rw [UnsignedLebesgueIntegral, EReal.indicator_eq_comp B,
      LowerUnsignedLebesgueIntegral.hom (UnsignedSimpleFunction.indicator hB_meas).unsignedMeasurable hM'_nn,
      LowerUnsignedLebesgueIntegral.eq_simpleIntegral (UnsignedSimpleFunction.indicator hB_meas),
      UnsignedSimpleFunction.integral_indicator hB_meas]
  have hB_fin : Lebesgue_measure B < ⊤ := by
    unfold Lebesgue_measure
    rw [Lebesgue_outer_measure.elementary B hB_elem, IsElementary.measure_of_box]
    exact EReal.coe_lt_top _
  have h_prod_ne_top : (M' : EReal) * Lebesgue_measure B ≠ ⊤ := by
    rw [EReal.mul_ne_top]
    exact ⟨Or.inl (EReal.coe_ne_bot M'), Or.inl (EReal.coe_nonneg.mpr hM'_nn),
      Or.inl (EReal.coe_ne_top M'), Or.inr hB_fin.ne_top⟩
  exact lt_of_le_of_lt (h_mono.trans_eq h_bound_val) (Ne.lt_top h_prod_ne_top)

theorem RiemannIntegral.eq_integ {I: BoundedInterval} {f: ℝ → ℝ} (hf: RiemannIntegrableOn f I) :
    riemannIntegral f I  = hf.realAbsolutelyIntegrable.integ := by
  -- [Exercise solution]
  let f_pos : ℝ → ℝ := fun x => max (f x) 0
  let f_neg : ℝ → ℝ := fun x => max (-f x) 0
  have hf_pos : RiemannIntegrableOn f_pos I := riemannIntegrableOn_posPart hf
  have hf_neg_base : RiemannIntegrableOn (-f) I := by
    have h_eq : (-f) = (-1 : ℝ) • f := by funext x; simp
    rw [h_eq]
    exact hf.smul (-1)
  have hf_neg : RiemannIntegrableOn f_neg I := riemannIntegrableOn_posPart hf_neg_base
  have hf_decomp : f = f_pos + (-1 : ℝ) • f_neg := by
    funext x
    simp only [f_pos, f_neg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases le_total (f x) 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring
  have h_riem_eq : riemannIntegral f I = riemannIntegral f_pos I - riemannIntegral f_neg I := by
    conv_lhs => rw [hf_decomp]
    rw [riemann_integral_add hf_pos (hf_neg.smul (-1)), riemann_integral_smul (-1) hf_neg]
    simp [smul_eq_mul, sub_eq_add_neg]
  have h_pos_ul := RiemannIntegral.eq_UnsignedLebesgueIntegral hf_pos (fun _ _ => le_max_right _ _)
  have h_neg_ul := RiemannIntegral.eq_UnsignedLebesgueIntegral hf_neg (fun _ _ => le_max_right _ _)
  have h_pos_fun : Real.toEReal ∘ (fun x ↦ f_pos x * I.toSet.indicator' x) ∘ EuclideanSpace'.equiv_Real =
      EReal.pos_fun ((fun x ↦ f x * I.toSet.indicator' x) ∘ EuclideanSpace'.equiv_Real) := by
    funext x
    simp only [Function.comp_apply, EReal.pos_fun, f_pos]
    congr 1
    by_cases hx : EuclideanSpace'.equiv_Real x ∈ I.toSet
    · rw [Set.indicator'_of_mem hx, mul_one, mul_one]
    · rw [Set.indicator'_of_notMem hx, mul_zero, mul_zero, max_self]
  have h_neg_fun : Real.toEReal ∘ (fun x ↦ f_neg x * I.toSet.indicator' x) ∘ EuclideanSpace'.equiv_Real =
      EReal.neg_fun ((fun x ↦ f x * I.toSet.indicator' x) ∘ EuclideanSpace'.equiv_Real) := by
    funext x
    simp only [Function.comp_apply, EReal.neg_fun, f_neg]
    congr 1
    by_cases hx : EuclideanSpace'.equiv_Real x ∈ I.toSet
    · rw [Set.indicator'_of_mem hx, mul_one, mul_one]
    · rw [Set.indicator'_of_notMem hx, mul_zero, mul_zero, neg_zero, max_self]
  rw [h_pos_fun] at h_pos_ul
  rw [h_neg_fun] at h_neg_ul
  have h_pos_real : riemannIntegral f_pos I = hf.realAbsolutelyIntegrable.pos.integ := by
    have := congrArg EReal.toReal h_pos_ul
    simpa [UnsignedAbsolutelyIntegrable.integ] using this
  have h_neg_real : riemannIntegral f_neg I = hf.realAbsolutelyIntegrable.neg.integ := by
    have := congrArg EReal.toReal h_neg_ul
    simpa [UnsignedAbsolutelyIntegrable.integ] using this
  rw [h_riem_eq, h_pos_real, h_neg_real]
  rfl

private def intIntervalSet (n : ℤ) : Set (EuclideanSpace' 1) :=
  (BoundedInterval.Ico (n : ℝ) ((n : ℝ) + 1) : Box 1).toSet

private lemma mem_intIntervalSet_iff (n : ℤ) (x : EuclideanSpace' 1) :
    x ∈ intIntervalSet n ↔ ⌊EuclideanSpace'.equiv_Real x⌋ = n := by
  simp only [intIntervalSet, Box.mem_toSet]
  rw [Int.floor_eq_iff]
  constructor
  · intro h
    have h0 := h 0
    simp only [BoundedInterval.set_Ico, Set.mem_Ico] at h0
    exact h0
  · intro h i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simpa [BoundedInterval.set_Ico, Set.mem_Ico] using h

private lemma intIntervalSet_measurable (n : ℤ) : LebesgueMeasurable (intIntervalSet n) :=
  IsElementary.measurable (IsElementary.box _)

private lemma intIntervalSet_measure (n : ℤ) : Lebesgue_measure (intIntervalSet n) = 1 := by
  unfold Lebesgue_measure intIntervalSet
  rw [Lebesgue_outer_measure.elementary _ (IsElementary.box _), IsElementary.measure_of_box]
  simp only [Box.volume, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
    BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
  have h1 : max ((n : ℝ) + 1 - (n : ℝ)) 0 = 1 := by
    rw [show (n : ℝ) + 1 - (n : ℝ) = 1 by ring, max_eq_left zero_le_one]
  rw [h1, EReal.coe_one]

private lemma ereal_tsum_int_eq_coe_ennreal (f : ℤ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑' n : ℤ, (f n : EReal)) = ((∑' n : ℤ, ((f n : EReal).toENNReal) : ENNReal) : EReal) := by
  let u : ℤ → ENNReal := fun n => (f n : EReal).toENNReal
  have hu_eq : ∀ n : ℤ, (f n : EReal) = (u n : EReal) := fun n =>
    (EReal.coe_toENNReal (EReal.coe_nonneg.mpr (hf n))).symm
  let φ : ENNReal →+ EReal := {
    toFun := (↑·)
    map_zero' := rfl
    map_add' := EReal.coe_ennreal_add
  }
  calc ∑' n : ℤ, (f n : EReal)
      = ∑' n : ℤ, φ (u n) := tsum_congr hu_eq
    _ = φ (∑' n : ℤ, u n) :=
        (Summable.map_tsum CompleteLattice.summable φ continuous_coe_ennreal_ereal).symm

/-- Exercise 1.3.21 (Absolute summability is a special case of absolute integrability) -/
theorem AbsolutelySummable.realAbsolutelyIntegrable_iff {a: ℤ → ℝ} : ∑' n, |a n|.toEReal < ⊤ ↔ RealAbsolutelyIntegrable (fun x ↦ a ⌊EuclideanSpace'.equiv_Real x⌋) := by
  -- [Exercise solution]
  let f : EuclideanSpace' 1 → ℝ := fun x ↦ a ⌊EuclideanSpace'.equiv_Real x⌋
  have hf_meas : RealMeasurable f := by
    let g : ℕ → EuclideanSpace' 1 → ℝ := fun N x =>
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, a n * (intIntervalSet n).indicator' x
    refine ⟨g, fun N => ?_, fun x => ?_⟩
    · let S := Finset.Icc (-(N : ℤ)) N
      let e : S ≃ Fin S.card := S.equivFin
      refine ⟨S.card, fun i => a (e.symm i).1, fun i => intIntervalSet (e.symm i).1,
        fun i => intIntervalSet_measurable _, ?_⟩
      funext x
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_coe_sort S (fun n => a n * (intIntervalSet n).indicator' x)]
      exact (Equiv.sum_comp e.symm (fun s : S => a s.1 * (intIntervalSet s.1).indicator' x)).symm
    · have h_ev : ∀ᶠ N in Filter.atTop, g N x = f x := by
        rw [Filter.eventually_atTop]
        refine ⟨⌊EuclideanSpace'.equiv_Real x⌋.natAbs, fun N hN => ?_⟩
        let n₀ := ⌊EuclideanSpace'.equiv_Real x⌋
        have hn₀_mem : n₀ ∈ Finset.Icc (-(N : ℤ)) N := by
          rw [Finset.mem_Icc]
          have h1 : (n₀.natAbs : ℤ) ≤ N := Int.ofNat_le.mpr hN
          have h2 : -((n₀.natAbs : ℤ)) ≤ n₀ ∧ n₀ ≤ n₀.natAbs := abs_le.mp (by simp)
          omega
        simp only [g]
        rw [Finset.sum_eq_single n₀]
        · rw [Set.indicator'_of_mem ((mem_intIntervalSet_iff n₀ x).mpr rfl), mul_one]
        · intro m _ hm
          have hnot : x ∉ intIntervalSet m := by
            rw [mem_intIntervalSet_iff]; exact Ne.symm hm
          rw [Set.indicator'_of_notMem hnot, mul_zero]
        · intro h_abs; exact absurd hn₀_mem h_abs
      exact tendsto_const_nhds.congr' (h_ev.mono fun _ h => h.symm)
  let s : ℕ → EuclideanSpace' 1 → EReal := fun N x =>
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (|a n|.toEReal) * EReal.indicator (intIntervalSet n) x
  have hs_simple : ∀ N, UnsignedSimpleFunction (s N) := fun N => by
    let S := Finset.Icc (-(N : ℤ)) N
    let e : S ≃ Fin S.card := S.equivFin
    refine ⟨S.card, fun i => |a (e.symm i).1|.toEReal, fun i => intIntervalSet (e.symm i).1,
      fun i => ⟨intIntervalSet_measurable _, EReal.coe_nonneg.mpr (abs_nonneg _)⟩, ?_⟩
    funext x
    simp only [s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_coe_sort S (fun n => |a n|.toEReal * EReal.indicator (intIntervalSet n) x)]
    exact (Equiv.sum_comp e.symm (fun s : S => |a s.1|.toEReal * EReal.indicator (intIntervalSet s.1) x)).symm
  have hs_integ : ∀ N, (hs_simple N).integ = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, |a n|.toEReal := fun N => by
    let S := Finset.Icc (-(N : ℤ)) N
    let e : S ≃ Fin S.card := S.equivFin
    have heq : s N = ∑ i : Fin S.card,
        ((|a (e.symm i).1|.toEReal) • EReal.indicator (intIntervalSet (e.symm i).1)) := by
      funext x
      simp only [s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_coe_sort S (fun n => |a n|.toEReal * EReal.indicator (intIntervalSet n) x)]
      exact (Equiv.sum_comp e.symm (fun s : S => |a s.1|.toEReal * EReal.indicator (intIntervalSet s.1) x)).symm
    rw [UnsignedSimpleFunction.integral_eq (hs_simple N)
      (fun i => intIntervalSet_measurable _) (fun i => EReal.coe_nonneg.mpr (abs_nonneg _)) heq]
    have h_term : ∀ i : Fin S.card,
        |a (e.symm i).1|.toEReal * Lebesgue_measure (intIntervalSet (e.symm i).1) =
        |a (e.symm i).1|.toEReal := fun i => by
      rw [intIntervalSet_measure, mul_one]
    simp_rw [h_term]
    rw [Equiv.sum_comp e.symm (fun s : S => |a s.1|.toEReal),
      Finset.sum_coe_sort S (fun n => |a n|.toEReal)]
  constructor
  · intro hsum
    refine ⟨hf_meas, ?_⟩
    have hf_abs_meas : UnsignedMeasurable (EReal.abs_fun f) := realMeasurable_abs hf_meas
    have h_horiz := LowerUnsignedLebesgueIntegral.eq_lim_horiz_trunc hf_abs_meas
    have h_le_sum : ∀ m : ℕ,
        LowerUnsignedLebesgueIntegral (EReal.abs_fun f * Real.toEReal ∘ (Metric.ball 0 m).indicator') ≤
        ∑' n : ℤ, |a n|.toEReal := fun m => by
      have hpt : ∀ x : EuclideanSpace' 1,
          (EReal.abs_fun f * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' 1) m).indicator') x ≤ s m x := fun x => by
        simp only [Pi.mul_apply, Function.comp_apply, EReal.abs_fun, f]
        by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace' 1) m
        · rw [Set.indicator'_of_mem hx, EReal.coe_one, mul_one, Real.norm_eq_abs]
          have hx_norm : |EuclideanSpace'.equiv_Real x| < m := by
            rw [Metric.mem_ball, dist_zero_right] at hx
            simpa [EuclideanSpace'.equiv_Real, PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs] using hx
          have hn_mem : ⌊EuclideanSpace'.equiv_Real x⌋ ∈ Finset.Icc (-(m : ℤ)) m := by
            rw [Finset.mem_Icc]
            have hlt := abs_lt.mp hx_norm
            constructor
            · exact Int.le_floor.mpr (by exact_mod_cast le_of_lt hlt.1)
            · exact le_of_lt (Int.floor_lt.mpr (by exact_mod_cast hlt.2))
          have hsm : s m x = |a ⌊EuclideanSpace'.equiv_Real x⌋|.toEReal := by
            simp only [s]
            rw [Finset.sum_eq_single ⌊EuclideanSpace'.equiv_Real x⌋]
            · rw [EReal.indicator_of_mem ((mem_intIntervalSet_iff _ x).mpr rfl), mul_one]
            · intro k _ hk
              have hnot : x ∉ intIntervalSet k := by
                rw [mem_intIntervalSet_iff]; exact Ne.symm hk
              rw [EReal.indicator_of_notMem hnot, mul_zero]
            · intro h_abs; exact absurd hn_mem h_abs
          rw [hsm]
        · rw [Set.indicator'_of_notMem hx, EReal.coe_zero, mul_zero]
          exact (hs_simple m).unsigned x
      have h_mono := LowerUnsignedLebesgueIntegral.mono
        (UnsignedMeasurable.mul_indicator_ball hf_abs_meas m)
        (hs_simple m).unsignedMeasurable (AlmostAlways.ofAlways hpt)
      rw [LowerUnsignedLebesgueIntegral.eq_simpleIntegral (hs_simple m), hs_integ m] at h_mono
      have h_fin_le_tsum : ∑ n ∈ Finset.Icc (-(m : ℤ)) m, |a n|.toEReal ≤ ∑' n : ℤ, |a n|.toEReal := by
        rw [ereal_tsum_int_eq_coe_ennreal (fun n => |a n|) (fun n => abs_nonneg _)]
        let u : ℤ → ENNReal := fun n => (|a n|.toEReal).toENNReal
        have hu_eq : ∀ n : ℤ, |a n|.toEReal = (u n : EReal) := fun n =>
          (EReal.coe_toENNReal (EReal.coe_nonneg.mpr (abs_nonneg _))).symm
        calc ∑ n ∈ Finset.Icc (-(m : ℤ)) m, |a n|.toEReal
            = ∑ n ∈ Finset.Icc (-(m : ℤ)) m, (u n : EReal) := Finset.sum_congr rfl fun n _ => hu_eq n
          _ = ((∑ n ∈ Finset.Icc (-(m : ℤ)) m, u n : ENNReal) : EReal) := by
              clear h_mono hpt; induction Finset.Icc (-(m : ℤ)) m using Finset.induction with
              | empty => simp
              | insert k t hkt ih => simp [Finset.sum_insert hkt, ih, EReal.coe_ennreal_add]
          _ ≤ ((∑' n : ℤ, u n : ENNReal) : EReal) :=
              EReal.coe_ennreal_le_coe_ennreal_iff.mpr (sum_le_tsum _)
      exact h_mono.trans h_fin_le_tsum
    have h_ul_le : UnsignedLebesgueIntegral (EReal.abs_fun f) ≤ ∑' n : ℤ, |a n|.toEReal :=
      le_of_tendsto h_horiz (Filter.Eventually.of_forall h_le_sum)
    exact lt_of_le_of_lt h_ul_le hsum
  · intro hf_ai
    have hf_abs_meas : UnsignedMeasurable (EReal.abs_fun f) := realMeasurable_abs hf_meas
    have h_partial_le : ∀ N : ℕ,
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N, |a n|.toEReal ≤ UnsignedLebesgueIntegral (EReal.abs_fun f) := by
      intro N
      have hpt : ∀ x : EuclideanSpace' 1, s N x ≤ EReal.abs_fun f x := fun x => by
        simp only [s, EReal.abs_fun, f, Real.norm_eq_abs]
        by_cases hn : ⌊EuclideanSpace'.equiv_Real x⌋ ∈ Finset.Icc (-(N : ℤ)) N
        · rw [Finset.sum_eq_single ⌊EuclideanSpace'.equiv_Real x⌋]
          · rw [EReal.indicator_of_mem ((mem_intIntervalSet_iff _ x).mpr rfl), mul_one]
          · intro k _ hk
            have hnot : x ∉ intIntervalSet k := by
              rw [mem_intIntervalSet_iff]; exact Ne.symm hk
            rw [EReal.indicator_of_notMem hnot, mul_zero]
          · intro h_abs; exact absurd hn h_abs
        · have hzero : ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
              |a n|.toEReal * EReal.indicator (intIntervalSet n) x = 0 := by
            apply Finset.sum_eq_zero
            intro k hk
            have hnot : x ∉ intIntervalSet k := by
              rw [mem_intIntervalSet_iff]
              intro heq
              exact hn (heq ▸ hk)
            rw [EReal.indicator_of_notMem hnot, mul_zero]
          rw [hzero]
          exact EReal.coe_nonneg.mpr (abs_nonneg _)
      have h_mono := LowerUnsignedLebesgueIntegral.mono (hs_simple N).unsignedMeasurable
        hf_abs_meas (AlmostAlways.ofAlways hpt)
      rw [LowerUnsignedLebesgueIntegral.eq_simpleIntegral (hs_simple N), hs_integ N] at h_mono
      exact h_mono
    rw [ereal_tsum_int_eq_coe_ennreal (fun n => |a n|) (fun n => abs_nonneg _)]
    let u : ℤ → ENNReal := fun n => (|a n|.toEReal).toENNReal
    have hu_eq : ∀ n : ℤ, |a n|.toEReal = (u n : EReal) := fun n =>
      (EReal.coe_toENNReal (EReal.coe_nonneg.mpr (abs_nonneg _))).symm
    have h_enn_le : ∑' n : ℤ, u n ≤ (UnsignedLebesgueIntegral (EReal.abs_fun f)).toENNReal := by
      rw [tsum_eq_iSup_sum]
      apply iSup_le
      intro F
      let N : ℕ := F.sup Int.natAbs
      have hF_sub : F ⊆ Finset.Icc (-(N : ℤ)) N := by
        intro k hk
        rw [Finset.mem_Icc]
        have hle : k.natAbs ≤ N := Finset.le_sup hk
        have h1 : (k.natAbs : ℤ) ≤ N := Int.ofNat_le.mpr hle
        have h2 : -((k.natAbs : ℤ)) ≤ k ∧ k ≤ k.natAbs := abs_le.mp (by simp)
        omega
      have h_sum_le : ∑ n ∈ F, u n ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, u n :=
        Finset.sum_le_sum_of_subset hF_sub
      have h_coe : ((∑ n ∈ Finset.Icc (-(N : ℤ)) N, u n : ENNReal) : EReal) ≤
          UnsignedLebesgueIntegral (EReal.abs_fun f) := by
        have h_eq_sum : ((∑ n ∈ Finset.Icc (-(N : ℤ)) N, u n : ENNReal) : EReal) =
            ∑ n ∈ Finset.Icc (-(N : ℤ)) N, |a n|.toEReal := by
          simp_rw [hu_eq]
          clear h_sum_le h_partial_le
          induction Finset.Icc (-(N : ℤ)) N using Finset.induction with
          | empty => simp
          | insert k t hkt ih => simp [Finset.sum_insert hkt, ih, EReal.coe_ennreal_add]
        rw [h_eq_sum]
        exact h_partial_le N
      have h_enn' : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, u n ≤
          (UnsignedLebesgueIntegral (EReal.abs_fun f)).toENNReal := by
        rw [← EReal.coe_toENNReal (UnsignedLebesgueIntegral.nonneg hf_abs_meas)] at h_coe
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mp h_coe
      exact h_sum_le.trans h_enn'
    have h_coe_le : ((∑' n : ℤ, u n : ENNReal) : EReal) ≤ UnsignedLebesgueIntegral (EReal.abs_fun f) := by
      calc ((∑' n : ℤ, u n : ENNReal) : EReal)
          ≤ ((UnsignedLebesgueIntegral (EReal.abs_fun f)).toENNReal : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.mpr h_enn_le
        _ = UnsignedLebesgueIntegral (EReal.abs_fun f) :=
            EReal.coe_toENNReal (UnsignedLebesgueIntegral.nonneg hf_abs_meas)
    exact lt_of_le_of_lt h_coe_le hf_ai.2

theorem AbsolutelySummable.complexAbsolutelyIntegrable_iff {a: ℤ → ℂ} : ∑' n, ‖a n‖.toEReal < ⊤ ↔ ComplexAbsolutelyIntegrable (fun x ↦ a ⌊EuclideanSpace'.equiv_Real x⌋) := by
  -- [Exercise solution]
  have h_re_fun : Complex.re_fun (fun x ↦ a ⌊EuclideanSpace'.equiv_Real x⌋) =
      fun x ↦ (a ⌊EuclideanSpace'.equiv_Real x⌋).re := rfl
  have h_im_fun : Complex.im_fun (fun x ↦ a ⌊EuclideanSpace'.equiv_Real x⌋) =
      fun x ↦ (a ⌊EuclideanSpace'.equiv_Real x⌋).im := rfl
  rw [ComplexAbsolutelyIntegrable.iff, h_re_fun, h_im_fun,
    ← AbsolutelySummable.realAbsolutelyIntegrable_iff (a := fun n => (a n).re),
    ← AbsolutelySummable.realAbsolutelyIntegrable_iff (a := fun n => (a n).im)]
  rw [ereal_tsum_int_eq_coe_ennreal (fun n => ‖a n‖) (fun n => norm_nonneg _),
    ereal_tsum_int_eq_coe_ennreal (fun n => |(a n).re|) (fun n => abs_nonneg _),
    ereal_tsum_int_eq_coe_ennreal (fun n => |(a n).im|) (fun n => abs_nonneg _)]
  simp only [← EReal.coe_ennreal_top, EReal.coe_ennreal_lt_coe_ennreal_iff]
  let u : ℤ → ENNReal := fun n => (‖a n‖.toEReal).toENNReal
  let ure : ℤ → ENNReal := fun n => (|(a n).re|.toEReal).toENNReal
  let uim : ℤ → ENNReal := fun n => (|(a n).im|.toEReal).toENNReal
  have hre_le : ∀ n, ure n ≤ u n := fun n => by
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
    rw [EReal.coe_toENNReal (EReal.coe_nonneg.mpr (abs_nonneg _)),
      EReal.coe_toENNReal (EReal.coe_nonneg.mpr (norm_nonneg _))]
    exact EReal.coe_le_coe_iff.mpr (Complex.abs_re_le_norm (a n))
  have him_le : ∀ n, uim n ≤ u n := fun n => by
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
    rw [EReal.coe_toENNReal (EReal.coe_nonneg.mpr (abs_nonneg _)),
      EReal.coe_toENNReal (EReal.coe_nonneg.mpr (norm_nonneg _))]
    exact EReal.coe_le_coe_iff.mpr (Complex.abs_im_le_norm (a n))
  have hnorm_le : ∀ n, u n ≤ ure n + uim n := fun n => by
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
    rw [EReal.coe_ennreal_add,
      EReal.coe_toENNReal (EReal.coe_nonneg.mpr (norm_nonneg _)),
      EReal.coe_toENNReal (EReal.coe_nonneg.mpr (abs_nonneg _)),
      EReal.coe_toENNReal (EReal.coe_nonneg.mpr (abs_nonneg _)),
      ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (by
      have h1 := Complex.norm_le_abs_re_add_abs_im (a n)
      exact h1)
  constructor
  · intro hu
    exact ⟨lt_of_le_of_lt (tsum_le_tsum hre_le) hu,
      lt_of_le_of_lt (tsum_le_tsum him_le) hu⟩
  · rintro ⟨hre, him⟩
    calc ∑' n, u n ≤ ∑' n, (ure n + uim n) := tsum_le_tsum hnorm_le
      _ = ∑' n, ure n + ∑' n, uim n := tsum_add
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hre, him⟩

def ComplexAbsolutelyIntegrableOn {d:ℕ} (f: EuclideanSpace' d → ℂ) (E: Set (EuclideanSpace' d)) : Prop := ComplexAbsolutelyIntegrable (f * Complex.indicator E)

noncomputable def ComplexAbsolutelyIntegrableOn.integ {d:ℕ} {f: EuclideanSpace' d → ℂ} {E: Set (EuclideanSpace' d)} (hf: ComplexAbsolutelyIntegrableOn f E) : ℂ :=
  ComplexAbsolutelyIntegrable.integ hf

private lemma complex_integ_congr {d:ℕ} {f g: EuclideanSpace' d → ℂ}
    (hf: ComplexAbsolutelyIntegrable f) (hg: ComplexAbsolutelyIntegrable g) (h: f = g) :
    hf.integ = hg.integ := by
  subst h; rfl

private lemma complexAIOn_restrict {d:ℕ} {f: EuclideanSpace' d → ℂ} {E F: Set (EuclideanSpace' d)}
    (hf: ComplexAbsolutelyIntegrableOn f E) (hF: LebesgueMeasurable F) :
    ComplexAbsolutelyIntegrableOn (f * Complex.indicator F) E := by
  have h_eq : (f * Complex.indicator F) * Complex.indicator E = (f * Complex.indicator E) * Complex.indicator F := by
    ring
  rw [ComplexAbsolutelyIntegrableOn, h_eq]
  have hF_meas : ComplexMeasurable (Complex.indicator F) :=
    ⟨fun _ => Complex.indicator F, fun _ => ComplexSimpleFunction.indicator hF, fun _ => tendsto_const_nhds⟩
  have h_meas : ComplexMeasurable ((f * Complex.indicator E) * Complex.indicator F) :=
    ComplexMeasurable.mul hf.1 hF_meas
  refine ⟨h_meas, ?_⟩
  have h_abs_meas : UnsignedMeasurable (EReal.abs_fun ((f * Complex.indicator E) * Complex.indicator F)) := by
    constructor
    · intro x; simp only [EReal.abs_fun]; exact EReal.coe_nonneg.mpr (norm_nonneg _)
    · obtain ⟨g, hg_simple, hg_conv⟩ := h_meas
      refine ⟨fun n => EReal.abs_fun (g n), fun n => (hg_simple n).abs, fun x => ?_⟩
      simp only [EReal.abs_fun]
      exact (continuous_coe_real_ereal.comp continuous_norm).continuousAt.tendsto.comp (hg_conv x)
  have h_le : ∀ x, EReal.abs_fun ((f * Complex.indicator E) * Complex.indicator F) x ≤
      EReal.abs_fun (f * Complex.indicator E) x := fun x => by
    simp only [EReal.abs_fun, Pi.mul_apply, norm_mul]
    apply EReal.coe_le_coe_iff.mpr
    by_cases hx : x ∈ F
    · simp [Complex.indicator, Real.complex_fun, Set.indicator'_of_mem hx]
    · simp [Complex.indicator, Real.complex_fun, Set.indicator'_of_notMem hx]
      positivity
  have h_mono := LowerUnsignedLebesgueIntegral.mono h_abs_meas hf.abs.1 (AlmostAlways.ofAlways h_le)
  exact lt_of_le_of_lt h_mono hf.2

private lemma complexAIOn_mono {d:ℕ} {f: EuclideanSpace' d → ℂ} {E F: Set (EuclideanSpace' d)}
    (hf: ComplexAbsolutelyIntegrableOn f E) (_: LebesgueMeasurable E) (hF: LebesgueMeasurable F)
    (hsub: F ⊆ E) : ComplexAbsolutelyIntegrableOn f F := by
  have h_eq : f * Complex.indicator F = (f * Complex.indicator F) * Complex.indicator E := by
    funext x
    simp only [Pi.mul_apply, Complex.indicator, Real.complex_fun]
    by_cases hx : x ∈ F
    · simp [Set.indicator'_of_mem hx, Set.indicator'_of_mem (hsub hx)]
    · simp [Set.indicator'_of_notMem hx]
  rw [ComplexAbsolutelyIntegrableOn, h_eq]
  exact complexAIOn_restrict hf hF

/-- Exercise 1.3.22 -/
theorem ComplexAbsolutelyIntegrableOn.glue {d:ℕ} {f: EuclideanSpace' d → ℂ} {E F: Set (EuclideanSpace' d)}
    (hE: LebesgueMeasurable E) (hF: LebesgueMeasurable F) (hdisj: Disjoint E F)
    (hf: ComplexAbsolutelyIntegrableOn f (E ∪ F)) :
    ∃ hE : ComplexAbsolutelyIntegrableOn f E, ∃ hF: ComplexAbsolutelyIntegrableOn f F, hf.integ = hE.integ + hF.integ := by
  -- [Exercise solution]
  have hEF : LebesgueMeasurable (E ∪ F) := LebesgueMeasurable.union hE hF
  have hfE : ComplexAbsolutelyIntegrableOn f E := complexAIOn_mono hf hEF hE Set.subset_union_left
  have hfF : ComplexAbsolutelyIntegrableOn f F := complexAIOn_mono hf hEF hF Set.subset_union_right
  refine ⟨hfE, hfF, ?_⟩
  have h_ind : Complex.indicator (E ∪ F) = Complex.indicator E + Complex.indicator F := by
    funext x
    simp only [Complex.indicator, Real.complex_fun, Pi.add_apply]
    by_cases hxE : x ∈ E <;> by_cases hxF : x ∈ F
    · exact absurd hxF (Set.disjoint_left.mp hdisj hxE)
    · rw [Set.indicator'_of_mem (show x ∈ E ∪ F from Or.inl hxE),
        Set.indicator'_of_mem hxE, Set.indicator'_of_notMem hxF]
      simp
    · rw [Set.indicator'_of_mem (show x ∈ E ∪ F from Or.inr hxF),
        Set.indicator'_of_notMem hxE, Set.indicator'_of_mem hxF]
      simp
    · have hnot : x ∉ E ∪ F := fun h => h.elim hxE hxF
      rw [Set.indicator'_of_notMem hnot, Set.indicator'_of_notMem hxE, Set.indicator'_of_notMem hxF]
      simp
  have h_fun_eq : f * Complex.indicator (E ∪ F) = (f * Complex.indicator E) + (f * Complex.indicator F) := by
    rw [h_ind, mul_add]
  have h_integ_eq : hf.integ = (hfE.add hfF).integ :=
    complex_integ_congr hf (hfE.add hfF) h_fun_eq
  rw [h_integ_eq, complex_integ_add_aux hfE hfF]
  rfl

lemma ComplexAbsolutelyIntegrableOn.restrict {d:ℕ} {f: EuclideanSpace' d → ℂ} {E F: Set (EuclideanSpace' d)} (hf: ComplexAbsolutelyIntegrableOn f E) (hF: LebesgueMeasurable F): ComplexAbsolutelyIntegrableOn (f * Complex.indicator F) E := by
  -- [Exercise solution]
  exact complexAIOn_restrict hf hF

lemma ComplexAbsolutelyIntegrableOn.mono {d:ℕ} {f: EuclideanSpace' d → ℂ} {E F: Set (EuclideanSpace' d)} (hf: ComplexAbsolutelyIntegrableOn f E) (hE: LebesgueMeasurable E) (hF: LebesgueMeasurable F) (hsub: F ⊆ E): ComplexAbsolutelyIntegrableOn f F := by
  -- [Exercise solution]
  exact complexAIOn_mono hf hE hF hsub

theorem ComplexAbsolutelyIntegrableOn.integ_restrict {d:ℕ} {f: EuclideanSpace' d → ℂ} {E F: Set (EuclideanSpace' d)} (hE: LebesgueMeasurable E) (hF: LebesgueMeasurable F) (hsub: F ⊆ E) (hf: ComplexAbsolutelyIntegrableOn f E) : (hf.mono hE hF hsub).integ = (hf.restrict hF).integ:= by
  -- [Exercise solution]
  have h_eq : f * Complex.indicator F = (f * Complex.indicator F) * Complex.indicator E := by
    funext x
    simp only [Pi.mul_apply, Complex.indicator, Real.complex_fun]
    by_cases hx : x ∈ F
    · simp [Set.indicator'_of_mem hx, Set.indicator'_of_mem (hsub hx)]
    · simp [Set.indicator'_of_notMem hx]
  exact complex_integ_congr (hf.mono hE hF hsub) (hf.restrict hF) h_eq

/-- Lemma 1.3.19 (Triangle inequality) -/

-- Helper: |∫f| ≤ ∫|f| for real absolutely integrable functions
lemma RealAbsolutelyIntegrable.abs_integ_le {d:ℕ} {f: EuclideanSpace' d → ℝ}
    (hf: RealAbsolutelyIntegrable f) : |hf.integ| ≤ hf.abs.integ := by
  simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ]
  have h_pos_nonneg := EReal.toReal_nonneg (UnsignedLebesgueIntegral.nonneg hf.pos.1)
  have h_neg_nonneg := EReal.toReal_nonneg (UnsignedLebesgueIntegral.nonneg hf.neg.1)
  -- |a - b| ≤ a + b when a, b ≥ 0
  have h_abs_ineq : |(UnsignedLebesgueIntegral (EReal.pos_fun f)).toReal -
                     (UnsignedLebesgueIntegral (EReal.neg_fun f)).toReal| ≤
                    (UnsignedLebesgueIntegral (EReal.pos_fun f)).toReal +
                    (UnsignedLebesgueIntegral (EReal.neg_fun f)).toReal := by
    rw [abs_le]; constructor <;> linarith
  -- pos_fun + neg_fun = abs_fun pointwise
  have h_eq_pointwise : ∀ x, EReal.pos_fun f x + EReal.neg_fun f x = EReal.abs_fun f x := fun x => by
    simp only [EReal.pos_fun, EReal.neg_fun, EReal.abs_fun, ← EReal.coe_add]
    congr 1; rw [max_zero_add_max_neg_zero_eq_abs_self, Real.norm_eq_abs]
  have h_sum : UnsignedLebesgueIntegral (EReal.pos_fun f) + UnsignedLebesgueIntegral (EReal.neg_fun f) =
               UnsignedLebesgueIntegral (EReal.abs_fun f) := by
    have h_eq_fun : EReal.pos_fun f + EReal.neg_fun f = EReal.abs_fun f := funext h_eq_pointwise
    rw [← h_eq_fun]; symm
    apply LowerUnsignedLebesgueIntegral.add hf.pos.1 hf.neg.1
    rw [h_eq_fun]; exact hf.abs.1
  have h_pos_ne_top := hf.pos.2.ne_top
  have h_neg_ne_top := hf.neg.2.ne_top
  have h_pos_ne_bot := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hf.pos.1))
  have h_neg_ne_bot := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hf.neg.1))
  calc |(UnsignedLebesgueIntegral (EReal.pos_fun f)).toReal -
        (UnsignedLebesgueIntegral (EReal.neg_fun f)).toReal|
      ≤ (UnsignedLebesgueIntegral (EReal.pos_fun f)).toReal +
        (UnsignedLebesgueIntegral (EReal.neg_fun f)).toReal := h_abs_ineq
    _ = (UnsignedLebesgueIntegral (EReal.pos_fun f) + UnsignedLebesgueIntegral (EReal.neg_fun f)).toReal := by
        rw [EReal.toReal_add h_pos_ne_top h_pos_ne_bot h_neg_ne_top h_neg_ne_bot]
    _ = (UnsignedLebesgueIntegral (EReal.abs_fun f)).toReal := by rw [h_sum]

-- Helper: ∫|Re(f)| ≤ ∫|f| for complex absolutely integrable functions
lemma ComplexAbsolutelyIntegrable.re_abs_integ_le {d:ℕ} {f: EuclideanSpace' d → ℂ}
    (hf: ComplexAbsolutelyIntegrable f) : hf.re.abs.integ ≤ hf.abs.integ := by
  simp only [UnsignedAbsolutelyIntegrable.integ]
  have h_le_pointwise : ∀ x, EReal.abs_fun (Complex.re_fun f) x ≤ EReal.abs_fun f x := fun x => by
    simp only [EReal.abs_fun, Complex.re_fun, EReal.coe_le_coe_iff, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm (f x)
  have h_mono := LowerUnsignedLebesgueIntegral.mono hf.re.abs.1 hf.abs.1 (AlmostAlways.ofAlways h_le_pointwise)
  have h_re_ne_bot := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hf.re.abs.1))
  exact EReal.toReal_le_toReal h_mono h_re_ne_bot hf.abs.2.ne_top

-- Key identity for pos/neg parts under addition
-- (f+g)⁺ + f⁻ + g⁻ = f⁺ + g⁺ + (f+g)⁻
lemma Real.pos_neg_add_identity (a b : ℝ) :
    max (a + b) 0 + max (-a) 0 + max (-b) 0 =
    max a 0 + max b 0 + max (-(a + b)) 0 := by
  rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
  · have hab : a + b ≤ 0 := add_nonpos ha hb
    rw [max_eq_right hab, max_eq_right ha, max_eq_right hb,
        max_eq_left (neg_nonneg.mpr ha), max_eq_left (neg_nonneg.mpr hb),
        max_eq_left (neg_nonneg.mpr hab)]
    ring
  · rcases le_or_gt (a + b) 0 with hab | hab
    · rw [max_eq_right hab, max_eq_right ha, max_eq_left (le_of_lt hb),
          max_eq_left (neg_nonneg.mpr ha), max_eq_right (neg_nonpos.mpr (le_of_lt hb)),
          max_eq_left (neg_nonneg.mpr hab)]
      ring
    · rw [max_eq_left (le_of_lt hab), max_eq_right ha, max_eq_left (le_of_lt hb),
          max_eq_left (neg_nonneg.mpr ha), max_eq_right (neg_nonpos.mpr (le_of_lt hb)),
          max_eq_right (neg_nonpos.mpr (le_of_lt hab))]
      ring
  · rcases le_or_gt (a + b) 0 with hab | hab
    · rw [max_eq_right hab, max_eq_left (le_of_lt ha), max_eq_right hb,
          max_eq_right (neg_nonpos.mpr (le_of_lt ha)), max_eq_left (neg_nonneg.mpr hb),
          max_eq_left (neg_nonneg.mpr hab)]
      ring
    · rw [max_eq_left (le_of_lt hab), max_eq_left (le_of_lt ha), max_eq_right hb,
          max_eq_right (neg_nonpos.mpr (le_of_lt ha)), max_eq_left (neg_nonneg.mpr hb),
          max_eq_right (neg_nonpos.mpr (le_of_lt hab))]
      ring
  · have hab : 0 < a + b := add_pos ha hb
    rw [max_eq_left (le_of_lt hab), max_eq_left (le_of_lt ha), max_eq_left (le_of_lt hb),
        max_eq_right (neg_nonpos.mpr (le_of_lt ha)), max_eq_right (neg_nonpos.mpr (le_of_lt hb)),
        max_eq_right (neg_nonpos.mpr (le_of_lt hab))]
    ring

lemma EReal.pos_neg_add_identity {X: Type*} (f g : X → ℝ) :
    EReal.pos_fun (f + g) + EReal.neg_fun f + EReal.neg_fun g =
    EReal.pos_fun f + EReal.pos_fun g + EReal.neg_fun (f + g) := by
  funext x
  simp only [EReal.pos_fun, EReal.neg_fun, Pi.add_apply]
  have h := Real.pos_neg_add_identity (f x) (g x)
  simp only [← EReal.coe_add, h]

-- Key lemmas about pos_fun and neg_fun under scaling
lemma EReal.pos_fun_smul_nonneg {X: Type*} (f: X → ℝ) (c: ℝ) (hc: 0 ≤ c) :
    EReal.pos_fun (c • f) = (c : EReal) • EReal.pos_fun f := by
  funext x
  simp only [EReal.pos_fun, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [← mul_zero c, (mul_max_of_nonneg (f x) 0 hc).symm, mul_zero]

lemma EReal.neg_fun_smul_nonneg {X: Type*} (f: X → ℝ) (c: ℝ) (hc: 0 ≤ c) :
    EReal.neg_fun (c • f) = (c : EReal) • EReal.neg_fun f := by
  funext x
  simp only [EReal.neg_fun, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [show -(c * f x) = c * (-f x) from by ring]
  rw [← mul_zero c, (mul_max_of_nonneg (-f x) 0 hc).symm, mul_zero]

lemma EReal.pos_fun_smul_neg {X: Type*} (f: X → ℝ) (c: ℝ) (hc: c < 0) :
    EReal.pos_fun (c • f) = ((-c) : EReal) • EReal.neg_fun f := by
  funext x
  simp only [EReal.pos_fun, EReal.neg_fun, Pi.smul_apply, smul_eq_mul]
  have hnc : 0 ≤ -c := neg_nonneg.mpr (le_of_lt hc)
  congr 1
  rw [show c * f x = (-c) * (-f x) from by ring]
  rw [← mul_zero (-c), (mul_max_of_nonneg (-f x) 0 hnc).symm, mul_zero]

lemma EReal.neg_fun_smul_neg {X: Type*} (f: X → ℝ) (c: ℝ) (hc: c < 0) :
    EReal.neg_fun (c • f) = ((-c) : EReal) • EReal.pos_fun f := by
  funext x
  simp only [EReal.pos_fun, EReal.neg_fun, Pi.smul_apply, smul_eq_mul]
  have hnc : 0 ≤ -c := neg_nonneg.mpr (le_of_lt hc)
  congr 1
  rw [show -(c * f x) = (-c) * f x from by ring]
  rw [← mul_zero (-c), (mul_max_of_nonneg (f x) 0 hnc).symm, mul_zero]

-- Helper: scalar multiplication linearity for real integral
lemma RealAbsolutelyIntegrable.integ_smul' {d:ℕ} {f: EuclideanSpace' d → ℝ}
    (hf: RealAbsolutelyIntegrable f) (c: ℝ) : (hf.smul c).integ = c * hf.integ := by
  simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ]
  by_cases hc : 0 ≤ c
  · -- Case c ≥ 0
    have h_pos : EReal.pos_fun (c • f) = (c : EReal) • EReal.pos_fun f := EReal.pos_fun_smul_nonneg f c hc
    have h_neg : EReal.neg_fun (c • f) = (c : EReal) • EReal.neg_fun f := EReal.neg_fun_smul_nonneg f c hc
    have h_pos_scale : UnsignedLebesgueIntegral (EReal.pos_fun (c • f)) = c * UnsignedLebesgueIntegral (EReal.pos_fun f) := by
      simp only [UnsignedLebesgueIntegral, h_pos]
      exact LowerUnsignedLebesgueIntegral.hom hf.pos.1 hc
    have h_neg_scale : UnsignedLebesgueIntegral (EReal.neg_fun (c • f)) = c * UnsignedLebesgueIntegral (EReal.neg_fun f) := by
      simp only [UnsignedLebesgueIntegral, h_neg]
      exact LowerUnsignedLebesgueIntegral.hom hf.neg.1 hc
    rw [h_pos_scale, h_neg_scale, EReal.toReal_mul, EReal.toReal_mul, EReal.toReal_coe]
    ring
  · -- Case c < 0
    push Not at hc
    have h_pos : EReal.pos_fun (c • f) = ((-c) : EReal) • EReal.neg_fun f := EReal.pos_fun_smul_neg f c hc
    have h_neg : EReal.neg_fun (c • f) = ((-c) : EReal) • EReal.pos_fun f := EReal.neg_fun_smul_neg f c hc
    have hnc : 0 ≤ -c := neg_nonneg.mpr (le_of_lt hc)
    have h_pos_scale : UnsignedLebesgueIntegral (EReal.pos_fun (c • f)) = (-c) * UnsignedLebesgueIntegral (EReal.neg_fun f) := by
      simp only [UnsignedLebesgueIntegral, h_pos]
      exact LowerUnsignedLebesgueIntegral.hom hf.neg.1 hnc
    have h_neg_scale : UnsignedLebesgueIntegral (EReal.neg_fun (c • f)) = (-c) * UnsignedLebesgueIntegral (EReal.pos_fun f) := by
      simp only [UnsignedLebesgueIntegral, h_neg]
      exact LowerUnsignedLebesgueIntegral.hom hf.pos.1 hnc
    rw [h_pos_scale, h_neg_scale]
    have : (-↑c : EReal) = ↑(-c) := rfl
    simp only [EReal.toReal_mul, this, EReal.toReal_coe]
    ring

-- Helper: addition linearity for real integral
lemma RealAbsolutelyIntegrable.integ_add' {d:ℕ} {f g: EuclideanSpace' d → ℝ}
    (hf: RealAbsolutelyIntegrable f) (hg: RealAbsolutelyIntegrable g) :
    (hf.add hg).integ = hf.integ + hg.integ := by
  simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ]

  have h_id := EReal.pos_neg_add_identity f g

  -- Measurability
  have hpos_fg := (hf.add hg).pos.1
  have hneg_fg := (hf.add hg).neg.1
  have hpos_f := hf.pos.1
  have hneg_f := hf.neg.1
  have hpos_g := hg.pos.1
  have hneg_g := hg.neg.1

  -- Finiteness: ne_top
  have hpos_fg_ne_top := (hf.add hg).pos.2.ne_top
  have hneg_fg_ne_top := (hf.add hg).neg.2.ne_top
  have hpos_f_ne_top := hf.pos.2.ne_top
  have hneg_f_ne_top := hf.neg.2.ne_top
  have hpos_g_ne_top := hg.pos.2.ne_top
  have hneg_g_ne_top := hg.neg.2.ne_top

  -- Nonnegativity → not bot
  have hpos_fg_ne_bot := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hpos_fg))
  have hneg_fg_ne_bot := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hneg_fg))
  have hpos_f_ne_bot := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hpos_f))
  have hneg_f_ne_bot := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hneg_f))
  have hpos_g_ne_bot := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hpos_g))
  have hneg_g_ne_bot := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hneg_g))

  simp only [UnsignedLebesgueIntegral] at *

  -- Apply integral additivity to the pointwise identity
  have h_lhs_add1 := LowerUnsignedLebesgueIntegral.add hpos_fg hneg_f
                       (UnsignedMeasurable.add hpos_fg hneg_f)
  have h_lhs_add2 := LowerUnsignedLebesgueIntegral.add
                       (UnsignedMeasurable.add hpos_fg hneg_f) hneg_g
                       (UnsignedMeasurable.add (UnsignedMeasurable.add hpos_fg hneg_f) hneg_g)
  have h_rhs_add1 := LowerUnsignedLebesgueIntegral.add hpos_f hpos_g
                       (UnsignedMeasurable.add hpos_f hpos_g)
  have h_rhs_add2 := LowerUnsignedLebesgueIntegral.add
                       (UnsignedMeasurable.add hpos_f hpos_g) hneg_fg
                       (UnsignedMeasurable.add (UnsignedMeasurable.add hpos_f hpos_g) hneg_fg)

  -- From the identity, integrals are equal
  have h_integ_eq : LowerUnsignedLebesgueIntegral (EReal.pos_fun (f + g)) +
                    LowerUnsignedLebesgueIntegral (EReal.neg_fun f) +
                    LowerUnsignedLebesgueIntegral (EReal.neg_fun g) =
                    LowerUnsignedLebesgueIntegral (EReal.pos_fun f) +
                    LowerUnsignedLebesgueIntegral (EReal.pos_fun g) +
                    LowerUnsignedLebesgueIntegral (EReal.neg_fun (f + g)) := by
    rw [← h_lhs_add1, ← h_lhs_add2, ← h_rhs_add1, ← h_rhs_add2, h_id]

  -- Convert to Real arithmetic
  have h1 : (LowerUnsignedLebesgueIntegral (EReal.pos_fun (f + g)) +
             LowerUnsignedLebesgueIntegral (EReal.neg_fun f) +
             LowerUnsignedLebesgueIntegral (EReal.neg_fun g)).toReal =
            (LowerUnsignedLebesgueIntegral (EReal.pos_fun f) +
             LowerUnsignedLebesgueIntegral (EReal.pos_fun g) +
             LowerUnsignedLebesgueIntegral (EReal.neg_fun (f + g))).toReal := by
    rw [h_integ_eq]

  -- Expand toReal_add using the finiteness conditions
  have hsum1_ne_top := EReal.add_ne_top hpos_fg_ne_top hneg_f_ne_top
  have hsum1_ne_bot := EReal.add_ne_bot_iff.mpr ⟨hpos_fg_ne_bot, hneg_f_ne_bot⟩
  have hsum2_ne_top := EReal.add_ne_top hpos_f_ne_top hpos_g_ne_top
  have hsum2_ne_bot := EReal.add_ne_bot_iff.mpr ⟨hpos_f_ne_bot, hpos_g_ne_bot⟩

  rw [EReal.toReal_add hsum1_ne_top hsum1_ne_bot hneg_g_ne_top hneg_g_ne_bot,
      EReal.toReal_add hpos_fg_ne_top hpos_fg_ne_bot hneg_f_ne_top hneg_f_ne_bot] at h1
  rw [EReal.toReal_add hsum2_ne_top hsum2_ne_bot hneg_fg_ne_top hneg_fg_ne_bot,
      EReal.toReal_add hpos_f_ne_top hpos_f_ne_bot hpos_g_ne_top hpos_g_ne_bot] at h1

  linarith

-- Helper: subtraction linearity for real integral
lemma RealAbsolutelyIntegrable.integ_sub' {d:ℕ} {f g: EuclideanSpace' d → ℝ}
    (hf: RealAbsolutelyIntegrable f) (hg: RealAbsolutelyIntegrable g) :
    (hf.sub hg).integ = hf.integ - hg.integ := by
  -- f - g = f + (-1) • g pointwise
  have heq : f - g = f + (-1 : ℝ) • g := by funext x; simp [sub_eq_add_neg]
  -- The integral depends only on function values
  have h_integ_eq : (hf.sub hg).integ = (hf.add (hg.smul (-1 : ℝ))).integ := by
    simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ, heq]
  rw [h_integ_eq, RealAbsolutelyIntegrable.integ_add' (hf := hf) (hg := hg.smul _),
      RealAbsolutelyIntegrable.integ_smul' (hf := hg)]
  ring

-- Helper: scalar multiplication linearity for complex integral
lemma ComplexAbsolutelyIntegrable.integ_smul {d:ℕ} {f: EuclideanSpace' d → ℂ}
    (hf: ComplexAbsolutelyIntegrable f) (c: ℂ) : (hf.smul c).integ = c * hf.integ := by
  -- Expand the definition of complex integral
  simp only [ComplexAbsolutelyIntegrable.integ]
  -- Goal: (hf.smul c).re.integ + I * (hf.smul c).im.integ =
  --       c * (hf.re.integ + I * hf.im.integ)

  -- The function equalities (pointwise)
  have h_re_fun : Complex.re_fun (c • f) = c.re • Complex.re_fun f - c.im • Complex.im_fun f := by
    funext x
    simp only [Complex.re_fun, Complex.im_fun, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.mul_re]
  have h_im_fun : Complex.im_fun (c • f) = c.re • Complex.im_fun f + c.im • Complex.re_fun f := by
    funext x
    simp only [Complex.re_fun, Complex.im_fun, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.mul_im]

  -- Build the decomposed integrability proofs
  have h_re_decomp : RealAbsolutelyIntegrable (c.re • Complex.re_fun f - c.im • Complex.im_fun f) :=
    (hf.re.smul c.re).sub (hf.im.smul c.im)
  have h_im_decomp : RealAbsolutelyIntegrable (c.re • Complex.im_fun f + c.im • Complex.re_fun f) :=
    (hf.im.smul c.re).add (hf.re.smul c.im)

  -- The integrals of (hf.smul c).re and the decomposed form are equal
  -- because they're integrability proofs for the same function
  have h_re_integ : (hf.smul c).re.integ = h_re_decomp.integ := by
    simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ, h_re_fun]
  have h_im_integ : (hf.smul c).im.integ = h_im_decomp.integ := by
    simp only [RealAbsolutelyIntegrable.integ, UnsignedAbsolutelyIntegrable.integ, h_im_fun]

  -- Use linearity of real integral for the decomposed forms
  have h_re_linear : h_re_decomp.integ = c.re * hf.re.integ - c.im * hf.im.integ := by
    rw [show h_re_decomp = (hf.re.smul c.re).sub (hf.im.smul c.im) from rfl]
    rw [RealAbsolutelyIntegrable.integ_sub' (hf := hf.re.smul c.re) (hg := hf.im.smul c.im),
        RealAbsolutelyIntegrable.integ_smul' (hf := hf.re),
        RealAbsolutelyIntegrable.integ_smul' (hf := hf.im)]
  have h_im_linear : h_im_decomp.integ = c.re * hf.im.integ + c.im * hf.re.integ := by
    rw [show h_im_decomp = (hf.im.smul c.re).add (hf.re.smul c.im) from rfl]
    rw [RealAbsolutelyIntegrable.integ_add' (hf := hf.im.smul c.re) (hg := hf.re.smul c.im),
        RealAbsolutelyIntegrable.integ_smul' (hf := hf.im),
        RealAbsolutelyIntegrable.integ_smul' (hf := hf.re)]

  rw [h_re_integ, h_im_integ, h_re_linear, h_im_linear]
  -- Need to simplify the imaginary part of (re_integ + I * im_integ)
  have h_integ_im : (↑hf.re.integ + Complex.I * ↑hf.im.integ : ℂ).im = hf.im.integ := by
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
               Complex.ofReal_im]; ring
  have h_integ_re : (↑hf.re.integ + Complex.I * ↑hf.im.integ : ℂ).re = hf.re.integ := by
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
               Complex.ofReal_im]; ring
  -- Now just complex algebra - compare re and im parts
  apply Complex.ext
  · -- Real parts
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
               Complex.ofReal_im, mul_zero, sub_zero, h_integ_im, h_integ_re]
    ring
  · -- Imaginary parts
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
               Complex.ofReal_im, mul_zero, zero_add, h_integ_im, h_integ_re]
    ring

-- Helper: |u*f| integral equals |f| integral when |u| = 1
lemma ComplexAbsolutelyIntegrable.abs_smul_unit {d:ℕ} {f: EuclideanSpace' d → ℂ}
    (hf: ComplexAbsolutelyIntegrable f) (c: ℂ) (hc: ‖c‖ = 1) :
    (hf.smul c).abs.integ = hf.abs.integ := by
  simp only [UnsignedAbsolutelyIntegrable.integ]
  congr 1; congr 1
  funext x
  simp only [EReal.abs_fun, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]

-- Helper: integ.re = re.integ for complex absolutely integrable functions
lemma ComplexAbsolutelyIntegrable.integ_re_eq_re_integ {d:ℕ} {f: EuclideanSpace' d → ℂ}
    (hf: ComplexAbsolutelyIntegrable f) : hf.integ.re = hf.re.integ := by
  simp only [ComplexAbsolutelyIntegrable.integ, Complex.add_re, Complex.mul_re,
             Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

-- Main theorem: ‖∫f‖ ≤ ∫|f| for complex absolutely integrable functions
theorem ComplexAbsolutelyIntegrable.abs_le {d:ℕ} {f: EuclideanSpace' d → ℂ}
    (hf: ComplexAbsolutelyIntegrable f) : ‖hf.integ‖ ≤ hf.abs.integ := by
  by_cases h : hf.integ = 0
  · -- Case: ∫f = 0
    simp [h, UnsignedAbsolutelyIntegrable.integ]
    exact EReal.toReal_nonneg (UnsignedLebesgueIntegral.nonneg hf.abs.1)
  · -- Case: ∫f ≠ 0, use rotation trick
    -- Let u = conj(∫f) / ‖∫f‖ (a unit complex number)
    let u : ℂ := starRingEnd ℂ (hf.integ) / ‖hf.integ‖
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
                 abs_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr h)
    -- Show u * ∫f = ‖∫f‖ (a real positive number)
    have h_mul : u * hf.integ = ‖hf.integ‖ := by
      simp only [u]
      rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      push_cast
      rw [sq, mul_div_assoc, div_self, mul_one]
      exact_mod_cast norm_ne_zero_iff.mpr h
    -- By linearity: ∫(u*f) = u * ∫f = ‖∫f‖
    have h_integ_smul : (hf.smul u).integ = u * hf.integ := hf.integ_smul u
    have h_integ_eq : (hf.smul u).integ = ‖hf.integ‖ := by rw [h_integ_smul, h_mul]
    -- So (∫(u*f)).re = ‖∫f‖ and equals (hf.smul u).re.integ
    have h_re : (hf.smul u).integ.re = ‖hf.integ‖ := by rw [h_integ_eq]; simp
    have h_re_integ : (hf.smul u).integ.re = (hf.smul u).re.integ := (hf.smul u).integ_re_eq_re_integ
    have h_norm_eq : (‖hf.integ‖ : ℝ) = (hf.smul u).re.integ := by rw [← h_re, h_re_integ]
    -- Chain of inequalities: ‖∫f‖ = ∫Re(u * f) ≤ ∫|Re(u * f)| ≤ ∫|u*f| = ∫|f|
    calc (‖hf.integ‖ : ℝ)
        = (hf.smul u).re.integ := h_norm_eq
      _ ≤ |(hf.smul u).re.integ| := le_abs_self _
      _ ≤ (hf.smul u).re.abs.integ := (hf.smul u).re.abs_integ_le
      _ ≤ (hf.smul u).abs.integ := (hf.smul u).re_abs_integ_le
      _ = hf.abs.integ := hf.abs_smul_unit u hu_norm
