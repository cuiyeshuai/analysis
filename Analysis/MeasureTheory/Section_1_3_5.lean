import Analysis.MeasureTheory.Section_1_3_4
import Mathlib.Topology.UrysohnsLemma

/-!
# Introduction to Measure Theory, Section 1.3.5: Littlewood's three principles

A companion to (the introduction to) Section 1.3.5 of the book "An introduction to Measure Theory".

-/

/-- Helper: extract a simple function approximation from the sSup definition of the unsigned integral.
  Given an unsigned absolutely integrable f and ε > 0, there exists a simple g ≤ f pointwise
  whose integral is within ε of the integral of f. -/
private lemma unsigned_approx_from_sup {d:ℕ} {f: EuclideanSpace' d → EReal}
    (hf : UnsignedAbsolutelyIntegrable f) (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : EuclideanSpace' d → EReal) (hg : UnsignedSimpleFunction g),
      (∀ x, g x ≤ f x) ∧
      UnsignedLebesgueIntegral f ≤ hg.integ + ε := by
  set L := UnsignedLebesgueIntegral f with hL_def
  have hL_lt_top : L < ⊤ := hf.2
  have hL_ne_top : L ≠ ⊤ := ne_of_lt hL_lt_top
  have hL_nonneg : (0 : EReal) ≤ L := UnsignedLebesgueIntegral.nonneg hf.1
  have hL_ne_bot : L ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hL_nonneg)
  -- L - ε < L (since ε > 0 and L is finite)
  have hε_ne_bot : (ε : EReal) ≠ ⊥ := EReal.coe_ne_bot ε
  have hε_ne_top : (ε : EReal) ≠ ⊤ := EReal.coe_ne_top ε
  have hL_sub_lt : L - (ε : EReal) < L := by
    rw [EReal.sub_lt_iff (Or.inl hε_ne_bot) (Or.inl hε_ne_top)]
    calc L = 0 + L := (zero_add L).symm
      _ < (ε : EReal) + L := EReal.add_lt_add_of_lt_of_le
          (EReal.coe_pos.mpr hε) le_rfl hL_ne_bot hL_ne_top
      _ = L + (ε : EReal) := add_comm _ _
  -- Extract R from the sSup definition with R > L - ε
  -- L = sSup S by definition (after unfolding)
  have hR_exists : ∃ R ∈ { R : EReal | ∃ g : EuclideanSpace' d → EReal,
      ∃ hg : UnsignedSimpleFunction g, ∀ x, g x ≤ f x ∧ R = hg.integ },
      L - (ε : EReal) < R := by
    by_contra h_all
    push Not at h_all
    have h_le : L ≤ L - (ε : EReal) := by
      conv_lhs => rw [hL_def, UnsignedLebesgueIntegral, LowerUnsignedLebesgueIntegral]
      exact sSup_le fun R hR => h_all R hR
    exact absurd h_le (not_le.mpr hL_sub_lt)
  obtain ⟨R, hR_mem, hR_gt⟩ := hR_exists
  obtain ⟨g, hg, hcond⟩ := hR_mem
  have hg_le : ∀ x, g x ≤ f x := fun x => (hcond x).1
  have hR_eq : R = hg.integ := (hcond (0 : EuclideanSpace' d)).2
  refine ⟨g, hg, hg_le, ?_⟩
  rw [hR_eq] at hR_gt
  exact le_of_lt ((EReal.sub_lt_iff (Or.inl hε_ne_bot)
      (Or.inl hε_ne_top)).mp hR_gt)

/-- Helper: convert an unsigned simple function with finite values to a real simple function. -/
private lemma UnsignedSimpleFunction.toRealSimple {d:ℕ} {g: EuclideanSpace' d → EReal}
    (hg: UnsignedSimpleFunction g) (hfin: ∀ x, g x ≠ ⊤) :
    ∃ (h : EuclideanSpace' d → ℝ), RealSimpleFunction h ∧
      (∀ x, 0 ≤ h x) ∧ (∀ x, (h x : EReal) = g x) := by
  -- Unpack: g = ∑ i, c_i • indicator(E_i) with c_i ≥ 0, E_i measurable
  obtain ⟨k, c, E, hcond, heq⟩ := hg
  -- Define h = ∑ i, c_i.toReal • indicator'(E_i) as a real function
  set c' : Fin k → ℝ := fun i => (c i).toReal with hc'_def
  set h : EuclideanSpace' d → ℝ := fun x => ∑ i, c' i * (E i).indicator' x with hh_def
  refine ⟨h, ?_, ?_, ?_⟩
  · -- RealSimpleFunction h
    exact ⟨k, c', E, fun i => (hcond i).1, by ext x; simp [hh_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]⟩
  · -- h x ≥ 0 for all x
    intro x; simp only [hh_def]
    apply Finset.sum_nonneg; intro i _
    apply mul_nonneg
    · -- c'_i ≥ 0
      simp only [hc'_def]
      exact EReal.toReal_nonneg (hcond i).2
    · -- indicator' ≥ 0
      by_cases hx : x ∈ E i
      · simp [Set.indicator'_of_mem hx]
      · simp [Set.indicator'_of_notMem hx]
  · -- (h x : EReal) = g x
    intro x
    simp only [hh_def, heq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    -- Show term-by-term that the real sum cast to EReal = the EReal sum
    -- First, prove the casting lemma for sums
    have hcoe_sum : ∀ (n : ℕ) (a : Fin n → ℝ),
        (↑(∑ i, a i) : EReal) = ∑ i, (↑(a i) : EReal) := by
      intro n a; induction n with
      | zero => simp [Finset.univ_eq_empty]
      | succ m ih =>
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, EReal.coe_add]
        congr 1; exact ih (fun i => a i.castSucc)
    rw [hcoe_sum]
    congr 1; ext i
    -- Need: (c'_i * indicator'(E_i)(x) : EReal) = c_i * EReal.indicator(E_i)(x)
    by_cases hx : x ∈ E i
    · -- x ∈ E i: both sides equal c_i (resp. c_i.toReal cast)
      simp only [hc'_def, Set.indicator', Set.indicator_of_mem hx, mul_one,
        EReal.indicator, Real.EReal_fun]
      -- Goal: ((c i).toReal : EReal) = c i
      have hci_ne_bot : c i ≠ ⊥ :=
        ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hcond i).2)
      have hci_ne_top : c i ≠ ⊤ := by
        intro hci_top
        apply hfin x
        rw [heq]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply eq_top_iff.mpr
        have htop : c i * EReal.indicator (E i) x = ⊤ := by
          simp [hci_top, EReal.indicator, Real.EReal_fun, Set.indicator', Set.indicator_of_mem hx]
        calc ⊤ = c i * EReal.indicator (E i) x := htop.symm
          _ ≤ ∑ j, c j * EReal.indicator (E j) x :=
            Finset.single_le_sum (f := fun j => c j * EReal.indicator (E j) x)
              (fun j _ => mul_nonneg (hcond j).2 (by
                simp only [EReal.indicator, Real.EReal_fun]
                by_cases hxj : x ∈ E j
                · simp [Set.indicator'_of_mem hxj]
                · simp [Set.indicator'_of_notMem hxj])) (Finset.mem_univ i)
      rw [show (1 : ℝ).toEReal = (1 : EReal) from rfl, mul_one]
      exact EReal.coe_toReal hci_ne_top hci_ne_bot
    · -- x ∉ E i: both sides are 0
      simp only [Set.indicator'_of_notMem hx, mul_zero, EReal.coe_zero,
        EReal.indicator, Real.EReal_fun, MulZeroClass.mul_zero]

/-- Theorem 1.3.20(i) Approximation of $L^1$ functions by simple functions (real case) -/
theorem RealAbsolutelyIntegrable.approx_by_simple {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf : RealAbsolutelyIntegrable f)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (g : EuclideanSpace' d → ℝ), RealSimpleFunction g ∧ RealAbsolutelyIntegrable g ∧
    PreL1.norm (f - g) ≤ ε := by
  -- Step 1: Get approximations for positive and negative parts
  have hε2 : 0 < ε / 2 := half_pos hε
  have hf_pos := hf.pos  -- UnsignedAbsolutelyIntegrable (EReal.pos_fun f)
  have hf_neg := hf.neg  -- UnsignedAbsolutelyIntegrable (EReal.neg_fun f)
  obtain ⟨g_pos, hg_pos, hg_pos_le, hg_pos_bound⟩ := unsigned_approx_from_sup hf_pos (ε / 2) hε2
  obtain ⟨g_neg, hg_neg, hg_neg_le, hg_neg_bound⟩ := unsigned_approx_from_sup hf_neg (ε / 2) hε2
  -- Step 2: Convert to real simple functions
  have hg_pos_fin : ∀ x, g_pos x ≠ ⊤ := fun x =>
    ne_of_lt (lt_of_le_of_lt (hg_pos_le x) (by
      simp only [EReal.pos_fun]; exact EReal.coe_lt_top _))
  have hg_neg_fin : ∀ x, g_neg x ≠ ⊤ := fun x =>
    ne_of_lt (lt_of_le_of_lt (hg_neg_le x) (by
      simp only [EReal.neg_fun]; exact EReal.coe_lt_top _))
  obtain ⟨h_pos, hh_pos_simple, hh_pos_nonneg, hh_pos_eq⟩ :=
    UnsignedSimpleFunction.toRealSimple hg_pos hg_pos_fin
  obtain ⟨h_neg, hh_neg_simple, hh_neg_nonneg, hh_neg_eq⟩ :=
    UnsignedSimpleFunction.toRealSimple hg_neg hg_neg_fin
  -- Step 3: Define g = h_pos - h_neg
  set g : EuclideanSpace' d → ℝ := h_pos - h_neg with hg_def
  have hg_simple : RealSimpleFunction g := by
    rw [show g = h_pos + (-1 : ℝ) • h_neg from by ext x; simp [hg_def, sub_eq_add_neg]]
    exact RealSimpleFunction.add hh_pos_simple (RealSimpleFunction.smul hh_neg_simple (-1))
  -- Step 4: Show h_pos and h_neg are absolutely integrable
  have habs_fun_eq_pos : EReal.abs_fun h_pos = g_pos := by
    ext x; simp only [EReal.abs_fun, Real.norm_eq_abs, abs_of_nonneg (hh_pos_nonneg x)]
    exact hh_pos_eq x
  have habs_fun_eq_neg : EReal.abs_fun h_neg = g_neg := by
    ext x; simp only [EReal.abs_fun, Real.norm_eq_abs, abs_of_nonneg (hh_neg_nonneg x)]
    exact hh_neg_eq x
  have hh_pos_ai : RealAbsolutelyIntegrable h_pos := by
    constructor
    · exact ⟨fun _ => h_pos, fun _ => hh_pos_simple, fun _ => tendsto_const_nhds⟩
    · rw [UnsignedLebesgueIntegral, habs_fun_eq_pos,
          LowerUnsignedLebesgueIntegral.eq_simpleIntegral hg_pos]
      calc hg_pos.integ ≤ UnsignedLebesgueIntegral (EReal.pos_fun f) := by
            rw [UnsignedLebesgueIntegral, LowerUnsignedLebesgueIntegral]
            exact le_sSup ⟨g_pos, hg_pos, fun x => ⟨hg_pos_le x, rfl⟩⟩
        _ < ⊤ := hf_pos.2
  have hh_neg_ai : RealAbsolutelyIntegrable h_neg := by
    constructor
    · exact ⟨fun _ => h_neg, fun _ => hh_neg_simple, fun _ => tendsto_const_nhds⟩
    · rw [UnsignedLebesgueIntegral, habs_fun_eq_neg,
          LowerUnsignedLebesgueIntegral.eq_simpleIntegral hg_neg]
      calc hg_neg.integ ≤ UnsignedLebesgueIntegral (EReal.neg_fun f) := by
            rw [UnsignedLebesgueIntegral, LowerUnsignedLebesgueIntegral]
            exact le_sSup ⟨g_neg, hg_neg, fun x => ⟨hg_neg_le x, rfl⟩⟩
        _ < ⊤ := hf_neg.2
  have hg_ai : RealAbsolutelyIntegrable g := by
    rw [hg_def]; exact RealAbsolutelyIntegrable.sub hh_pos_ai hh_neg_ai
  -- Step 5: Show the norm bound PreL1.norm (f - g) ≤ ε
  refine ⟨g, hg_simple, hg_ai, ?_⟩
  show UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) ≤ (ε : EReal)
  -- Auxiliary: h_pos, h_neg bounded by max(f,0), max(-f,0)
  have h_pos_le : ∀ x, h_pos x ≤ max (f x) 0 := fun x =>
    EReal.coe_le_coe_iff.mp (le_trans (le_of_eq (hh_pos_eq x)) (hg_pos_le x))
  have h_neg_le : ∀ x, h_neg x ≤ max (-(f x)) 0 := fun x =>
    EReal.coe_le_coe_iff.mp (le_trans (le_of_eq (hh_neg_eq x)) (hg_neg_le x))
  -- Pointwise bound: ‖(f - g) x‖ + h_pos x + h_neg x ≤ ‖f x‖
  have h_pw : ∀ x, ‖(f - g) x‖ + h_pos x + h_neg x ≤ ‖f x‖ := by
    intro x
    simp only [hg_def, Pi.sub_apply, Real.norm_eq_abs]
    rcases le_or_gt 0 (f x) with hfx | hfx
    · -- f x ≥ 0: max(-f x, 0) = 0, so h_neg x = 0
      have hb0 : h_neg x = 0 :=
        le_antisymm (by linarith [h_neg_le x, max_eq_right (neg_nonpos.mpr hfx)])
          (hh_neg_nonneg x)
      have ha_le_fx : h_pos x ≤ f x := by
        have := h_pos_le x; rwa [max_eq_left hfx] at this
      rw [hb0]; simp only [sub_zero, add_zero]
      rw [abs_of_nonneg hfx, abs_of_nonneg (sub_nonneg.mpr ha_le_fx)]
      linarith
    · -- f x < 0: max(f x, 0) = 0, so h_pos x = 0
      have ha0 : h_pos x = 0 :=
        le_antisymm (by linarith [h_pos_le x, max_eq_right (le_of_lt hfx)])
          (hh_pos_nonneg x)
      have hb_le_neg : h_neg x ≤ -(f x) := by
        have := h_neg_le x; rwa [max_eq_left (neg_nonneg.mpr (le_of_lt hfx))] at this
      rw [ha0]; simp only [zero_sub, add_zero]
      rw [abs_of_neg hfx, show f x - -h_neg x = f x + h_neg x from by ring,
          abs_of_nonpos (by linarith)]
      linarith
  -- Convert to EReal: abs_fun(f-g)(x) + (g_pos + g_neg)(x) ≤ abs_fun(f)(x)
  have h_pw_e : ∀ x, (EReal.abs_fun (f - g) + (g_pos + g_neg)) x ≤ EReal.abs_fun f x := by
    intro x
    simp only [Pi.add_apply, EReal.abs_fun]
    rw [← hh_pos_eq x, ← hh_neg_eq x, ← EReal.coe_add, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (by linarith [h_pw x])
  -- Measurability
  have hm_gp : UnsignedMeasurable g_pos := hg_pos.unsignedMeasurable
  have hm_gn : UnsignedMeasurable g_neg := hg_neg.unsignedMeasurable
  have hm_gp_gn : UnsignedMeasurable (g_pos + g_neg) := hm_gp.add hm_gn
  have hm_abs_fg : UnsignedMeasurable (EReal.abs_fun (f - g)) :=
    (RealAbsolutelyIntegrable.abs _ (hf.sub hg_ai)).1
  have hm_abs_f : UnsignedMeasurable (EReal.abs_fun f) :=
    (RealAbsolutelyIntegrable.abs _ hf).1
  have hm_sum : UnsignedMeasurable (EReal.abs_fun (f - g) + (g_pos + g_neg)) :=
    hm_abs_fg.add hm_gp_gn
  -- Monotonicity: ∫(abs_fun(f-g) + (g_pos + g_neg)) ≤ ∫(abs_fun f)
  have h_mono : UnsignedLebesgueIntegral (EReal.abs_fun (f - g) + (g_pos + g_neg)) ≤
      UnsignedLebesgueIntegral (EReal.abs_fun f) :=
    LowerUnsignedLebesgueIntegral.mono hm_sum hm_abs_f (AlmostAlways.ofAlways h_pw_e)
  -- Additivity: ∫(abs_fun(f-g) + (g_pos + g_neg)) = ∫abs_fun(f-g) + ∫(g_pos + g_neg)
  have h_add_lhs : UnsignedLebesgueIntegral (EReal.abs_fun (f - g) + (g_pos + g_neg)) =
      UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) +
      UnsignedLebesgueIntegral (g_pos + g_neg) :=
    LowerUnsignedLebesgueIntegral.add hm_abs_fg hm_gp_gn hm_sum
  -- ∫(g_pos + g_neg) = ∫g_pos + ∫g_neg
  have h_add_gp_gn : UnsignedLebesgueIntegral (g_pos + g_neg) =
      UnsignedLebesgueIntegral g_pos + UnsignedLebesgueIntegral g_neg :=
    LowerUnsignedLebesgueIntegral.add hm_gp hm_gn hm_gp_gn
  -- Simple integrals
  have h_gp_integ : UnsignedLebesgueIntegral g_pos = hg_pos.integ :=
    LowerUnsignedLebesgueIntegral.eq_simpleIntegral hg_pos
  have h_gn_integ : UnsignedLebesgueIntegral g_neg = hg_neg.integ :=
    LowerUnsignedLebesgueIntegral.eq_simpleIntegral hg_neg
  -- abs_fun f = pos_fun f + neg_fun f
  have h_abs_eq : EReal.abs_fun f = EReal.pos_fun f + EReal.neg_fun f := by
    ext x; simp only [EReal.abs_fun, EReal.pos_fun, EReal.neg_fun, Pi.add_apply,
      Real.norm_eq_abs]
    rw [show (↑|f x| : EReal) = ↑(max (f x) 0 + max (-(f x)) 0) from by
      congr 1; rcases le_or_gt 0 (f x) with hfx | hfx
      · simp [max_eq_left hfx, max_eq_right (neg_nonpos.mpr hfx), abs_of_nonneg hfx]
      · simp [max_eq_right (le_of_lt hfx), max_eq_left (neg_nonneg.mpr (le_of_lt hfx)),
              abs_of_neg hfx]]
    exact EReal.coe_add _ _
  have h_abs_add : UnsignedLebesgueIntegral (EReal.abs_fun f) =
      UnsignedLebesgueIntegral (EReal.pos_fun f) +
      UnsignedLebesgueIntegral (EReal.neg_fun f) := by
    rw [h_abs_eq]
    exact LowerUnsignedLebesgueIntegral.add hf_pos.1 hf_neg.1
      (by rw [← h_abs_eq]; exact hm_abs_f)
  -- Set C = ∫(g_pos + g_neg) = hg_pos.integ + hg_neg.integ
  set C := UnsignedLebesgueIntegral (g_pos + g_neg) with hC_def
  have hC_eq : C = hg_pos.integ + hg_neg.integ := by
    have := h_add_gp_gn; rw [h_gp_integ, h_gn_integ] at this; exact this
  have hC_lt_top : C < ⊤ := by
    rw [hC_eq]
    calc hg_pos.integ + hg_neg.integ
        ≤ UnsignedLebesgueIntegral (EReal.pos_fun f) +
          UnsignedLebesgueIntegral (EReal.neg_fun f) :=
          add_le_add
            (by rw [UnsignedLebesgueIntegral, LowerUnsignedLebesgueIntegral]
                exact le_sSup ⟨g_pos, hg_pos, fun x => ⟨hg_pos_le x, rfl⟩⟩)
            (by rw [UnsignedLebesgueIntegral, LowerUnsignedLebesgueIntegral]
                exact le_sSup ⟨g_neg, hg_neg, fun x => ⟨hg_neg_le x, rfl⟩⟩)
      _ = UnsignedLebesgueIntegral (EReal.abs_fun f) := h_abs_add.symm
      _ < ⊤ := hf.2
  have hC_ne_top : C ≠ ⊤ := ne_of_lt hC_lt_top
  have hC_nonneg : (0 : EReal) ≤ C := UnsignedLebesgueIntegral.nonneg hm_gp_gn
  have hC_ne_bot : C ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hC_nonneg)
  -- Upper bound: ∫|f| ≤ C + ε
  have h_upper : UnsignedLebesgueIntegral (EReal.abs_fun f) ≤ C + (ε : EReal) := by
    rw [h_abs_add, hC_eq]
    calc UnsignedLebesgueIntegral (EReal.pos_fun f) +
          UnsignedLebesgueIntegral (EReal.neg_fun f)
        ≤ (hg_pos.integ + (ε / 2 : ℝ)) + (hg_neg.integ + (ε / 2 : ℝ)) :=
          add_le_add hg_pos_bound hg_neg_bound
      _ = hg_pos.integ + hg_neg.integ + (ε : EReal) := by
          rw [show (ε : EReal) = (↑(ε / 2) : EReal) + (↑(ε / 2) : EReal) from by
            rw [← EReal.coe_add]; congr 1; linarith]
          abel
  -- Lower bound from monotonicity + additivity
  have h_lower : UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) + C ≤
      UnsignedLebesgueIntegral (EReal.abs_fun f) := by
    calc UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) + C
        ≤ UnsignedLebesgueIntegral (EReal.abs_fun (f - g) + (g_pos + g_neg)) := by
          rw [h_add_lhs]
      _ ≤ UnsignedLebesgueIntegral (EReal.abs_fun f) := h_mono
  -- Combine and cancel C
  have h_combined : UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) + C ≤ C + (ε : EReal) :=
    le_trans h_lower h_upper
  have hC_real : C = (C.toReal : EReal) := (EReal.coe_toReal hC_ne_top hC_ne_bot).symm
  rw [hC_real] at h_combined
  rw [add_comm (↑C.toReal : EReal) (↑ε : EReal)] at h_combined
  exact (EReal.addLECancellable_coe C.toReal).add_le_add_iff_right.mp h_combined

/-- Theorem 1.3.20(i) Approximation of $L^1$ functions by simple functions (complex case) -/
theorem ComplexAbsolutelyIntegrable.approx_by_simple {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf : ComplexAbsolutelyIntegrable f)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (g : EuclideanSpace' d → ℂ), ComplexSimpleFunction g ∧ ComplexAbsolutelyIntegrable g ∧
    PreL1.norm (f - g) ≤ ε := by
  -- Approximate real and imaginary parts within ε/2
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨g_re, hg_re_simple, hg_re_ai, hg_re_norm⟩ :=
    (ComplexAbsolutelyIntegrable.re f hf).approx_by_simple (ε / 2) hε2
  obtain ⟨g_im, hg_im_simple, hg_im_ai, hg_im_norm⟩ :=
    (ComplexAbsolutelyIntegrable.im f hf).approx_by_simple (ε / 2) hε2
  -- Construct complex approximation g = ↑g_re + I • ↑g_im
  set g : EuclideanSpace' d → ℂ :=
    Real.complex_fun g_re + Complex.I • Real.complex_fun g_im with hg_def
  have hg_re_eq : Complex.re_fun g = g_re := by
    ext x; simp only [Complex.re_fun, hg_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Real.complex_fun, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  have hg_im_eq : Complex.im_fun g = g_im := by
    ext x; simp only [Complex.im_fun, hg_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Real.complex_fun, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring
  have hg_simple : ComplexSimpleFunction g :=
    ComplexSimpleFunction.add
      (RealSimpleFunction.toComplex g_re hg_re_simple)
      (ComplexSimpleFunction.smul (RealSimpleFunction.toComplex g_im hg_im_simple) Complex.I)
  have hg_ai : ComplexAbsolutelyIntegrable g := by
    apply (ComplexAbsolutelyIntegrable.iff g).mpr
    exact ⟨hg_re_eq ▸ hg_re_ai, hg_im_eq ▸ hg_im_ai⟩
  refine ⟨g, hg_simple, hg_ai, ?_⟩
  -- Norm bound: PreL1.norm (f - g) ≤ ε
  show UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) ≤ (ε : EReal)
  -- Re/Im of f - g
  have hfg_re : Complex.re_fun (f - g) = Complex.re_fun f - g_re := by
    ext x; simp only [Complex.re_fun, hg_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Real.complex_fun, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  have hfg_im : Complex.im_fun (f - g) = Complex.im_fun f - g_im := by
    ext x; simp only [Complex.im_fun, hg_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Real.complex_fun, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring
  -- Pointwise: |f-g| ≤ |Re(f-g)| + |Im(f-g)|
  have h_bound : ∀ x, EReal.abs_fun (f - g) x ≤
      (EReal.abs_fun (Complex.re_fun (f - g)) + EReal.abs_fun (Complex.im_fun (f - g))) x :=
    fun x => by
      simp only [EReal.abs_fun, Complex.re_fun, Complex.im_fun, Pi.add_apply]
      rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (by
        calc ‖(f - g) x‖ ≤ |((f - g) x).re| + |((f - g) x).im| :=
            Complex.norm_le_abs_re_add_abs_im _
          _ = ‖((f - g) x).re‖ + ‖((f - g) x).im‖ := by rw [Real.norm_eq_abs, Real.norm_eq_abs])
  -- Measurability
  have hfg_ai := hf.sub hg_ai
  have hfg_re_ai := ComplexAbsolutelyIntegrable.re (f - g) hfg_ai
  have hfg_im_ai := ComplexAbsolutelyIntegrable.im (f - g) hfg_ai
  -- Monotonicity: ∫|f-g| ≤ ∫(|Re(f-g)| + |Im(f-g)|)
  have h_mono : UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) ≤
      UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun (f - g)) +
                                EReal.abs_fun (Complex.im_fun (f - g))) :=
    LowerUnsignedLebesgueIntegral.mono hfg_ai.abs.1
      (hfg_re_ai.abs.1.add hfg_im_ai.abs.1) (AlmostAlways.ofAlways h_bound)
  -- Additivity: ∫(|Re(f-g)| + |Im(f-g)|) = ∫|Re(f-g)| + ∫|Im(f-g)|
  have h_add : UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun (f - g)) +
      EReal.abs_fun (Complex.im_fun (f - g))) =
      UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun (f - g))) +
      UnsignedLebesgueIntegral (EReal.abs_fun (Complex.im_fun (f - g))) :=
    LowerUnsignedLebesgueIntegral.add hfg_re_ai.abs.1 hfg_im_ai.abs.1
      (hfg_re_ai.abs.1.add hfg_im_ai.abs.1)
  rw [h_add] at h_mono
  -- Rewrite using hfg_re, hfg_im to connect to PreL1.norm
  rw [show EReal.abs_fun (Complex.re_fun (f - g)) =
        EReal.abs_fun (Complex.re_fun f - g_re) from by rw [hfg_re],
      show EReal.abs_fun (Complex.im_fun (f - g)) =
        EReal.abs_fun (Complex.im_fun f - g_im) from by rw [hfg_im]] at h_mono
  -- Combine: ≤ ε/2 + ε/2 = ε
  calc UnsignedLebesgueIntegral (EReal.abs_fun (f - g))
      ≤ UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun f - g_re)) +
        UnsignedLebesgueIntegral (EReal.abs_fun (Complex.im_fun f - g_im)) := h_mono
    _ ≤ (↑(ε / 2) : EReal) + (↑(ε / 2) : EReal) := add_le_add hg_re_norm hg_im_norm
    _ = (ε : EReal) := by rw [← EReal.coe_add]; congr 1; linarith

def ComplexStepFunction {d:ℕ} (f: EuclideanSpace' d → ℂ) : Prop :=
  ∃ (S: Finset (Box d)) (c: S → ℂ), f = ∑ B, (c B • Complex.indicator (B.val.toSet))

def RealStepFunction {d:ℕ} (f: EuclideanSpace' d → ℝ) : Prop :=
  ∃ (S: Finset (Box d)) (c: S → ℝ), f = ∑ B, (c B • (B.val.toSet).indicator')

/-- Theorem 1.3.20(ii) Approximation of $L^1$ functions by step functions -/

-- Helper: indicator of an elementary set gives a step function
private lemma elementary_indicator_is_step {d:ℕ} {E : Set (EuclideanSpace' d)}
    (hE : IsElementary E) : RealStepFunction E.indicator' := by
  obtain ⟨T, hT_disj, hE_eq⟩ := hE.partition
  refine ⟨T, fun _ => 1, ?_⟩
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  rw [hE_eq]
  by_cases hx : x ∈ ⋃ B ∈ T, B.toSet
  · rw [Set.indicator'_of_mem hx]
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨B, hB_mem, hx_mem⟩ := hx
    have : ∑ B : T, (B.val.toSet).indicator' x = 1 := by
      rw [Finset.sum_eq_single ⟨B, hB_mem⟩]
      · exact Set.indicator'_of_mem hx_mem
      · intro ⟨B', hB'_mem⟩ _ hne
        apply Set.indicator'_of_notMem
        intro hx_B'
        have hBB' : B ≠ B' := fun h => hne (Subtype.ext h.symm)
        exact Set.disjoint_left.mp
          (hT_disj (Finset.mem_coe.mpr hB_mem) (Finset.mem_coe.mpr hB'_mem) hBB')
          hx_mem hx_B'
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this]
  · rw [Set.indicator'_of_notMem hx]
    symm; apply Finset.sum_eq_zero
    intro ⟨B, hB_mem⟩ _
    apply Set.indicator'_of_notMem
    intro hx_mem
    exact hx (Set.mem_iUnion₂.mpr ⟨B, hB_mem, hx_mem⟩)

-- Helper: step functions are closed under scalar multiplication
private lemma RealStepFunction.smul' {d:ℕ} {f : EuclideanSpace' d → ℝ}
    (hf : RealStepFunction f) (a : ℝ) : RealStepFunction (a • f) := by
  obtain ⟨S, c, hf_eq⟩ := hf
  exact ⟨S, fun B => a * c B, by
    rw [hf_eq]; ext x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    congr 1; ext B; rw [mul_assoc]⟩

-- Helper: step functions are closed under addition
private lemma RealStepFunction.add' {d:ℕ} {f g : EuclideanSpace' d → ℝ}
    (hf : RealStepFunction f) (hg : RealStepFunction g) : RealStepFunction (f + g) := by
  obtain ⟨S₁, c₁, hf_eq⟩ := hf
  obtain ⟨S₂, c₂, hg_eq⟩ := hg
  refine ⟨S₁ ∪ S₂, fun B =>
    (if h : B.val ∈ S₁ then c₁ ⟨B.val, h⟩ else 0) +
    (if h : B.val ∈ S₂ then c₂ ⟨B.val, h⟩ else 0), ?_⟩
  -- Rewrite f as sum over S₁ ∪ S₂ (extending c₁ by 0 outside S₁)
  have hf_union : ∀ x, (∑ B : ↥S₁, c₁ B • (B.val.toSet).indicator') x =
      (∑ B : ↥(S₁ ∪ S₂), (if h : B.val ∈ S₁ then c₁ ⟨B.val, h⟩ else 0) •
        (B.val.toSet).indicator') x := by
    intro x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    -- Embed S₁ into S₁ ∪ S₂
    set ι : ↥S₁ → ↥(S₁ ∪ S₂) :=
      fun B => ⟨B.val, Finset.mem_union_left S₂ B.prop⟩
    have hι_inj : Function.Injective ι :=
      fun ⟨a, _⟩ ⟨b, _⟩ h => Subtype.ext (Subtype.mk.inj h)
    -- The sum over S₁ ∪ S₂ restricts to S₁
    have h_zero : ∀ B : ↥(S₁ ∪ S₂), B ∉ Set.range ι →
        (if h : B.val ∈ S₁ then c₁ ⟨B.val, h⟩ else 0) * (B.val.toSet).indicator' x = 0 := by
      intro ⟨B, hB⟩ hni
      have : B ∉ S₁ := by
        intro hB₁
        exact hni ⟨⟨B, hB₁⟩, Subtype.ext rfl⟩
      simp [this]
    rw [← Finset.sum_filter_of_ne (fun B _ => not_imp_comm.mpr (h_zero B))]
    -- Show the filter equals the image of univ under ι
    have hfilter : Finset.univ.filter (fun B : ↥(S₁ ∪ S₂) => B ∈ Set.range ι) =
        Finset.univ.image ι := by
      ext ⟨B, hB⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Set.mem_range]
    rw [hfilter, Finset.sum_image (fun _ _ _ _ h => hι_inj h)]
    apply Finset.sum_congr rfl
    intro ⟨B, hB⟩ _
    simp only [ι, hB, dite_true]
  have hg_union : ∀ x, (∑ B : ↥S₂, c₂ B • (B.val.toSet).indicator') x =
      (∑ B : ↥(S₁ ∪ S₂), (if h : B.val ∈ S₂ then c₂ ⟨B.val, h⟩ else 0) •
        (B.val.toSet).indicator') x := by
    intro x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    set ι : ↥S₂ → ↥(S₁ ∪ S₂) :=
      fun B => ⟨B.val, Finset.mem_union_right S₁ B.prop⟩
    have hι_inj : Function.Injective ι :=
      fun ⟨a, _⟩ ⟨b, _⟩ h => Subtype.ext (Subtype.mk.inj h)
    have h_zero : ∀ B : ↥(S₁ ∪ S₂), B ∉ Set.range ι →
        (if h : B.val ∈ S₂ then c₂ ⟨B.val, h⟩ else 0) * (B.val.toSet).indicator' x = 0 := by
      intro ⟨B, hB⟩ hni
      have : B ∉ S₂ := by
        intro hB₂
        exact hni ⟨⟨B, hB₂⟩, Subtype.ext rfl⟩
      simp [this]
    rw [← Finset.sum_filter_of_ne (fun B _ => not_imp_comm.mpr (h_zero B))]
    have hfilter : Finset.univ.filter (fun B : ↥(S₁ ∪ S₂) => B ∈ Set.range ι) =
        Finset.univ.image ι := by
      ext ⟨B, hB⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Set.mem_range]
    rw [hfilter, Finset.sum_image (fun _ _ _ _ h => hι_inj h)]
    apply Finset.sum_congr rfl
    intro ⟨B, hB⟩ _
    simp only [ι, hB, dite_true]
  ext x
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hf_eq, hg_eq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (∑ B : ↥S₁, c₁ B * (B.val.toSet).indicator' x) =
      (∑ B : ↥S₁, c₁ B • (B.val.toSet).indicator') x from by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
  rw [show (∑ B : ↥S₂, c₂ B * (B.val.toSet).indicator' x) =
      (∑ B : ↥S₂, c₂ B • (B.val.toSet).indicator') x from by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
  rw [hf_union x, hg_union x]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← add_mul, ← Finset.sum_add_distrib]

-- Helper: lift a real step function to a complex step function
private lemma RealStepFunction.toComplexStep {d:ℕ} {f : EuclideanSpace' d → ℝ}
    (hf : RealStepFunction f) : ComplexStepFunction (Real.complex_fun f) := by
  obtain ⟨S, c, hf_eq⟩ := hf
  refine ⟨S, fun B => ↑(c B), ?_⟩
  ext x
  simp only [Real.complex_fun, Complex.indicator, hf_eq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Complex.ofReal_sum]
  congr 1; ext B
  exact Complex.ofReal_mul (c B) ((B.val.toSet).indicator' x)

-- Helper: complex step functions are closed under addition
private lemma ComplexStepFunction.add {d:ℕ} {f g : EuclideanSpace' d → ℂ}
    (hf : ComplexStepFunction f) (hg : ComplexStepFunction g) :
    ComplexStepFunction (f + g) := by
  obtain ⟨S₁, c₁, hf_eq⟩ := hf
  obtain ⟨S₂, c₂, hg_eq⟩ := hg
  refine ⟨S₁ ∪ S₂, fun B =>
    (if h : B.val ∈ S₁ then c₁ ⟨B.val, h⟩ else 0) +
    (if h : B.val ∈ S₂ then c₂ ⟨B.val, h⟩ else 0), ?_⟩
  -- Extend f-sum from S₁ to S₁ ∪ S₂
  have hf_union : ∀ x, (∑ B : ↥S₁, c₁ B • Complex.indicator (B.val.toSet)) x =
      (∑ B : ↥(S₁ ∪ S₂), (if h : B.val ∈ S₁ then c₁ ⟨B.val, h⟩ else 0) •
        Complex.indicator (B.val.toSet)) x := by
    intro x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    set ι : ↥S₁ → ↥(S₁ ∪ S₂) := fun B => ⟨B.val, Finset.mem_union_left S₂ B.prop⟩
    have hι_inj : Function.Injective ι :=
      fun ⟨a, _⟩ ⟨b, _⟩ h => Subtype.ext (Subtype.mk.inj h)
    have h_zero : ∀ B : ↥(S₁ ∪ S₂), B ∉ Set.range ι →
        (if h : B.val ∈ S₁ then c₁ ⟨B.val, h⟩ else 0) * Complex.indicator (B.val.toSet) x = 0 := by
      intro ⟨B, hB⟩ hni
      have : B ∉ S₁ := by intro hB₁; exact hni ⟨⟨B, hB₁⟩, Subtype.ext rfl⟩
      simp [this]
    rw [← Finset.sum_filter_of_ne (fun B _ => not_imp_comm.mpr (h_zero B))]
    have hfilter : Finset.univ.filter (fun B : ↥(S₁ ∪ S₂) => B ∈ Set.range ι) =
        Finset.univ.image ι := by
      ext ⟨B, hB⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Set.mem_range]
    rw [hfilter, Finset.sum_image (fun _ _ _ _ h => hι_inj h)]
    apply Finset.sum_congr rfl; intro ⟨B, hB⟩ _; simp only [ι, hB, dite_true]
  -- Extend g-sum from S₂ to S₁ ∪ S₂
  have hg_union : ∀ x, (∑ B : ↥S₂, c₂ B • Complex.indicator (B.val.toSet)) x =
      (∑ B : ↥(S₁ ∪ S₂), (if h : B.val ∈ S₂ then c₂ ⟨B.val, h⟩ else 0) •
        Complex.indicator (B.val.toSet)) x := by
    intro x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    set ι : ↥S₂ → ↥(S₁ ∪ S₂) := fun B => ⟨B.val, Finset.mem_union_right S₁ B.prop⟩
    have hι_inj : Function.Injective ι :=
      fun ⟨a, _⟩ ⟨b, _⟩ h => Subtype.ext (Subtype.mk.inj h)
    have h_zero : ∀ B : ↥(S₁ ∪ S₂), B ∉ Set.range ι →
        (if h : B.val ∈ S₂ then c₂ ⟨B.val, h⟩ else 0) * Complex.indicator (B.val.toSet) x = 0 := by
      intro ⟨B, hB⟩ hni
      have : B ∉ S₂ := by intro hB₂; exact hni ⟨⟨B, hB₂⟩, Subtype.ext rfl⟩
      simp [this]
    rw [← Finset.sum_filter_of_ne (fun B _ => not_imp_comm.mpr (h_zero B))]
    have hfilter : Finset.univ.filter (fun B : ↥(S₁ ∪ S₂) => B ∈ Set.range ι) =
        Finset.univ.image ι := by
      ext ⟨B, hB⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Set.mem_range]
    rw [hfilter, Finset.sum_image (fun _ _ _ _ h => hι_inj h)]
    apply Finset.sum_congr rfl; intro ⟨B, hB⟩ _; simp only [ι, hB, dite_true]
  ext x
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hf_eq, hg_eq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (∑ B : ↥S₁, c₁ B * Complex.indicator (B.val.toSet) x) =
      (∑ B : ↥S₁, c₁ B • Complex.indicator (B.val.toSet)) x from by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
  rw [show (∑ B : ↥S₂, c₂ B * Complex.indicator (B.val.toSet) x) =
      (∑ B : ↥S₂, c₂ B • Complex.indicator (B.val.toSet)) x from by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
  rw [hf_union x, hg_union x]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← add_mul, ← Finset.sum_add_distrib]

-- Helper: complex step functions are closed under scalar multiplication
private lemma ComplexStepFunction.smul {d:ℕ} {f : EuclideanSpace' d → ℂ}
    (hf : ComplexStepFunction f) (a : ℂ) : ComplexStepFunction (a • f) := by
  obtain ⟨S, c, hf_eq⟩ := hf
  exact ⟨S, fun B => a * c B, by
    rw [hf_eq]; ext x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    congr 1; ext B; rw [mul_assoc]⟩

-- Helper: the zero function is real absolutely integrable
private lemma RealAbsolutelyIntegrable.zero_fun {d:ℕ} :
    RealAbsolutelyIntegrable (0 : EuclideanSpace' d → ℝ) := by
  constructor
  · exact ⟨fun _ => 0, fun _ => ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, by funext x; simp [Finset.univ_eq_empty]⟩,
      fun _ => tendsto_const_nhds⟩
  · have h_zero : EReal.abs_fun (0 : EuclideanSpace' d → ℝ) = 0 := by
      funext x; simp only [EReal.abs_fun, Pi.zero_apply, norm_zero]; rfl
    rw [h_zero, UnsignedLebesgueIntegral]
    have h_simple : UnsignedSimpleFunction (0 : EuclideanSpace' d → EReal) := by
      use 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i
      exact ⟨fun i => Fin.elim0 i, by funext x; simp [Finset.univ_eq_empty]⟩
    rw [LowerUnsignedLebesgueIntegral.eq_simpleIntegral h_simple]
    calc h_simple.integ = 0 := UnsignedSimpleFunction.integ_zero
      _ < ⊤ := EReal.zero_lt_top

-- Helper: PreL1.norm of zero ≤ any nonneg EReal value
private lemma PreL1.norm_zero_le {d:ℕ} {a : EReal} (ha : 0 ≤ a) :
    PreL1.norm (0 : EuclideanSpace' d → ℝ) ≤ a := by
  unfold PreL1.norm
  have h_zero : EReal.abs_fun (0 : EuclideanSpace' d → ℝ) = 0 := by
    funext x; simp only [EReal.abs_fun, Pi.zero_apply, norm_zero]; rfl
  rw [h_zero, UnsignedLebesgueIntegral]
  have h_simple : UnsignedSimpleFunction (0 : EuclideanSpace' d → EReal) := by
    use 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i
    exact ⟨fun i => Fin.elim0 i, by funext x; simp [Finset.univ_eq_empty]⟩
  rw [LowerUnsignedLebesgueIntegral.eq_simpleIntegral h_simple,
    UnsignedSimpleFunction.integ_zero]
  exact ha

-- Helper: smul indicator is absolutely integrable when support has finite measure
private lemma RealAbsolutelyIntegrable.smul_indicator {d:ℕ}
    {E : Set (EuclideanSpace' d)} (hE : LebesgueMeasurable E)
    (c : ℝ) (hfin : c ≠ 0 → Lebesgue_measure E < ⊤) :
    RealAbsolutelyIntegrable (c • E.indicator') := by
  by_cases hc : c = 0
  · simp only [hc, zero_smul]; exact RealAbsolutelyIntegrable.zero_fun
  · have h_simple : RealSimpleFunction (c • E.indicator') :=
      ⟨1, fun _ => c, fun _ => E, fun _ => hE, by
        ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one]⟩
    exact h_simple.absolutelyIntegrable_iff'.mp (h_simple.absolutelyIntegrable_iff.mpr (by
      calc Lebesgue_measure (Support (c • E.indicator'))
          ≤ Lebesgue_outer_measure E := Lebesgue_outer_measure.mono (fun x hx => by
            rw [Support, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx
            by_contra h_not
            exact hx (by rw [Set.indicator'_of_notMem h_not, mul_zero]))
        _ < ⊤ := hfin hc))

-- Helper: PreL1.norm of scalar * indicator of symmDiff
private lemma PreL1.norm_smul_indicator_symmDiff_le {d:ℕ}
    {E F : Set (EuclideanSpace' d)} (hE : LebesgueMeasurable E) (hF : LebesgueMeasurable F)
    (c : ℝ) :
    PreL1.norm (c • E.indicator' - c • F.indicator') ≤
      ↑(|c|) * Lebesgue_outer_measure (symmDiff E F) := by
  have hSD : LebesgueMeasurable (symmDiff E F) :=
    (hE.inter hF.complement).union (hF.inter hE.complement)
  have hSD_simple := UnsignedSimpleFunction.indicator hSD
  have hc_nn : (Real.toEReal |c|) ≥ 0 := by exact_mod_cast abs_nonneg c
  have h_simple := hSD_simple.smul hc_nn
  -- Pointwise: |c * indicator'_E(x) - c * indicator'_F(x)| = |c| * indicator'_{E△F}(x)
  have h_pw : EReal.abs_fun (c • E.indicator' - c • F.indicator') =
      (Real.toEReal |c|) • (Real.toEReal ∘ (symmDiff E F).indicator') := by
    funext x
    simp only [EReal.abs_fun, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Function.comp]
    by_cases hxE : x ∈ E <;> by_cases hxF : x ∈ F <;>
      simp [symmDiff_def, hxE, hxF]
  -- Compute: ∫|f| = |c| • ∫indicator(E△F) = |c| * μ(E△F)
  unfold PreL1.norm UnsignedLebesgueIntegral
  rw [h_pw, LowerUnsignedLebesgueIntegral.eq_simpleIntegral h_simple,
    UnsignedSimpleFunction.integral_smul hSD_simple hc_nn,
    UnsignedSimpleFunction.integral_indicator hSD]
  unfold Lebesgue_measure; exact le_refl _

-- Helper: triangle inequality for PreL1.norm
private lemma PreL1.norm_sub_le_add {d:ℕ} {f g h : EuclideanSpace' d → ℝ}
    (hfg_ai : RealAbsolutelyIntegrable (f - g))
    (hgh_ai : RealAbsolutelyIntegrable (g - h))
    (hfg : PreL1.norm (f - g) ≤ a) (hgh : PreL1.norm (g - h) ≤ b) :
    PreL1.norm (f - h) ≤ a + b := by
  -- Key: f - h = (f - g) + (g - h), so |f-h| ≤ |f-g| + |g-h| pointwise
  have h_eq : f - h = (f - g) + (g - h) := by ext x; simp [Pi.sub_apply]
  have hfh_ai : RealAbsolutelyIntegrable (f - h) := h_eq ▸ hfg_ai.add hgh_ai
  have h_le : ∀ x, EReal.abs_fun (f - h) x ≤
      (EReal.abs_fun (f - g) + EReal.abs_fun (g - h)) x := fun x => by
    rw [h_eq]
    simp only [EReal.abs_fun, Pi.add_apply]
    rw [← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (norm_add_le ((f - g) x) ((g - h) x))
  have hfg_abs := RealAbsolutelyIntegrable.abs _ hfg_ai
  have hgh_abs := RealAbsolutelyIntegrable.abs _ hgh_ai
  have hfh_abs := RealAbsolutelyIntegrable.abs _ hfh_ai
  -- Monotonicity: ∫|f-h| ≤ ∫(|f-g| + |g-h|)
  have h_mono : UnsignedLebesgueIntegral (EReal.abs_fun (f - h)) ≤
      UnsignedLebesgueIntegral (EReal.abs_fun (f - g) + EReal.abs_fun (g - h)) :=
    LowerUnsignedLebesgueIntegral.mono hfh_abs.1 (hfg_abs.1.add hgh_abs.1)
      (AlmostAlways.ofAlways h_le)
  -- Additivity: ∫(|f-g| + |g-h|) = ∫|f-g| + ∫|g-h|
  have h_add : UnsignedLebesgueIntegral (EReal.abs_fun (f - g) + EReal.abs_fun (g - h)) =
      UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) + UnsignedLebesgueIntegral (EReal.abs_fun (g - h)) :=
    LowerUnsignedLebesgueIntegral.add hfg_abs.1 hgh_abs.1 (hfg_abs.1.add hgh_abs.1)
  -- Combine
  unfold PreL1.norm at hfg hgh ⊢
  calc UnsignedLebesgueIntegral (EReal.abs_fun (f - h))
      ≤ UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) +
        UnsignedLebesgueIntegral (EReal.abs_fun (g - h)) := by rw [← h_add]; exact h_mono
    _ ≤ a + b := add_le_add hfg hgh

-- Main helper: every absolutely integrable simple function can be approximated by a step function
private lemma RealSimpleFunction.approx_by_step_aux {d:ℕ} {g : EuclideanSpace' d → ℝ}
    (hg_simple : RealSimpleFunction g) (hg_ai : RealAbsolutelyIntegrable g)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (h : EuclideanSpace' d → ℝ), RealStepFunction h ∧ RealAbsolutelyIntegrable h ∧
      PreL1.norm (g - h) ≤ δ := by
  obtain ⟨k, c, E, hE_meas, hg_eq⟩ := hg_simple
  by_cases hk : k = 0
  · subst hk
    have hg_zero : g = 0 := by rw [hg_eq]; funext x; simp [Finset.univ_eq_empty]
    refine ⟨0, ?_, RealAbsolutelyIntegrable.zero_fun, ?_⟩
    · exact ⟨∅, fun x => (Finset.notMem_empty x.1 x.2).elim, by simp⟩
    · rw [hg_zero, sub_zero]
      exact PreL1.norm_zero_le (EReal.coe_nonneg.mpr (le_of_lt hδ))
  · -- Case k ≠ 0: use disjoint representation and approximate each atom
    -- Step 1: Get disjoint representation of g
    have hg_simple' : RealSimpleFunction g := ⟨k, c, E, hE_meas, hg_eq⟩
    obtain ⟨n, v, A, hA_meas, hA_disj, hg_eq'⟩ := hg_simple'.disjoint_representation
    -- Step 2: Show Lebesgue_measure (Support g) < ⊤
    have hg_abs_int : hg_simple'.AbsolutelyIntegrable :=
      hg_simple'.absolutelyIntegrable_iff'.mpr hg_ai
    have hg_support_fin : Lebesgue_measure (Support g) < ⊤ :=
      hg_simple'.absolutelyIntegrable_iff.mp hg_abs_int
    -- Step 3: For each j with v j ≠ 0, A j ⊆ Support g, hence finite measure
    have hA_sub_support : ∀ j, v j ≠ 0 → A j ⊆ Support g := by
      intro j hvj x hx
      rw [Support, Set.mem_ofPred_eq, hg_eq']
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · exact mul_ne_zero hvj (Set.indicator'_of_mem hx ▸ one_ne_zero)
      · intro i _ hij
        rw [Set.indicator'_of_notMem]
        · ring
        · intro hxi
          exact absurd hxi (Set.disjoint_left.mp
            (hA_disj (Set.mem_univ j) (Set.mem_univ i) (Ne.symm hij)) hx)
      · intro h; exact absurd (Finset.mem_univ j) h
    have hA_fin : ∀ j, v j ≠ 0 → Lebesgue_measure (A j) < ⊤ := by
      intro j hvj
      calc Lebesgue_measure (A j)
          ≤ Lebesgue_outer_measure (Support g) := Lebesgue_outer_measure.mono (hA_sub_support j hvj)
        _ < ⊤ := hg_support_fin
    -- Handle n = 0 separately (g = 0 in this case)
    by_cases hn : n = 0
    · -- If n = 0, g = 0, so h = 0 works
      have hg_zero : g = 0 := by
        rw [hg_eq']; subst hn; funext x; simp [Finset.univ_eq_empty]
      refine ⟨0, ?_, RealAbsolutelyIntegrable.zero_fun, ?_⟩
      · exact ⟨∅, fun x => (Finset.notMem_empty x.1 x.2).elim, by simp⟩
      · rw [hg_zero, sub_zero]
        exact PreL1.norm_zero_le (EReal.coe_nonneg.mpr (le_of_lt hδ))
    -- Step 4: n ≠ 0, choose elementary approximations for each A j
    · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      -- For each j with v j ≠ 0, use TFAE to get elementary F j with small symmDiff
      have hε_j : ∀ j : Fin n, 0 < δ / (↑n * (|v j| + 1)) := by
        intro j; apply div_pos hδ
        exact mul_pos hn_pos (by linarith [abs_nonneg (v j)])
      have hF_exists : ∀ j : Fin n, ∃ F : Set (EuclideanSpace' d),
          IsElementary F ∧
          (v j ≠ 0 → Lebesgue_outer_measure (symmDiff F (A j)) ≤
            ↑(δ / (↑n * (|v j| + 1)))) := by
        intro j
        by_cases hvj : v j = 0
        · exact ⟨∅, IsElementary.empty d, fun h => absurd hvj h⟩
        · have h_tfae := (LebesgueMeasurable.finite_TFAE (A j)).out 1 8
          have h_approx := h_tfae.mp ⟨hA_meas j, hA_fin j hvj⟩
          obtain ⟨F, hF_elem, hF_bound⟩ :=
            h_approx (↑(δ / (↑n * (|v j| + 1))))
              (EReal.coe_pos.mpr (hε_j j))
          exact ⟨F, hF_elem, fun _ => hF_bound⟩
      choose F hF_elem hF_bound using hF_exists
      -- Step 5: Define h = ∑ j : Fin n, v j • (F j).indicator'
      set h : EuclideanSpace' d → ℝ := ∑ j : Fin n, v j • (F j).indicator' with hh_def
      -- Each F j is elementary, so Lebesgue_outer_measure (F j) < ⊤
      have hF_fin : ∀ j : Fin n, Lebesgue_outer_measure (F j) < ⊤ := by
        intro j
        rw [Lebesgue_outer_measure.elementary (F j) (hF_elem j)]
        exact EReal.coe_lt_top _
      refine ⟨h, ?_, ?_, ?_⟩
      -- Step 6: h is a step function (by Finset induction)
      · rw [hh_def]; exact Finset.sum_induction _
          (fun f => RealStepFunction f)
          (fun f g hf hg => RealStepFunction.add' hf hg)
          ⟨∅, fun x => (Finset.notMem_empty x.1 x.2).elim, by simp⟩
          (fun j _ => RealStepFunction.smul'
            (elementary_indicator_is_step (hF_elem j)) (v j))
      -- Step 7: h is absolutely integrable
      · have hh_simple : RealSimpleFunction h :=
          ⟨n, v, fun j => F j,
           fun j => Jordan_measurable.lebesgue
             (IsElementary.jordanMeasurable (hF_elem j)),
           by rw [hh_def]⟩
        exact hh_simple.absolutelyIntegrable_iff'.mp
          ((hh_simple.absolutelyIntegrable_iff).mpr (by
            have h_support_sub : Support h ⊆ ⋃ j : Fin n, F j := by
              intro x hx
              rw [Support, Set.mem_ofPred_eq] at hx
              rw [Set.mem_iUnion]
              by_contra h_not; push Not at h_not; apply hx
              rw [hh_def]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              exact Finset.sum_eq_zero fun j _ =>
                by rw [Set.indicator'_of_notMem (h_not j)]; ring
            calc Lebesgue_measure (Support h)
                ≤ Lebesgue_outer_measure (⋃ j : Fin n, F j) :=
                  Lebesgue_outer_measure.mono h_support_sub
              _ ≤ ∑ j : Fin n, Lebesgue_outer_measure (F j) :=
                  Lebesgue_outer_measure.finite_union_le F
              _ < ⊤ := by
                  have : ∀ j : Fin n, Lebesgue_outer_measure (F j) =
                      ↑((hF_elem j).measure) :=
                    fun j => Lebesgue_outer_measure.elementary (F j) (hF_elem j)
                  simp_rw [this]
                  rw [← EReal.coe_finset_sum
                    (fun j _ => IsElementary.measure_nonneg (hF_elem j))]
                  exact EReal.coe_lt_top _))
      -- Step 8: Bound PreL1.norm (g - h) ≤ δ via induction on Finset
      · have hgh_eq : g - h = ∑ j : Fin n, (v j • (A j).indicator' - v j • (F j).indicator') := by
          rw [hg_eq', hh_def, ← Finset.sum_sub_distrib]
        suffices h_bound : ∀ (S : Finset (Fin n)),
            RealAbsolutelyIntegrable (∑ j ∈ S, (v j • (A j).indicator' - v j • (F j).indicator')) ∧
            PreL1.norm (∑ j ∈ S, (v j • (A j).indicator' - v j • (F j).indicator'))
            ≤ ∑ j ∈ S, (↑(|v j|) * Lebesgue_outer_measure (symmDiff (A j) (F j))) by
          rw [hgh_eq]
          have h1 := (h_bound Finset.univ).2
          calc PreL1.norm (∑ j : Fin n, (v j • (A j).indicator' - v j • (F j).indicator'))
              ≤ ∑ j : Fin n, (↑(|v j|) * Lebesgue_outer_measure (symmDiff (A j) (F j))) := h1
            _ ≤ ∑ j : Fin n, (↑(δ / ↑n) : EReal) := by
                apply Finset.sum_le_sum
                intro j _
                by_cases hvj : v j = 0
                · simp [hvj]
                  exact le_of_lt (div_pos hδ hn_pos)
                · have h_symmDiff := hF_bound j hvj
                  rw [symmDiff_comm] at h_symmDiff
                  calc ↑(|v j|) * Lebesgue_outer_measure (symmDiff (A j) (F j))
                      ≤ ↑(|v j|) * ↑(δ / (↑n * (|v j| + 1))) :=
                        mul_le_mul_of_nonneg_left h_symmDiff
                          (EReal.coe_nonneg.mpr (abs_nonneg _))
                    _ = ↑(|v j| * (δ / (↑n * (|v j| + 1)))) := by
                        rw [← EReal.coe_mul]
                    _ ≤ ↑(δ / ↑n) := by
                        rw [EReal.coe_le_coe_iff]
                        have hab : 0 < |v j| + 1 := by linarith [abs_nonneg (v j)]
                        calc |v j| * (δ / (↑n * (|v j| + 1)))
                            = |v j| * δ / (↑n * (|v j| + 1)) := by ring
                          _ ≤ (|v j| + 1) * δ / (↑n * (|v j| + 1)) := by
                              apply div_le_div_of_nonneg_right
                              · exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
                              · exact (mul_pos hn_pos hab).le
                          _ = δ / ↑n := by
                              rw [mul_comm (|v j| + 1) δ, mul_div_mul_right _ _
                                (ne_of_gt hab)]
            _ = ↑δ := by
                rw [← EReal.coe_finset_sum (fun _ _ => le_of_lt (div_pos hδ hn_pos))]
                congr 1
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                    mul_div_cancel₀ δ (Nat.cast_ne_zero.mpr hn)]
        -- Each term v j • (A j).indicator' - v j • (F j).indicator' is absolutely integrable
        have hterm_ai : ∀ j : Fin n, RealAbsolutelyIntegrable
            (v j • (A j).indicator' - v j • (F j).indicator') := fun j =>
          (RealAbsolutelyIntegrable.smul_indicator (hA_meas j) (v j) (hA_fin j)).sub
            (RealAbsolutelyIntegrable.smul_indicator
              (Jordan_measurable.lebesgue (IsElementary.jordanMeasurable (hF_elem j)))
              (v j) (fun _ => hF_fin j))
        -- Prove the suffices: induction on S
        intro S
        induction S using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty]
          exact ⟨RealAbsolutelyIntegrable.zero_fun, PreL1.norm_zero_le le_rfl⟩
        | @insert a S haS ih =>
          rw [Finset.sum_insert haS, Finset.sum_insert haS]
          have h_single := PreL1.norm_smul_indicator_symmDiff_le (hA_meas a)
            (Jordan_measurable.lebesgue (IsElementary.jordanMeasurable (hF_elem a))) (v a)
          set f_a := v a • (A a).indicator' - v a • (F a).indicator'
          set sum_S := ∑ j ∈ S, (v j • (A j).indicator' - v j • (F j).indicator')
          have hfa_ai : RealAbsolutelyIntegrable f_a := hterm_ai a
          have hsum_ai : RealAbsolutelyIntegrable sum_S := ih.1
          -- Triangle inequality via PreL1.norm_sub_le_add
          have h_eq1 : f_a + sum_S - sum_S = f_a := by
            ext x; simp [f_a, sum_S, Pi.add_apply, Pi.sub_apply]
          have h_eq2 : sum_S - 0 = sum_S := by ext x; simp
          have h_eq3 : f_a + sum_S - 0 = f_a + sum_S := by ext x; simp
          have h_triangle : PreL1.norm (f_a + sum_S) ≤
              PreL1.norm f_a + PreL1.norm sum_S := by
            have hfg : PreL1.norm ((f_a + sum_S) - sum_S) ≤ PreL1.norm f_a := by
              rw [show (f_a + sum_S) - sum_S = f_a from h_eq1]
            have hgh : PreL1.norm (sum_S - 0) ≤ PreL1.norm sum_S := by
              rw [show sum_S - 0 = sum_S from h_eq2]
            have hfg_ai' : RealAbsolutelyIntegrable ((f_a + sum_S) - sum_S) := by
              rw [show (f_a + sum_S) - sum_S = f_a from h_eq1]; exact hfa_ai
            have hgh_ai' : RealAbsolutelyIntegrable (sum_S - 0) := by
              rw [show sum_S - 0 = sum_S from h_eq2]; exact hsum_ai
            calc PreL1.norm (f_a + sum_S)
                = PreL1.norm ((f_a + sum_S) - 0) := by congr 1; exact h_eq3.symm
              _ ≤ PreL1.norm f_a + PreL1.norm sum_S :=
                  PreL1.norm_sub_le_add hfg_ai' hgh_ai' hfg hgh
          constructor
          · exact hfa_ai.add hsum_ai
          · calc PreL1.norm (f_a + sum_S)
                ≤ PreL1.norm f_a + PreL1.norm sum_S := h_triangle
              _ ≤ (↑(|v a|) * Lebesgue_outer_measure (symmDiff (A a) (F a))) +
                  (∑ j ∈ S, (↑(|v j|) * Lebesgue_outer_measure (symmDiff (A j) (F j)))) :=
                  add_le_add h_single ih.2

theorem RealAbsolutelyIntegrable.approx_by_step {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf : RealAbsolutelyIntegrable f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : EuclideanSpace' d → ℝ), RealStepFunction g ∧ RealAbsolutelyIntegrable g ∧
        PreL1.norm (f - g) ≤ ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨g₁, hg₁_simple, hg₁_ai, hg₁_norm⟩ := hf.approx_by_simple (ε / 2) hε2
  obtain ⟨g₂, hg₂_step, hg₂_ai, hg₂_norm⟩ :=
    RealSimpleFunction.approx_by_step_aux hg₁_simple hg₁_ai (ε / 2) hε2
  refine ⟨g₂, hg₂_step, hg₂_ai, ?_⟩
  have h_combined := PreL1.norm_sub_le_add (hf.sub hg₁_ai) (hg₁_ai.sub hg₂_ai) hg₁_norm hg₂_norm
  calc PreL1.norm (f - g₂) ≤ ↑(ε / 2) + ↑(ε / 2) := h_combined
    _ = (ε : EReal) := by rw [← EReal.coe_add]; congr 1; linarith

theorem ComplexAbsolutelyIntegrable.approx_by_step {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf : ComplexAbsolutelyIntegrable f)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (g : EuclideanSpace' d → ℂ), ComplexStepFunction g ∧ ComplexAbsolutelyIntegrable g ∧
    PreL1.norm (f - g) ≤ ε := by
  -- Approximate real and imaginary parts within ε/2
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨g_re, hg_re_step, hg_re_ai, hg_re_norm⟩ :=
    (ComplexAbsolutelyIntegrable.re f hf).approx_by_step (ε / 2) hε2
  obtain ⟨g_im, hg_im_step, hg_im_ai, hg_im_norm⟩ :=
    (ComplexAbsolutelyIntegrable.im f hf).approx_by_step (ε / 2) hε2
  -- Construct complex approximation g = ↑g_re + I • ↑g_im
  set g : EuclideanSpace' d → ℂ :=
    Real.complex_fun g_re + Complex.I • Real.complex_fun g_im with hg_def
  have hg_re_eq : Complex.re_fun g = g_re := by
    ext x; simp only [Complex.re_fun, hg_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Real.complex_fun, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  have hg_im_eq : Complex.im_fun g = g_im := by
    ext x; simp only [Complex.im_fun, hg_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Real.complex_fun, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring
  -- g is a complex step function
  have hg_step : ComplexStepFunction g :=
    ComplexStepFunction.add
      (RealStepFunction.toComplexStep hg_re_step)
      (ComplexStepFunction.smul (RealStepFunction.toComplexStep hg_im_step) Complex.I)
  -- g is absolutely integrable
  have hg_ai : ComplexAbsolutelyIntegrable g := by
    apply (ComplexAbsolutelyIntegrable.iff g).mpr
    exact ⟨hg_re_eq ▸ hg_re_ai, hg_im_eq ▸ hg_im_ai⟩
  refine ⟨g, hg_step, hg_ai, ?_⟩
  -- Norm bound: PreL1.norm (f - g) ≤ ε
  show UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) ≤ (ε : EReal)
  have hfg_re : Complex.re_fun (f - g) = Complex.re_fun f - g_re := by
    ext x; simp only [Complex.re_fun, hg_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Real.complex_fun, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  have hfg_im : Complex.im_fun (f - g) = Complex.im_fun f - g_im := by
    ext x; simp only [Complex.im_fun, hg_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Real.complex_fun, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring
  have h_bound : ∀ x, EReal.abs_fun (f - g) x ≤
      (EReal.abs_fun (Complex.re_fun (f - g)) + EReal.abs_fun (Complex.im_fun (f - g))) x :=
    fun x => by
      simp only [EReal.abs_fun, Complex.re_fun, Complex.im_fun, Pi.add_apply]
      rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (by
        calc ‖(f - g) x‖ ≤ |((f - g) x).re| + |((f - g) x).im| :=
            Complex.norm_le_abs_re_add_abs_im _
          _ = ‖((f - g) x).re‖ + ‖((f - g) x).im‖ := by rw [Real.norm_eq_abs, Real.norm_eq_abs])
  have hfg_ai := hf.sub hg_ai
  have hfg_re_ai := ComplexAbsolutelyIntegrable.re (f - g) hfg_ai
  have hfg_im_ai := ComplexAbsolutelyIntegrable.im (f - g) hfg_ai
  have h_mono : UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) ≤
      UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun (f - g)) +
                                EReal.abs_fun (Complex.im_fun (f - g))) :=
    LowerUnsignedLebesgueIntegral.mono hfg_ai.abs.1
      (hfg_re_ai.abs.1.add hfg_im_ai.abs.1) (AlmostAlways.ofAlways h_bound)
  have h_add : UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun (f - g)) +
      EReal.abs_fun (Complex.im_fun (f - g))) =
      UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun (f - g))) +
      UnsignedLebesgueIntegral (EReal.abs_fun (Complex.im_fun (f - g))) :=
    LowerUnsignedLebesgueIntegral.add hfg_re_ai.abs.1 hfg_im_ai.abs.1
      (hfg_re_ai.abs.1.add hfg_im_ai.abs.1)
  rw [h_add] at h_mono
  rw [show EReal.abs_fun (Complex.re_fun (f - g)) =
        EReal.abs_fun (Complex.re_fun f - g_re) from by rw [hfg_re],
      show EReal.abs_fun (Complex.im_fun (f - g)) =
        EReal.abs_fun (Complex.im_fun f - g_im) from by rw [hfg_im]] at h_mono
  calc UnsignedLebesgueIntegral (EReal.abs_fun (f - g))
      ≤ UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun f - g_re)) +
        UnsignedLebesgueIntegral (EReal.abs_fun (Complex.im_fun f - g_im)) := h_mono
    _ ≤ (↑(ε / 2) : EReal) + (↑(ε / 2) : EReal) := add_le_add hg_re_norm hg_im_norm
    _ = (ε : EReal) := by rw [← EReal.coe_add]; congr 1; linarith

def CompactlySupported {X Y:Type*} [TopologicalSpace X] [Zero Y] (f: X → Y) : Prop :=
  ∃ (K: Set X), IsCompact K ∧ ∀ x, x ∉ K → f x = 0

-- Helper: approximate a scaled box indicator by a continuous compactly supported function
private lemma Box.scaled_indicator_approx_continuous {d:ℕ} (B : Box d) (c : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (g : EuclideanSpace' d → ℝ), Continuous g ∧ CompactlySupported g ∧
      RealAbsolutelyIntegrable g ∧ PreL1.norm (c • B.toSet.indicator' - g) ≤ δ := by
  -- Case 1: c = 0, then g = 0 works
  by_cases hc : c = 0
  · refine ⟨0, continuous_const, ⟨∅, isCompact_empty, fun x _ => rfl⟩,
      RealAbsolutelyIntegrable.zero_fun, ?_⟩
    have : c • B.toSet.indicator' - (0 : EuclideanSpace' d → ℝ) = 0 := by
      ext x; simp [hc]
    rw [this]
    exact PreL1.norm_zero_le (EReal.coe_nonneg.mpr (le_of_lt hδ))
  -- Case 2: c ≠ 0
  · -- B.toSet is elementary, hence Lebesgue measurable with finite measure
    have hB_elem : IsElementary B.toSet := IsElementary.box B
    have hB_meas : LebesgueMeasurable B.toSet :=
      Jordan_measurable.lebesgue (IsElementary.jordanMeasurable hB_elem)
    have hB_fin : Lebesgue_measure B.toSet < ⊤ := by
      unfold Lebesgue_measure
      rw [Lebesgue_outer_measure.elementary B.toSet hB_elem]
      exact EReal.coe_lt_top _
    -- Choose ε₀ = δ / (2 * |c|) > 0
    have hc_abs_pos : 0 < |c| := abs_pos.mpr hc
    set ε₀ : ℝ := δ / (2 * |c|) with hε₀_def
    have hε₀ : 0 < ε₀ := div_pos hδ (mul_pos two_pos hc_abs_pos)
    -- Get compact K ⊆ B.toSet with measure(B.toSet \ K) ≤ ε₀
    have h_tfae_03 := (LebesgueMeasurable.finite_TFAE B.toSet).out 1 4
    obtain ⟨K, hK_compact, hK_sub, hK_bound⟩ :=
      h_tfae_03.mp ⟨hB_meas, hB_fin⟩ (↑ε₀) (EReal.coe_pos.mpr hε₀)
    -- Get open U ⊇ B.toSet with measure(U \ B.toSet) ≤ ε₀ and finite measure
    have h_tfae_01 := (LebesgueMeasurable.finite_TFAE B.toSet).out 1 2
    obtain ⟨U, hU_open, hB_sub_U, hU_fin, hU_diff_bound⟩ :=
      h_tfae_01.mp ⟨hB_meas, hB_fin⟩ (↑ε₀) (EReal.coe_pos.mpr hε₀)
    -- K ⊆ U (since K ⊆ B.toSet ⊆ U)
    have hKU : K ⊆ U := hK_sub.trans hB_sub_U
    -- K and Uᶜ are disjoint
    have hKU_disj : Disjoint K Uᶜ :=
      Set.disjoint_compl_right_iff_subset.mpr hKU
    -- Apply Urysohn: get continuous φ with HasCompactSupport, φ=1 on K, φ=0 outside U
    obtain ⟨φ, hφ_one, hφ_zero, hφ_cs, hφ_range⟩ :=
      exists_continuous_one_zero_of_isCompact hK_compact hU_open.isClosed_compl hKU_disj
    -- Define g = c • φ
    set g : EuclideanSpace' d → ℝ := fun x => c * φ x with hg_def
    -- Set up notation for the difference
    set diff : EuclideanSpace' d → ℝ := c • B.toSet.indicator' - g with hdiff_def
    -- Key properties of φ
    have hφ_zero' : ∀ x, x ∉ U → φ x = 0 := by
      intro x hxU
      have := hφ_zero (show x ∈ Uᶜ from hxU)
      simp at this; exact this
    -- Pointwise bound: |diff(x)| ≤ |c| and diff = 0 outside U
    have hdiff_bound : ∀ x, ‖diff x‖ ≤ |c| := by
      intro x
      simp only [diff, hg_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hφ_bdd := hφ_range x
      rw [show c * B.toSet.indicator' x - c * φ x = c * (B.toSet.indicator' x - φ x) by ring]
      rw [norm_mul, Real.norm_eq_abs]
      apply mul_le_of_le_one_right (abs_nonneg c)
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · by_cases hxB : x ∈ B.toSet
        · rw [Set.indicator'_of_mem hxB]; linarith [hφ_bdd.2]
        · rw [Set.indicator'_of_notMem hxB]; linarith [hφ_bdd.2]
      · by_cases hxB : x ∈ B.toSet
        · rw [Set.indicator'_of_mem hxB]; linarith [hφ_bdd.1]
        · rw [Set.indicator'_of_notMem hxB]; linarith [hφ_bdd.1]
    have hdiff_support : ∀ x, x ∉ U → diff x = 0 := by
      intro x hxU
      simp only [diff, hg_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [Set.indicator'_of_notMem (fun h => hxU (hB_sub_U h)), mul_zero,
        hφ_zero' x hxU, mul_zero, sub_self]
    -- Measurability
    have hg_meas : RealMeasurable g :=
      (continuous_const.mul φ.continuous).RealMeasurable
    have hcB_ai : RealAbsolutelyIntegrable (c • B.toSet.indicator') :=
      RealAbsolutelyIntegrable.smul_indicator hB_meas c (fun _ => hB_fin)
    have hdiff_meas : RealMeasurable diff := RealMeasurable.sub hcB_ai.1 hg_meas
    -- Measurability of sets involved
    have hBK_meas : LebesgueMeasurable (B.toSet \ K) :=
      hB_meas.inter (hK_compact.isClosed.measurable).complement
    have hUB_meas : LebesgueMeasurable (U \ B.toSet) :=
      (IsOpen.measurable hU_open).inter hB_meas.complement
    -- Key pointwise bound: |diff(x)| ≤ |c| * (1_{B\K}(x) + 1_{U\B}(x))
    -- Also: simpler bound |diff(x)| ≤ |c| * 1_U(x) for AI proof
    have h_pw_U : ∀ x, EReal.abs_fun diff x ≤
        ((Real.toEReal |c|) • (Real.toEReal ∘ U.indicator')) x := by
      intro x
      simp only [EReal.abs_fun, Pi.smul_apply, smul_eq_mul, Function.comp]
      by_cases hxU : x ∈ U
      · rw [Set.indicator'_of_mem hxU]
        have : Real.toEReal 1 = (1 : EReal) := rfl
        rw [this, mul_one]
        exact EReal.coe_le_coe_iff.mpr (hdiff_bound x)
      · rw [hdiff_support x hxU, norm_zero, Set.indicator'_of_notMem hxU]
        have : Real.toEReal 0 = (0 : EReal) := rfl
        rw [this, mul_zero]
    -- Tighter pointwise bound (for the norm bound)
    have h_pw_tight : ∀ x, EReal.abs_fun diff x ≤
        ((Real.toEReal |c|) • ((Real.toEReal ∘ (B.toSet \ K).indicator') +
                                (Real.toEReal ∘ (U \ B.toSet).indicator'))) x := by
      intro x
      simp only [EReal.abs_fun, Pi.smul_apply, smul_eq_mul, Function.comp, Pi.add_apply]
      by_cases hxK : x ∈ K
      · -- On K: diff = 0
        have hdx : diff x = 0 := by
          simp only [diff, hg_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have h1 := hφ_one hxK; simp only [Pi.one_apply] at h1
          rw [Set.indicator'_of_mem (hK_sub hxK), mul_one, h1, mul_one, sub_self]
        rw [hdx, norm_zero]
        apply mul_nonneg (EReal.coe_nonneg.mpr (abs_nonneg c))

        apply add_nonneg <;> exact EReal.coe_nonneg.mpr ((Set.indicator_nonneg (fun _ _ => zero_le_one) x))
      · by_cases hxB : x ∈ B.toSet
        · -- On B \ K: |diff| ≤ |c|, bound by |c| * 1
          rw [Set.indicator'_of_mem (show x ∈ B.toSet \ K from ⟨hxB, hxK⟩),
            Set.indicator'_of_notMem (show x ∉ U \ B.toSet from fun h => h.2 hxB)]
          have h0 : Real.toEReal 0 = (0 : EReal) := rfl
          have h1 : Real.toEReal 1 = (1 : EReal) := rfl
          rw [h1, h0, add_zero, mul_one]
          exact EReal.coe_le_coe_iff.mpr (hdiff_bound x)
        · by_cases hxU : x ∈ U
          · -- On U \ B: |diff| ≤ |c|, bound by |c| * 1
            rw [Set.indicator'_of_notMem (show x ∉ B.toSet \ K from fun h => hxB h.1),
              Set.indicator'_of_mem (show x ∈ U \ B.toSet from ⟨hxU, hxB⟩)]
            have h0 : Real.toEReal 0 = (0 : EReal) := rfl
            have h1 : Real.toEReal 1 = (1 : EReal) := rfl
            rw [h0, h1, zero_add, mul_one]
            exact EReal.coe_le_coe_iff.mpr (hdiff_bound x)
          · -- Outside U: diff = 0
            rw [hdiff_support x hxU, norm_zero]
            apply mul_nonneg (EReal.coe_nonneg.mpr (abs_nonneg c))
            apply add_nonneg <;> exact EReal.coe_nonneg.mpr ((Set.indicator_nonneg (fun _ _ => zero_le_one) x))
    -- Derive AI for diff (using the U bound)
    have hU_meas : LebesgueMeasurable U := IsOpen.measurable hU_open
    have hU_simple := UnsignedSimpleFunction.indicator hU_meas
    have hc_nn : (Real.toEReal |c|) ≥ 0 := by exact_mod_cast abs_nonneg c
    have hdiff_abs_meas : UnsignedMeasurable (EReal.abs_fun diff) := by
      constructor
      · intro x; simp only [EReal.abs_fun]; exact EReal.coe_nonneg.mpr (norm_nonneg _)
      · obtain ⟨g, hg_simple, hg_conv⟩ := hdiff_meas
        exact ⟨fun n => EReal.abs_fun (g n), fun n => (hg_simple n).abs, fun x => by
          simp only [EReal.abs_fun]
          exact (continuous_coe_real_ereal.comp continuous_norm).continuousAt.tendsto.comp (hg_conv x)⟩
    have hdiff_ai : RealAbsolutelyIntegrable diff := by
      constructor
      · exact hdiff_meas
      · have hbound_simple := hU_simple.smul hc_nn
        have hbound_meas := UnsignedSimpleFunction.unsignedMeasurable hbound_simple
        have h_mono := LowerUnsignedLebesgueIntegral.mono
          hdiff_abs_meas hbound_meas
          (AlmostAlways.ofAlways h_pw_U)
        have h_integ : LowerUnsignedLebesgueIntegral
            ((Real.toEReal |c|) • (Real.toEReal ∘ U.indicator')) =
            (Real.toEReal |c|) * Lebesgue_measure U := by
          rw [LowerUnsignedLebesgueIntegral.eq_simpleIntegral hbound_simple,
            UnsignedSimpleFunction.integral_smul hU_simple hc_nn,
            UnsignedSimpleFunction.integral_indicator hU_meas]
        rw [UnsignedLebesgueIntegral]
        calc LowerUnsignedLebesgueIntegral (EReal.abs_fun diff)
            ≤ LowerUnsignedLebesgueIntegral
                ((Real.toEReal |c|) • (Real.toEReal ∘ U.indicator')) := h_mono
          _ = (Real.toEReal |c|) * Lebesgue_measure U := h_integ
          _ < ⊤ := by
              apply Ne.lt_top
              exact (EReal.mul_ne_top (↑|c|) (Lebesgue_measure U)).mpr
                ⟨Or.inl (EReal.coe_ne_bot _),
                 Or.inl (le_of_lt (EReal.coe_pos.mpr hc_abs_pos)),
                 Or.inl (EReal.coe_ne_top _),
                 Or.inr (ne_of_lt hU_fin)⟩
    -- g = (c • B.toSet.indicator') - diff, so g is AI
    have hg_ai : RealAbsolutelyIntegrable g := by
      have : g = c • B.toSet.indicator' - diff := by
        ext x; simp [diff, hg_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [this]
      exact hcB_ai.sub hdiff_ai
    refine ⟨g, ?_, ?_, hg_ai, ?_⟩
    -- g is continuous
    · exact continuous_const.mul φ.continuous
    -- g is compactly supported
    · refine ⟨tsupport φ, hφ_cs, fun x hx => ?_⟩
      simp only [hg_def]
      have : φ x = 0 := by
        by_contra h
        exact hx (subset_tsupport φ (Function.mem_support.mpr h))
      rw [this, mul_zero]
    -- PreL1.norm bound: PreL1.norm diff ≤ δ
    · -- Use the tight pointwise bound
      have hBK_simple := UnsignedSimpleFunction.indicator hBK_meas
      have hUB_simple := UnsignedSimpleFunction.indicator hUB_meas
      have hsum_simple : UnsignedSimpleFunction
          ((Real.toEReal ∘ (B.toSet \ K).indicator') +
           (Real.toEReal ∘ (U \ B.toSet).indicator')) :=
        UnsignedSimpleFunction.add hBK_simple hUB_simple
      have hbound_simple := hsum_simple.smul hc_nn
      have hbound_meas2 := UnsignedSimpleFunction.unsignedMeasurable hbound_simple
      have h_mono := LowerUnsignedLebesgueIntegral.mono
        hdiff_abs_meas hbound_meas2
        (AlmostAlways.ofAlways h_pw_tight)
      have h_integ_bound : LowerUnsignedLebesgueIntegral
          ((Real.toEReal |c|) • ((Real.toEReal ∘ (B.toSet \ K).indicator') +
                                  (Real.toEReal ∘ (U \ B.toSet).indicator'))) =
          (Real.toEReal |c|) * (Lebesgue_measure (B.toSet \ K) +
                                 Lebesgue_measure (U \ B.toSet)) := by
        rw [LowerUnsignedLebesgueIntegral.eq_simpleIntegral hbound_simple,
          UnsignedSimpleFunction.integral_smul hsum_simple hc_nn]
        congr 1
        rw [← LowerUnsignedLebesgueIntegral.eq_simpleIntegral hsum_simple,
          LowerUnsignedLebesgueIntegral.add
          (UnsignedSimpleFunction.unsignedMeasurable hBK_simple)
          (UnsignedSimpleFunction.unsignedMeasurable hUB_simple)
          (UnsignedSimpleFunction.unsignedMeasurable hsum_simple),
          LowerUnsignedLebesgueIntegral.eq_simpleIntegral hBK_simple,
          LowerUnsignedLebesgueIntegral.eq_simpleIntegral hUB_simple,
          UnsignedSimpleFunction.integral_indicator hBK_meas,
          UnsignedSimpleFunction.integral_indicator hUB_meas]
      unfold PreL1.norm UnsignedLebesgueIntegral
      calc LowerUnsignedLebesgueIntegral (EReal.abs_fun diff)
          ≤ LowerUnsignedLebesgueIntegral
              ((Real.toEReal |c|) • ((Real.toEReal ∘ (B.toSet \ K).indicator') +
                                      (Real.toEReal ∘ (U \ B.toSet).indicator'))) := h_mono
        _ = (Real.toEReal |c|) * (Lebesgue_measure (B.toSet \ K) +
                                   Lebesgue_measure (U \ B.toSet)) := h_integ_bound
        _ ≤ (Real.toEReal |c|) * (↑ε₀ + ↑ε₀) := by
            apply mul_le_mul_of_nonneg_left _ hc_nn.le
            unfold Lebesgue_measure
            exact add_le_add hK_bound hU_diff_bound
        _ = ↑δ := by
            rw [← EReal.coe_add, ← EReal.coe_mul]
            congr 1
            rw [hε₀_def]
            field_simp
            ring

-- Helper: a step function can be approximated by a continuous compactly supported function
private lemma RealStepFunction.approx_by_continuous_compact_aux {d:ℕ}
    {h : EuclideanSpace' d → ℝ} (hh : RealStepFunction h) (_hh_ai : RealAbsolutelyIntegrable h)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (g : EuclideanSpace' d → ℝ), Continuous g ∧ CompactlySupported g ∧
      RealAbsolutelyIntegrable g ∧ PreL1.norm (h - g) ≤ δ := by
  obtain ⟨S, c, hh_eq⟩ := hh
  -- Handle empty finset
  by_cases hS : S = ∅
  · have hh_zero : h = 0 := by
      subst hS; rw [hh_eq]; simp [Finset.univ_eq_empty]
    refine ⟨0, continuous_const, ⟨∅, isCompact_empty, fun x _ => rfl⟩,
      RealAbsolutelyIntegrable.zero_fun, ?_⟩
    rw [hh_zero, sub_zero]
    exact PreL1.norm_zero_le (EReal.coe_nonneg.mpr (le_of_lt hδ))
  -- S is nonempty
  · have hS_nonempty : S.Nonempty := Finset.nonempty_of_ne_empty hS
    have hS_card_pos : 0 < S.card := Finset.Nonempty.card_pos hS_nonempty
    have hS_card_pos_real : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS_card_pos
    -- Budget per box
    have hδ_per : 0 < δ / S.card := div_pos hδ hS_card_pos_real
    -- For each box B ∈ S, approximate c B • B.val.toSet.indicator' by continuous g_B
    have h_approx : ∀ B : S, ∃ (g_B : EuclideanSpace' d → ℝ),
        Continuous g_B ∧ CompactlySupported g_B ∧
        RealAbsolutelyIntegrable g_B ∧
        PreL1.norm (c B • B.val.toSet.indicator' - g_B) ≤ δ / S.card :=
      fun B => Box.scaled_indicator_approx_continuous B.val (c B) (δ / S.card) hδ_per
    choose g_B hg_cont hg_cs hg_ai hg_norm using h_approx
    -- Define g = ∑ B ∈ S, g_B
    set g : EuclideanSpace' d → ℝ := fun x => ∑ B : S, g_B B x with hg_def
    -- h - g = ∑ B ∈ S, (c B • B.val.toSet.indicator' - g_B B)
    have hfg_eq : h - g = fun x => ∑ B : S, (c B • B.val.toSet.indicator' - g_B B) x := by
      ext x
      simp only [Pi.sub_apply, hg_def, hh_eq, Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_sub_distrib]
    -- Each term is AI
    have hterm_ai : ∀ B : S,
        RealAbsolutelyIntegrable (c B • B.val.toSet.indicator' - g_B B) :=
      fun B => by
        have hB_meas : LebesgueMeasurable B.val.toSet :=
          Jordan_measurable.lebesgue (IsElementary.jordanMeasurable (IsElementary.box B.val))
        have hB_fin : Lebesgue_measure B.val.toSet < ⊤ := by
          unfold Lebesgue_measure
          rw [Lebesgue_outer_measure.elementary B.val.toSet (IsElementary.box B.val)]
          exact EReal.coe_lt_top _
        exact (RealAbsolutelyIntegrable.smul_indicator hB_meas (c B) (fun _ => hB_fin)).sub
          (hg_ai B)
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    -- g is continuous
    · show Continuous g
      apply continuous_finsetSum
      intro B _
      exact hg_cont B
    -- g is compactly supported
    · obtain ⟨B₀, hB₀⟩ := hS_nonempty
      -- Each g_B has compact support K_B
      choose K hK_compact hK_support using fun B => (hg_cs B)
      refine ⟨⋃ B : S, K B, ?_, ?_⟩
      · exact isCompact_iUnion (fun B => (hK_compact B))
      · intro x hx
        rw [Set.mem_iUnion] at hx
        push Not at hx
        simp only [hg_def]
        exact Finset.sum_eq_zero (fun B _ => hK_support B x (hx B))
    -- g is AI (sum of AI functions)
    · show RealAbsolutelyIntegrable g
      have hg_eq_sum : g = ∑ B : S, g_B B := by
        ext x; simp [hg_def]
      rw [hg_eq_sum]
      exact Finset.sum_induction _ RealAbsolutelyIntegrable
        (fun f g hf hg => hf.add hg) RealAbsolutelyIntegrable.zero_fun
        (fun B _ => hg_ai B)
    -- PreL1.norm (h - g) ≤ δ
    · -- Set up difference terms
      set diff_term : S → (EuclideanSpace' d → ℝ) :=
        fun B => c B • B.val.toSet.indicator' - g_B B with hdiff_term_def
      -- h - g = ∑ diff_term
      have hfg_eq' : h - g = ∑ B : S, diff_term B := by
        ext x
        simp only [Pi.sub_apply, hh_eq, hg_def, hdiff_term_def, Finset.sum_apply,
          Pi.smul_apply, Pi.sub_apply]
        rw [Finset.sum_sub_distrib]
      -- Prove by finset induction: AI of partial sum and norm bound
      suffices h_bound : ∀ (T : Finset S),
          RealAbsolutelyIntegrable (∑ B ∈ T, diff_term B) ∧
          PreL1.norm (∑ B ∈ T, diff_term B) ≤
          ∑ B ∈ T, PreL1.norm (diff_term B) by
        rw [hfg_eq']
        have h1 := (h_bound Finset.univ).2
        calc PreL1.norm (∑ B : S, diff_term B)
            ≤ ∑ B : S, PreL1.norm (diff_term B) := h1
          _ ≤ ∑ _B : S, (↑(δ / ↑S.card) : EReal) :=
              Finset.sum_le_sum (fun B _ => hg_norm B)
          _ = ↑δ := by
              rw [← EReal.coe_finset_sum (fun _ _ => le_of_lt hδ_per)]
              congr 1
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
                nsmul_eq_mul, mul_div_cancel₀ δ
                  (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hS_card_pos))]
      -- Prove the suffices by induction
      intro T
      induction T using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact ⟨RealAbsolutelyIntegrable.zero_fun, PreL1.norm_zero_le le_rfl⟩
      | @insert a T' haT ih =>
        rw [Finset.sum_insert haT, Finset.sum_insert haT]
        set f_a := diff_term a
        set sum_T := ∑ B ∈ T', diff_term B
        have hfa_ai : RealAbsolutelyIntegrable f_a := hterm_ai a
        have hsum_ai : RealAbsolutelyIntegrable sum_T := ih.1
        constructor
        · exact hfa_ai.add hsum_ai
        · -- Triangle inequality
          have h_eq1 : (f_a + sum_T) - sum_T = f_a := by
            ext x; simp [f_a, sum_T, Pi.add_apply, Pi.sub_apply]
          have h_eq2 : sum_T - 0 = sum_T := by ext x; simp
          have h_eq3 : (f_a + sum_T) - 0 = f_a + sum_T := by ext x; simp
          have hfg_ai' : RealAbsolutelyIntegrable ((f_a + sum_T) - sum_T) := by
            rw [h_eq1]; exact hfa_ai
          have hgh_ai' : RealAbsolutelyIntegrable (sum_T - 0) := by
            rw [h_eq2]; exact hsum_ai
          have hfg : PreL1.norm ((f_a + sum_T) - sum_T) ≤ PreL1.norm f_a := by rw [h_eq1]
          have hgh : PreL1.norm (sum_T - 0) ≤ PreL1.norm sum_T := by rw [h_eq2]
          calc PreL1.norm (f_a + sum_T)
              = PreL1.norm ((f_a + sum_T) - 0) := by congr 1; exact h_eq3.symm
            _ ≤ PreL1.norm f_a + PreL1.norm sum_T :=
                PreL1.norm_sub_le_add hfg_ai' hgh_ai' hfg hgh
            _ ≤ PreL1.norm f_a +
                ∑ B ∈ T', PreL1.norm (diff_term B) :=
                add_le_add le_rfl ih.2

/-- Theorem 1.3.20(iii) Approximation of $L^1$ functions by continuous compactly supported functions -/
theorem RealAbsolutelyIntegrable.approx_by_continuous_compact {d:ℕ} {f: EuclideanSpace' d → ℝ} (hf : RealAbsolutelyIntegrable f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : EuclideanSpace' d → ℝ), Continuous g ∧ CompactlySupported g ∧
        PreL1.norm (f - g) ≤ ε := by
  -- Step 1: approximate f by step function h
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨h, hh_step, hh_ai, hh_norm⟩ := hf.approx_by_step (ε / 2) hε2
  -- Step 4: approximate step function h by continuous compactly supported g
  obtain ⟨g, hg_cont, hg_cs, hg_ai, hg_norm⟩ :=
    RealStepFunction.approx_by_continuous_compact_aux hh_step hh_ai (ε / 2) hε2
  -- Step 5: combine via triangle inequality
  refine ⟨g, hg_cont, hg_cs, ?_⟩
  have h_combined := PreL1.norm_sub_le_add (hf.sub hh_ai) (hh_ai.sub hg_ai) hh_norm hg_norm
  calc PreL1.norm (f - g) ≤ ↑(ε / 2) + ↑(ε / 2) := h_combined
    _ = (ε : EReal) := by rw [← EReal.coe_add]; congr 1; linarith

theorem ComplexAbsolutelyIntegrable.approx_by_continuous_compact {d:ℕ} {f: EuclideanSpace' d → ℂ} (hf : ComplexAbsolutelyIntegrable f)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (g : EuclideanSpace' d → ℂ), Continuous g ∧ CompactlySupported g ∧
    PreL1.norm (f - g) ≤ ε := by
  -- Approximate real and imaginary parts within ε/2
  -- Use internal aux helpers to also get RealAbsolutelyIntegrable
  have hε2 : 0 < ε / 2 := half_pos hε
  have hε4 : 0 < ε / 2 / 2 := half_pos hε2
  -- Real part: step function approximation then continuous approximation
  obtain ⟨h_re, hh_re_step, hh_re_ai, hh_re_norm⟩ :=
    (ComplexAbsolutelyIntegrable.re f hf).approx_by_step (ε / 2 / 2) hε4
  obtain ⟨g_re, hg_re_cont, hg_re_cs, hg_re_ai, hg_re_norm'⟩ :=
    RealStepFunction.approx_by_continuous_compact_aux hh_re_step hh_re_ai (ε / 2 / 2) hε4
  have hg_re_norm : PreL1.norm (Complex.re_fun f - g_re) ≤ ↑(ε / 2) := by
    have := PreL1.norm_sub_le_add ((ComplexAbsolutelyIntegrable.re f hf).sub hh_re_ai)
      (hh_re_ai.sub hg_re_ai) hh_re_norm hg_re_norm'
    calc PreL1.norm (Complex.re_fun f - g_re)
        ≤ ↑(ε / 2 / 2) + ↑(ε / 2 / 2) := this
      _ = ↑(ε / 2) := by rw [← EReal.coe_add]; congr 1; linarith
  -- Imaginary part: step function approximation then continuous approximation
  obtain ⟨h_im, hh_im_step, hh_im_ai, hh_im_norm⟩ :=
    (ComplexAbsolutelyIntegrable.im f hf).approx_by_step (ε / 2 / 2) hε4
  obtain ⟨g_im, hg_im_cont, hg_im_cs, hg_im_ai, hg_im_norm'⟩ :=
    RealStepFunction.approx_by_continuous_compact_aux hh_im_step hh_im_ai (ε / 2 / 2) hε4
  have hg_im_norm : PreL1.norm (Complex.im_fun f - g_im) ≤ ↑(ε / 2) := by
    have := PreL1.norm_sub_le_add ((ComplexAbsolutelyIntegrable.im f hf).sub hh_im_ai)
      (hh_im_ai.sub hg_im_ai) hh_im_norm hg_im_norm'
    calc PreL1.norm (Complex.im_fun f - g_im)
        ≤ ↑(ε / 2 / 2) + ↑(ε / 2 / 2) := this
      _ = ↑(ε / 2) := by rw [← EReal.coe_add]; congr 1; linarith
  -- Construct complex approximation g = ↑g_re + I • ↑g_im
  set g : EuclideanSpace' d → ℂ :=
    Real.complex_fun g_re + Complex.I • Real.complex_fun g_im with hg_def
  have hg_re_eq : Complex.re_fun g = g_re := by
    ext x; simp only [Complex.re_fun, hg_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Real.complex_fun, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  have hg_im_eq : Complex.im_fun g = g_im := by
    ext x; simp only [Complex.im_fun, hg_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Real.complex_fun, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring
  -- g is continuous
  have hg_cont : Continuous g := by
    apply Continuous.add
    · exact Complex.continuous_ofReal.comp hg_re_cont
    · exact continuous_const.mul (Complex.continuous_ofReal.comp hg_im_cont)
  -- g is compactly supported
  have hg_cs : CompactlySupported g := by
    obtain ⟨K_re, hK_re_compact, hK_re_supp⟩ := hg_re_cs
    obtain ⟨K_im, hK_im_compact, hK_im_supp⟩ := hg_im_cs
    refine ⟨K_re ∪ K_im, hK_re_compact.union hK_im_compact, fun x hx => ?_⟩
    rw [Set.mem_union] at hx; push Not at hx
    simp only [hg_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.complex_fun]
    rw [hK_re_supp x hx.1, hK_im_supp x hx.2]
    simp
  -- g is absolutely integrable
  have hg_ai : ComplexAbsolutelyIntegrable g := by
    apply (ComplexAbsolutelyIntegrable.iff g).mpr
    exact ⟨hg_re_eq ▸ hg_re_ai, hg_im_eq ▸ hg_im_ai⟩
  refine ⟨g, hg_cont, hg_cs, ?_⟩
  -- Norm bound: PreL1.norm (f - g) ≤ ε
  show UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) ≤ (ε : EReal)
  have hfg_re : Complex.re_fun (f - g) = Complex.re_fun f - g_re := by
    ext x; simp only [Complex.re_fun, hg_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Real.complex_fun, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  have hfg_im : Complex.im_fun (f - g) = Complex.im_fun f - g_im := by
    ext x; simp only [Complex.im_fun, hg_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Real.complex_fun, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring
  have h_bound : ∀ x, EReal.abs_fun (f - g) x ≤
      (EReal.abs_fun (Complex.re_fun (f - g)) + EReal.abs_fun (Complex.im_fun (f - g))) x :=
    fun x => by
      simp only [EReal.abs_fun, Complex.re_fun, Complex.im_fun, Pi.add_apply]
      rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (by
        calc ‖(f - g) x‖ ≤ |((f - g) x).re| + |((f - g) x).im| :=
            Complex.norm_le_abs_re_add_abs_im _
          _ = ‖((f - g) x).re‖ + ‖((f - g) x).im‖ := by rw [Real.norm_eq_abs, Real.norm_eq_abs])
  have hfg_ai := hf.sub hg_ai
  have hfg_re_ai := ComplexAbsolutelyIntegrable.re (f - g) hfg_ai
  have hfg_im_ai := ComplexAbsolutelyIntegrable.im (f - g) hfg_ai
  have h_mono : UnsignedLebesgueIntegral (EReal.abs_fun (f - g)) ≤
      UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun (f - g)) +
                                EReal.abs_fun (Complex.im_fun (f - g))) :=
    LowerUnsignedLebesgueIntegral.mono hfg_ai.abs.1
      (hfg_re_ai.abs.1.add hfg_im_ai.abs.1) (AlmostAlways.ofAlways h_bound)
  have h_add : UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun (f - g)) +
      EReal.abs_fun (Complex.im_fun (f - g))) =
      UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun (f - g))) +
      UnsignedLebesgueIntegral (EReal.abs_fun (Complex.im_fun (f - g))) :=
    LowerUnsignedLebesgueIntegral.add hfg_re_ai.abs.1 hfg_im_ai.abs.1
      (hfg_re_ai.abs.1.add hfg_im_ai.abs.1)
  rw [h_add] at h_mono
  rw [show EReal.abs_fun (Complex.re_fun (f - g)) =
        EReal.abs_fun (Complex.re_fun f - g_re) from by rw [hfg_re],
      show EReal.abs_fun (Complex.im_fun (f - g)) =
        EReal.abs_fun (Complex.im_fun f - g_im) from by rw [hfg_im]] at h_mono
  calc UnsignedLebesgueIntegral (EReal.abs_fun (f - g))
      ≤ UnsignedLebesgueIntegral (EReal.abs_fun (Complex.re_fun f - g_re)) +
        UnsignedLebesgueIntegral (EReal.abs_fun (Complex.im_fun f - g_im)) := h_mono
    _ ≤ (↑(ε / 2) : EReal) + (↑(ε / 2) : EReal) := add_le_add hg_re_norm hg_im_norm
    _ = (ε : EReal) := by rw [← EReal.coe_add]; congr 1; linarith

def UniformlyConvergesTo {X Y:Type*} [PseudoMetricSpace Y] (f: ℕ → X → Y) (g: X → Y) : Prop := ∀ ε>0, ∃ N, ∀ n ≥ N, ∀ x, dist (f n x) (g x) ≤ ε

def UniformlyConvergesToOn {X Y:Type*} [PseudoMetricSpace Y] (f: ℕ → X → Y) (g: X → Y) (S: Set X): Prop := UniformlyConvergesTo (fun n (x:S) ↦ f n x.val) (fun x ↦ g x.val)

/-- Definition 1.3.21 (Locally uniform convergence) -/
def LocallyUniformlyConvergesTo {X Y:Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f: ℕ → X → Y) (g: X → Y) : Prop :=
  ∀ (K: Set X), Bornology.IsBounded K → UniformlyConvergesToOn f g K

/-- Remark 1.3.22 -/
theorem LocallyUniformlyConvergesTo.iff {d:ℕ} {Y:Type*} [PseudoMetricSpace Y] (f: ℕ → EuclideanSpace' d → Y) (g: EuclideanSpace' d → Y) :
  LocallyUniformlyConvergesTo f g ↔
  ∀ x₀, ∃ U: Set (EuclideanSpace' d), x₀ ∈ U ∧ IsOpen U ∧ UniformlyConvergesToOn f g U := by
  -- [Exercise solution]
  constructor
  · intro h x₀
    refine ⟨Metric.ball x₀ 1, Metric.mem_ball_self one_pos, Metric.isOpen_ball, ?_⟩
    exact h (Metric.ball x₀ 1) Metric.isBounded_ball
  · intro h K hK ε hε
    choose U hxU hU_open hU_unif using h
    have hK_compact : IsCompact (closure K) := hK.isCompact_closure
    have h_cover : closure K ⊆ ⋃ x₀ : EuclideanSpace' d, U x₀ := fun x _ =>
      Set.mem_iUnion.mpr ⟨x, hxU x⟩
    obtain ⟨t, ht_cover⟩ := hK_compact.elim_finite_subcover U hU_open h_cover
    choose N hN using fun x₀ => hU_unif x₀ ε hε
    refine ⟨t.sup N, fun n hn x => ?_⟩
    have hx_closure : x.val ∈ closure K := subset_closure x.prop
    obtain ⟨x₀, hx₀_t, hx_U⟩ := Set.mem_iUnion₂.mp (ht_cover hx_closure)
    have hn_x₀ : N x₀ ≤ n := le_trans (Finset.le_sup hx₀_t) hn
    exact hN x₀ n hn_x₀ ⟨x.val, hx_U⟩

def LocallyUniformlyConvergesToOn {X Y:Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f: ℕ → X → Y) (g: X → Y) (S: Set X): Prop :=
  LocallyUniformlyConvergesTo (fun n (x:S) ↦ f n x.val) (fun x ↦ g x.val)

/-- Example 1.3.23 -/
example : LocallyUniformlyConvergesTo (fun n (x:EuclideanSpace' 1) ↦ x.toReal / n) (fun x ↦ 0) := by
  -- [Exercise solution]
  intro K hK ε hε
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace' 1)] at hK
  obtain ⟨R, hKR⟩ := hK
  have hR_nonneg : 0 ≤ max R 1 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max R 1 / ε)
  refine ⟨max N 1, fun n hn x => ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn))
  have hx_norm : ‖x.val‖ ≤ R := by
    have := hKR x.prop
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hx_abs : |x.val.toReal| ≤ max R 1 := by
    calc |x.val.toReal| = |x.val ⟨0, by simp⟩| := rfl
      _ ≤ ‖x.val‖ := EuclideanSpace'.coord_le_norm x.val ⟨0, by simp⟩
      _ ≤ R := hx_norm
      _ ≤ max R 1 := le_max_left R 1
  have hN_le_n : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left N 1) hn)
  have hR_div : max R 1 / n ≤ ε := by
    rw [div_le_iff₀ hn_pos]
    have h_lt : max R 1 < ε * n := by
      have h1 : max R 1 / ε < N := hN
      rw [div_lt_iff₀ hε] at h1
      nlinarith
    linarith
  simp only [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast]
  calc |x.val.toReal| / (n : ℝ) ≤ max R 1 / n := div_le_div_of_nonneg_right hx_abs hn_pos.le
    _ ≤ ε := hR_div

example : ¬ UniformlyConvergesTo (fun n (x:EuclideanSpace' 1) ↦ x.toReal / n) (fun x ↦ 0) := by
  -- [Exercise solution]
  intro h
  obtain ⟨N, hN⟩ := h 1 one_pos
  let n : ℕ := max N 1
  have hn_ge : N ≤ n := le_max_left N 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
  let x : EuclideanSpace' 1 := Real.toEuclideanSpace' (2 * n : ℝ)
  have h_dist := hN n hn_ge x
  simp only [Real.dist_eq, sub_zero, x, Real.toEuclideanSpace', EuclideanSpace'.toReal,
    Equiv.apply_symm_apply] at h_dist
  rw [mul_div_cancel_right₀ (2 : ℝ) (ne_of_gt hn_pos), abs_of_pos two_pos] at h_dist
  linarith

/-- Example 1.3.24 -/
example : LocallyUniformlyConvergesTo (fun N (x:EuclideanSpace' 1) ↦ ∑ n ∈ Finset.range N, x.toReal^n / n.factorial) (fun x ↦ x.toReal.exp) := by
  -- [Exercise solution]
  intro K hK ε hε
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace' 1)] at hK
  obtain ⟨R, hKR⟩ := hK
  let M : ℝ := max R 0
  have hM_nonneg : 0 ≤ M := le_max_right R 0
  have h_exp_eq : ∀ y : ℝ, y.exp = ∑' n : ℕ, y ^ n / n.factorial := by
    intro y
    have h1 : Filter.atTop.Tendsto (fun N => ∑ n ∈ Finset.range N, (y : ℂ) ^ n / n.factorial)
        (nhds (Complex.exp y)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := CauSeq.equiv_lim (Complex.exp' (y : ℂ)) δ hδ
      refine ⟨N, fun n hn => ?_⟩
      simpa [Complex.dist_eq, Complex.exp_def, Complex.exp'] using hN n hn
    have h2 : Filter.atTop.Tendsto (fun N => ∑ n ∈ Finset.range N, y ^ n / n.factorial)
        (nhds y.exp) := by
      have hre := Complex.continuous_re.continuousAt.tendsto.comp h1
      simpa [Function.comp_def, Complex.exp_ofReal_re, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
    exact tendsto_nhds_unique h2 (Real.summable_pow_div_factorial y).hasSum.tendsto_sum_nat
  have h_sum_M : Summable (fun n : ℕ => M ^ n / n.factorial) := Real.summable_pow_div_factorial M
  have hM_eq : M.exp = ∑' n : ℕ, M ^ n / n.factorial := h_exp_eq M
  have h_tendsto : Filter.atTop.Tendsto (fun N => ∑ n ∈ Finset.range N, M ^ n / n.factorial) (nhds M.exp) := by
    rw [hM_eq]
    exact h_sum_M.hasSum.tendsto_sum_nat
  have h_diff_tendsto : Filter.atTop.Tendsto (fun N => M.exp - ∑ n ∈ Finset.range N, M ^ n / n.factorial) (nhds 0) := by
    have h_sub := tendsto_const_nhds (x := M.exp) |>.sub h_tendsto
    simpa [sub_self] using h_sub
  rw [Metric.tendsto_atTop] at h_diff_tendsto
  obtain ⟨N₀, hN₀⟩ := h_diff_tendsto ε hε
  refine ⟨N₀, fun N hN x => ?_⟩
  have hx_norm : ‖x.val‖ ≤ R := by
    have := hKR x.prop
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hx_abs : |x.val.toReal| ≤ M := by
    calc |x.val.toReal| = |x.val ⟨0, by simp⟩| := rfl
      _ ≤ ‖x.val‖ := EuclideanSpace'.coord_le_norm x.val ⟨0, by simp⟩
      _ ≤ R := hx_norm
      _ ≤ M := le_max_left R 0
  have h_sum_x : Summable (fun n : ℕ => x.val.toReal ^ n / n.factorial) :=
    Real.summable_pow_div_factorial x.val.toReal
  have hx_eq : x.val.toReal.exp = ∑' n : ℕ, x.val.toReal ^ n / n.factorial := h_exp_eq x.val.toReal
  have h_tail_x : x.val.toReal.exp - ∑ n ∈ Finset.range N, x.val.toReal ^ n / n.factorial =
      ∑' n : ℕ, x.val.toReal ^ (N + n) / (N + n).factorial := by
    have h_split := h_sum_x.sum_add_tsum_nat_add N
    simp_rw [Nat.add_comm _ N] at h_split
    rw [← hx_eq] at h_split
    linarith
  have h_tail_M : M.exp - ∑ n ∈ Finset.range N, M ^ n / n.factorial =
      ∑' n : ℕ, M ^ (N + n) / (N + n).factorial := by
    have h_split := h_sum_M.sum_add_tsum_nat_add N
    simp_rw [Nat.add_comm _ N] at h_split
    rw [← hM_eq] at h_split
    linarith
  have h_sum_tail_x : Summable (fun n : ℕ => ‖x.val.toReal ^ (N + n) / (N + n).factorial‖) :=
    (h_sum_x.comp_injective (fun a b hab => by omega)).norm
  have h_sum_tail_M : Summable (fun n : ℕ => M ^ (N + n) / (N + n).factorial) :=
    h_sum_M.comp_injective (fun a b hab => by omega)
  have h_dist_le : dist (∑ n ∈ Finset.range N, x.val.toReal ^ n / n.factorial) x.val.toReal.exp ≤
      M.exp - ∑ n ∈ Finset.range N, M ^ n / n.factorial := by
    rw [dist_comm, Real.dist_eq, ← Real.norm_eq_abs, h_tail_x]
    calc ‖∑' n : ℕ, x.val.toReal ^ (N + n) / (N + n).factorial‖
        ≤ ∑' n : ℕ, ‖x.val.toReal ^ (N + n) / (N + n).factorial‖ := norm_tsum_le_tsum_norm h_sum_tail_x
      _ ≤ ∑' n : ℕ, M ^ (N + n) / (N + n).factorial := by
          apply Summable.tsum_le_tsum _ h_sum_tail_x h_sum_tail_M
          intro n
          rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
          apply div_le_div_of_nonneg_right
          · exact pow_le_pow_left₀ (abs_nonneg _) hx_abs _
          · positivity
      _ = M.exp - ∑ n ∈ Finset.range N, M ^ n / n.factorial := h_tail_M.symm
  have h_M_bound := hN₀ N hN
  rw [Real.dist_eq, sub_zero] at h_M_bound
  have h_M_nonneg : 0 ≤ M.exp - ∑ n ∈ Finset.range N, M ^ n / n.factorial := by
    rw [h_tail_M]
    exact tsum_nonneg (fun n => by positivity)
  rw [abs_of_nonneg h_M_nonneg] at h_M_bound
  exact le_trans h_dist_le (le_of_lt h_M_bound)

example : PointwiseConvergesTo (fun N (x:EuclideanSpace' 1) ↦ ∑ n ∈ Finset.range N, x.toReal^n / n.factorial) (fun x ↦ x.toReal.exp) := by
  -- [Exercise solution]
  intro x
  dsimp only
  have h1 : Filter.atTop.Tendsto (fun N => ∑ n ∈ Finset.range N, (x.toReal : ℂ) ^ n / n.factorial)
      (nhds (Complex.exp x.toReal)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := CauSeq.equiv_lim (Complex.exp' (x.toReal : ℂ)) δ hδ
    refine ⟨N, fun n hn => ?_⟩
    simpa [Complex.dist_eq, Complex.exp_def, Complex.exp'] using hN n hn
  have hre := Complex.continuous_re.continuousAt.tendsto.comp h1
  simpa [Function.comp_def, Complex.exp_ofReal_re, ← Complex.ofReal_pow, Complex.ofReal_re] using hre

example : ¬ UniformlyConvergesTo (fun N (x:EuclideanSpace' 1) ↦ ∑ n ∈ Finset.range N, x.toReal^n / n.factorial) (fun x ↦ x.toReal.exp) := by
  -- [Exercise solution]
  intro h
  obtain ⟨N, hN⟩ := h 1 one_pos
  let R : ℝ := 2 * ((N + 1).factorial : ℝ) + 1
  have hR_ge_one : 1 ≤ R := by
    have : (0 : ℝ) ≤ ((N + 1).factorial : ℝ) := Nat.cast_nonneg _
    linarith
  have hR_pos : 0 < R := by linarith
  let x : EuclideanSpace' 1 := Real.toEuclideanSpace' R
  have h_dist := hN N le_rfl x
  simp only [x, Real.toEuclideanSpace', EuclideanSpace'.toReal, Equiv.apply_symm_apply] at h_dist
  have h_le_exp : ∑ n ∈ Finset.range (N + 2), R ^ n / n.factorial ≤ R.exp :=
    Real.sum_le_exp_of_nonneg hR_pos.le (N + 2)
  have h_split : ∑ n ∈ Finset.range (N + 2), R ^ n / n.factorial =
      (∑ n ∈ Finset.range N, R ^ n / n.factorial) + R ^ N / N.factorial + R ^ (N + 1) / (N + 1).factorial := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h_pow_ge : R ≤ R ^ (N + 1) := le_self_pow₀ hR_ge_one (Nat.succ_ne_zero N)
  have h_term_gt : 2 < R ^ (N + 1) / (N + 1).factorial := by
    have hfac_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [lt_div_iff₀ hfac_pos]
    dsimp [R] at h_pow_ge ⊢
    linarith
  have h_RN_nonneg : 0 ≤ R ^ N / N.factorial := by positivity
  have h_diff_gt : 2 < R.exp - ∑ n ∈ Finset.range N, R ^ n / n.factorial := by linarith
  rw [dist_comm, Real.dist_eq, abs_of_pos (by linarith)] at h_dist
  linarith

/-- Example 1.3.25 -/
example : PointwiseConvergesTo (fun n (x:EuclideanSpace' 1) ↦ if x.toReal > 0 then 1 / (n * x.toReal) else 0) (fun x ↦ 0) := by
  -- [Exercise solution]
  intro x
  by_cases hx : x.toReal > 0
  · simp only [hx, ↓reduceIte]
    have h_inv : Filter.atTop.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h_mul : Filter.atTop.Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (x.toReal)⁻¹) (nhds (0 * (x.toReal)⁻¹)) :=
      h_inv.mul_const _
    simpa [one_div, mul_inv, zero_mul, mul_comm] using h_mul
  · simp only [hx, ↓reduceIte]
    exact tendsto_const_nhds

example : ¬ LocallyUniformlyConvergesTo (fun n (x:EuclideanSpace' 1) ↦ if x.toReal > 0 then 1 / (n * x.toReal) else 0) (fun x ↦ 0) := by
  -- [Exercise solution]
  intro h
  have h_ball := h (Metric.ball (0 : EuclideanSpace' 1) 1) Metric.isBounded_ball (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := h_ball
  let n : ℕ := max N 1
  have hn_ge : N ≤ n := le_max_left N 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
  let r : ℝ := 1 / (2 * (n : ℝ))
  have hr_pos : 0 < r := by positivity
  have hr_lt_one : r < 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 1
    dsimp [r]
    rw [div_lt_one (by positivity)]
    linarith
  let x : EuclideanSpace' 1 := Real.toEuclideanSpace' r
  have hx_mem : x ∈ Metric.ball (0 : EuclideanSpace' 1) 1 := by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace'.norm_eq]
    have h_sq : (∑ i : Fin 1, (x i) ^ 2) = r ^ 2 := by
      simp [x, Real.toEuclideanSpace']
    rw [h_sq, Real.sqrt_sq hr_pos.le]
    exact hr_lt_one
  have h_dist := hN n hn_ge ⟨x, hx_mem⟩
  dsimp only at h_dist
  have hx_real : x.toReal = r := by
    simp [x, Real.toEuclideanSpace', EuclideanSpace'.toReal]
  rw [hx_real] at h_dist
  simp only [hr_pos, ↓reduceIte, Real.dist_eq, sub_zero] at h_dist
  have h_val : 1 / ((n : ℝ) * r) = 2 := by
    dsimp [r]
    field_simp [ne_of_gt hn_pos]
  rw [h_val, abs_of_pos two_pos] at h_dist
  linarith

-- Helper for Egorov's theorem: uniform convergence outside a small set on a finite-measure set
private lemma egorov_finite_measure {d:ℕ} {f : ℕ → EuclideanSpace' d → ℂ} {g : EuclideanSpace' d → ℂ}
  (hf: ∀ n, ComplexMeasurable (f n))
  (hfg: PointwiseAeConvergesTo f g)
  (S: Set (EuclideanSpace' d))
  (hSm: LebesgueMeasurable S)
  (hS: Lebesgue_measure S < ⊤)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (E: Set (EuclideanSpace' d)), LebesgueMeasurable E ∧
    Lebesgue_measure E ≤ ε ∧
    UniformlyConvergesToOn f g (S ∩ Eᶜ) := by
  have hg_meas : ComplexMeasurable g := ComplexMeasurable.aeLimit f hf hfg
  -- For each k, n, define A k n = S ∩ { x | 1 / (k + 1) ≤ ‖f n x - g x‖ }
  let A : ℕ → ℕ → Set (EuclideanSpace' d) :=
    fun k n => S ∩ { x | 1 / ((k : ℝ) + 1) ≤ ‖f n x - g x‖ }
  have hA_meas : ∀ k n, LebesgueMeasurable (A k n) := by
    intro k n
    apply LebesgueMeasurable.inter hSm
    have h_diff_meas : ComplexMeasurable (f n - g) := ComplexMeasurable.sub (hf n) hg_meas
    have h_iff := (ComplexMeasurable.TFAE (f := f n - g)).out 1 6
    have h_closed : IsClosed { z : ℂ | 1 / ((k : ℝ) + 1) ≤ ‖z‖ } :=
      isClosed_Ici.preimage continuous_norm
    simpa [Set.preimage, Pi.sub_apply] using h_iff.mp h_diff_meas _ h_closed
  -- Define B k N = ⋃ m, A k (N + m)
  let B : ℕ → ℕ → Set (EuclideanSpace' d) := fun k N => ⋃ m : ℕ, A k (N + m)
  have hB_meas : ∀ k N, LebesgueMeasurable (B k N) := fun k N =>
    LebesgueMeasurable.countable_union (fun m => hA_meas k (N + m))
  have hB_mono : ∀ k N, B k (N + 1) ⊆ B k N := by
    intro k N x hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨m + 1, by simpa [Nat.add_assoc, Nat.add_comm 1 m] using hm⟩
  have hB_fin : ∀ k, ∃ N, Lebesgue_measure (B k N) < ⊤ := by
    intro k
    refine ⟨0, lt_of_le_of_lt (Lebesgue_outer_measure.mono ?_) hS⟩
    intro x hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    exact hm.1
  -- The intersection ⋂ N, B k N is contained in the non-convergence null set
  have hB_inter_null : ∀ k, Lebesgue_measure (⋂ N, B k N) = 0 := by
    intro k
    have h_sub : (⋂ N, B k N) ⊆ { x | ¬ Filter.atTop.Tendsto (fun n => f n x) (nhds (g x)) } := by
      intro x hx h_tendsto
      rw [Metric.tendsto_atTop] at h_tendsto
      obtain ⟨N, hN⟩ := h_tendsto (1 / ((k : ℝ) + 1)) (by positivity)
      have hxN := Set.mem_iInter.mp hx N
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hxN
      have h_dist := hN (N + m) (Nat.le_add_right N m)
      rw [Complex.dist_eq] at h_dist
      exact not_lt_of_ge hm.2 h_dist
    have h_le : Lebesgue_outer_measure (⋂ N, B k N) ≤ 0 := by
      calc Lebesgue_outer_measure (⋂ N, B k N)
          ≤ Lebesgue_outer_measure { x | ¬ Filter.atTop.Tendsto (fun n => f n x) (nhds (g x)) } :=
            Lebesgue_outer_measure.mono h_sub
        _ = 0 := hfg
    exact le_antisymm h_le (Lebesgue_outer_measure.nonneg _)
  -- By downward monotone convergence, Lebesgue_measure (B k N) → 0
  have hN_exists : ∀ k : ℕ, ∃ N : ℕ, Lebesgue_measure (B k N) ≤ ((ε / 2 ^ (k + 1) : ℝ) : EReal) := by
    intro k
    have h_tendsto := Lebesgue_measure.downward_monotone_convergence (hB_meas k) (hB_mono k) (hB_fin k)
    rw [hB_inter_null k] at h_tendsto
    have h_pos : (0 : EReal) < ((ε / 2 ^ (k + 1) : ℝ) : EReal) := EReal.coe_pos.mpr (by positivity)
    have h_ev : Filter.atTop.Eventually (fun N => Lebesgue_measure (B k N) < ((ε / 2 ^ (k + 1) : ℝ) : EReal)) :=
      h_tendsto.eventually (Iio_mem_nhds h_pos)
    obtain ⟨N, hN⟩ := h_ev.exists_forall_of_atTop
    exact ⟨N, le_of_lt (hN N le_rfl)⟩
  choose N hN_bound using hN_exists
  -- Set E = ⋃ k, B k (N k)
  let E : Set (EuclideanSpace' d) := ⋃ k : ℕ, B k (N k)
  refine ⟨E, LebesgueMeasurable.countable_union (fun k => hB_meas k (N k)), ?_, ?_⟩
  · -- Measure bound: Lebesgue_measure E ≤ ε
    calc Lebesgue_measure E
        ≤ ∑' k : ℕ, Lebesgue_measure (B k (N k)) := Lebesgue_outer_measure.union_le _
      _ ≤ ∑' k : ℕ, ((ε / 2 ^ (k + 1) : ℝ) : EReal) := by
          apply EReal.tsum_le_coe_tsum_of_forall_le
          · intro k; exact Lebesgue_outer_measure.nonneg _
          · intro k; positivity
          · exact (summable_geometric_two' ε).congr (fun k => by ring)
          · exact hN_bound
      _ = (ε : EReal) := by
          have h_sum : ∑' k : ℕ, ε / 2 ^ (k + 1) = ε := tsum_geometric_eps ε hε
          have h_summable : Summable (fun k : ℕ => ε / 2 ^ (k + 1)) :=
            (summable_geometric_two' ε).congr (fun k => by ring)
          rw [← EReal.coe_tsum_of_nonneg (fun k => by positivity) h_summable, h_sum]
  · -- Uniform convergence on S ∩ Eᶜ
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨N k, fun n hn x => ?_⟩
    have hxS : x.val ∈ S := x.prop.1
    have hxE : x.val ∉ E := x.prop.2
    have hxB : x.val ∉ B k (N k) := fun h => hxE (Set.mem_iUnion.mpr ⟨k, h⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_comm m (N k)]
    have hxA : x.val ∉ A k (N k + m) := fun h => hxB (Set.mem_iUnion.mpr ⟨m, h⟩)
    have h_lt : ‖f (N k + m) x.val - g x.val‖ < 1 / ((k : ℝ) + 1) := by
      by_contra h_ge
      push Not at h_ge
      exact hxA ⟨hxS, h_ge⟩
    rw [Complex.dist_eq]
    exact le_of_lt (lt_trans h_lt hk)

/-- Theorem 1.3.26 (Egorov's theorem). -/
theorem PointwiseAeConvergesTo.locallyUniformlyConverges_outside_small {d:ℕ} {f : ℕ → EuclideanSpace' d → ℂ} {g : EuclideanSpace' d → ℂ}
  (hf: ∀ n, ComplexMeasurable (f n))
  (hfg: PointwiseAeConvergesTo f g)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (E: Set (EuclideanSpace' d)), LebesgueMeasurable E ∧
    Lebesgue_measure E ≤ ε ∧
    LocallyUniformlyConvergesToOn f g Eᶜ := by
  -- [Exercise solution]
  have hS_meas : ∀ m : ℕ, LebesgueMeasurable (Metric.closedBall (0 : EuclideanSpace' d) m) :=
    fun m => LebesgueMeasurable.closedBall 0 m
  have hS_fin : ∀ m : ℕ, Lebesgue_measure (Metric.closedBall (0 : EuclideanSpace' d) m) < ⊤ := by
    intro m
    obtain ⟨A, hA_elem, h_sub⟩ := IsElementary.contains_bounded (Metric.isBounded_closedBall (x := (0 : EuclideanSpace' d)) (r := (m : ℝ)))
    calc Lebesgue_measure (Metric.closedBall (0 : EuclideanSpace' d) m)
        ≤ Lebesgue_outer_measure A := Lebesgue_outer_measure.mono h_sub
      _ = ↑hA_elem.measure := Lebesgue_outer_measure.elementary A hA_elem
      _ < ⊤ := EReal.coe_lt_top _
  have h_egorov : ∀ m : ℕ, ∃ E_m : Set (EuclideanSpace' d), LebesgueMeasurable E_m ∧
      Lebesgue_measure E_m ≤ ((ε / 2 ^ (m + 1) : ℝ) : EReal) ∧
      UniformlyConvergesToOn f g (Metric.closedBall (0 : EuclideanSpace' d) m ∩ E_mᶜ) :=
    fun m => egorov_finite_measure hf hfg (Metric.closedBall 0 m) (hS_meas m) (hS_fin m)
      (ε / 2 ^ (m + 1)) (by positivity)
  choose E_m hE_meas hE_bound hE_unif using h_egorov
  let E : Set (EuclideanSpace' d) := ⋃ m : ℕ, E_m m
  refine ⟨E, LebesgueMeasurable.countable_union hE_meas, ?_, ?_⟩
  · calc Lebesgue_measure E
        ≤ ∑' m : ℕ, Lebesgue_measure (E_m m) := Lebesgue_outer_measure.union_le _
      _ ≤ ∑' m : ℕ, ((ε / 2 ^ (m + 1) : ℝ) : EReal) := by
          apply EReal.tsum_le_coe_tsum_of_forall_le
          · intro m; exact Lebesgue_outer_measure.nonneg _
          · intro m; positivity
          · exact (summable_geometric_two' ε).congr (fun m => by ring)
          · exact hE_bound
      _ = (ε : EReal) := by
          have h_sum : ∑' m : ℕ, ε / 2 ^ (m + 1) = ε := tsum_geometric_eps ε hε
          have h_summable : Summable (fun m : ℕ => ε / 2 ^ (m + 1)) :=
            (summable_geometric_two' ε).congr (fun m => by ring)
          rw [← EReal.coe_tsum_of_nonneg (fun m => by positivity) h_summable, h_sum]
  · intro K hK δ hδ
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hK
    have hK_val : Bornology.IsBounded (Subtype.val '' K) := by
      rw [Metric.isBounded_iff]
      refine ⟨C, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact hC hx hy
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace' d)] at hK_val
    obtain ⟨R, hKR⟩ := hK_val
    obtain ⟨m, hm⟩ := exists_nat_ge R
    obtain ⟨N, hN⟩ := hE_unif m δ hδ
    refine ⟨N, fun n hn x => ?_⟩
    have hx_ball : x.val.val ∈ Metric.closedBall (0 : EuclideanSpace' d) m := by
      have hx_R := hKR ⟨x.val, x.prop, rfl⟩
      exact Metric.closedBall_subset_closedBall hm hx_R
    have hx_not_Em : x.val.val ∉ E_m m := fun h => x.val.prop (Set.mem_iUnion.mpr ⟨m, h⟩)
    exact hN n hn ⟨x.val.val, hx_ball, hx_not_Em⟩

/-- The exceptional set in Egorov's theorem cannot be taken to be null -/
example : ∃ (d:ℕ) (f : ℕ → EuclideanSpace' d → ℝ) (g : EuclideanSpace' d → ℝ),
    (∀ n, RealMeasurable (f n)) ∧
    PointwiseAeConvergesTo f g ∧
    ∀ (E: Set (EuclideanSpace' d)), LebesgueMeasurable E ∧
      Lebesgue_measure E = 0 →
      ¬ LocallyUniformlyConvergesToOn f g Eᶜ := by
  -- [Exercise solution]
  let B : Box 1 := BoundedInterval.Ico 0 1
  let f : ℕ → EuclideanSpace' 1 → ℝ := fun n x => (x.toReal ^ n) * B.toSet.indicator' x
  let g : EuclideanSpace' 1 → ℝ := fun _ => 0
  refine ⟨1, f, g, ?_, ?_, ?_⟩
  · intro n
    have h_pow : RealMeasurable (fun x : EuclideanSpace' 1 => x.toReal ^ n) :=
      Continuous.RealMeasurable ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) ⟨0, by simp⟩).pow n)
    have h_ind : RealMeasurable B.toSet.indicator' := by
      refine ⟨fun _ => B.toSet.indicator', fun _ => ?_, fun _ => tendsto_const_nhds⟩
      exact ⟨1, fun _ => 1, fun _ => B.toSet,
        fun _ => Jordan_measurable.lebesgue (IsElementary.jordanMeasurable (IsElementary.box B)), by
        ext x; simp⟩
    exact RealMeasurable.mul h_pow h_ind
  · apply AlmostAlways.ofAlways
    intro x
    by_cases hx : x ∈ B.toSet
    · have hx_mem : x.toReal ∈ Set.Ico (0 : ℝ) 1 := by
        rw [BoundedInterval.coe_of_box] at hx
        obtain ⟨r, hr, rfl⟩ := hx
        simpa [Real.toEuclideanSpace', EuclideanSpace'.toReal] using hr
      simp only [f, g, Set.indicator'_of_mem hx, mul_one]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hx_mem.1 hx_mem.2
    · simp only [f, g, Set.indicator'_of_notMem hx, mul_zero]
      exact tendsto_const_nhds
  · intro E ⟨_, hE_null⟩ h_loc
    let K : Set (↥Eᶜ) := { x : ↥Eᶜ | x.val ∈ B.toSet }
    have hK_bdd : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff]
      refine ⟨1, fun x hx y hy => ?_⟩
      have hx' : x.val.toReal ∈ Set.Ico (0 : ℝ) 1 := by
        have hmem : x.val ∈ B.toSet := hx
        rw [BoundedInterval.coe_of_box] at hmem
        obtain ⟨r, hr, hrx⟩ := hmem
        rw [← hrx]
        simpa [Real.toEuclideanSpace', EuclideanSpace'.toReal] using hr
      have hy' : y.val.toReal ∈ Set.Ico (0 : ℝ) 1 := by
        have hmem : y.val ∈ B.toSet := hy
        rw [BoundedInterval.coe_of_box] at hmem
        obtain ⟨r, hr, hry⟩ := hmem
        rw [← hry]
        simpa [Real.toEuclideanSpace', EuclideanSpace'.toReal] using hr
      change dist x.val y.val ≤ 1
      rw [dist_eq_norm, EuclideanSpace'.norm_eq]
      have h_sq : (∑ i : Fin 1, ((x.val - y.val) i) ^ 2) = (x.val.toReal - y.val.toReal) ^ 2 := by
        simp [EuclideanSpace'.toReal]
      rw [h_sq, Real.sqrt_sq_eq_abs, abs_le]
      constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]
    obtain ⟨N, hN⟩ := h_loc K hK_bdd (1 / 2) (by norm_num)
    let n : ℕ := max N 1
    have hn_ge : N ≤ n := le_max_left N 1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
    let a : ℝ := 1 - 1 / (4 * (n : ℝ))
    have ha_lt : a < 1 := by dsimp [a]; linarith [show (0 : ℝ) < 1 / (4 * (n : ℝ)) by positivity]
    have ha_ge : 3 / 4 ≤ a := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 1
      have h2 : 1 / (4 * (n : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      dsimp [a]; linarith
    let I : Box 1 := BoundedInterval.Ioo a 1
    have hI_meas : Lebesgue_measure I.toSet = (1 - a : ℝ) := by
      unfold Lebesgue_measure
      rw [Lebesgue_outer_measure.elementary _ (IsElementary.box I), IsElementary.measure_of_box]
      simp [I, Box.volume_of_interval, BoundedInterval.length, max_eq_left (sub_nonneg.mpr ha_lt.le)]
    have h_not_sub : ¬ (I.toSet ⊆ E) := by
      intro hsub
      have h_pos : (0 : EReal) < ((1 - a : ℝ) : EReal) := EReal.coe_pos.mpr (sub_pos.mpr ha_lt)
      have h_le : ((1 - a : ℝ) : EReal) ≤ 0 := by
        calc ((1 - a : ℝ) : EReal)
            = Lebesgue_measure I.toSet := hI_meas.symm
          _ ≤ Lebesgue_measure E := Lebesgue_outer_measure.mono hsub
          _ = 0 := hE_null
      exact not_lt_of_ge h_le h_pos
    obtain ⟨x, hxI, hxE⟩ := Set.not_subset.mp h_not_sub
    have hx_Ioo : x.toReal ∈ Set.Ioo a 1 := by
      rw [BoundedInterval.coe_of_box] at hxI
      obtain ⟨r, hr, rfl⟩ := hxI
      simpa [Real.toEuclideanSpace', EuclideanSpace'.toReal] using hr
    have hx_B : x ∈ B.toSet := by
      rw [BoundedInterval.coe_of_box]
      refine ⟨x.toReal, ⟨by linarith [hx_Ioo.1, ha_ge], hx_Ioo.2⟩, ?_⟩
      exact EuclideanSpace'.equiv_Real.symm_apply_apply x
    have hx_K : (⟨x, hxE⟩ : ↥Eᶜ) ∈ K := hx_B
    have h_dist := hN n hn_ge ⟨⟨x, hxE⟩, hx_K⟩
    have h_pow_ge : 3 / 4 ≤ x.toReal ^ n := by
      have h_bernoulli : (1 : ℝ) + (n : ℝ) * (-1 / (4 * (n : ℝ))) ≤ (1 + (-1 / (4 * (n : ℝ)))) ^ n :=
        one_add_mul_le_pow (by
          have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 1
          have h2 : 1 / (4 * (n : ℝ)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          rw [neg_div]
          linarith) n
      have h_eq1 : (1 : ℝ) + (-1 / (4 * (n : ℝ))) = a := by dsimp [a]; ring
      have h_eq2 : (1 : ℝ) + (n : ℝ) * (-1 / (4 * (n : ℝ))) = 3 / 4 := by
        field_simp [ne_of_gt hn_pos]; ring
      rw [h_eq1, h_eq2] at h_bernoulli
      have h_mono : a ^ n ≤ x.toReal ^ n :=
        pow_le_pow_left₀ (by linarith) hx_Ioo.1.le n
      linarith
    simp only [f, g, Set.indicator'_of_mem hx_B, mul_one, Real.dist_eq, sub_zero] at h_dist
    rw [abs_of_nonneg (by positivity)] at h_dist
    linarith

/-- Remark 1.3.27: Local uniform convergence in Egorov's theorem cannot be upgraded to uniform convergence -/
example : ∃ (d:ℕ) (f : ℕ → EuclideanSpace' d → ℝ) (g : EuclideanSpace' d → ℝ),
    (∀ n, RealMeasurable (f n)) ∧
    PointwiseAeConvergesTo f g ∧
    ∃ (ε : ℝ) (hε : 0 < ε),
      ∀ (E: Set (EuclideanSpace' d)), LebesgueMeasurable E ∧
        Lebesgue_measure E ≤ ε →
        ¬ UniformlyConvergesToOn f g Eᶜ := by
  -- [Exercise solution]
  let B : ℕ → Box 1 := fun n => BoundedInterval.Ico (n : ℝ) ((n : ℝ) + 1)
  let f : ℕ → EuclideanSpace' 1 → ℝ := fun n x => (B n).toSet.indicator' x
  let g : EuclideanSpace' 1 → ℝ := fun _ => 0
  refine ⟨1, f, g, ?_, ?_, 1 / 2, by norm_num, ?_⟩
  · intro n
    refine ⟨fun _ => f n, fun _ => ?_, fun _ => tendsto_const_nhds⟩
    exact ⟨1, fun _ => 1, fun _ => (B n).toSet,
      fun _ => Jordan_measurable.lebesgue (IsElementary.jordanMeasurable (IsElementary.box (B n))), by
      ext x; simp [f]⟩
  · apply AlmostAlways.ofAlways
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt x.toReal
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hx_not : x ∉ (B n).toSet := by
      intro hx
      have hx0 := hx ⟨0, by simp⟩
      simp only [B, BoundedInterval.set_Ico, Set.mem_Ico] at hx0
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have : x.toReal = x ⟨0, by simp⟩ := rfl
      linarith
    simp only [f, g, Set.indicator'_of_notMem hx_not]
  · intro E ⟨_, hE_le⟩ h_unif
    obtain ⟨N, hN⟩ := h_unif (1 / 2) (by norm_num)
    have hBN_meas : Lebesgue_measure (B N).toSet = 1 := by
      unfold Lebesgue_measure
      rw [Lebesgue_outer_measure.elementary _ (IsElementary.box (B N)), IsElementary.measure_of_box]
      simp [B, Box.volume_of_interval, BoundedInterval.length]
    have h_not_sub : ¬ ((B N).toSet ⊆ E) := by
      intro hsub
      have h1 : (1 : EReal) ≤ (1 / 2 : ℝ) := by
        calc (1 : EReal)
            = Lebesgue_measure (B N).toSet := hBN_meas.symm
          _ ≤ Lebesgue_measure E := Lebesgue_outer_measure.mono hsub
          _ ≤ (1 / 2 : ℝ) := hE_le
      have h2 := EReal.coe_le_coe_iff.mp h1
      norm_num at h2
    obtain ⟨x, hxB, hxE⟩ := Set.not_subset.mp h_not_sub
    have h_dist := hN N le_rfl ⟨x, hxE⟩
    simp only [f, g, Set.indicator'_of_mem hxB, Real.dist_eq, sub_zero, abs_one] at h_dist
    norm_num at h_dist

/-- But uniform convergence can be recovered on a fixed set of finite measure -/
theorem PointwiseAeConvergesTo.uniformlyConverges_outside_small {d:ℕ} {f : ℕ → EuclideanSpace' d → ℂ} {g : EuclideanSpace' d → ℂ}
  (hf: ∀ n, ComplexMeasurable (f n))
  (hfg: PointwiseAeConvergesTo f g)
  (S: Set (EuclideanSpace' d))
  (hSm: LebesgueMeasurable S)
  (hS: Lebesgue_measure S < ⊤)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (E: Set (EuclideanSpace' d)), LebesgueMeasurable E ∧
    Lebesgue_measure E ≤ ε ∧
    UniformlyConvergesToOn f g (S ∩ Eᶜ) := by
  -- [Exercise solution]
  exact egorov_finite_measure hf hfg S hSm hS ε hε

-- Helper: finite subadditivity for two sets
private lemma outer_measure_union_le_add {d:ℕ} (A B : Set (EuclideanSpace' d)) :
    Lebesgue_outer_measure (A ∪ B) ≤ Lebesgue_outer_measure A + Lebesgue_outer_measure B := by
  let S : Fin 2 → Set (EuclideanSpace' d) := ![A, B]
  have h_eq : A ∪ B = ⋃ i : Fin 2, S i := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two, S, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  rw [h_eq]
  calc Lebesgue_outer_measure (⋃ i : Fin 2, S i)
      ≤ ∑ i : Fin 2, Lebesgue_outer_measure (S i) := Lebesgue_outer_measure.finite_union_le S
    _ = Lebesgue_outer_measure A + Lebesgue_outer_measure B := by
        simp [Fin.sum_univ_two, S]

-- Helper: |f| is unsigned measurable when f is complex measurable
private lemma ComplexMeasurable.abs_unsignedMeasurable {d:ℕ} {f : EuclideanSpace' d → ℂ}
    (hf : ComplexMeasurable f) : UnsignedMeasurable (EReal.abs_fun f) := by
  constructor
  · intro x; simp only [EReal.abs_fun]; exact EReal.coe_nonneg.mpr (norm_nonneg _)
  · obtain ⟨g, hg_simple, hg_conv⟩ := hf
    refine ⟨fun n => EReal.abs_fun (g n), fun n => (hg_simple n).abs, fun x => ?_⟩
    simp only [EReal.abs_fun]
    exact (continuous_coe_real_ereal.comp continuous_norm).continuousAt.tendsto.comp (hg_conv x)

-- Helper: bounded complex measurable function on a finite-measure set is absolutely integrable
private lemma complexMeasurable_bounded_ai {d:ℕ} {f : EuclideanSpace' d → ℂ}
    (hf : ComplexMeasurable f) {S : Set (EuclideanSpace' d)}
    (hS : LebesgueMeasurable S) (hS_fin : Lebesgue_measure S < ⊤)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x ∈ S, ‖f x‖ ≤ M) :
    ComplexAbsolutelyIntegrable (f * Complex.indicator S) := by
  have h_ind_simple : ComplexSimpleFunction (Complex.indicator S) := ComplexSimpleFunction.indicator hS
  have h_ind_meas : ComplexMeasurable (Complex.indicator S) :=
    ⟨fun _ => Complex.indicator S, fun _ => h_ind_simple, fun _ => tendsto_const_nhds⟩
  have h_prod_meas : ComplexMeasurable (f * Complex.indicator S) := ComplexMeasurable.mul hf h_ind_meas
  refine ⟨h_prod_meas, ?_⟩
  have h_abs_meas : UnsignedMeasurable (EReal.abs_fun (f * Complex.indicator S)) :=
    h_prod_meas.abs_unsignedMeasurable
  have hM_nn : (0 : EReal) ≤ (M : EReal) := EReal.coe_nonneg.mpr hM
  let h_bound_simple : UnsignedSimpleFunction ((M : EReal) • EReal.indicator S) :=
    (UnsignedSimpleFunction.indicator hS).smul hM_nn
  have h_pw : ∀ x, EReal.abs_fun (f * Complex.indicator S) x ≤ ((M : EReal) • EReal.indicator S) x := by
    intro x
    simp only [EReal.abs_fun, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ S
    · simp only [Complex.indicator, Real.complex_fun, Set.indicator'_of_mem hx, Complex.ofReal_one,
        mul_one, EReal.indicator_of_mem hx]
      exact EReal.coe_le_coe_iff.mpr (hbdd x hx)
    · simp only [Complex.indicator, Real.complex_fun, Set.indicator'_of_notMem hx, Complex.ofReal_zero,
        mul_zero, norm_zero, EReal.coe_zero, EReal.indicator_of_notMem hx]
      exact le_rfl
  have h_mono : UnsignedLebesgueIntegral (EReal.abs_fun (f * Complex.indicator S)) ≤
      UnsignedLebesgueIntegral ((M : EReal) • EReal.indicator S) :=
    LowerUnsignedLebesgueIntegral.mono h_abs_meas h_bound_simple.unsignedMeasurable
      (AlmostAlways.ofAlways h_pw)
  have h_integ : UnsignedLebesgueIntegral ((M : EReal) • EReal.indicator S) =
      (M : EReal) * Lebesgue_measure S := by
    rw [EReal.indicator_eq_comp S, UnsignedLebesgueIntegral,
      LowerUnsignedLebesgueIntegral.eq_simpleIntegral ((UnsignedSimpleFunction.indicator hS).smul hM_nn),
      UnsignedSimpleFunction.integral_smul (UnsignedSimpleFunction.indicator hS) hM_nn,
      UnsignedSimpleFunction.integral_indicator hS]
  rw [h_integ] at h_mono
  have h_lt : (M : EReal) * Lebesgue_measure S < ⊤ := by
    apply Ne.lt_top
    exact (EReal.mul_ne_top (M : EReal) (Lebesgue_measure S)).mpr
      ⟨Or.inl (EReal.coe_ne_bot M), Or.inl (EReal.coe_nonneg.mpr hM),
       Or.inl (EReal.coe_ne_top M), Or.inr hS_fin.ne⟩
  exact lt_of_le_of_lt h_mono h_lt

/-- Theorem 1.3.28 (Lusin's theorem) -/
theorem ComplexAbsolutelyIntegrable.approx_by_continuous_outside_small {d:ℕ} {f : EuclideanSpace' d → ℂ}
  (hf: ComplexAbsolutelyIntegrable f)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (g : EuclideanSpace' d → ℂ) (E: Set (EuclideanSpace' d)), ContinuousOn g Eᶜ ∧ LebesgueMeasurable E ∧
      Lebesgue_measure E ≤ ε ∧
      ∀ x ∉ E, g x = f x := by
  -- [Exercise solution]
  have h_approx : ∀ n : ℕ, ∃ (h : EuclideanSpace' d → ℂ), Continuous h ∧ CompactlySupported h ∧
      PreL1.norm (f - h) ≤ ((ε / (2 ^ (n + 1) * ((n : ℝ) + 1)) : ℝ) : EReal) :=
    fun n => hf.approx_by_continuous_compact (ε / (2 ^ (n + 1) * ((n : ℝ) + 1))) (by positivity)
  choose h hh_cont _hh_cs hh_norm using h_approx
  let A : ℕ → Set (EuclideanSpace' d) := fun n => { x | 1 / ((n : ℝ) + 1) ≤ ‖f x - h n x‖ }
  have h_diff_meas : ∀ n, ComplexMeasurable (f - h n) :=
    fun n => ComplexMeasurable.sub hf.1 (Continuous.ComplexMeasurable (hh_cont n))
  have hA_meas : ∀ n, LebesgueMeasurable (A n) := by
    intro n
    have h_iff := (ComplexMeasurable.TFAE (f := f - h n)).out 1 6
    have h_closed : IsClosed { z : ℂ | 1 / ((n : ℝ) + 1) ≤ ‖z‖ } :=
      isClosed_Ici.preimage continuous_norm
    simpa [A, Set.preimage, Pi.sub_apply] using h_iff.mp (h_diff_meas n) _ h_closed
  have hA_bound : ∀ n, Lebesgue_measure (A n) ≤ ((ε / 2 ^ (n + 1) : ℝ) : EReal) := by
    intro n
    have ht_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h_markov := UnsignedLebesgueIntegral.markov_inequality
      (h_diff_meas n).abs_unsignedMeasurable ht_pos
    have hA_eq : A n = { x | EReal.abs_fun (f - h n) x ≥ ((1 / ((n : ℝ) + 1) : ℝ) : EReal) } := by
      ext x; simp [A, EReal.abs_fun, Pi.sub_apply, EReal.coe_le_coe_iff]
    rw [← hA_eq] at h_markov
    have h_integ_eq : (h_diff_meas n).abs_unsignedMeasurable.integ = PreL1.norm (f - h n) := rfl
    rw [h_integ_eq] at h_markov
    calc Lebesgue_measure (A n)
        ≤ PreL1.norm (f - h n) / ((1 / ((n : ℝ) + 1) : ℝ) : EReal) := h_markov
      _ ≤ ((ε / (2 ^ (n + 1) * ((n : ℝ) + 1)) : ℝ) : EReal) / ((1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
          gcongr
          exact hh_norm n
      _ = ((ε / 2 ^ (n + 1) : ℝ) : EReal) := by
          rw [← EReal.coe_div]
          congr 1
          have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hn1]
  let E : Set (EuclideanSpace' d) := ⋃ n : ℕ, A n
  refine ⟨f, E, ?_, LebesgueMeasurable.countable_union hA_meas, ?_, fun _ _ => rfl⟩
  · -- Show ContinuousOn f Eᶜ as a uniform limit of h n on Eᶜ
    have h_unif : TendstoUniformlyOn h f Filter.atTop Eᶜ := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx => ?_⟩
      have hx_not_An : x ∉ A n := fun hxA => hx (Set.mem_iUnion.mpr ⟨n, hxA⟩)
      have h_lt : ‖f x - h n x‖ < 1 / ((n : ℝ) + 1) := by
        by_contra h_ge
        push Not at h_ge
        exact hx_not_An h_ge
      have h_div_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      rw [Complex.dist_eq]
      exact lt_trans (lt_of_lt_of_le h_lt h_div_le) hN
    exact h_unif.continuousOn (Filter.Eventually.of_forall fun n => (hh_cont n).continuousOn).frequently
  · calc Lebesgue_measure E
        ≤ ∑' n : ℕ, Lebesgue_measure (A n) := Lebesgue_outer_measure.union_le _
      _ ≤ ∑' n : ℕ, ((ε / 2 ^ (n + 1) : ℝ) : EReal) := by
          apply EReal.tsum_le_coe_tsum_of_forall_le
          · intro n; exact Lebesgue_outer_measure.nonneg _
          · intro n; positivity
          · exact (summable_geometric_two' ε).congr (fun n => by ring)
          · exact hA_bound
      _ = (ε : EReal) := by
          have h_sum : ∑' n : ℕ, ε / 2 ^ (n + 1) = ε := tsum_geometric_eps ε hε
          have h_summable : Summable (fun n : ℕ => ε / 2 ^ (n + 1)) :=
            (summable_geometric_two' ε).congr (fun n => by ring)
          rw [← EReal.coe_tsum_of_nonneg (fun n => by positivity) h_summable, h_sum]

/-- Lusin's theorem does not make the original function continuous outside of E -/
example : ∃ (d:ℕ) (f : EuclideanSpace' d → ℝ),
    RealMeasurable f ∧
    ∀ (E: Set (EuclideanSpace' d)), LebesgueMeasurable E → Lebesgue_measure E ≤ 1 →
      ¬ ∀ x ∈ Eᶜ, ContinuousAt f x := by
  -- [Exercise solution]
  let Q : Set (EuclideanSpace' 1) := Real.equiv_EuclideanSpace' '' Set.range (Rat.cast : ℚ → ℝ)
  have hQ_null : IsNull Q := by
    obtain ⟨q, hq_surj⟩ := exists_surjective_nat ℚ
    have hQ_eq : Q = ⋃ n : ℕ, {Real.toEuclideanSpace' (q n : ℝ)} := by
      ext x
      simp only [Q, Set.mem_image, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff]
      constructor
      · rintro ⟨r, ⟨a, rfl⟩, rfl⟩
        obtain ⟨n, rfl⟩ := hq_surj a
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨(q n : ℝ), ⟨q n, rfl⟩, rfl⟩
    have h_sing_zero : ∀ r : ℝ, Lebesgue_outer_measure {Real.toEuclideanSpace' r} = 0 := by
      intro r
      let B : Box 1 := BoundedInterval.Icc r r
      have hB_eq : B.toSet = {Real.toEuclideanSpace' r} := by
        ext x
        rw [BoundedInterval.coe_of_box]
        simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
          have : y = r := le_antisymm hy2 hy1
          subst this; rfl
        · rintro rfl
          exact ⟨r, ⟨le_rfl, le_rfl⟩, rfl⟩
      rw [← hB_eq, Lebesgue_outer_measure.elementary _ (IsElementary.box B), IsElementary.measure_of_box]
      simp [B, Box.volume_of_interval, BoundedInterval.length]
    have h_le : Lebesgue_outer_measure Q ≤ 0 := by
      rw [hQ_eq]
      calc Lebesgue_outer_measure (⋃ n : ℕ, {Real.toEuclideanSpace' (q n : ℝ)})
          ≤ ∑' n : ℕ, Lebesgue_outer_measure {Real.toEuclideanSpace' (q n : ℝ)} :=
            Lebesgue_outer_measure.union_le _
        _ = ∑' _ : ℕ, (0 : EReal) := by
            congr 1; ext n; exact h_sing_zero (q n : ℝ)
        _ = 0 := tsum_zero
    exact le_antisymm h_le (Lebesgue_outer_measure.nonneg _)
  have hQ_meas : LebesgueMeasurable Q := IsNull.measurable hQ_null
  let f : EuclideanSpace' 1 → ℝ := Q.indicator'
  refine ⟨1, f, ?_, ?_⟩
  · refine ⟨fun _ => f, fun _ => ?_, fun _ => tendsto_const_nhds⟩
    exact ⟨1, fun _ => 1, fun _ => Q, fun _ => hQ_meas, by ext x; simp [f]⟩
  · intro E _ hE_le h_cont
    let B : Box 1 := BoundedInterval.Icc 0 2
    have hB_meas : Lebesgue_measure B.toSet = 2 := by
      unfold Lebesgue_measure
      rw [Lebesgue_outer_measure.elementary _ (IsElementary.box B), IsElementary.measure_of_box]
      simp [B, Box.volume_of_interval, BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
      norm_cast
    have h_not_sub : ¬ (B.toSet ⊆ E) := by
      intro hsub
      have h_le : (2 : EReal) ≤ (1 : EReal) := by
        calc (2 : EReal) = Lebesgue_measure B.toSet := hB_meas.symm
          _ ≤ Lebesgue_measure E := Lebesgue_outer_measure.mono hsub
          _ ≤ (1 : ℝ) := hE_le
      have h_real := EReal.coe_le_coe_iff.mp h_le
      norm_num at h_real
    obtain ⟨x, _, hxE⟩ := Set.not_subset.mp h_not_sub
    have hfx_cont := h_cont x hxE
    rw [Metric.continuousAt_iff] at hfx_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := hfx_cont (1 / 2) (by norm_num)
    by_cases hxQ : x ∈ Q
    · obtain ⟨y, hy_irrat, hy_lo, hy_hi⟩ :=
        exists_irrational_btwn (show x.toReal < x.toReal + δ / 2 by linarith)
      let y' : EuclideanSpace' 1 := Real.toEuclideanSpace' y
      have hy'_not_Q : y' ∉ Q := by
        rintro ⟨r, ⟨a, rfl⟩, hy_eq⟩
        have h_eq : (a : ℝ) = y := by
          have := congrArg EuclideanSpace'.equiv_Real hy_eq
          simpa [y', Real.toEuclideanSpace'] using this
        exact hy_irrat ⟨a, h_eq⟩
      have h_dist_y : dist y' x < δ := by
        rw [dist_eq_norm, EuclideanSpace'.norm_eq]
        have h_sq : (∑ i : Fin 1, ((y' - x) i) ^ 2) = (y - x.toReal) ^ 2 := by
          simp [y', Real.toEuclideanSpace', EuclideanSpace'.toReal]
        rw [h_sq, Real.sqrt_sq_eq_abs, abs_lt]
        constructor <;> linarith
      have h_f_dist := hδ h_dist_y
      simp only [f, Set.indicator'_of_mem hxQ, Set.indicator'_of_notMem hy'_not_Q,
        Real.dist_eq] at h_f_dist
      norm_num at h_f_dist
    · obtain ⟨q, hq_lo, hq_hi⟩ :=
        exists_rat_btwn (show x.toReal < x.toReal + δ / 2 by linarith)
      let q' : EuclideanSpace' 1 := Real.toEuclideanSpace' (q : ℝ)
      have hq'_Q : q' ∈ Q := ⟨(q : ℝ), ⟨q, rfl⟩, rfl⟩
      have h_dist_q : dist q' x < δ := by
        rw [dist_eq_norm, EuclideanSpace'.norm_eq]
        have h_sq : (∑ i : Fin 1, ((q' - x) i) ^ 2) = ((q : ℝ) - x.toReal) ^ 2 := by
          simp [q', Real.toEuclideanSpace', EuclideanSpace'.toReal]
        rw [h_sq, Real.sqrt_sq_eq_abs, abs_lt]
        constructor <;> linarith
      have h_f_dist := hδ h_dist_q
      simp only [f, Set.indicator'_of_mem hq'_Q, Set.indicator'_of_notMem hxQ,
        Real.dist_eq] at h_f_dist
      norm_num at h_f_dist

def LocallyComplexAbsolutelyIntegrable {d:ℕ} (f: EuclideanSpace' d → ℂ) : Prop :=
  ∀ (S: Set (EuclideanSpace' d)), LebesgueMeasurable S ∧ Bornology.IsBounded S → ComplexAbsolutelyIntegrableOn f S

/-- Exercise 1.3.23 (Lusin's theorem only requires local absolute integrability). -/
theorem LocallyComplexAbsolutelyIntegrable.approx_by_continuous_outside_small {d:ℕ} {f : EuclideanSpace' d → ℂ}
  (hf: LocallyComplexAbsolutelyIntegrable f)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (g : EuclideanSpace' d → ℂ) (E: Set (EuclideanSpace' d)), ContinuousOn g Eᶜ ∧ LebesgueMeasurable E ∧
      Lebesgue_measure E ≤ ε ∧
      ∀ x ∉ E, g x = f x := by
  -- [Exercise solution]
  let B : ℕ → Set (EuclideanSpace' d) := fun n => Metric.ball 0 ((n : ℝ) + 1)
  have hB_open : ∀ n, IsOpen (B n) := fun _ => Metric.isOpen_ball
  have hB_meas : ∀ n, LebesgueMeasurable (B n) := fun n => (hB_open n).measurable
  have hB_bdd : ∀ n, Bornology.IsBounded (B n) := fun _ => Metric.isBounded_ball
  have h_loc_ai : ∀ n, ComplexAbsolutelyIntegrable (f * Complex.indicator (B n)) :=
    fun n => hf (B n) ⟨hB_meas n, hB_bdd n⟩
  have h_lusin : ∀ n : ℕ, ∃ (g_n : EuclideanSpace' d → ℂ) (E_n : Set (EuclideanSpace' d)),
      ContinuousOn g_n E_nᶜ ∧ LebesgueMeasurable E_n ∧
      Lebesgue_measure E_n ≤ ((ε / 2 ^ (n + 1) : ℝ) : EReal) ∧
      ∀ x ∉ E_n, g_n x = (f * Complex.indicator (B n)) x :=
    fun n => (h_loc_ai n).approx_by_continuous_outside_small (ε / 2 ^ (n + 1)) (by positivity)
  choose g_n E_n hg_cont hE_meas hE_bound hg_eq using h_lusin
  let E : Set (EuclideanSpace' d) := ⋃ n : ℕ, E_n n
  refine ⟨f, E, ?_, LebesgueMeasurable.countable_union hE_meas, ?_, fun _ _ => rfl⟩
  · intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    have hxB : x ∈ B n := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hEc_sub : Eᶜ ⊆ (E_n n)ᶜ := Set.compl_subset_compl.mpr (Set.subset_iUnion E_n n)
    have hxEn : x ∈ (E_n n)ᶜ := hEc_sub hx
    have hg_cwa : ContinuousWithinAt (g_n n) Eᶜ x :=
      ((hg_cont n).mono hEc_sub).continuousWithinAt hx
    have h_ev : g_n n =ᶠ[nhdsWithin x Eᶜ] f := by
      have h_mem : Eᶜ ∩ B n ∈ nhdsWithin x Eᶜ :=
        inter_mem_nhdsWithin Eᶜ ((hB_open n).mem_nhds hxB)
      refine Filter.eventually_of_mem h_mem ?_
      intro y ⟨hyE, hyB⟩
      have hyEn : y ∉ E_n n := fun h => hyE (Set.mem_iUnion.mpr ⟨n, h⟩)
      rw [hg_eq n y hyEn]
      simp [Complex.indicator, Real.complex_fun, Set.indicator'_of_mem hyB]
    exact hg_cwa.congr_of_eventuallyEq h_ev.symm (by
      rw [hg_eq n x (fun h => hx (Set.mem_iUnion.mpr ⟨n, h⟩))]
      simp [Complex.indicator, Real.complex_fun, Set.indicator'_of_mem hxB])
  · calc Lebesgue_measure E
        ≤ ∑' n : ℕ, Lebesgue_measure (E_n n) := Lebesgue_outer_measure.union_le _
      _ ≤ ∑' n : ℕ, ((ε / 2 ^ (n + 1) : ℝ) : EReal) := by
          apply EReal.tsum_le_coe_tsum_of_forall_le
          · intro n; exact Lebesgue_outer_measure.nonneg _
          · intro n; positivity
          · exact (summable_geometric_two' ε).congr (fun n => by ring)
          · exact hE_bound
      _ = (ε : EReal) := by
          have h_sum : ∑' n : ℕ, ε / 2 ^ (n + 1) = ε := tsum_geometric_eps ε hε
          have h_summable : Summable (fun n : ℕ => ε / 2 ^ (n + 1)) :=
            (summable_geometric_two' ε).congr (fun n => by ring)
          rw [← EReal.coe_tsum_of_nonneg (fun n => by positivity) h_summable, h_sum]

theorem ComplexMeasurable.approx_by_continuous_outside_small {d:ℕ} {f : EuclideanSpace' d → ℂ}
  (hf: ComplexMeasurable f)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (g : EuclideanSpace' d → ℂ) (E: Set (EuclideanSpace' d)), ContinuousOn g Eᶜ ∧ LebesgueMeasurable E ∧
      Lebesgue_measure E ≤ ε ∧
      ∀ x ∉ E, g x = f x := by
  -- [Exercise solution]
  let B : ℕ → Set (EuclideanSpace' d) := fun n => Metric.ball 0 ((n : ℝ) + 1)
  have hB_open : ∀ n, IsOpen (B n) := fun _ => Metric.isOpen_ball
  have hB_meas : ∀ n, LebesgueMeasurable (B n) := fun n => (hB_open n).measurable
  have hB_fin : ∀ n, Lebesgue_measure (B n) < ⊤ := by
    intro n
    obtain ⟨A, hA_elem, h_sub⟩ := IsElementary.contains_bounded (Metric.isBounded_ball (x := (0 : EuclideanSpace' d)) (r := (n : ℝ) + 1))
    calc Lebesgue_measure (B n)
        ≤ Lebesgue_outer_measure A := Lebesgue_outer_measure.mono h_sub
      _ = ↑hA_elem.measure := Lebesgue_outer_measure.elementary A hA_elem
      _ < ⊤ := EReal.coe_lt_top _
  let S : ℕ → ℕ → Set (EuclideanSpace' d) := fun n M => B n ∩ { x | (M : ℝ) < ‖f x‖ }
  have hS_meas : ∀ n M, LebesgueMeasurable (S n M) := by
    intro n M
    apply LebesgueMeasurable.inter (hB_meas n)
    have h_iff := (ComplexMeasurable.TFAE (f := f)).out 1 5
    have h_open : IsOpen { z : ℂ | (M : ℝ) < ‖z‖ } := isOpen_lt continuous_const continuous_norm
    simpa [Set.preimage] using h_iff.mp hf _ h_open
  have hS_mono : ∀ n M, S n (M + 1) ⊆ S n M := by
    intro n M x ⟨hxB, hxM⟩
    refine ⟨hxB, ?_⟩
    have : (M : ℝ) < (M + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self M
    exact lt_trans this hxM
  have hS_inter : ∀ n, (⋂ M : ℕ, S n M) = ∅ := by
    intro n
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨M, hM⟩ := exists_nat_gt ‖f x‖
    exact ⟨M, fun h => not_lt_of_gt hM h.2⟩
  have hM_exists : ∀ n : ℕ, ∃ M : ℕ, Lebesgue_measure (S n M) ≤ ((ε / 2 ^ (n + 2) : ℝ) : EReal) := by
    intro n
    have h_tendsto := Lebesgue_measure.downward_monotone_convergence (hS_meas n) (hS_mono n)
      ⟨0, lt_of_le_of_lt (Lebesgue_outer_measure.mono Set.inter_subset_left) (hB_fin n)⟩
    rw [hS_inter n, Lebesgue_measure.empty] at h_tendsto
    have h_pos : (0 : EReal) < ((ε / 2 ^ (n + 2) : ℝ) : EReal) := EReal.coe_pos.mpr (by positivity)
    have h_ev := h_tendsto.eventually (Iio_mem_nhds h_pos)
    obtain ⟨M, hM⟩ := h_ev.exists_forall_of_atTop
    exact ⟨M, le_of_lt (hM M le_rfl)⟩
  choose M hM_bound using hM_exists
  let F : ℕ → Set (EuclideanSpace' d) := fun n => S n (M n)
  have hF_meas : ∀ n, LebesgueMeasurable (F n) := fun n => hS_meas n (M n)
  have h_ai : ∀ n, ComplexAbsolutelyIntegrable (f * Complex.indicator (B n \ F n)) := by
    intro n
    apply complexMeasurable_bounded_ai hf (LebesgueMeasurable.inter (hB_meas n) (hF_meas n).complement)
      (lt_of_le_of_lt (Lebesgue_outer_measure.mono Set.sdiff_subset) (hB_fin n)) (Nat.cast_nonneg (M n))
    intro x ⟨hxB, hxF⟩
    by_contra h_gt
    push Not at h_gt
    exact hxF ⟨hxB, h_gt⟩
  have h_lusin : ∀ n : ℕ, ∃ (g_n : EuclideanSpace' d → ℂ) (E_n : Set (EuclideanSpace' d)),
      ContinuousOn g_n E_nᶜ ∧ LebesgueMeasurable E_n ∧
      Lebesgue_measure E_n ≤ ((ε / 2 ^ (n + 2) : ℝ) : EReal) ∧
      ∀ x ∉ E_n, g_n x = (f * Complex.indicator (B n \ F n)) x :=
    fun n => (h_ai n).approx_by_continuous_outside_small (ε / 2 ^ (n + 2)) (by positivity)
  choose g_n E_n hg_cont hE_meas hE_bound hg_eq using h_lusin
  let E : Set (EuclideanSpace' d) := ⋃ n : ℕ, (F n ∪ E_n n)
  refine ⟨f, E, ?_, LebesgueMeasurable.countable_union (fun n => (hF_meas n).union (hE_meas n)), ?_, fun _ _ => rfl⟩
  · intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    have hxB : x ∈ B n := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hEc_sub : Eᶜ ⊆ (E_n n)ᶜ := by
      apply Set.compl_subset_compl.mpr
      exact Set.Subset.trans Set.subset_union_right (Set.subset_iUnion (fun n => F n ∪ E_n n) n)
    have hg_cwa : ContinuousWithinAt (g_n n) Eᶜ x :=
      ((hg_cont n).mono hEc_sub).continuousWithinAt hx
    have hxFn : x ∉ F n := fun h => hx (Set.mem_iUnion.mpr ⟨n, Or.inl h⟩)
    have hxEn : x ∉ E_n n := fun h => hx (Set.mem_iUnion.mpr ⟨n, Or.inr h⟩)
    have h_ev : g_n n =ᶠ[nhdsWithin x Eᶜ] f := by
      have h_mem : Eᶜ ∩ B n ∈ nhdsWithin x Eᶜ :=
        inter_mem_nhdsWithin Eᶜ ((hB_open n).mem_nhds hxB)
      refine Filter.eventually_of_mem h_mem ?_
      intro y ⟨hyE, hyB⟩
      have hyFn : y ∉ F n := fun h => hyE (Set.mem_iUnion.mpr ⟨n, Or.inl h⟩)
      have hyEn : y ∉ E_n n := fun h => hyE (Set.mem_iUnion.mpr ⟨n, Or.inr h⟩)
      rw [hg_eq n y hyEn]
      simp [Complex.indicator, Real.complex_fun, Set.indicator'_of_mem (show y ∈ B n \ F n from ⟨hyB, hyFn⟩)]
    exact hg_cwa.congr_of_eventuallyEq h_ev.symm (by
      rw [hg_eq n x hxEn]
      simp [Complex.indicator, Real.complex_fun, Set.indicator'_of_mem (show x ∈ B n \ F n from ⟨hxB, hxFn⟩)])
  · have h_term_le : ∀ n : ℕ, Lebesgue_measure (F n ∪ E_n n) ≤ ((ε / 2 ^ (n + 1) : ℝ) : EReal) := by
      intro n
      calc Lebesgue_measure (F n ∪ E_n n)
          ≤ Lebesgue_measure (F n) + Lebesgue_measure (E_n n) := outer_measure_union_le_add _ _
        _ ≤ ((ε / 2 ^ (n + 2) : ℝ) : EReal) + ((ε / 2 ^ (n + 2) : ℝ) : EReal) :=
            add_le_add (hM_bound n) (hE_bound n)
        _ = ((ε / 2 ^ (n + 1) : ℝ) : EReal) := by
            rw [← EReal.coe_add]
            congr 1
            ring
    calc Lebesgue_measure E
        ≤ ∑' n : ℕ, Lebesgue_measure (F n ∪ E_n n) := Lebesgue_outer_measure.union_le _
      _ ≤ ∑' n : ℕ, ((ε / 2 ^ (n + 1) : ℝ) : EReal) := by
          apply EReal.tsum_le_coe_tsum_of_forall_le
          · intro n; exact Lebesgue_outer_measure.nonneg _
          · intro n; positivity
          · exact (summable_geometric_two' ε).congr (fun n => by ring)
          · exact h_term_le
      _ = (ε : EReal) := by
          have h_sum : ∑' n : ℕ, ε / 2 ^ (n + 1) = ε := tsum_geometric_eps ε hε
          have h_summable : Summable (fun n : ℕ => ε / 2 ^ (n + 1)) :=
            (summable_geometric_two' ε).congr (fun n => by ring)
          rw [← EReal.coe_tsum_of_nonneg (fun n => by positivity) h_summable, h_sum]

/-- Exercise 1.3.24 -/
theorem ComplexMeasurable.iff_pointwiseae_of_continuous {d:ℕ} {f : EuclideanSpace' d → ℂ} :
  ComplexMeasurable f ↔
  ∃ (g : ℕ → EuclideanSpace' d → ℂ), (∀ n, Continuous (g n)) ∧ PointwiseAeConvergesTo g f := by
  -- [Exercise solution]
  constructor
  · intro hf
    let B : ℕ → Set (EuclideanSpace' d) := fun n => Metric.ball 0 ((n : ℝ) + 1)
    have hB_meas : ∀ n, LebesgueMeasurable (B n) := fun n => Metric.isOpen_ball.measurable
    have hB_fin : ∀ n, Lebesgue_measure (B n) < ⊤ := by
      intro n
      obtain ⟨A, hA_elem, h_sub⟩ := IsElementary.contains_bounded (Metric.isBounded_ball (x := (0 : EuclideanSpace' d)) (r := (n : ℝ) + 1))
      calc Lebesgue_measure (B n)
          ≤ Lebesgue_outer_measure A := Lebesgue_outer_measure.mono h_sub
        _ = ↑hA_elem.measure := Lebesgue_outer_measure.elementary A hA_elem
        _ < ⊤ := EReal.coe_lt_top _
    let S : ℕ → ℕ → Set (EuclideanSpace' d) := fun n M => B n ∩ { x | (M : ℝ) < ‖f x‖ }
    have hS_meas : ∀ n M, LebesgueMeasurable (S n M) := by
      intro n M
      apply LebesgueMeasurable.inter (hB_meas n)
      have h_iff := (ComplexMeasurable.TFAE (f := f)).out 1 5
      have h_open : IsOpen { z : ℂ | (M : ℝ) < ‖z‖ } := isOpen_lt continuous_const continuous_norm
      simpa [Set.preimage] using h_iff.mp hf _ h_open
    have hS_mono : ∀ n M, S n (M + 1) ⊆ S n M := by
      intro n M x ⟨hxB, hxM⟩
      refine ⟨hxB, ?_⟩
      have : (M : ℝ) < (M + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self M
      exact lt_trans this hxM
    have hS_inter : ∀ n, (⋂ M : ℕ, S n M) = ∅ := by
      intro n
      ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨M, hM⟩ := exists_nat_gt ‖f x‖
      exact ⟨M, fun h => not_lt_of_gt hM h.2⟩
    have hM_exists : ∀ n : ℕ, ∃ M : ℕ, Lebesgue_measure (S n M) ≤ ((1 / 2 ^ (n + 2) : ℝ) : EReal) := by
      intro n
      have h_tendsto := Lebesgue_measure.downward_monotone_convergence (hS_meas n) (hS_mono n)
        ⟨0, lt_of_le_of_lt (Lebesgue_outer_measure.mono Set.inter_subset_left) (hB_fin n)⟩
      rw [hS_inter n, Lebesgue_measure.empty] at h_tendsto
      have h_pos : (0 : EReal) < ((1 / 2 ^ (n + 2) : ℝ) : EReal) := EReal.coe_pos.mpr (by positivity)
      have h_ev := h_tendsto.eventually (Iio_mem_nhds h_pos)
      obtain ⟨M, hM⟩ := h_ev.exists_forall_of_atTop
      exact ⟨M, le_of_lt (hM M le_rfl)⟩
    choose M hM_bound using hM_exists
    let F : ℕ → Set (EuclideanSpace' d) := fun n => S n (M n)
    have hF_meas : ∀ n, LebesgueMeasurable (F n) := fun n => hS_meas n (M n)
    let fn : ℕ → EuclideanSpace' d → ℂ := fun n => f * Complex.indicator (B n \ F n)
    have hfn_ai : ∀ n, ComplexAbsolutelyIntegrable (fn n) := by
      intro n
      apply complexMeasurable_bounded_ai hf (LebesgueMeasurable.inter (hB_meas n) (hF_meas n).complement)
        (lt_of_le_of_lt (Lebesgue_outer_measure.mono Set.sdiff_subset) (hB_fin n)) (Nat.cast_nonneg (M n))
      intro x ⟨hxB, hxF⟩
      by_contra h_gt
      push Not at h_gt
      exact hxF ⟨hxB, h_gt⟩
    have h_approx : ∀ n : ℕ, ∃ (g_n : EuclideanSpace' d → ℂ), Continuous g_n ∧ CompactlySupported g_n ∧
        PreL1.norm (fn n - g_n) ≤ ((1 / (2 ^ (n + 2) * ((n : ℝ) + 1)) : ℝ) : EReal) :=
      fun n => (hfn_ai n).approx_by_continuous_compact (1 / (2 ^ (n + 2) * ((n : ℝ) + 1))) (by positivity)
    choose g hg_cont _hg_cs hg_norm using h_approx
    let A : ℕ → Set (EuclideanSpace' d) := fun n => { x | 1 / ((n : ℝ) + 1) ≤ ‖fn n x - g n x‖ }
    have h_diff_meas : ∀ n, ComplexMeasurable (fn n - g n) :=
      fun n => ComplexMeasurable.sub (hfn_ai n).1 (Continuous.ComplexMeasurable (hg_cont n))
    have hA_bound : ∀ n, Lebesgue_measure (A n) ≤ ((1 / 2 ^ (n + 2) : ℝ) : EReal) := by
      intro n
      have ht_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h_markov := UnsignedLebesgueIntegral.markov_inequality
        (h_diff_meas n).abs_unsignedMeasurable ht_pos
      have hA_eq : A n = { x | EReal.abs_fun (fn n - g n) x ≥ ((1 / ((n : ℝ) + 1) : ℝ) : EReal) } := by
        ext x; simp [A, EReal.abs_fun, Pi.sub_apply, EReal.coe_le_coe_iff]
      rw [← hA_eq] at h_markov
      have h_integ_eq : (h_diff_meas n).abs_unsignedMeasurable.integ = PreL1.norm (fn n - g n) := rfl
      rw [h_integ_eq] at h_markov
      calc Lebesgue_measure (A n)
          ≤ PreL1.norm (fn n - g n) / ((1 / ((n : ℝ) + 1) : ℝ) : EReal) := h_markov
        _ ≤ ((1 / (2 ^ (n + 2) * ((n : ℝ) + 1)) : ℝ) : EReal) / ((1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
            gcongr
            exact hg_norm n
        _ = ((1 / 2 ^ (n + 2) : ℝ) : EReal) := by
            rw [← EReal.coe_div]
            congr 1
            have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hn1]
    let U : ℕ → Set (EuclideanSpace' d) := fun n => F n ∪ A n
    have hU_bound : ∀ n, Lebesgue_measure (U n) ≤ ((1 / 2 ^ (n + 1) : ℝ) : EReal) := by
      intro n
      calc Lebesgue_measure (U n)
          ≤ Lebesgue_measure (F n) + Lebesgue_measure (A n) := outer_measure_union_le_add _ _
        _ ≤ ((1 / 2 ^ (n + 2) : ℝ) : EReal) + ((1 / 2 ^ (n + 2) : ℝ) : EReal) :=
            add_le_add (hM_bound n) (hA_bound n)
        _ = ((1 / 2 ^ (n + 1) : ℝ) : EReal) := by
            rw [← EReal.coe_add]
            congr 1
            ring
    let N : Set (EuclideanSpace' d) := ⋂ k : ℕ, ⋃ m : ℕ, U (k + m)
    have hN_null : IsNull N := by
      have h_le_pow : ∀ k : ℕ, Lebesgue_outer_measure N ≤ ((1 / 2 ^ k : ℝ) : EReal) := by
        intro k
        calc Lebesgue_outer_measure N
            ≤ Lebesgue_outer_measure (⋃ m : ℕ, U (k + m)) :=
              Lebesgue_outer_measure.mono (Set.iInter_subset _ k)
          _ ≤ ∑' m : ℕ, Lebesgue_outer_measure (U (k + m)) := Lebesgue_outer_measure.union_le _
          _ ≤ ∑' m : ℕ, ((1 / 2 ^ (k + m + 1) : ℝ) : EReal) := by
              apply EReal.tsum_le_coe_tsum_of_forall_le
              · intro m; exact Lebesgue_outer_measure.nonneg _
              · intro m; positivity
              · exact (summable_geometric_two' (1 / 2 ^ k)).congr (fun m => by
                  rw [pow_add, pow_add, pow_one]; ring)
              · intro m; exact hU_bound (k + m)
          _ = ((1 / 2 ^ k : ℝ) : EReal) := by
              have h_sum : ∑' m : ℕ, (1 / 2 ^ k : ℝ) / 2 ^ (m + 1) = 1 / 2 ^ k :=
                tsum_geometric_eps (1 / 2 ^ k) (by positivity)
              have h_eq : (fun m : ℕ => (1 : ℝ) / 2 ^ (k + m + 1)) =
                  fun m : ℕ => (1 / 2 ^ k : ℝ) / 2 ^ (m + 1) := by
                ext m; rw [pow_add, pow_add, pow_one]; ring
              have h_summable : Summable (fun m : ℕ => (1 : ℝ) / 2 ^ (k + m + 1)) := by
                rw [h_eq]; exact (summable_geometric_two' (1 / 2 ^ k)).congr (fun m => by ring)
              rw [← EReal.coe_tsum_of_nonneg (fun m => by positivity) h_summable, h_eq, h_sum]
      have h_le_zero : Lebesgue_outer_measure N ≤ 0 := by
        apply EReal.le_of_forall_pos_le_add'
        intro δ hδ
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
        have h_pow_lt : (1 : ℝ) / 2 ^ k ≤ 1 / ((k : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
          have : (k : ℝ) + 1 ≤ (2 ^ k : ℕ) := by exact_mod_cast hk_lt
          simpa using this
        calc Lebesgue_outer_measure N
            ≤ ((1 / 2 ^ k : ℝ) : EReal) := h_le_pow k
          _ ≤ (δ : EReal) := EReal.coe_le_coe_iff.mpr (le_trans h_pow_lt hk.le)
          _ = 0 + (δ : EReal) := (zero_add _).symm
      exact le_antisymm h_le_zero (Lebesgue_outer_measure.nonneg _)
    refine ⟨g, hg_cont, ?_⟩
    unfold PointwiseAeConvergesTo AlmostAlways
    refine IsNull.subset hN_null (fun x hx => ?_)
    by_contra hxN
    apply hx
    simp only [N, Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hxN
    obtain ⟨k, hk⟩ := hxN
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt ‖x‖
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hδ
    refine ⟨max (max k n₀) n₁, fun n hn => ?_⟩
    have hkn : k ≤ n := le_trans (le_trans (le_max_left k n₀) (le_max_left _ n₁)) hn
    have hn₀n : n₀ ≤ n := le_trans (le_trans (le_max_right k n₀) (le_max_left _ n₁)) hn
    have hn₁n : n₁ ≤ n := le_trans (le_max_right _ n₁) hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkn
    rw [Nat.add_comm m k] at hn₀n hn₁n ⊢
    have hxU : x ∉ U (k + m) := hk m
    have hxF : x ∉ F (k + m) := fun h => hxU (Or.inl h)
    have hxA : x ∉ A (k + m) := fun h => hxU (Or.inr h)
    have hxB : x ∈ B (k + m) := by
      rw [Metric.mem_ball, dist_zero_right]
      have : (n₀ : ℝ) ≤ ((k + m : ℕ) : ℝ) := Nat.cast_le.mpr hn₀n
      linarith
    have hfn_eq : fn (k + m) x = f x := by
      simp [fn, Complex.indicator, Real.complex_fun, Set.indicator'_of_mem (show x ∈ B (k + m) \ F (k + m) from ⟨hxB, hxF⟩)]
    have h_lt : ‖fn (k + m) x - g (k + m) x‖ < 1 / (((k + m : ℕ) : ℝ) + 1) := by
      by_contra h_ge
      push Not at h_ge
      exact hxA h_ge
    rw [hfn_eq, norm_sub_rev, ← Complex.dist_eq] at h_lt
    have h_div_le : 1 / (((k + m : ℕ) : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (n₁ : ℝ) ≤ ((k + m : ℕ) : ℝ) := Nat.cast_le.mpr hn₁n
      linarith
    exact lt_trans (lt_of_lt_of_le h_lt h_div_le) hn₁
  · rintro ⟨g, hg_cont, hg_conv⟩
    exact ComplexMeasurable.aeLimit g (fun n => Continuous.ComplexMeasurable (hg_cont n)) hg_conv

/-- Remark 1.3.29 -/
theorem UnsignedMeasurable.approx_by_continuous_outside_small {d:ℕ} {f : EuclideanSpace' d → EReal}
  (hf: UnsignedMeasurable f) (hfin: AlmostAlways (fun x ↦ f x < ⊤))
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (g : EuclideanSpace' d → ℝ) (E: Set (EuclideanSpace' d)), ContinuousOn g Eᶜ ∧ LebesgueMeasurable E ∧
      Lebesgue_measure E ≤ ε ∧
      ∀ x ∉ E, g x = f x := by
  -- [Exercise solution]
  let N_top : Set (EuclideanSpace' d) := { x | ¬ (f x < ⊤) }
  have hN_null : IsNull N_top := hfin
  have hN_meas : LebesgueMeasurable N_top := IsNull.measurable hN_null
  let f_real : EuclideanSpace' d → ℝ := fun x => (f x).toReal
  have hf_real_nn : ∀ x, 0 ≤ f_real x := fun x => EReal.toReal_nonneg (hf.1 x)
  have h_neg_zero : EReal.neg_fun f_real = 0 := by
    ext x
    simp only [EReal.neg_fun, Pi.zero_apply]
    rw [max_eq_right (neg_nonpos.mpr (hf_real_nn x)), EReal.coe_zero]
  have h_neg_meas : UnsignedMeasurable (EReal.neg_fun f_real) := by
    rw [h_neg_zero]
    exact ⟨fun _ => le_rfl, fun _ => 0, fun _ => ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, by ext x; simp [Finset.univ_eq_empty]⟩, fun _ => tendsto_const_nhds⟩
  have h_pos_ae : AlmostEverywhereEqual f (EReal.pos_fun f_real) := by
    unfold AlmostEverywhereEqual AlmostAlways
    refine IsNull.subset hN_null (fun x hx => ?_)
    by_contra hxN
    apply hx
    have hfx_top : f x < ⊤ := by
      by_contra h_not
      exact hxN h_not
    have hfx_ne_top : f x ≠ ⊤ := ne_of_lt hfx_top
    have hfx_ne_bot : f x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hf.1 x))
    simp only [EReal.pos_fun, f_real, max_eq_left (hf_real_nn x)]
    exact (EReal.coe_toReal hfx_ne_top hfx_ne_bot).symm
  have h_pos_meas : UnsignedMeasurable (EReal.pos_fun f_real) :=
    hf.aeEqual (fun x => EReal.coe_nonneg.mpr (le_max_right _ _)) h_pos_ae
  have h_tfae : RealMeasurable f_real ↔
      UnsignedMeasurable (EReal.pos_fun f_real) ∧ UnsignedMeasurable (EReal.neg_fun f_real) :=
    (RealMeasurable.TFAE (f := f_real)).out 1 3
  have hf_real_meas : RealMeasurable f_real := h_tfae.mpr ⟨h_pos_meas, h_neg_meas⟩
  have hf_c_meas : ComplexMeasurable (Real.complex_fun f_real) := RealMeasurable.iff.mp hf_real_meas
  obtain ⟨g_c, E₀, hg_c_cont, hE₀_meas, hE₀_bound, hg_c_eq⟩ :=
    hf_c_meas.approx_by_continuous_outside_small ε hε
  let g : EuclideanSpace' d → ℝ := Complex.re_fun g_c
  let E : Set (EuclideanSpace' d) := E₀ ∪ N_top
  refine ⟨g, E, ?_, hE₀_meas.union hN_meas, ?_, ?_⟩
  · have hEc_sub : Eᶜ ⊆ E₀ᶜ := Set.compl_subset_compl.mpr Set.subset_union_left
    exact Complex.continuous_re.comp_continuousOn (hg_c_cont.mono hEc_sub)
  · calc Lebesgue_measure E
        ≤ Lebesgue_measure E₀ + Lebesgue_measure N_top := outer_measure_union_le_add _ _
      _ = Lebesgue_measure E₀ + 0 := by rw [show Lebesgue_measure N_top = 0 from hN_null]
      _ = Lebesgue_measure E₀ := add_zero _
      _ ≤ (ε : EReal) := hE₀_bound
  · intro x hx
    have hxE₀ : x ∉ E₀ := fun h => hx (Or.inl h)
    have hxN : x ∉ N_top := fun h => hx (Or.inr h)
    have hfx_top : f x < ⊤ := by
      by_contra h_not
      exact hxN h_not
    have hfx_ne_top : f x ≠ ⊤ := ne_of_lt hfx_top
    have hfx_ne_bot : f x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hf.1 x))
    have hgc : g x = f_real x := by
      simp only [g, Complex.re_fun, hg_c_eq x hxE₀, Real.complex_fun, Complex.ofReal_re]
    rw [hgc]
    exact EReal.coe_toReal hfx_ne_top hfx_ne_bot

/-- Exercise 1.3.25 (a) (Littlewood-like principle) -/
theorem ComplexAbsolutelyIntegrable.almost_bounded_support {d:ℕ} {f : EuclideanSpace' d → ℂ}
  (hf: ComplexAbsolutelyIntegrable f)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (R: ℝ), PreL1.norm (f * Complex.indicator (Metric.ball 0 R)ᶜ) ≤ ε := by
  -- [Exercise solution]
  obtain ⟨g, _hg_cont, hg_cs, hg_norm⟩ := hf.approx_by_continuous_compact ε hε
  obtain ⟨K, hK_compact, hg_supp⟩ := hg_cs
  obtain ⟨R₀, hKR₀⟩ := hK_compact.isBounded.subset_closedBall (0 : EuclideanSpace' d)
  let R : ℝ := max R₀ 0 + 1
  refine ⟨R, ?_⟩
  have hB_meas : LebesgueMeasurable (Metric.ball (0 : EuclideanSpace' d) R)ᶜ :=
    Metric.isOpen_ball.measurable.complement
  have h_ind_meas : ComplexMeasurable (Complex.indicator (Metric.ball (0 : EuclideanSpace' d) R)ᶜ) :=
    ⟨fun _ => Complex.indicator (Metric.ball 0 R)ᶜ,
     fun _ => ComplexSimpleFunction.indicator hB_meas, fun _ => tendsto_const_nhds⟩
  have h_prod_meas : ComplexMeasurable (f * Complex.indicator (Metric.ball 0 R)ᶜ) :=
    ComplexMeasurable.mul hf.1 h_ind_meas
  have h_diff_meas : ComplexMeasurable (f - g) :=
    ComplexMeasurable.sub hf.1 (Continuous.ComplexMeasurable _hg_cont)
  have h_pw : ∀ x, EReal.abs_fun (f * Complex.indicator (Metric.ball 0 R)ᶜ) x ≤
      EReal.abs_fun (f - g) x := by
    intro x
    simp only [EReal.abs_fun, Pi.mul_apply, Pi.sub_apply]
    by_cases hx : x ∈ (Metric.ball (0 : EuclideanSpace' d) R)ᶜ
    · have hx_not_K : x ∉ K := by
        intro hxK
        have hxR₀ : dist x 0 ≤ R₀ := hKR₀ hxK
        have hxR : dist x 0 < R := by dsimp [R]; linarith [le_max_left R₀ 0]
        exact hx hxR
      simp only [Complex.indicator, Real.complex_fun, Set.indicator'_of_mem hx, Complex.ofReal_one,
        mul_one, hg_supp x hx_not_K, sub_zero, le_rfl]
    · simp only [Complex.indicator, Real.complex_fun, Set.indicator'_of_notMem hx, Complex.ofReal_zero,
        mul_zero]
      exact EReal.coe_le_coe_iff.mpr (by simp)
  have h_mono : PreL1.norm (f * Complex.indicator (Metric.ball 0 R)ᶜ) ≤ PreL1.norm (f - g) :=
    LowerUnsignedLebesgueIntegral.mono h_prod_meas.abs_unsignedMeasurable
      h_diff_meas.abs_unsignedMeasurable (AlmostAlways.ofAlways h_pw)
  exact le_trans h_mono hg_norm

def BoundedOn {X Y:Type*} [PseudoMetricSpace Y] (f: X → Y) (S: Set X) : Prop := Bornology.IsBounded (f '' S)

/-- Exercise 1.3.25 (b) (Littlewood-like principle) -/
theorem ComplexAbsolutelyIntegrable.almost_bounded {d:ℕ} {f : EuclideanSpace' d → ℂ}
  (hf: ComplexAbsolutelyIntegrable f)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ (E: Set (EuclideanSpace' d)), LebesgueMeasurable E ∧
    Lebesgue_measure E ≤ ε ∧
    BoundedOn f Eᶜ := by
  -- [Exercise solution]
  have h_abs_meas : UnsignedMeasurable (EReal.abs_fun f) := hf.1.abs_unsignedMeasurable
  have h_nonneg : 0 ≤ UnsignedLebesgueIntegral (EReal.abs_fun f) :=
    UnsignedLebesgueIntegral.nonneg h_abs_meas
  have h_ne_top : UnsignedLebesgueIntegral (EReal.abs_fun f) ≠ ⊤ := hf.2.ne
  have h_ne_bot : UnsignedLebesgueIntegral (EReal.abs_fun f) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero h_nonneg)
  let M : ℝ := (UnsignedLebesgueIntegral (EReal.abs_fun f)).toReal
  have hM_nonneg : 0 ≤ M := EReal.toReal_nonneg h_nonneg
  have hM_eq : UnsignedLebesgueIntegral (EReal.abs_fun f) = (M : EReal) :=
    (EReal.coe_toReal h_ne_top h_ne_bot).symm
  let t : ℝ := (M + 1) / ε
  have ht_pos : 0 < t := by positivity
  let E : Set (EuclideanSpace' d) := { x | t ≤ ‖f x‖ }
  have hE_meas : LebesgueMeasurable E := by
    have h_iff := (ComplexMeasurable.TFAE (f := f)).out 1 6
    have h_closed : IsClosed { z : ℂ | t ≤ ‖z‖ } := isClosed_Ici.preimage continuous_norm
    simpa [E, Set.preimage] using h_iff.mp hf.1 _ h_closed
  refine ⟨E, hE_meas, ?_, ?_⟩
  · have h_markov := UnsignedLebesgueIntegral.markov_inequality h_abs_meas ht_pos
    have hE_eq : E = { x | EReal.abs_fun f x ≥ (t : EReal) } := by
      ext x; simp [E, EReal.abs_fun, EReal.coe_le_coe_iff]
    rw [← hE_eq] at h_markov
    have h_integ_eq : h_abs_meas.integ = (M : EReal) := hM_eq
    rw [h_integ_eq] at h_markov
    calc Lebesgue_measure E
        ≤ (M : EReal) / (t : EReal) := h_markov
      _ = ((M / t : ℝ) : EReal) := (EReal.coe_div M t).symm
      _ ≤ (ε : EReal) := by
          rw [EReal.coe_le_coe_iff]
          have : M / t = M / (M + 1) * ε := by
            dsimp [t]; field_simp [ne_of_gt hε]
          rw [this]
          have hM_le : M / (M + 1) ≤ 1 := by
            rw [div_le_one (by linarith)]
            linarith
          nlinarith
  · refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := t)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    by_contra h_ge
    push Not at h_ge
    exact hx h_ge
