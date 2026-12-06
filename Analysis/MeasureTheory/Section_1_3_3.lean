import Analysis.MeasureTheory.Section_1_3_2

/-!
# Introduction to Measure Theory, Section 1.3.3: Unsigned Lebesgue integrals

A companion to (the introduction to) Section 1.3.3 of the book "An introduction to Measure Theory".

-/

/-- Definition 1.3.12 (Lower unsigned Lebesgue integral) -/
noncomputable def LowerUnsignedLebesgueIntegral {d:ℕ} (f: EuclideanSpace' d → EReal) : EReal :=
  sSup { R | ∃ g: EuclideanSpace' d → EReal, ∃ hg: UnsignedSimpleFunction g, ∀ x, g x ≤ f x ∧ R = hg.integ}

/-- Definition 1.3.12 (Upper unsigned Lebesgue integral) -/
noncomputable def UpperUnsignedLebesgueIntegral {d:ℕ} (f: EuclideanSpace' d → EReal) : EReal :=
  sInf { R | ∃ g: EuclideanSpace' d → EReal, ∃ hg: UnsignedSimpleFunction g, ∀ x, g x ≥ f x ∧ R = hg.integ}

theorem LowerUnsignedLebesgueIntegral.eq {d:ℕ} {f: EuclideanSpace' d → EReal} (hf : ∀ x, 0 ≤ f x) : LowerUnsignedLebesgueIntegral f =
  sSup { R | ∃ g: EuclideanSpace' d → EReal, ∃ hg: UnsignedSimpleFunction g, (AlmostAlways (fun x ↦ g x ≤ f x)) ∧ R = hg.integ} := by
  -- Both sides are suprema over sets of integrals of simple functions g bounded by f.
  -- LHS: pointwise everywhere g ≤ f; RHS: almost everywhere g ≤ f.
  -- Equality follows since the simple integral is invariant under modification on null sets.
  unfold LowerUnsignedLebesgueIntegral
  -- First, simplify the weird definition: ∀ x, g x ≤ f x ∧ R = hg.integ is equivalent to
  -- (∀ x, g x ≤ f x) ∧ R = hg.integ (since R = hg.integ is constant in x)
  congr 1
  ext R
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro ⟨g, hg, hcond⟩
    -- Extract the pointwise bound and the equality
    have hle : ∀ x, g x ≤ f x := fun x ↦ (hcond x).1
    have hReq : R = hg.integ := by
      -- hcond gives us R = hg.integ for any x, so pick any x
      -- EuclideanSpace' d is always nonempty
      haveI : Nonempty (EuclideanSpace' d) := inferInstance
      exact (hcond (Classical.arbitrary _)).2
    exact ⟨g, hg, AlmostAlways.ofAlways hle, hReq⟩
  · intro ⟨g, hg, hae, hReq⟩
    -- Need to find g' with g' ≤ f everywhere and same integral
    -- Let N = {x | g x > f x} be the null set where g exceeds f
    let N := {x | ¬(g x ≤ f x)}
    have hN_null : IsNull N := hae
    have hN_meas : LebesgueMeasurable N := IsNull.measurable hN_null
    -- Define g' = g * indicator(Nᶜ) = g where g ≤ f, 0 elsewhere
    let g' := fun x => g x * (EReal.indicator Nᶜ x)
    -- g' is a simple function (product of simple function with indicator of measurable set)
    have hg'_simple : UnsignedSimpleFunction g' := by
      -- This follows from the definition of simple functions as linear combinations of indicators
      -- g = ∑ c_i • indicator(E_i), so g' = ∑ c_i • indicator(E_i ∩ Nᶜ)
      obtain ⟨k, c, E, ⟨hcE, hg_eq⟩⟩ := hg
      use k, c, fun i => E i ∩ Nᶜ
      constructor
      · intro i
        constructor
        · exact LebesgueMeasurable.inter (hcE i).1 (LebesgueMeasurable.complement hN_meas)
        · exact (hcE i).2
      · -- Prove g' = ∑ c_i • indicator(E_i ∩ Nᶜ) pointwise
        funext x
        simp only [g', hg_eq, EReal.indicator, Real.EReal_fun]
        -- Use Finset.sum_fn to convert (∑ i, f i) x to ∑ i, f i x
        conv_lhs => rw [Finset.sum_fn]; simp only [Pi.smul_apply]
        conv_rhs => rw [Finset.sum_fn]; simp only [Pi.smul_apply]
        by_cases hx : x ∈ Nᶜ
        · -- x ∈ Nᶜ: multiply by 1, and E_i ∩ Nᶜ membership reduces to E_i membership
          rw [Set.indicator'_of_mem hx, EReal.coe_one, mul_one]
          apply Finset.sum_congr rfl
          intro i _
          simp only [Real.EReal_fun]
          by_cases hEi : x ∈ E i
          · rw [Set.indicator'_of_mem hEi, Set.indicator'_of_mem (Set.mem_inter hEi hx)]
          · have hnotinter : x ∉ E i ∩ Nᶜ := fun h => hEi (Set.mem_of_mem_inter_left h)
            rw [Set.indicator'_of_notMem hEi, Set.indicator'_of_notMem hnotinter]
        · -- x ∉ Nᶜ: multiply by 0, and E_i ∩ Nᶜ is empty at x
          rw [Set.indicator'_of_notMem hx, EReal.coe_zero, mul_zero]
          symm
          apply Finset.sum_eq_zero
          intro i _
          have hnotinter : x ∉ E i ∩ Nᶜ := fun h => hx (Set.mem_of_mem_inter_right h)
          simp only [Real.EReal_fun, Set.indicator'_of_notMem hnotinter, EReal.coe_zero, smul_zero]
    -- g' ≤ f everywhere
    have hg'_le_f : ∀ x, g' x ≤ f x := by
      intro x
      by_cases hx : x ∈ N
      · -- On N: g' x = g x * 0 = 0 ≤ f x (using hf)
        simp only [g', EReal.indicator, Real.EReal_fun]
        have hnotmem : x ∉ Nᶜ := by simp only [Set.mem_compl_iff, not_not]; exact hx
        rw [Set.indicator'_of_notMem hnotmem, EReal.coe_zero, mul_zero]
        exact hf x
      · -- On Nᶜ: g' x = g x * 1 = g x ≤ f x (by definition of N)
        simp only [N, Set.mem_ofPred_eq] at hx
        push Not at hx
        simp only [g', EReal.indicator, Real.EReal_fun]
        have hmem : x ∈ Nᶜ := by simp only [Set.mem_compl_iff, N, Set.mem_ofPred_eq, hx, not_true_eq_false, not_false_eq_true]
        rw [Set.indicator'_of_mem hmem, EReal.coe_one, mul_one]
        exact hx
    -- g' = g almost everywhere (they differ only on N which is null)
    have hg'_ae : AlmostEverywhereEqual g' g := by
      unfold AlmostEverywhereEqual AlmostAlways IsNull
      -- {x | g' x ≠ g x} ⊆ N, and N is null
      have hsub : {x | g' x ≠ g x} ⊆ N := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx
        by_contra hxN
        -- If x ∉ N, then g' x = g x * 1 = g x
        have hmem : x ∈ Nᶜ := by simp only [Set.mem_compl_iff, N, Set.mem_ofPred_eq]; exact hxN
        simp only [g', EReal.indicator, Real.EReal_fun, Set.indicator'_of_mem hmem,
                   EReal.coe_one, mul_one] at hx
        exact hx rfl
      have hle : Lebesgue_outer_measure {x | g' x ≠ g x} ≤ 0 :=
        calc Lebesgue_outer_measure {x | g' x ≠ g x}
            ≤ Lebesgue_outer_measure N := Lebesgue_outer_measure.mono hsub
          _ = 0 := hN_null
      exact le_antisymm hle (Lebesgue_outer_measure.nonneg _)
    -- By Exercise 1.3.1(iv), same integral
    have hinteg_eq : hg'_simple.integ = hg.integ :=
      UnsignedSimpleFunction.integral_eq_integral_of_aeEqual hg'_simple hg hg'_ae
    -- Now construct the witness
    use g', hg'_simple
    intro x
    constructor
    · exact hg'_le_f x
    · rw [hReq, ← hinteg_eq]

private lemma EReal.indicator_nonneg_pt {X : Type*} (A : Set X) (x : X) :
    (0 : EReal) ≤ EReal.indicator A x := by
  simp only [EReal.indicator, Real.EReal_fun]
  exact EReal.coe_nonneg.mpr (Set.indicator_nonneg (fun _ _ => zero_le_one) x)

private lemma le_coe_of_ereal_abs_le {x : EReal} {M : NNReal} (hnn : 0 ≤ x) (habs : x.abs ≤ M) :
    x ≤ (M : EReal) := by
  cases x with
  | bot => exact bot_le
  | top =>
    have : (⊤ : EReal).abs = ⊤ := rfl
    rw [this] at habs
    exact absurd (top_le_iff.mp habs) ENNReal.coe_ne_top
  | coe r =>
    have hr_nn : 0 ≤ r := EReal.coe_nonneg.mp hnn
    have hr_abs : ENNReal.ofReal |r| ≤ (M : ENNReal) := habs
    have hr_le : |r| ≤ (M : ℝ) :=
      (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hr_abs
    rw [abs_of_nonneg hr_nn] at hr_le
    exact EReal.coe_le_coe_iff.mpr hr_le

private lemma ereal_abs_le_of_nonneg_le {x : EReal} {M : NNReal} (hnn : 0 ≤ x) (hle : x ≤ (M : EReal)) :
    x.abs ≤ M := by
  cases x with
  | bot => exact absurd hnn (not_le.mpr EReal.bot_lt_zero)
  | top => exact absurd (top_le_iff.mp hle) (EReal.coe_ne_top (M : ℝ))
  | coe r =>
    have hr_nn : 0 ≤ r := EReal.coe_nonneg.mp hnn
    have hr_le : r ≤ (M : ℝ) := EReal.coe_le_coe_iff.mp hle
    have hr_abs : ENNReal.ofReal |r| ≤ (M : ENNReal) := by
      rw [abs_of_nonneg hr_nn]
      exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mpr hr_le
    exact hr_abs

private lemma UnsignedSimpleFunction.integ_nonneg {d : ℕ} {f : EuclideanSpace' d → EReal}
    (hf : UnsignedSimpleFunction f) : 0 ≤ hf.integ := by
  have ⟨k, c, E, hcE, heq⟩ := hf
  rw [hf.integral_eq (fun i => (hcE i).1) (fun i => (hcE i).2) heq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hcE i).2 (Lebesgue_outer_measure.nonneg _)

private lemma UnsignedSimpleFunction.zero_fn {d : ℕ} :
    UnsignedSimpleFunction (0 : EuclideanSpace' d → EReal) := by
  use 0, Fin.elim0, Fin.elim0
  refine ⟨fun i => Fin.elim0 i, ?_⟩
  ext x
  simp

private lemma UnsignedSimpleFunction.zero_integ {d : ℕ} :
    (UnsignedSimpleFunction.zero_fn (d := d)).integ = 0 := by
  rw [(UnsignedSimpleFunction.zero_fn (d := d)).integral_eq
    (k := 0) (c := Fin.elim0) (E := Fin.elim0)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by ext x; simp)]
  simp

private lemma LowerUnsignedLebesgueIntegral.nonneg {d : ℕ} {f : EuclideanSpace' d → EReal}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ LowerUnsignedLebesgueIntegral f := by
  unfold LowerUnsignedLebesgueIntegral
  apply le_sSup
  refine ⟨0, UnsignedSimpleFunction.zero_fn, fun x => ⟨hf x, ?_⟩⟩
  exact UnsignedSimpleFunction.zero_integ.symm

private lemma UpperUnsignedLebesgueIntegral.nonneg {d : ℕ} (f : EuclideanSpace' d → EReal) :
    0 ≤ UpperUnsignedLebesgueIntegral f := by
  unfold UpperUnsignedLebesgueIntegral
  apply le_sInf
  rintro R ⟨g, hg, hcond⟩
  have : Nonempty (EuclideanSpace' d) := inferInstance
  rw [(hcond (Classical.arbitrary _)).2]
  exact hg.integ_nonneg

private lemma UnsignedSimpleFunction.mul_indicator {d : ℕ} {g : EuclideanSpace' d → EReal}
    (hg : UnsignedSimpleFunction g) {E : Set (EuclideanSpace' d)} (hE : LebesgueMeasurable E) :
    UnsignedSimpleFunction (g * Real.toEReal ∘ E.indicator') := by
  obtain ⟨k, c, A, hcA, hg_eq⟩ := hg
  use k, c, fun i => A i ∩ E
  refine ⟨fun i => ⟨LebesgueMeasurable.inter (hcA i).1 hE, (hcA i).2⟩, ?_⟩
  ext x
  simp only [Pi.mul_apply, Function.comp_apply, hg_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ E
  · rw [Set.indicator'_of_mem hx, EReal.coe_one, mul_one]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hAi : x ∈ A i
    · rw [EReal.indicator_of_mem hAi, EReal.indicator_of_mem (Set.mem_inter hAi hx)]
    · rw [EReal.indicator_of_notMem hAi, EReal.indicator_of_notMem (fun h => hAi (Set.mem_of_mem_inter_left h))]
  · rw [Set.indicator'_of_notMem hx, EReal.coe_zero, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hnot : x ∉ A i ∩ E := fun h => hx (Set.mem_of_mem_inter_right h)
    rw [EReal.indicator_of_notMem hnot, mul_zero]

private lemma UnsignedMeasurable.mul_indicator {d : ℕ} {f : EuclideanSpace' d → EReal}
    (hf : UnsignedMeasurable f) {E : Set (EuclideanSpace' d)} (hE : LebesgueMeasurable E) :
    UnsignedMeasurable (f * Real.toEReal ∘ E.indicator') := by
  obtain ⟨hf_nn, g, hg_simple, hg_conv⟩ := hf
  refine ⟨?_, fun n => g n * Real.toEReal ∘ E.indicator', fun n => (hg_simple n).mul_indicator hE, ?_⟩
  · intro x
    simp only [Pi.mul_apply, Function.comp_apply]
    apply mul_nonneg (hf_nn x)
    by_cases hx : x ∈ E
    · simp [Set.indicator'_of_mem hx]
    · simp [Set.indicator'_of_notMem hx]
  · intro x
    simp only [Pi.mul_apply, Function.comp_apply]
    by_cases hx : x ∈ E
    · simp only [Set.indicator'_of_mem hx, EReal.coe_one, mul_one]
      exact hg_conv x
    · simp only [Set.indicator'_of_notMem hx, EReal.coe_zero, mul_zero]
      exact tendsto_const_nhds

private lemma UnsignedSimpleFunction.disjoint_representation {d : ℕ} {g : EuclideanSpace' d → EReal}
    (hg : UnsignedSimpleFunction g) :
    ∃ (m : ℕ) (v : Fin m → EReal) (A : Fin m → Set (EuclideanSpace' d)),
      (∀ i, LebesgueMeasurable (A i) ∧ 0 ≤ v i) ∧
      Set.univ.PairwiseDisjoint A ∧
      (∀ x, ∃! i, x ∈ A i) ∧
      g = ∑ i, (v i) • (EReal.indicator (A i)) := by
  classical
  open UnsignedSimpleFunction.IntegralWellDef in
  obtain ⟨k, c, E, hcE, hg_eq⟩ := hg
  let A : Fin (2 ^ k) → Set (EuclideanSpace' d) := singleAtom E
  let v : Fin (2 ^ k) → EReal := fun n => ∑ i : Fin k, if n.val.testBit i.val then c i else 0
  refine ⟨2 ^ k, v, A, ?_, singleAtom_pairwiseDisjoint E, exists_unique_singleAtom E, ?_⟩
  · intro n
    refine ⟨?_, ?_⟩
    · simp only [A, singleAtom]
      exact atom_measurable (fun i => (hcE i).1) (fun i => Fin.elim0 i)
        ⟨n.val, by simp only [add_zero]; exact n.isLt⟩
    · apply Finset.sum_nonneg
      intro i _
      split_ifs
      · exact (hcE i).2
      · exact le_rfl
  · ext x
    obtain ⟨n, hn_mem, hn_unique⟩ := exists_unique_singleAtom E x
    rw [hg_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hrhs : (∑ m : Fin (2 ^ k), v m * EReal.indicator (A m) x) = v n := by
      rw [Finset.sum_eq_single n]
      · rw [EReal.indicator_of_mem hn_mem, mul_one]
      · intro m _ hm_ne
        have hx_notin : x ∉ A m := fun h => hm_ne (hn_unique m h)
        rw [EReal.indicator_of_notMem hx_notin, mul_zero]
      · intro h; exact absurd (Finset.mem_univ n) h
    rw [hrhs]
    simp only [v]
    apply Finset.sum_congr rfl
    intro i _
    have hbit_iff := (mem_singleAtom_iff E n x).mp hn_mem i
    by_cases hbit : (n.val.testBit i.val) = true
    · simp only [hbit, ↓reduceIte, EReal.indicator_of_mem (hbit_iff.mp hbit), mul_one]
    · have hbit_false : (n.val.testBit i.val) = false := Bool.eq_false_iff.mpr hbit
      have hx_out : x ∉ E i := fun h => hbit (hbit_iff.mpr h)
      simp only [hbit_false, Bool.false_eq_true, ↓reduceIte, EReal.indicator_of_notMem hx_out, mul_zero]

private lemma UnsignedSimpleFunction.comp_nonneg {d : ℕ} {g : EuclideanSpace' d → EReal}
    (hg : UnsignedSimpleFunction g) (φ : EReal → EReal) (hφ : ∀ y ≥ 0, φ y ≥ 0) :
    UnsignedSimpleFunction (φ ∘ g) := by
  obtain ⟨m, v, A, hA, _, huniq, hg_eq⟩ := hg.disjoint_representation
  refine ⟨m, fun i => φ (v i), A, fun i => ⟨(hA i).1, hφ (v i) (hA i).2⟩, ?_⟩
  ext x
  obtain ⟨n, hn_mem, hn_unique⟩ := huniq x
  have hgx : g x = v n := by
    rw [hg_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single n]
    · rw [EReal.indicator_of_mem hn_mem, mul_one]
    · intro j _ hj; rw [EReal.indicator_of_notMem (fun h => hj (hn_unique j h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ n) h
  simp only [Function.comp_apply, hgx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  symm
  rw [Finset.sum_eq_single n]
  · rw [EReal.indicator_of_mem hn_mem, mul_one]
  · intro j _ hj; rw [EReal.indicator_of_notMem (fun h => hj (hn_unique j h)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ n) h

private lemma EReal.tendsto_finset_sum_nonneg {ι : Type*} (s : Finset ι)
    (f : ℕ → ι → EReal) (l : ι → EReal)
    (_hf_nn : ∀ n i, 0 ≤ f n i) (hl_nn : ∀ i, 0 ≤ l i)
    (htend : ∀ i ∈ s, Filter.atTop.Tendsto (fun n => f n i) (nhds (l i))) :
    Filter.atTop.Tendsto (fun n => ∑ i ∈ s, f n i) (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha_t := htend a (Finset.mem_insert_self a s)
    have hs_t := ih (fun i hi => htend i (Finset.mem_insert_of_mem hi))
    have ha_nb : l a ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hl_nn a))
    have hs_nb : (∑ i ∈ s, l i) ≠ ⊥ := by
      apply ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero _)
      exact Finset.sum_nonneg fun i _ => hl_nn i
    have hcont := (EReal.continuousAt_add (p := (l a, ∑ i ∈ s, l i)) (Or.inr hs_nb) (Or.inl ha_nb)).tendsto
    have hpair := ha_t.prodMk_nhds hs_t
    simpa only [Finset.sum_insert ha, Function.comp_def] using hcont.comp hpair

private lemma EReal.tendsto_min_nat_mul {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Filter.atTop.Tendsto (fun n : ℕ => min a (n : EReal) * b) (nhds (a * b)) := by
  have hmono : Monotone (fun n : ℕ => min a (n : EReal) * b) := by
    intro m n hmn
    apply mul_le_mul_of_nonneg_right _ hb
    exact min_le_min_left a (Nat.cast_le.mpr hmn)
  have hle : ∀ n : ℕ, min a (n : EReal) * b ≤ a * b := fun n =>
    mul_le_mul_of_nonneg_right (min_le_left a _) hb
  have hsup : iSup (fun n : ℕ => min a (n : EReal) * b) = a * b := by
    apply le_antisymm (iSup_le hle)
    by_cases hb0 : b = 0
    · simp [hb0]
    have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    by_cases ha_top : a = ⊤
    · subst ha_top
      rw [EReal.top_mul_of_pos hb_pos]
      by_cases hb_top : b = ⊤
      · subst hb_top
        have h1 : (⊤ : EReal) ≤ min (⊤ : EReal) ((1 : ℕ) : EReal) * ⊤ := by
          simp
        exact le_trans h1 (le_iSup (fun n : ℕ => min (⊤ : EReal) (n : EReal) * ⊤) 1)
      · have hb_nb : b ≠ ⊥ := ne_of_gt (lt_trans EReal.bot_lt_zero hb_pos)
        have hb_real_pos : 0 < b.toReal := EReal.toReal_pos hb_pos hb_top
        rw [top_le_iff]
        by_contra hlt
        have hsup_lt : iSup (fun n : ℕ => min (⊤ : EReal) (n : EReal) * b) < ⊤ :=
          lt_of_le_of_ne le_top hlt
        have hsup_nb : iSup (fun n : ℕ => min (⊤ : EReal) (n : EReal) * b) ≠ ⊥ := by
          apply ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero _)
          exact le_iSup_of_le 0 (mul_nonneg (le_min le_top (EReal.coe_nonneg.mpr (Nat.cast_nonneg 0))) hb)
        set S := (iSup (fun n : ℕ => min (⊤ : EReal) (n : EReal) * b)).toReal
        obtain ⟨N, hN⟩ := exists_nat_gt (S / b.toReal)
        have hN_mul : S < (N : ℝ) * b.toReal := (div_lt_iff₀ hb_real_pos).mp hN
        have hle_sup : ((N : ℝ) * b.toReal : EReal) ≤
            iSup (fun n : ℕ => min (⊤ : EReal) (n : EReal) * b) := by
          have h_eq : ((N : ℝ) * b.toReal : EReal) = min (⊤ : EReal) (N : EReal) * b := by
            rw [min_eq_right le_top, ← EReal.coe_toReal hb_top hb_nb, ← EReal.coe_mul]
            rfl
          rw [h_eq]
          exact le_iSup (fun n : ℕ => min (⊤ : EReal) (n : EReal) * b) N
        rw [← EReal.coe_toReal (ne_of_lt hsup_lt) hsup_nb] at hle_sup
        exact not_lt.mpr (EReal.coe_le_coe_iff.mp hle_sup) hN_mul
    · have ha_nb : a ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ha)
      obtain ⟨N, hN⟩ := exists_nat_ge a.toReal
      have ha_le_N : a ≤ (N : EReal) := by
        rw [← EReal.coe_toReal ha_top ha_nb]
        exact EReal.coe_le_coe_iff.mpr hN
      have h_eq : a * b = min a (N : EReal) * b := by rw [min_eq_left ha_le_N]
      rw [h_eq]
      exact le_iSup (fun n : ℕ => min a (n : EReal) * b) N
  rw [← hsup]
  exact tendsto_atTop_iSup hmono

private lemma EReal.tendsto_mul_of_monotone {a b : EReal} (ha : 0 ≤ a)
    {u : ℕ → EReal} (hu_nn : ∀ n, 0 ≤ u n) (hu_mono : Monotone u)
    (hu_tend : Filter.atTop.Tendsto u (nhds b)) :
    Filter.atTop.Tendsto (fun n => a * u n) (nhds (a * b)) := by
  have hb_eq : b = iSup u := tendsto_nhds_unique hu_tend (tendsto_atTop_iSup hu_mono)
  have hu_le : ∀ n, u n ≤ b := fun n => hb_eq ▸ le_iSup u n
  have hb_nn : 0 ≤ b := le_trans (hu_nn 0) (hu_le 0)
  have hmono : Monotone (fun n => a * u n) := fun m n hmn =>
    mul_le_mul_of_nonneg_left (hu_mono hmn) ha
  have hle : ∀ n, a * u n ≤ a * b := fun n => mul_le_mul_of_nonneg_left (hu_le n) ha
  have hsup : iSup (fun n => a * u n) = a * b := by
    apply le_antisymm (iSup_le hle)
    by_cases ha0 : a = 0
    · simp [ha0]
    have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    by_cases hb0 : b = 0
    · simp only [hb0, mul_zero]
      exact le_iSup_of_le 0 (mul_nonneg ha (hu_nn 0))
    have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
    by_cases ha_top : a = ⊤
    · subst ha_top
      rw [EReal.top_mul_of_pos hb_pos]
      have h_ev : ∀ᶠ n in Filter.atTop, (0 : EReal) < u n :=
        hu_tend.eventually (Ioi_mem_nhds hb_pos)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h_ev
      have h_top : (⊤ : EReal) * u N = ⊤ := EReal.top_mul_of_pos (hN N le_rfl)
      calc (⊤ : EReal) = (⊤ : EReal) * u N := h_top.symm
        _ ≤ iSup (fun n => (⊤ : EReal) * u n) := le_iSup (fun n => (⊤ : EReal) * u n) N
    · have ha_nb : a ≠ ⊥ := ne_of_gt (lt_trans EReal.bot_lt_zero ha_pos)
      have ha_real_pos : 0 < a.toReal := EReal.toReal_pos ha_pos ha_top
      by_cases hb_top : b = ⊤
      · subst hb_top
        rw [EReal.mul_top_of_pos ha_pos]
        rw [top_le_iff]
        by_contra hlt
        have hsup_lt : iSup (fun n => a * u n) < ⊤ := lt_of_le_of_ne le_top hlt
        have hsup_nb : iSup (fun n => a * u n) ≠ ⊥ := by
          apply ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero _)
          exact le_iSup_of_le 0 (mul_nonneg ha (hu_nn 0))
        set S := (iSup (fun n => a * u n)).toReal
        have h_ev : ∀ᶠ n in Filter.atTop, (((S + 1) / a.toReal : ℝ) : EReal) < u n :=
          hu_tend.eventually (Ioi_mem_nhds (EReal.coe_lt_top _))
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h_ev
        have h_gt : ((S + 1 : ℝ) : EReal) < a * u N := by
          have ha_eq : (a.toReal : EReal) = a := EReal.coe_toReal ha_top ha_nb
          have h_eq : ((S + 1 : ℝ) : EReal) = a * (((S + 1) / a.toReal : ℝ) : EReal) := by
            conv_rhs => lhs; rw [← ha_eq]
            rw [← EReal.coe_mul, mul_div_cancel₀ _ ha_real_pos.ne']
          have huN_gt := hN N le_rfl
          by_cases huN_top : u N = ⊤
          · rw [huN_top, EReal.mul_top_of_pos ha_pos]
            exact EReal.coe_lt_top (S + 1 : ℝ)
          · have huN_nb : u N ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hu_nn N))
            have huN_lt_real : (S + 1) / a.toReal < (u N).toReal := by
              rw [← EReal.coe_toReal huN_top huN_nb] at huN_gt
              exact EReal.coe_lt_coe_iff.mp huN_gt
            rw [h_eq]
            have huN_eq : ((u N).toReal : EReal) = u N := EReal.coe_toReal huN_top huN_nb
            conv_lhs => lhs; rw [← ha_eq]
            conv_rhs => lhs; rw [← ha_eq]
            conv_rhs => rhs; rw [← huN_eq]
            rw [← EReal.coe_mul, ← EReal.coe_mul]
            exact EReal.coe_lt_coe_iff.mpr (mul_lt_mul_of_pos_left huN_lt_real ha_real_pos)
        have h_le : a * u N ≤ (S : EReal) := by
          rw [EReal.coe_toReal (ne_of_lt hsup_lt) hsup_nb]
          exact le_iSup (fun n => a * u n) N
        have h_contr : ((S + 1 : ℝ) : EReal) < (S : EReal) := lt_of_lt_of_le h_gt h_le
        exact not_lt.mpr (by linarith : S ≤ S + 1) (EReal.coe_lt_coe_iff.mp h_contr)
      · have hb_nb : b ≠ ⊥ := ne_of_gt (lt_trans EReal.bot_lt_zero hb_pos)
        apply EReal.le_of_forall_pos_le_add'
        intro ε hε
        have hδ_pos : (0 : ℝ) < ε / a.toReal := _root_.div_pos hε ha_real_pos
        have hb_sub_lt : b - ((ε / a.toReal : ℝ) : EReal) < b := by
          rw [← EReal.coe_toReal hb_top hb_nb]
          norm_cast
          linarith
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hu_tend.eventually (Ioi_mem_nhds hb_sub_lt))
        have huN := le_of_lt (hN N le_rfl)
        have h_mul : a * (b - ((ε / a.toReal : ℝ) : EReal)) ≤ a * u N :=
          mul_le_mul_of_nonneg_left huN ha
        have h_lhs : a * b ≤ a * (b - ((ε / a.toReal : ℝ) : EReal)) + (ε : EReal) := by
          rw [← EReal.coe_toReal ha_top ha_nb, ← EReal.coe_toReal hb_top hb_nb]
          norm_cast
          have : a.toReal * b.toReal = a.toReal * (b.toReal - ε / a.toReal) + ε := by
            field_simp [ha_real_pos.ne']
            ring
          exact le_of_eq this
        exact le_trans h_lhs (add_le_add (le_trans h_mul (le_iSup (fun n => a * u n) N)) le_rfl)
  rw [← hsup]
  exact tendsto_atTop_iSup hmono

/-- Exercise 1.3.10(i) (Compatibility with the simple integral) -/
theorem LowerUnsignedLebesgueIntegral.eq_simpleIntegral {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedSimpleFunction f) :
    LowerUnsignedLebesgueIntegral f = hf.integ := by
  -- [Exercise solution]
  unfold LowerUnsignedLebesgueIntegral
  apply le_antisymm
  · apply sSup_le
    rintro R ⟨g, hg, hcond⟩
    haveI : Nonempty (EuclideanSpace' d) := inferInstance
    rw [(hcond (Classical.arbitrary _)).2]
    exact UnsignedSimpleFunction.integral_le_integral_of_aeLe hg hf
      (AlmostAlways.ofAlways fun x => (hcond x).1)
  · apply le_sSup
    exact ⟨f, hf, fun _ => ⟨le_rfl, rfl⟩⟩

/-- Exercise 1.3.10(ii) (Monotonicity) -/
theorem LowerUnsignedLebesgueIntegral.mono {d:ℕ} {f g: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) (hg: UnsignedMeasurable g)
    (hfg: AlmostAlways (fun x ↦ f x ≤ g x)) :
    LowerUnsignedLebesgueIntegral f ≤ LowerUnsignedLebesgueIntegral g := by
  -- [Exercise solution]
  rw [LowerUnsignedLebesgueIntegral.eq hg.1]
  unfold LowerUnsignedLebesgueIntegral
  apply sSup_le
  rintro R ⟨φ, hφ, hcond⟩
  have hle : ∀ x, φ x ≤ f x := fun x => (hcond x).1
  haveI : Nonempty (EuclideanSpace' d) := inferInstance
  have hReq : R = hφ.integ := (hcond (Classical.arbitrary _)).2
  apply le_sSup
  refine ⟨φ, hφ, ?_, hReq⟩
  exact AlmostAlways.mp hfg fun x hx => le_trans (hle x) hx

/-- Exercise 1.3.10(iii) (Homogeneity) -/
theorem LowerUnsignedLebesgueIntegral.hom {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) {c: ℝ} (hc: 0 ≤ c) :
    LowerUnsignedLebesgueIntegral ((c:EReal) • f) = c * LowerUnsignedLebesgueIntegral f := by
  -- [Exercise solution]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hzero : ((0 : ℝ) : EReal) • f = 0 := by
      ext x
      simp
    rw [hzero, LowerUnsignedLebesgueIntegral.eq_simpleIntegral UnsignedSimpleFunction.zero_fn,
      UnsignedSimpleFunction.zero_integ, EReal.coe_zero, zero_mul]
  · have hle_dir : ∀ {h : EuclideanSpace' d → EReal} {a : ℝ}, 0 < a →
        LowerUnsignedLebesgueIntegral ((a : EReal) • h) ≤ (a : EReal) * LowerUnsignedLebesgueIntegral h := by
      intro h a ha
      unfold LowerUnsignedLebesgueIntegral
      apply sSup_le
      rintro R ⟨g, hg, hcond⟩
      haveI : Nonempty (EuclideanSpace' d) := inferInstance
      have hReq : R = hg.integ := (hcond (Classical.arbitrary _)).2
      have ha_inv_nn : (0 : EReal) ≤ ((a⁻¹ : ℝ) : EReal) := EReal.coe_nonneg.mpr (inv_nonneg.mpr ha.le)
      have hg' : UnsignedSimpleFunction (((a⁻¹ : ℝ) : EReal) • g) := hg.smul ha_inv_nn
      have h_le_h : ∀ x, (((a⁻¹ : ℝ) : EReal) • g) x ≤ h x := by
        intro x
        simp only [Pi.smul_apply, smul_eq_mul]
        have hx := (hcond x).1
        simp only [Pi.smul_apply, smul_eq_mul] at hx
        calc ((a⁻¹ : ℝ) : EReal) * g x
            ≤ ((a⁻¹ : ℝ) : EReal) * ((a : EReal) * h x) := mul_le_mul_of_nonneg_left hx ha_inv_nn
          _ = (((a⁻¹ * a : ℝ) : EReal)) * h x := by rw [← mul_assoc, ← EReal.coe_mul]
          _ = h x := by rw [inv_mul_cancel₀ ha.ne', EReal.coe_one, one_mul]
      have h_mem : hg'.integ ≤ LowerUnsignedLebesgueIntegral h := by
        unfold LowerUnsignedLebesgueIntegral
        apply le_sSup
        exact ⟨((a⁻¹ : ℝ) : EReal) • g, hg', fun x => ⟨h_le_h x, rfl⟩⟩
      have h_integ : hg.integ = (a : EReal) * hg'.integ := by
        rw [hg.integral_smul ha_inv_nn, ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ha.ne',
          EReal.coe_one, one_mul]
      rw [hReq, h_integ]
      exact mul_le_mul_of_nonneg_left h_mem (EReal.coe_nonneg.mpr ha.le)
    apply le_antisymm (hle_dir hc_pos)
    have h_inv := hle_dir (inv_pos.mpr hc_pos) (h := (c : EReal) • f)
    have h_eq : ((c⁻¹ : ℝ) : EReal) • ((c : EReal) • f) = f := by
      ext x
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc_pos.ne', EReal.coe_one, one_mul]
    rw [h_eq] at h_inv
    calc (c : EReal) * LowerUnsignedLebesgueIntegral f
        ≤ (c : EReal) * (((c⁻¹ : ℝ) : EReal) * LowerUnsignedLebesgueIntegral ((c : EReal) • f)) :=
          mul_le_mul_of_nonneg_left h_inv (EReal.coe_nonneg.mpr hc)
      _ = (((c * c⁻¹ : ℝ) : EReal)) * LowerUnsignedLebesgueIntegral ((c : EReal) • f) := by
          rw [← mul_assoc, ← EReal.coe_mul]
      _ = LowerUnsignedLebesgueIntegral ((c : EReal) • f) := by
          rw [mul_inv_cancel₀ hc_pos.ne', EReal.coe_one, one_mul]

/-- Exercise 1.3.10(iv) (Equivalence) -/
theorem LowerUnsignedLebesgueIntegral.integral_eq_integral_of_aeEqual {d:ℕ} {f g: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) (hg: UnsignedMeasurable g)
    (heq: AlmostEverywhereEqual f g) :
    LowerUnsignedLebesgueIntegral f = LowerUnsignedLebesgueIntegral g := by
  -- [Exercise solution]
  apply le_antisymm
  · exact LowerUnsignedLebesgueIntegral.mono hf hg (heq.mp fun _ h => le_of_eq h)
  · exact LowerUnsignedLebesgueIntegral.mono hg hf (heq.mp fun _ h => le_of_eq h.symm)

/-- Exercise 1.3.10(v) (Superadditivity) -/
theorem LowerUnsignedLebesgueIntegral.superadditive {d:ℕ} {f g: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) (hg: UnsignedMeasurable g) :
    LowerUnsignedLebesgueIntegral (f + g) ≥ LowerUnsignedLebesgueIntegral f + LowerUnsignedLebesgueIntegral g := by
  -- [Exercise solution]
  have hf_nn : 0 ≤ LowerUnsignedLebesgueIntegral f := LowerUnsignedLebesgueIntegral.nonneg hf.1
  have hg_nn : 0 ≤ LowerUnsignedLebesgueIntegral g := LowerUnsignedLebesgueIntegral.nonneg hg.1
  by_cases hf_top : LowerUnsignedLebesgueIntegral f = ⊤
  · have h_fg_top : LowerUnsignedLebesgueIntegral (f + g) = ⊤ := by
      have h_le : LowerUnsignedLebesgueIntegral f ≤ LowerUnsignedLebesgueIntegral (f + g) := by
        apply LowerUnsignedLebesgueIntegral.mono hf (hf.add hg)
        apply AlmostAlways.ofAlways
        intro x
        exact le_add_of_nonneg_right (hg.1 x)
      rw [hf_top] at h_le
      exact top_le_iff.mp h_le
    rw [h_fg_top]
    exact le_top
  by_cases hg_top : LowerUnsignedLebesgueIntegral g = ⊤
  · have h_fg_top : LowerUnsignedLebesgueIntegral (f + g) = ⊤ := by
      have h_le : LowerUnsignedLebesgueIntegral g ≤ LowerUnsignedLebesgueIntegral (f + g) := by
        apply LowerUnsignedLebesgueIntegral.mono hg (hf.add hg)
        apply AlmostAlways.ofAlways
        intro x
        exact le_add_of_nonneg_left (hf.1 x)
      rw [hg_top] at h_le
      exact top_le_iff.mp h_le
    rw [h_fg_top]
    exact le_top
  have hf_nb : LowerUnsignedLebesgueIntegral f ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hf_nn)
  have hg_nb : LowerUnsignedLebesgueIntegral g ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hg_nn)
  apply EReal.le_of_forall_pos_le_add'
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := half_pos hε
  have hf_lt : LowerUnsignedLebesgueIntegral f - (ε / 2 : ℝ) < LowerUnsignedLebesgueIntegral f := by
    rw [← EReal.coe_toReal hf_top hf_nb]
    norm_cast
    linarith
  have hg_lt : LowerUnsignedLebesgueIntegral g - (ε / 2 : ℝ) < LowerUnsignedLebesgueIntegral g := by
    rw [← EReal.coe_toReal hg_top hg_nb]
    norm_cast
    linarith
  obtain ⟨a, ha_mem, ha_gt⟩ := lt_sSup_iff.mp hf_lt
  obtain ⟨b, hb_mem, hb_gt⟩ := lt_sSup_iff.mp hg_lt
  obtain ⟨φ, hφ, hφ_cond⟩ := ha_mem
  obtain ⟨ψ, hψ, hψ_cond⟩ := hb_mem
  haveI : Nonempty (EuclideanSpace' d) := inferInstance
  have ha_eq : a = hφ.integ := (hφ_cond (Classical.arbitrary _)).2
  have hb_eq : b = hψ.integ := (hψ_cond (Classical.arbitrary _)).2
  have h_sum_le : a + b ≤ LowerUnsignedLebesgueIntegral (f + g) := by
    unfold LowerUnsignedLebesgueIntegral
    apply le_sSup
    refine ⟨φ + ψ, hφ.add hψ, fun x => ⟨add_le_add (hφ_cond x).1 (hψ_cond x).1, ?_⟩⟩
    rw [ha_eq, hb_eq, hφ.integral_add hψ]
  have h_f_le : LowerUnsignedLebesgueIntegral f ≤ a + (ε / 2 : ℝ) := by
    rw [← EReal.coe_toReal hf_top hf_nb] at ha_gt ⊢
    cases a with
    | bot => simp at ha_gt
    | top => exact le_top
    | coe a' =>
      have ha_r : (LowerUnsignedLebesgueIntegral f).toReal - ε / 2 < a' := by
        exact_mod_cast ha_gt
      exact_mod_cast (show (LowerUnsignedLebesgueIntegral f).toReal ≤ a' + ε / 2 by linarith)
  have h_g_le : LowerUnsignedLebesgueIntegral g ≤ b + (ε / 2 : ℝ) := by
    rw [← EReal.coe_toReal hg_top hg_nb] at hb_gt ⊢
    cases b with
    | bot => simp at hb_gt
    | top => exact le_top
    | coe b' =>
      have hb_r : (LowerUnsignedLebesgueIntegral g).toReal - ε / 2 < b' := by
        exact_mod_cast hb_gt
      exact_mod_cast (show (LowerUnsignedLebesgueIntegral g).toReal ≤ b' + ε / 2 by linarith)
  calc LowerUnsignedLebesgueIntegral f + LowerUnsignedLebesgueIntegral g
      ≤ (a + (ε / 2 : ℝ)) + (b + (ε / 2 : ℝ)) := add_le_add h_f_le h_g_le
    _ = (a + b) + (ε : ℝ) := by
        have hε_eq : ((ε / 2 : ℝ) : EReal) + ((ε / 2 : ℝ) : EReal) = (ε : EReal) := by
          rw [← EReal.coe_add, add_halves]
        rw [← hε_eq]
        abel
    _ ≤ LowerUnsignedLebesgueIntegral (f + g) + (ε : ℝ) := by
        exact add_le_add h_sum_le le_rfl

/-- Exercise 1.3.10(vi) (Subadditivity of upper integral). -/
theorem UpperUnsignedLebesgueIntegral.subadditive {d:ℕ} {f g: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) (hg: UnsignedMeasurable g) :
    UpperUnsignedLebesgueIntegral (f + g) ≤ UpperUnsignedLebesgueIntegral f + UpperUnsignedLebesgueIntegral g := by
  -- [Exercise solution]
  have _ := hf
  have _ := hg
  have hf_nn : 0 ≤ UpperUnsignedLebesgueIntegral f := UpperUnsignedLebesgueIntegral.nonneg f
  have hg_nn : 0 ≤ UpperUnsignedLebesgueIntegral g := UpperUnsignedLebesgueIntegral.nonneg g
  have hf_nb : UpperUnsignedLebesgueIntegral f ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hf_nn)
  have hg_nb : UpperUnsignedLebesgueIntegral g ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hg_nn)
  by_cases hf_top : UpperUnsignedLebesgueIntegral f = ⊤
  · rw [hf_top, EReal.top_add_of_ne_bot hg_nb]
    exact le_top
  by_cases hg_top : UpperUnsignedLebesgueIntegral g = ⊤
  · rw [hg_top, EReal.add_top_of_ne_bot hf_nb]
    exact le_top
  apply EReal.le_of_forall_pos_le_add'
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := half_pos hε
  have hf_lt : UpperUnsignedLebesgueIntegral f < UpperUnsignedLebesgueIntegral f + (ε / 2 : ℝ) :=
    EReal.lt_add_of_pos_coe hε2 hf_nb hf_top
  have hg_lt : UpperUnsignedLebesgueIntegral g < UpperUnsignedLebesgueIntegral g + (ε / 2 : ℝ) :=
    EReal.lt_add_of_pos_coe hε2 hg_nb hg_top
  obtain ⟨a, ha_mem, ha_lt⟩ := sInf_lt_iff.mp hf_lt
  obtain ⟨b, hb_mem, hb_lt⟩ := sInf_lt_iff.mp hg_lt
  obtain ⟨φ, hφ, hφ_cond⟩ := ha_mem
  obtain ⟨ψ, hψ, hψ_cond⟩ := hb_mem
  haveI : Nonempty (EuclideanSpace' d) := inferInstance
  have ha_eq : a = hφ.integ := (hφ_cond (Classical.arbitrary _)).2
  have hb_eq : b = hψ.integ := (hψ_cond (Classical.arbitrary _)).2
  have h_le_sum : UpperUnsignedLebesgueIntegral (f + g) ≤ a + b := by
    unfold UpperUnsignedLebesgueIntegral
    apply sInf_le
    refine ⟨φ + ψ, hφ.add hψ, fun x => ⟨add_le_add (hφ_cond x).1 (hψ_cond x).1, ?_⟩⟩
    rw [ha_eq, hb_eq, hφ.integral_add hψ]
  have hε_eq : ((ε / 2 : ℝ) : EReal) + ((ε / 2 : ℝ) : EReal) = (ε : EReal) := by
    rw [← EReal.coe_add, add_halves]
  calc UpperUnsignedLebesgueIntegral (f + g)
      ≤ a + b := h_le_sum
    _ ≤ (UpperUnsignedLebesgueIntegral f + (ε / 2 : ℝ)) + (UpperUnsignedLebesgueIntegral g + (ε / 2 : ℝ)) :=
        add_le_add (le_of_lt ha_lt) (le_of_lt hb_lt)
    _ = (UpperUnsignedLebesgueIntegral f + UpperUnsignedLebesgueIntegral g) + (ε : ℝ) := by
        rw [← hε_eq]
        abel

/-- Exercise 1.3.10(vii) (Divisibility) -/
theorem LowerUnsignedLebesgueIntegral.eq_add {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) {E: Set (EuclideanSpace' d)} (hE: LebesgueMeasurable E) :
    LowerUnsignedLebesgueIntegral f = LowerUnsignedLebesgueIntegral (f * Real.toEReal ∘ E.indicator') +
      LowerUnsignedLebesgueIntegral (f * Real.toEReal ∘ Eᶜ.indicator') := by
  -- [Exercise solution]
  have hfE : UnsignedMeasurable (f * Real.toEReal ∘ E.indicator') := hf.mul_indicator hE
  have hfEc : UnsignedMeasurable (f * Real.toEReal ∘ Eᶜ.indicator') := hf.mul_indicator hE.complement
  have h_split : f = f * Real.toEReal ∘ E.indicator' + f * Real.toEReal ∘ Eᶜ.indicator' := by
    ext x
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
    by_cases hx : x ∈ E
    · have hx_c : x ∉ Eᶜ := fun h => h hx
      rw [Set.indicator'_of_mem hx, Set.indicator'_of_notMem hx_c, EReal.coe_one, EReal.coe_zero,
        mul_one, mul_zero, add_zero]
    · have hx_c : x ∈ Eᶜ := hx
      rw [Set.indicator'_of_notMem hx, Set.indicator'_of_mem hx_c, EReal.coe_zero, EReal.coe_one,
        mul_zero, mul_one, zero_add]
  apply le_antisymm
  · unfold LowerUnsignedLebesgueIntegral
    apply sSup_le
    rintro R ⟨g, hg, hcond⟩
    haveI : Nonempty (EuclideanSpace' d) := inferInstance
    have hReq : R = hg.integ := (hcond (Classical.arbitrary _)).2
    let gE := g * Real.toEReal ∘ E.indicator'
    let gEc := g * Real.toEReal ∘ Eᶜ.indicator'
    have hgE : UnsignedSimpleFunction gE := hg.mul_indicator hE
    have hgEc : UnsignedSimpleFunction gEc := hg.mul_indicator hE.complement
    have hg_split : g = gE + gEc := by
      ext x
      simp only [gE, gEc, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
      by_cases hx : x ∈ E
      · have hx_c : x ∉ Eᶜ := fun h => h hx
        rw [Set.indicator'_of_mem hx, Set.indicator'_of_notMem hx_c, EReal.coe_one, EReal.coe_zero,
          mul_one, mul_zero, add_zero]
      · have hx_c : x ∈ Eᶜ := hx
        rw [Set.indicator'_of_notMem hx, Set.indicator'_of_mem hx_c, EReal.coe_zero, EReal.coe_one,
          mul_zero, mul_one, zero_add]
    have hg_integ : hg.integ = hgE.integ + hgEc.integ := by
      rw [← hgE.integral_add hgEc]
      exact UnsignedSimpleFunction.integral_eq_integral_of_aeEqual hg (hgE.add hgEc)
        (AlmostAlways.ofAlways fun x => congrFun hg_split x)
    have h1 : hgE.integ ≤ sSup { R | ∃ g, ∃ hg : UnsignedSimpleFunction g,
        ∀ x, g x ≤ (f * Real.toEReal ∘ E.indicator') x ∧ R = hg.integ } := by
      apply le_sSup
      refine ⟨gE, hgE, fun x => ⟨?_, rfl⟩⟩
      simp only [gE, Pi.mul_apply, Function.comp_apply]
      by_cases hx : x ∈ E
      · simp only [Set.indicator'_of_mem hx, EReal.coe_one, mul_one]; exact (hcond x).1
      · simp only [Set.indicator'_of_notMem hx, EReal.coe_zero, mul_zero]; exact le_rfl
    have h2 : hgEc.integ ≤ sSup { R | ∃ g, ∃ hg : UnsignedSimpleFunction g,
        ∀ x, g x ≤ (f * Real.toEReal ∘ Eᶜ.indicator') x ∧ R = hg.integ } := by
      apply le_sSup
      refine ⟨gEc, hgEc, fun x => ⟨?_, rfl⟩⟩
      simp only [gEc, Pi.mul_apply, Function.comp_apply]
      by_cases hx : x ∈ Eᶜ
      · simp only [Set.indicator'_of_mem hx, EReal.coe_one, mul_one]; exact (hcond x).1
      · simp only [Set.indicator'_of_notMem hx, EReal.coe_zero, mul_zero]; exact le_rfl
    rw [hReq, hg_integ]
    exact add_le_add h1 h2
  · conv_rhs => rw [h_split]
    exact LowerUnsignedLebesgueIntegral.superadditive hfE hfEc

private lemma UnsignedMeasurable.min_nat {d : ℕ} {f : EuclideanSpace' d → EReal}
    (hf : UnsignedMeasurable f) (n : ℕ) :
    UnsignedMeasurable (fun x => min (f x) (n : EReal)) := by
  have hφ : Continuous (fun y : EReal => min y (n : EReal)) :=
    continuous_min.comp (continuous_id.prodMk continuous_const)
  have hφ_nn : ∀ y ≥ (0 : EReal), min y (n : EReal) ≥ 0 := fun y hy =>
    le_min hy (EReal.coe_nonneg.mpr (Nat.cast_nonneg n))
  exact hf.comp_cts hφ hφ_nn

/-- Exercise 1.3.10(viii) (Vertical truncation). -/
theorem LowerUnsignedLebesgueIntegral.eq_lim_vert_trunc {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) : Filter.atTop.Tendsto (fun n:ℕ ↦ LowerUnsignedLebesgueIntegral (fun x ↦ min (f x) n)) (nhds (LowerUnsignedLebesgueIntegral f)) := by
  -- [Exercise solution]
  let F : ℕ → EReal := fun n => LowerUnsignedLebesgueIntegral (fun x => min (f x) (n : EReal))
  have hF_mono : Monotone F := by
    intro m n hmn
    apply LowerUnsignedLebesgueIntegral.mono (hf.min_nat m) (hf.min_nat n)
    apply AlmostAlways.ofAlways
    intro x
    exact min_le_min_left (f x) (Nat.cast_le.mpr hmn)
  have hF_le : ∀ n : ℕ, F n ≤ LowerUnsignedLebesgueIntegral f := by
    intro n
    apply LowerUnsignedLebesgueIntegral.mono (hf.min_nat n) hf
    apply AlmostAlways.ofAlways
    intro x
    exact min_le_left (f x) (n : EReal)
  have h_sup : iSup F = LowerUnsignedLebesgueIntegral f := by
    apply le_antisymm (iSup_le hF_le)
    unfold LowerUnsignedLebesgueIntegral
    apply sSup_le
    rintro R ⟨g, hg, hcond⟩
    haveI : Nonempty (EuclideanSpace' d) := inferInstance
    rw [(hcond (Classical.arbitrary _)).2]
    obtain ⟨m, v, A, hA, _, huniq, hg_eq⟩ := hg.disjoint_representation
    let g_n : ℕ → EuclideanSpace' d → EReal := fun n x => min (g x) (n : EReal)
    have hg_n_simple : ∀ n, UnsignedSimpleFunction (g_n n) := fun n =>
      hg.comp_nonneg (fun y => min y (n : EReal))
        (fun y hy => le_min hy (EReal.coe_nonneg.mpr (Nat.cast_nonneg n)))
    have hg_n_eq : ∀ n, g_n n = ∑ i : Fin m, min (v i) (n : EReal) • EReal.indicator (A i) := by
      intro n
      ext x
      obtain ⟨j, hj_mem, hj_uniq⟩ := huniq x
      have hgx : g x = v j := by
        rw [hg_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · rw [EReal.indicator_of_mem hj_mem, mul_one]
        · intro i _ hi; rw [EReal.indicator_of_notMem (fun h => hi (hj_uniq i h)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      simp only [g_n, hgx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      symm
      rw [Finset.sum_eq_single j]
      · rw [EReal.indicator_of_mem hj_mem, mul_one]
      · intro i _ hi; rw [EReal.indicator_of_notMem (fun h => hi (hj_uniq i h)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h_integ_eq : hg.integ = ∑ i : Fin m, v i * Lebesgue_measure (A i) :=
      hg.integral_eq (fun i => (hA i).1) (fun i => (hA i).2) hg_eq
    have h_integ_n : ∀ n, (hg_n_simple n).integ =
        ∑ i : Fin m, min (v i) (n : EReal) * Lebesgue_measure (A i) := fun n =>
      (hg_n_simple n).integral_eq (fun i => (hA i).1)
        (fun i => le_min (hA i).2 (EReal.coe_nonneg.mpr (Nat.cast_nonneg n))) (hg_n_eq n)
    have h_tend : Filter.atTop.Tendsto (fun n => (hg_n_simple n).integ) (nhds hg.integ) := by
      simp_rw [h_integ_n, h_integ_eq]
      apply EReal.tendsto_finset_sum_nonneg Finset.univ
      · intro n i
        exact mul_nonneg (le_min (hA i).2 (EReal.coe_nonneg.mpr (Nat.cast_nonneg n)))
          (Lebesgue_outer_measure.nonneg _)
      · intro i
        exact mul_nonneg (hA i).2 (Lebesgue_outer_measure.nonneg _)
      · intro i _
        exact EReal.tendsto_min_nat_mul (hA i).2 (Lebesgue_outer_measure.nonneg _)
    have h_le_F : ∀ n, (hg_n_simple n).integ ≤ F n := by
      intro n
      have h1 : (hg_n_simple n).integ = LowerUnsignedLebesgueIntegral (g_n n) :=
        (LowerUnsignedLebesgueIntegral.eq_simpleIntegral (hg_n_simple n)).symm
      rw [h1]
      apply LowerUnsignedLebesgueIntegral.mono (hg_n_simple n).unsignedMeasurable (hf.min_nat n)
      apply AlmostAlways.ofAlways
      intro x
      exact min_le_min_right (n : EReal) (hcond x).1
    exact le_of_tendsto h_tend (Filter.Eventually.of_forall fun n => le_trans (h_le_F n) (le_iSup F n))
  rw [← h_sup]
  exact tendsto_atTop_iSup hF_mono

private noncomputable def vertI (k : ℕ) : Set (EuclideanSpace' 1) :=
  Real.equiv_EuclideanSpace' '' Set.Ico ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)

private lemma vertI_eq_preimage (k : ℕ) :
    vertI k = EuclideanSpace'.equiv_Real ⁻¹' Set.Ico ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k) := by
  ext x
  simp only [vertI, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa using hr
  · intro hx
    exact ⟨EuclideanSpace'.equiv_Real x, hx, EuclideanSpace'.equiv_Real.symm_apply_apply x⟩

private lemma vertI_measurable (k : ℕ) : LebesgueMeasurable (vertI k) := by
  rw [vertI_eq_preimage]
  have hcont : Continuous (fun x : EuclideanSpace' 1 => EuclideanSpace'.equiv_Real x) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0
  have h1 : LebesgueMeasurable (EuclideanSpace'.equiv_Real ⁻¹' Set.Ici ((1 / 2 : ℝ) ^ (k + 1))) :=
    IsClosed.measurable (isClosed_Ici.preimage hcont)
  have h2 : LebesgueMeasurable (EuclideanSpace'.equiv_Real ⁻¹' Set.Iio ((1 / 2 : ℝ) ^ k)) :=
    IsOpen.measurable (isOpen_Iio.preimage hcont)
  have h_eq : EuclideanSpace'.equiv_Real ⁻¹' Set.Ico ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k) =
      (EuclideanSpace'.equiv_Real ⁻¹' Set.Ici ((1 / 2 : ℝ) ^ (k + 1))) ∩
        (EuclideanSpace'.equiv_Real ⁻¹' Set.Iio ((1 / 2 : ℝ) ^ k)) := rfl
  rw [h_eq]
  exact LebesgueMeasurable.inter h1 h2

private lemma vertI_measure_pos (k : ℕ) : 0 < Lebesgue_measure (vertI k) := by
  let a : ℝ := (1 / 2 : ℝ) ^ (k + 1)
  let b : ℝ := (1 / 2 : ℝ) ^ k
  have hab : a < b := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self k)
  let c : ℝ := a + (b - a) / 4
  let d' : ℝ := b - (b - a) / 4
  have hcd : c ≤ d' := by dsimp [c, d']; linarith
  have hsub : Real.equiv_EuclideanSpace' '' Set.Icc c d' ⊆ vertI k := by
    rintro x ⟨r, hr, rfl⟩
    refine ⟨r, ⟨?_, ?_⟩, rfl⟩
    · dsimp [a, c] at hr ⊢; linarith [hr.1]
    · dsimp [b, d'] at hr ⊢; linarith [hr.2]
  have hm_eq : Lebesgue_measure (Real.equiv_EuclideanSpace' '' Set.Icc c d') = ((d' - c : ℝ) : EReal) :=
    Lebesgue_measure.Icc_eq c d' hcd
  have hpos : (0 : EReal) < ((d' - c : ℝ) : EReal) := by
    apply EReal.coe_pos.mpr
    dsimp [c, d']
    linarith
  rw [← hm_eq] at hpos
  exact lt_of_lt_of_le hpos (Lebesgue_outer_measure.mono hsub)

private lemma vertI_measure_le (k : ℕ) :
    Lebesgue_measure (vertI k) ≤ (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : EReal) := by
  have hsub : vertI k ⊆ Real.equiv_EuclideanSpace' '' Set.Icc ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k) := by
    rintro x ⟨r, hr, rfl⟩
    exact ⟨r, ⟨hr.1, le_of_lt hr.2⟩, rfl⟩
  have hle : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  calc Lebesgue_measure (vertI k)
      ≤ Lebesgue_measure (Real.equiv_EuclideanSpace' '' Set.Icc ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) :=
        Lebesgue_outer_measure.mono hsub
    _ = (((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) : ℝ) : EReal) :=
        Lebesgue_measure.Icc_eq _ _ hle
    _ = (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : EReal) := by
        congr 1; ring

private noncomputable def vertCounterexample : EuclideanSpace' 1 → EReal :=
  fun x => iSup (fun k : ℕ => (k : EReal) * EReal.indicator (vertI k) x)

private lemma vertCounterexample_measurable : UnsignedMeasurable vertCounterexample := by
  apply UnsignedMeasurable.sup
  intro k
  have hk : UnsignedSimpleFunction ((k : EReal) • EReal.indicator (vertI k)) :=
    (UnsignedSimpleFunction.indicator (vertI_measurable k)).smul
      (EReal.coe_nonneg.mpr (Nat.cast_nonneg k))
  have h_eq : (fun x => (k : EReal) * EReal.indicator (vertI k) x) =
      (k : EReal) • EReal.indicator (vertI k) := rfl
  rw [h_eq]
  exact hk.unsignedMeasurable

private lemma vertCounterexample_eq_on_vertI (k : ℕ) {x : EuclideanSpace' 1} (hx : x ∈ vertI k) :
    vertCounterexample x = (k : EReal) := by
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases hjk : j = k
    · subst hjk; rw [EReal.indicator_of_mem hx, mul_one]
    · have hdisj : x ∉ vertI j := by
        intro hxj
        obtain ⟨r, hr, hrx⟩ := hx
        obtain ⟨s, hs, hsx⟩ := hxj
        have hrs : r = s := Real.equiv_EuclideanSpace'.injective (hrx.trans hsx.symm)
        subst hrs
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hpow : (1 / 2 : ℝ) ^ (j + 1) ≥ (1 / 2 : ℝ) ^ k :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
          linarith [hr.2, hs.1]
        · have hpow : (1 / 2 : ℝ) ^ (k + 1) ≥ (1 / 2 : ℝ) ^ j :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
          linarith [hr.1, hs.2]
      rw [EReal.indicator_of_notMem hdisj, mul_zero]
      exact EReal.coe_nonneg.mpr (Nat.cast_nonneg k)
  · calc (k : EReal) = (k : EReal) * EReal.indicator (vertI k) x := by
          rw [EReal.indicator_of_mem hx, mul_one]
      _ ≤ vertCounterexample x :=
          le_iSup (fun j : ℕ => (j : EReal) * EReal.indicator (vertI j) x) k

private lemma vertCounterexample_upper_eq_top :
    UpperUnsignedLebesgueIntegral vertCounterexample = ⊤ := by
  unfold UpperUnsignedLebesgueIntegral
  apply le_antisymm le_top
  apply le_sInf
  rintro R ⟨g, hg, hcond⟩
  have : Nonempty (EuclideanSpace' 1) := inferInstance
  have hReq : R = hg.integ := (hcond (Classical.arbitrary _)).2
  have ⟨m, c, E, hcE, hg_eq⟩ := hg
  let M_real : ℝ := ∑ i : Fin m, if c i = ⊤ then 0 else (c i).toReal
  obtain ⟨k, hk⟩ := exists_nat_gt M_real
  have hsub : vertI k ⊆ ⋃ i : Fin m, if c i = ⊤ then E i else ∅ := by
    intro x hx
    have hfx : vertCounterexample x = (k : EReal) := vertCounterexample_eq_on_vertI k hx
    have hle : (k : EReal) ≤ g x := hfx ▸ (hcond x).1
    by_contra hx_not
    simp only [Set.mem_iUnion] at hx_not
    push Not at hx_not
    have hg_le : g x ≤ (M_real : EReal) := by
      rw [hg_eq]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h_term : ∀ i : Fin m, c i * EReal.indicator (E i) x ≤
          ((if c i = ⊤ then (0 : ℝ) else (c i).toReal : ℝ) : EReal) := by
        intro i
        by_cases hci : c i = ⊤
        · have hxEi : x ∉ E i := by
            have := hx_not i
            simpa [hci] using this
          simp only [hci, ↓reduceIte, EReal.indicator_of_notMem hxEi, mul_zero, EReal.coe_zero, le_rfl]
        · simp only [hci, ↓reduceIte]
          have hci_nb : c i ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hcE i).2)
          have hci_nn : 0 ≤ (c i).toReal := EReal.toReal_nonneg (hcE i).2
          by_cases hxEi : x ∈ E i
          · rw [EReal.indicator_of_mem hxEi, mul_one, EReal.coe_toReal hci hci_nb]
          · rw [EReal.indicator_of_notMem hxEi, mul_zero]
            exact EReal.coe_nonneg.mpr hci_nn
      calc ∑ i : Fin m, c i * EReal.indicator (E i) x
          ≤ ∑ i : Fin m, ((if c i = ⊤ then (0 : ℝ) else (c i).toReal : ℝ) : EReal) :=
            Finset.sum_le_sum fun i _ => h_term i
        _ = (M_real : EReal) := by
            rw [← EReal.coe_finset_sum]
            intro i _
            split_ifs
            · exact le_rfl
            · exact EReal.toReal_nonneg (hcE i).2
    have hk_le : (k : EReal) ≤ (M_real : EReal) := le_trans hle hg_le
    exact not_lt.mpr (EReal.coe_le_coe_iff.mp hk_le) hk
  have hm_pos : 0 < Lebesgue_measure (vertI k) := vertI_measure_pos k
  have h_sum_pos : 0 < ∑ i : Fin m, Lebesgue_outer_measure (if c i = ⊤ then E i else ∅) :=
    lt_of_lt_of_le hm_pos (le_trans (Lebesgue_outer_measure.mono hsub) (Lebesgue_outer_measure.finite_union_le _))
  have h_exists : ∃ i : Fin m, c i = ⊤ ∧ 0 < Lebesgue_measure (E i) := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ i : Fin m, Lebesgue_outer_measure (if c i = ⊤ then E i else ∅) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hci
      · exact le_antisymm (hnone i hci) (Lebesgue_outer_measure.nonneg _)
      · exact Lebesgue_outer_measure.of_empty 1
    rw [h0] at h_sum_pos
    exact lt_irrefl 0 h_sum_pos
  obtain ⟨i, hci, hEi_pos⟩ := h_exists
  rw [hReq, hg.integral_eq (fun j => (hcE j).1) (fun j => (hcE j).2) hg_eq]
  have hterm : c i * Lebesgue_measure (E i) = ⊤ := by
    rw [hci]
    exact EReal.top_mul_of_pos hEi_pos
  have hle_sum : c i * Lebesgue_measure (E i) ≤ ∑ j : Fin m, c j * Lebesgue_measure (E j) :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hcE j).2 (Lebesgue_outer_measure.nonneg _)) (Finset.mem_univ i)
  rw [hterm] at hle_sum
  exact hle_sum

private lemma vertCounterexample_trunc_le (n : ℕ) :
    UpperUnsignedLebesgueIntegral (fun x => min (vertCounterexample x) (n : EReal)) ≤ 1 := by
  let tail : Set (EuclideanSpace' 1) :=
    Real.equiv_EuclideanSpace' '' Set.Ioo 0 ((1 / 2 : ℝ) ^ n)
  have htail_meas : LebesgueMeasurable tail := by
    have h_eq : tail = EuclideanSpace'.equiv_Real ⁻¹' Set.Ioo 0 ((1 / 2 : ℝ) ^ n) := by
      ext x
      simp only [tail, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨r, hr, rfl⟩; simpa using hr
      · intro hx; exact ⟨EuclideanSpace'.equiv_Real x, hx, EuclideanSpace'.equiv_Real.symm_apply_apply x⟩
    rw [h_eq]
    exact IsOpen.measurable (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0))
  have htail_le : Lebesgue_measure tail ≤ (((1 / 2 : ℝ) ^ n : ℝ) : EReal) := by
    have hsub : tail ⊆ Real.equiv_EuclideanSpace' '' Set.Icc 0 ((1 / 2 : ℝ) ^ n) := by
      rintro x ⟨r, hr, rfl⟩
      exact ⟨r, ⟨le_of_lt hr.1, le_of_lt hr.2⟩, rfl⟩
    calc Lebesgue_measure tail
        ≤ Lebesgue_measure (Real.equiv_EuclideanSpace' '' Set.Icc 0 ((1 / 2 : ℝ) ^ n)) :=
          Lebesgue_outer_measure.mono hsub
      _ = (((1 / 2 : ℝ) ^ n - 0 : ℝ) : EReal) :=
          Lebesgue_measure.Icc_eq _ _ (by positivity)
      _ = (((1 / 2 : ℝ) ^ n : ℝ) : EReal) := by simp
  let g : EuclideanSpace' 1 → EReal :=
    (∑ k : Fin n, ((k : ℕ) : EReal) • EReal.indicator (vertI k)) +
      (n : EReal) • EReal.indicator tail
  have hg_simple : UnsignedSimpleFunction g := by
    refine UnsignedSimpleFunction.add ?_ ?_
    · refine ⟨n, fun k => (k : EReal), fun k => vertI k,
        fun k => ⟨vertI_measurable k, EReal.coe_nonneg.mpr (Nat.cast_nonneg k)⟩, rfl⟩
    · exact (UnsignedSimpleFunction.indicator htail_meas).smul
        (EReal.coe_nonneg.mpr (Nat.cast_nonneg n))
  have hg_ge : ∀ x, min (vertCounterexample x) (n : EReal) ≤ g x := by
    intro x
    by_cases hmem : ∃ k : ℕ, x ∈ vertI k
    · obtain ⟨k, hk⟩ := hmem
      rw [vertCounterexample_eq_on_vertI k hk]
      by_cases hkn : k < n
      · have hkn_e : ((k : ℕ) : EReal) ≤ (n : EReal) := by exact_mod_cast hkn.le
        rw [min_eq_left hkn_e]
        have h_term : ((k : EReal) • EReal.indicator (vertI k)) x ≤ g x := by
          have h1 : ((k : EReal) • EReal.indicator (vertI k)) x ≤
              (∑ j : Fin n, ((j : ℕ) : EReal) • EReal.indicator (vertI j)) x := by
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            exact Finset.single_le_sum (f := fun j : Fin n => ((j : ℕ) : EReal) * EReal.indicator (vertI j) x)
              (fun j _ => mul_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg j))
                (EReal.indicator_nonneg_pt _ _)) (Finset.mem_univ (⟨k, hkn⟩ : Fin n))
          have h2 : (0 : EReal) ≤ ((n : EReal) • EReal.indicator tail) x :=
            mul_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg n)) (EReal.indicator_nonneg_pt _ _)
          exact le_trans h1 (le_add_of_nonneg_right h2)
        simpa [Pi.smul_apply, smul_eq_mul, EReal.indicator_of_mem hk, mul_one] using h_term
      · push Not at hkn
        have hnk_e : (n : EReal) ≤ ((k : ℕ) : EReal) := by exact_mod_cast hkn
        rw [min_eq_right hnk_e]
        have hx_tail : x ∈ tail := by
          obtain ⟨r, hr, rfl⟩ := hk
          refine ⟨r, ⟨lt_of_lt_of_le (by positivity) hr.1, ?_⟩, rfl⟩
          exact lt_of_lt_of_le hr.2 (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkn)
        have h1 : (0 : EReal) ≤ (∑ j : Fin n, ((j : ℕ) : EReal) • EReal.indicator (vertI j)) x := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_nonneg fun j _ => mul_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg j))
            (EReal.indicator_nonneg_pt _ _)
        have h2 : ((n : EReal) • EReal.indicator tail) x = (n : EReal) := by
          simp [Pi.smul_apply, smul_eq_mul, EReal.indicator_of_mem hx_tail]
        exact le_trans (le_of_eq h2.symm) (le_add_of_nonneg_left h1)
    · push Not at hmem
      have h0 : vertCounterexample x = 0 := by
        apply le_antisymm
        · apply iSup_le
          intro k
          rw [EReal.indicator_of_notMem (hmem k), mul_zero]
        · exact le_iSup_of_le 0 (by simp [EReal.indicator_of_notMem (hmem 0)])
      rw [h0]
      exact le_trans (min_le_left 0 _) (hg_simple.unsigned x)
  have h_upper_le : UpperUnsignedLebesgueIntegral (fun x => min (vertCounterexample x) (n : EReal)) ≤ hg_simple.integ := by
    unfold UpperUnsignedLebesgueIntegral
    exact sInf_le ⟨g, hg_simple, fun x => ⟨hg_ge x, rfl⟩⟩
  let g1 : EuclideanSpace' 1 → EReal := ∑ k : Fin n, ((k : ℕ) : EReal) • EReal.indicator (vertI k)
  have hg1 : UnsignedSimpleFunction g1 :=
    ⟨n, fun k => (k : EReal), fun k => vertI k,
      fun k => ⟨vertI_measurable k, EReal.coe_nonneg.mpr (Nat.cast_nonneg k)⟩, rfl⟩
  let g2 : EuclideanSpace' 1 → EReal := (n : EReal) • EReal.indicator tail
  have hg2 : UnsignedSimpleFunction g2 :=
    (UnsignedSimpleFunction.indicator htail_meas).smul (EReal.coe_nonneg.mpr (Nat.cast_nonneg n))
  have hg_eq : hg_simple.integ = hg1.integ + hg2.integ := by
    have h_ae : AlmostEverywhereEqual g (g1 + g2) := AlmostAlways.ofAlways fun _ => rfl
    exact (UnsignedSimpleFunction.integral_eq_integral_of_aeEqual hg_simple (hg1.add hg2) h_ae).trans
      (hg1.integral_add hg2)
  have hg1_eq : hg1.integ = ∑ k : Fin n, ((k : ℕ) : EReal) * Lebesgue_measure (vertI k) :=
    hg1.integral_eq (fun k => vertI_measurable k) (fun k => EReal.coe_nonneg.mpr (Nat.cast_nonneg k)) rfl
  have hg2_eq : hg2.integ = (n : EReal) * Lebesgue_measure tail := by
    have h_eq : g2 = ∑ _ : Fin 1, (n : EReal) • EReal.indicator tail := by
      ext x; simp [g2]
    have h := hg2.integral_eq (fun _ : Fin 1 => htail_meas)
      (fun _ : Fin 1 => EReal.coe_nonneg.mpr (Nat.cast_nonneg n)) h_eq
    simpa using h
  have h_bound_real : ∀ m : ℕ, ∑ k : Fin m, (k : ℝ) * (1 / 2 : ℝ) ^ ((k : ℕ) + 1) +
      (m : ℝ) * (1 / 2 : ℝ) ^ m = 1 - (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      push_cast
      rw [add_assoc, show (m : ℝ) * (1 / 2 : ℝ) ^ (m + 1) + ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + 1) =
        (m : ℝ) * (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ (m + 1) by ring]
      linarith [ih, show (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) by ring]
  have hg_le_one : hg_simple.integ ≤ 1 := by
    rw [hg_eq, hg1_eq, hg2_eq]
    have h1 : ∑ k : Fin n, ((k : ℕ) : EReal) * Lebesgue_measure (vertI k) ≤
        ∑ k : Fin n, (((k : ℝ) * (1 / 2 : ℝ) ^ ((k : ℕ) + 1) : ℝ) : EReal) := by
      apply Finset.sum_le_sum
      intro k _
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (vertI_measure_le k) (EReal.coe_nonneg.mpr (Nat.cast_nonneg k))
    have h2 : (n : EReal) * Lebesgue_measure tail ≤ (((n : ℝ) * (1 / 2 : ℝ) ^ n : ℝ) : EReal) := by
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left htail_le (EReal.coe_nonneg.mpr (Nat.cast_nonneg n))
    calc ∑ k : Fin n, ((k : ℕ) : EReal) * Lebesgue_measure (vertI k) + (n : EReal) * Lebesgue_measure tail
        ≤ ∑ k : Fin n, (((k : ℝ) * (1 / 2 : ℝ) ^ ((k : ℕ) + 1) : ℝ) : EReal) +
            (((n : ℝ) * (1 / 2 : ℝ) ^ n : ℝ) : EReal) := add_le_add h1 h2
      _ = ((∑ k : Fin n, (k : ℝ) * (1 / 2 : ℝ) ^ ((k : ℕ) + 1) + (n : ℝ) * (1 / 2 : ℝ) ^ n : ℝ) : EReal) := by
          rw [← EReal.coe_finset_sum (fun k _ => by positivity), ← EReal.coe_add]
      _ = ((1 - (1 / 2 : ℝ) ^ n : ℝ) : EReal) := by rw [h_bound_real n]
      _ ≤ ((1 : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity])
  exact le_trans h_upper_le hg_le_one

def UpperUnsignedLebesgueIntegral.eq_lim_vert_trunc : Decidable (∀ (d:ℕ) (f: EuclideanSpace' d → EReal) (hf: UnsignedMeasurable f), Filter.atTop.Tendsto (fun n:ℕ ↦ UpperUnsignedLebesgueIntegral (fun x ↦ min (f x) n)) (nhds (UpperUnsignedLebesgueIntegral f))) := by
  -- [Exercise solution]
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`.
  apply isFalse
  intro h
  have htend := h 1 vertCounterexample vertCounterexample_measurable
  rw [vertCounterexample_upper_eq_top] at htend
  have hle : (⊤ : EReal) ≤ 1 := le_of_tendsto' htend vertCounterexample_trunc_le
  exact EReal.coe_ne_top 1 (top_le_iff.mp hle)

/-- Exercise 1.3.10(ix) (Horizontal truncation). -/
theorem LowerUnsignedLebesgueIntegral.eq_lim_horiz_trunc {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) : Filter.atTop.Tendsto (fun n:ℕ ↦ LowerUnsignedLebesgueIntegral (f * Real.toEReal ∘ (Metric.ball 0 n).indicator')) (nhds (LowerUnsignedLebesgueIntegral f)) := by
  -- [Exercise solution]
  let B : ℕ → Set (EuclideanSpace' d) := fun n => Metric.ball (0 : EuclideanSpace' d) n
  have hB_meas : ∀ n, LebesgueMeasurable (B n) := fun n => Metric.isOpen_ball.measurable
  have hB_mono : ∀ n, B n ⊆ B (n + 1) := fun n x hx =>
    lt_of_lt_of_le (Metric.mem_ball.mp hx) (Nat.cast_le.mpr (Nat.le_succ n))
  have hB_union : ⋃ n : ℕ, B n = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    exact ⟨N, Metric.mem_ball.mpr (by simpa [dist_zero_right] using hN)⟩
  let F : ℕ → EReal := fun n =>
    LowerUnsignedLebesgueIntegral (f * Real.toEReal ∘ (B n).indicator')
  have hF_meas : ∀ n, UnsignedMeasurable (f * Real.toEReal ∘ (B n).indicator') := fun n =>
    hf.mul_indicator (hB_meas n)
  have hF_mono : Monotone F := by
    intro m n hmn
    apply LowerUnsignedLebesgueIntegral.mono (hF_meas m) (hF_meas n)
    apply AlmostAlways.ofAlways
    intro x
    simp only [Pi.mul_apply, Function.comp_apply]
    by_cases hxm : x ∈ B m
    · have hxn : x ∈ B n := lt_of_lt_of_le (Metric.mem_ball.mp hxm) (Nat.cast_le.mpr hmn)
      rw [Set.indicator'_of_mem hxm, Set.indicator'_of_mem hxn]
    · rw [Set.indicator'_of_notMem hxm, EReal.coe_zero, mul_zero]
      exact (hF_meas n).1 x
  have hF_le : ∀ n, F n ≤ LowerUnsignedLebesgueIntegral f := by
    intro n
    apply LowerUnsignedLebesgueIntegral.mono (hF_meas n) hf
    apply AlmostAlways.ofAlways
    intro x
    simp only [Pi.mul_apply, Function.comp_apply]
    by_cases hx : x ∈ B n
    · rw [Set.indicator'_of_mem hx, EReal.coe_one, mul_one]
    · rw [Set.indicator'_of_notMem hx, EReal.coe_zero, mul_zero]; exact hf.1 x
  have h_sup : iSup F = LowerUnsignedLebesgueIntegral f := by
    apply le_antisymm (iSup_le hF_le)
    unfold LowerUnsignedLebesgueIntegral
    apply sSup_le
    rintro R ⟨g, hg, hcond⟩
    have : Nonempty (EuclideanSpace' d) := inferInstance
    rw [(hcond (Classical.arbitrary _)).2]
    have ⟨k, c, E, hcE, hg_eq⟩ := hg
    let g_n : ℕ → EuclideanSpace' d → EReal := fun n => g * Real.toEReal ∘ (B n).indicator'
    have hg_n_simple : ∀ n, UnsignedSimpleFunction (g_n n) := fun n =>
      hg.mul_indicator (hB_meas n)
    have hg_n_eq : ∀ n, g_n n = ∑ i : Fin k, (c i) • EReal.indicator (E i ∩ B n) := by
      intro n
      ext x
      simp only [g_n, Pi.mul_apply, Function.comp_apply, hg_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hx : x ∈ B n
      · rw [Set.indicator'_of_mem hx, EReal.coe_one, mul_one]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hEi : x ∈ E i
        · rw [EReal.indicator_of_mem hEi, EReal.indicator_of_mem (Set.mem_inter hEi hx)]
        · rw [EReal.indicator_of_notMem hEi, EReal.indicator_of_notMem (fun h => hEi (Set.mem_of_mem_inter_left h))]
      · rw [Set.indicator'_of_notMem hx, EReal.coe_zero, mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro i _
        rw [EReal.indicator_of_notMem (fun h => hx (Set.mem_of_mem_inter_right h)), mul_zero]
    have h_integ_eq : hg.integ = ∑ i : Fin k, c i * Lebesgue_measure (E i) :=
      hg.integral_eq (fun i => (hcE i).1) (fun i => (hcE i).2) hg_eq
    have h_integ_n : ∀ n, (hg_n_simple n).integ =
        ∑ i : Fin k, c i * Lebesgue_measure (E i ∩ B n) := fun n =>
      (hg_n_simple n).integral_eq (fun i => LebesgueMeasurable.inter (hcE i).1 (hB_meas n))
        (fun i => (hcE i).2) (hg_n_eq n)
    have h_tend : Filter.atTop.Tendsto (fun n => (hg_n_simple n).integ) (nhds hg.integ) := by
      simp_rw [h_integ_n, h_integ_eq]
      apply EReal.tendsto_finset_sum_nonneg Finset.univ
      · intro n i; exact mul_nonneg (hcE i).2 (Lebesgue_outer_measure.nonneg _)
      · intro i; exact mul_nonneg (hcE i).2 (Lebesgue_outer_measure.nonneg _)
      · intro i _
        apply EReal.tendsto_mul_of_monotone (hcE i).2 (fun n => Lebesgue_outer_measure.nonneg _)
        · intro m n hmn
          apply Lebesgue_outer_measure.mono
          intro x ⟨hxE, hxB⟩
          exact ⟨hxE, lt_of_lt_of_le (Metric.mem_ball.mp hxB) (Nat.cast_le.mpr hmn)⟩
        · have h_conv := Lebesgue_measure.upward_monotone_convergence
            (fun n => LebesgueMeasurable.inter (hcE i).1 (hB_meas n))
            (fun n x ⟨hxE, hxB⟩ => ⟨hxE, hB_mono n hxB⟩)
          have h_un : ⋃ n, (E i ∩ B n) = E i := by
            rw [← Set.inter_iUnion, hB_union, Set.inter_univ]
          rwa [h_un] at h_conv
    have h_le_F : ∀ n, (hg_n_simple n).integ ≤ F n := by
      intro n
      rw [← LowerUnsignedLebesgueIntegral.eq_simpleIntegral (hg_n_simple n)]
      apply LowerUnsignedLebesgueIntegral.mono (hg_n_simple n).unsignedMeasurable (hF_meas n)
      apply AlmostAlways.ofAlways
      intro x
      simp only [g_n, Pi.mul_apply, Function.comp_apply]
      by_cases hx : x ∈ B n
      · simp only [Set.indicator'_of_mem hx, EReal.coe_one, mul_one]; exact (hcond x).1
      · simp only [Set.indicator'_of_notMem hx, EReal.coe_zero, mul_zero]; exact le_rfl
    exact le_of_tendsto h_tend (Filter.Eventually.of_forall fun n => le_trans (h_le_F n) (le_iSup F n))
  rw [← h_sup]
  exact tendsto_atTop_iSup hF_mono

private noncomputable def horizJ (k : ℕ) : Set (EuclideanSpace' 1) :=
  Real.equiv_EuclideanSpace' '' Set.Ico (k : ℝ) ((k : ℝ) + 1)

private lemma horizJ_eq_preimage (k : ℕ) :
    horizJ k = EuclideanSpace'.equiv_Real ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
  ext x
  simp only [horizJ, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨r, hr, rfl⟩; simpa using hr
  · intro hx; exact ⟨EuclideanSpace'.equiv_Real x, hx, EuclideanSpace'.equiv_Real.symm_apply_apply x⟩

private lemma horizJ_measurable (k : ℕ) : LebesgueMeasurable (horizJ k) := by
  rw [horizJ_eq_preimage]
  have hcont : Continuous (fun x : EuclideanSpace' 1 => EuclideanSpace'.equiv_Real x) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0
  have h1 : LebesgueMeasurable (EuclideanSpace'.equiv_Real ⁻¹' Set.Ici (k : ℝ)) :=
    IsClosed.measurable (isClosed_Ici.preimage hcont)
  have h2 : LebesgueMeasurable (EuclideanSpace'.equiv_Real ⁻¹' Set.Iio ((k : ℝ) + 1)) :=
    IsOpen.measurable (isOpen_Iio.preimage hcont)
  have h_eq : EuclideanSpace'.equiv_Real ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) =
      (EuclideanSpace'.equiv_Real ⁻¹' Set.Ici (k : ℝ)) ∩
        (EuclideanSpace'.equiv_Real ⁻¹' Set.Iio ((k : ℝ) + 1)) := rfl
  rw [h_eq]
  exact LebesgueMeasurable.inter h1 h2

private lemma horizJ_measure_le (k : ℕ) : Lebesgue_measure (horizJ k) ≤ 1 := by
  have hsub : horizJ k ⊆ Real.equiv_EuclideanSpace' '' Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
    rintro x ⟨r, hr, rfl⟩
    exact ⟨r, ⟨hr.1, le_of_lt hr.2⟩, rfl⟩
  calc Lebesgue_measure (horizJ k)
      ≤ Lebesgue_measure (Real.equiv_EuclideanSpace' '' Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
        Lebesgue_outer_measure.mono hsub
    _ = (((k : ℝ) + 1 - k : ℝ) : EReal) := Lebesgue_measure.Icc_eq _ _ (by linarith)
    _ = (1 : EReal) := by norm_num

private noncomputable def horizCounterexample : EuclideanSpace' 1 → EReal :=
  fun x => iSup (fun k : ℕ => (((1 / 2 : ℝ) ^ k : ℝ) : EReal) * EReal.indicator (horizJ k) x)

private lemma horizCounterexample_measurable : UnsignedMeasurable horizCounterexample := by
  apply UnsignedMeasurable.sup
  intro k
  have hk : UnsignedSimpleFunction ((((1 / 2 : ℝ) ^ k : ℝ) : EReal) • EReal.indicator (horizJ k)) :=
    (UnsignedSimpleFunction.indicator (horizJ_measurable k)).smul
      (EReal.coe_nonneg.mpr (by positivity))
  have h_eq : (fun x => (((1 / 2 : ℝ) ^ k : ℝ) : EReal) * EReal.indicator (horizJ k) x) =
      (((1 / 2 : ℝ) ^ k : ℝ) : EReal) • EReal.indicator (horizJ k) := rfl
  rw [h_eq]
  exact hk.unsignedMeasurable

private lemma horizCounterexample_bounded : EReal.BoundedFunction horizCounterexample := by
  refine ⟨1, fun x => ?_⟩
  have hnn : 0 ≤ horizCounterexample x :=
    le_iSup_of_le 0 (mul_nonneg (EReal.coe_nonneg.mpr (by positivity)) (EReal.indicator_nonneg_pt _ _))
  have hle : horizCounterexample x ≤ (1 : EReal) := by
    apply iSup_le
    intro k
    calc (((1 / 2 : ℝ) ^ k : ℝ) : EReal) * EReal.indicator (horizJ k) x
        ≤ (1 : EReal) * 1 := by
          apply mul_le_mul
          · norm_cast; exact pow_le_one₀ (by norm_num) (by norm_num)
          · by_cases hx : x ∈ horizJ k
            · rw [EReal.indicator_of_mem hx]
            · rw [EReal.indicator_of_notMem hx]; exact zero_le_one
          · exact EReal.indicator_nonneg_pt _ _
          · exact zero_le_one
      _ = 1 := one_mul 1
  exact ereal_abs_le_of_nonneg_le hnn hle

private lemma horizCounterexample_eq_on_horizJ (k : ℕ) {x : EuclideanSpace' 1} (hx : x ∈ horizJ k) :
    horizCounterexample x = (((1 / 2 : ℝ) ^ k : ℝ) : EReal) := by
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases hjk : j = k
    · subst hjk; rw [EReal.indicator_of_mem hx, mul_one]
    · have hdisj : x ∉ horizJ j := by
        intro hxj
        obtain ⟨r, hr, hrx⟩ := hx
        obtain ⟨s, hs, hsx⟩ := hxj
        have hrs : r = s := Real.equiv_EuclideanSpace'.injective (hrx.trans hsx.symm)
        subst hrs
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
          linarith [hr.1, hs.2]
        · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
          linarith [hr.2, hs.1]
      rw [EReal.indicator_of_notMem hdisj, mul_zero]
      exact EReal.coe_nonneg.mpr (by positivity)
  · calc (((1 / 2 : ℝ) ^ k : ℝ) : EReal) = (((1 / 2 : ℝ) ^ k : ℝ) : EReal) * EReal.indicator (horizJ k) x := by
          rw [EReal.indicator_of_mem hx, mul_one]
      _ ≤ horizCounterexample x :=
          le_iSup (fun j : ℕ => (((1 / 2 : ℝ) ^ j : ℝ) : EReal) * EReal.indicator (horizJ j) x) k

private lemma horizCounterexample_upper_eq_top :
    UpperUnsignedLebesgueIntegral horizCounterexample = ⊤ := by
  unfold UpperUnsignedLebesgueIntegral
  apply le_antisymm le_top
  apply le_sInf
  rintro R ⟨g, hg, hcond⟩
  have : Nonempty (EuclideanSpace' 1) := inferInstance
  have hReq : R = hg.integ := (hcond (Classical.arbitrary _)).2
  have ⟨m, c, E, hcE, hg_eq⟩ := hg
  let Ici0 : Set (EuclideanSpace' 1) := Real.equiv_EuclideanSpace' '' Set.Ici 0
  have hIci0_top : Lebesgue_measure Ici0 = ⊤ := by
    rw [← top_le_iff]
    by_contra hlt
    have h_ne_top : Lebesgue_measure Ici0 ≠ ⊤ := fun h => hlt (h ▸ le_rfl)
    have h_nb : Lebesgue_measure Ici0 ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
    obtain ⟨N, hN⟩ := exists_nat_gt (Lebesgue_measure Ici0).toReal
    have hsub : Real.equiv_EuclideanSpace' '' Set.Icc 0 (N : ℝ) ⊆ Ici0 := by
      rintro x ⟨r, hr, rfl⟩
      exact ⟨r, hr.1, rfl⟩
    have hle : (N : EReal) ≤ Lebesgue_measure Ici0 := by
      calc (N : EReal) = ((N - 0 : ℝ) : EReal) := by norm_num
        _ = Lebesgue_measure (Real.equiv_EuclideanSpace' '' Set.Icc 0 (N : ℝ)) :=
            (Lebesgue_measure.Icc_eq 0 N (Nat.cast_nonneg N)).symm
        _ ≤ Lebesgue_measure Ici0 := Lebesgue_outer_measure.mono hsub
    rw [← EReal.coe_toReal h_ne_top h_nb] at hle
    exact not_lt.mpr (EReal.coe_le_coe_iff.mp hle) hN
  have hsub : Ici0 ⊆ ⋃ i : Fin m, if 0 < c i then E i else ∅ := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := hx
    let k := Nat.floor r
    have hk_mem : Real.equiv_EuclideanSpace' r ∈ horizJ k := by
      refine ⟨r, ⟨Nat.floor_le hr, Nat.lt_floor_add_one r⟩, rfl⟩
    have hfx_pos : 0 < horizCounterexample (Real.equiv_EuclideanSpace' r) := by
      rw [horizCounterexample_eq_on_horizJ k hk_mem]
      exact EReal.coe_pos.mpr (by positivity)
    have hgx_pos : 0 < g (Real.equiv_EuclideanSpace' r) :=
      lt_of_lt_of_le hfx_pos (hcond _).1
    rw [hg_eq] at hgx_pos
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgx_pos
    by_contra hx_not
    simp only [Set.mem_iUnion] at hx_not
    push Not at hx_not
    have h0 : ∑ i : Fin m, c i * EReal.indicator (E i) (Real.equiv_EuclideanSpace' r) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hci : 0 < c i
      · have hxEi : Real.equiv_EuclideanSpace' r ∉ E i := by
          have := hx_not i
          simpa [hci] using this
        rw [EReal.indicator_of_notMem hxEi, mul_zero]
      · have hci0 : c i = 0 := le_antisymm (le_of_not_gt hci) (hcE i).2
        rw [hci0, zero_mul]
    rw [h0] at hgx_pos
    exact lt_irrefl 0 hgx_pos
  have h_sum_top : ∑ i : Fin m, Lebesgue_outer_measure (if 0 < c i then E i else ∅) = ⊤ := by
    have hle : Lebesgue_measure Ici0 ≤ ∑ i : Fin m, Lebesgue_outer_measure (if 0 < c i then E i else ∅) :=
      le_trans (Lebesgue_outer_measure.mono hsub) (Lebesgue_outer_measure.finite_union_le _)
    rw [hIci0_top] at hle
    exact top_le_iff.mp hle
  have h_exists : ∃ i : Fin m, 0 < c i ∧ Lebesgue_measure (E i) = ⊤ := by
    by_contra hnone
    push Not at hnone
    have h_lt : ∀ i : Fin m, Lebesgue_outer_measure (if 0 < c i then E i else ∅) < ⊤ := by
      intro i
      split_ifs with hci
      · exact lt_of_le_of_ne le_top (hnone i hci)
      · rw [Lebesgue_outer_measure.of_empty 1]; exact EReal.zero_lt_top
    have h_sum_lt_top : ∀ (s : Finset (Fin m)) (f : Fin m → EReal),
        (∀ i ∈ s, f i < ⊤) → ∑ i ∈ s, f i < ⊤ := by
      intro s f hf
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact EReal.add_lt_top (ne_of_lt (hf a (Finset.mem_insert_self a s)))
          (ne_of_lt (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    have hsum_lt : ∑ i : Fin m, Lebesgue_outer_measure (if 0 < c i then E i else ∅) < ⊤ :=
      h_sum_lt_top Finset.univ _ (fun i _ => h_lt i)
    rw [h_sum_top] at hsum_lt
    exact lt_irrefl ⊤ hsum_lt
  obtain ⟨i, hci_pos, hEi_top⟩ := h_exists
  rw [hReq, hg.integral_eq (fun j => (hcE j).1) (fun j => (hcE j).2) hg_eq]
  have hterm : c i * Lebesgue_measure (E i) = ⊤ := by
    rw [hEi_top]
    exact EReal.mul_top_of_pos hci_pos
  have hle_sum : c i * Lebesgue_measure (E i) ≤ ∑ j : Fin m, c j * Lebesgue_measure (E j) :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hcE j).2 (Lebesgue_outer_measure.nonneg _)) (Finset.mem_univ i)
  rw [hterm] at hle_sum
  exact hle_sum

private lemma horizCounterexample_trunc_le (n : ℕ) :
    UpperUnsignedLebesgueIntegral (horizCounterexample * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' 1) n).indicator') ≤ 2 := by
  let B : Set (EuclideanSpace' 1) := Metric.ball (0 : EuclideanSpace' 1) n
  have hB_meas : LebesgueMeasurable B := Metric.isOpen_ball.measurable
  let g : EuclideanSpace' 1 → EReal :=
    ∑ k : Fin n, (((1 / 2 : ℝ) ^ (k : ℕ) : ℝ) : EReal) • EReal.indicator (horizJ k ∩ B)
  have hg_simple : UnsignedSimpleFunction g :=
    ⟨n, fun k => (((1 / 2 : ℝ) ^ (k : ℕ) : ℝ) : EReal), fun k => horizJ k ∩ B,
      fun k => ⟨LebesgueMeasurable.inter (horizJ_measurable k) hB_meas,
        EReal.coe_nonneg.mpr (by positivity)⟩, rfl⟩
  have hg_eq : horizCounterexample * Real.toEReal ∘ B.indicator' = g := by
    ext x
    simp only [Pi.mul_apply, Function.comp_apply, g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hxB : x ∈ B
    · rw [Set.indicator'_of_mem hxB, EReal.coe_one, mul_one]
      have hx_norm : |EuclideanSpace'.equiv_Real x| < n := by
        have h1 := Metric.mem_ball.mp hxB
        rw [dist_zero_right] at h1
        have h2 := EuclideanSpace'.coord_le_norm x 0
        exact lt_of_le_of_lt h2 h1
      by_cases hmem : ∃ k : ℕ, x ∈ horizJ k
      · obtain ⟨k, hk⟩ := hmem
        rw [horizCounterexample_eq_on_horizJ k hk]
        have hkn : k < n := by
          obtain ⟨r, hr, rfl⟩ := hk
          have hr_abs : |r| < n := by simpa using hx_norm
          have hr_lt : r < n := lt_of_le_of_lt (le_abs_self r) hr_abs
          exact_mod_cast lt_of_le_of_lt hr.1 hr_lt
        symm
        rw [Finset.sum_eq_single (⟨k, hkn⟩ : Fin n)]
        · rw [EReal.indicator_of_mem (Set.mem_inter hk hxB), mul_one]
        · intro j _ hj
          have hxj : x ∉ horizJ j := by
            intro hxj'
            obtain ⟨r, hr, hrx⟩ := hk
            obtain ⟨s, hs, hsx⟩ := hxj'
            have hrs : r = s := Real.equiv_EuclideanSpace'.injective (hrx.trans hsx.symm)
            subst hrs
            have hne : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
              linarith [hr.1, hs.2]
            · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
              linarith [hr.2, hs.1]
          rw [EReal.indicator_of_notMem (fun h => hxj (Set.mem_of_mem_inter_left h)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hmem
        have h0 : horizCounterexample x = 0 := by
          apply le_antisymm
          · apply iSup_le; intro k; rw [EReal.indicator_of_notMem (hmem k), mul_zero]
          · exact le_iSup_of_le 0 (by simp [EReal.indicator_of_notMem (hmem 0)])
        rw [h0]
        symm
        apply Finset.sum_eq_zero
        intro j _
        rw [EReal.indicator_of_notMem (fun h => hmem j (Set.mem_of_mem_inter_left h)), mul_zero]
    · rw [Set.indicator'_of_notMem hxB, EReal.coe_zero, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [EReal.indicator_of_notMem (fun h => hxB (Set.mem_of_mem_inter_right h)), mul_zero]
  have h_upper_le : UpperUnsignedLebesgueIntegral (horizCounterexample * Real.toEReal ∘ B.indicator') ≤ hg_simple.integ := by
    unfold UpperUnsignedLebesgueIntegral
    exact sInf_le ⟨g, hg_simple, fun x => ⟨le_of_eq (congrFun hg_eq x), rfl⟩⟩
  have h_geom : ∀ m : ℕ, ∑ k : Fin m, (1 / 2 : ℝ) ^ (k : ℕ) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring
  have hg_le_two : hg_simple.integ ≤ 2 := by
    rw [hg_simple.integral_eq (fun k => LebesgueMeasurable.inter (horizJ_measurable k) hB_meas)
      (fun k => EReal.coe_nonneg.mpr (by positivity)) rfl]
    calc ∑ k : Fin n, (((1 / 2 : ℝ) ^ (k : ℕ) : ℝ) : EReal) * Lebesgue_measure (horizJ k ∩ B)
        ≤ ∑ k : Fin n, (((1 / 2 : ℝ) ^ (k : ℕ) : ℝ) : EReal) * 1 := by
          apply Finset.sum_le_sum
          intro k _
          apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.mpr (by positivity))
          exact le_trans (Lebesgue_outer_measure.mono Set.inter_subset_left) (horizJ_measure_le k)
      _ = ((∑ k : Fin n, (1 / 2 : ℝ) ^ (k : ℕ) : ℝ) : EReal) := by
          simp_rw [mul_one]
          rw [← EReal.coe_finset_sum (fun k _ => by positivity)]
      _ = ((2 - 2 * (1 / 2 : ℝ) ^ n : ℝ) : EReal) := by rw [h_geom n]
      _ ≤ ((2 : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity])
  exact le_trans h_upper_le hg_le_two

def UpperUnsignedLebesgueIntegral.eq_lim_horiz_trunc : Decidable (∀ (d:ℕ) (f: EuclideanSpace' d → EReal) (hf: UnsignedMeasurable f), Filter.atTop.Tendsto (fun n:ℕ ↦ UpperUnsignedLebesgueIntegral (f * Real.toEReal ∘ (Metric.ball 0 n).indicator')) (nhds (UpperUnsignedLebesgueIntegral f))) := by
  -- [Exercise solution]
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`.
  apply isFalse
  intro h
  have htend := h 1 horizCounterexample horizCounterexample_measurable
  rw [horizCounterexample_upper_eq_top] at htend
  have hle : (⊤ : EReal) ≤ 2 := le_of_tendsto' htend horizCounterexample_trunc_le
  exact EReal.coe_ne_top 2 (top_le_iff.mp hle)

/-- Exercise 1.3.10(x) (Reflection) -/
theorem LowerUnsignedLebesgueIntegral.sum_of_reflect_eq {d:ℕ} {f g: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) (hg: UnsignedMeasurable g)
    (hfg: UnsignedSimpleFunction (f+g)) (hbound: EReal.BoundedFunction (f + g)) (hsupport: FiniteMeasureSupport (f + g)) :
    hfg.integ = LowerUnsignedLebesgueIntegral f + LowerUnsignedLebesgueIntegral g := by
  -- [Exercise solution]
  apply le_antisymm
  · let S := Support (f + g)
    have hS_meas : LebesgueMeasurable S := UnsignedSimpleFunction.support_measurable hfg
    have hS_fin : Lebesgue_measure S < ⊤ := hsupport
    have hS_nb : Lebesgue_measure S ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
    by_cases hS_zero : Lebesgue_measure S = 0
    · have hfg_ae0 : AlmostAlways (fun x => (f + g) x = 0) := by
        unfold AlmostAlways IsNull
        have hsub : {x | ¬((f + g) x = 0)} ⊆ S := fun _ hx => hx
        exact le_antisymm (le_trans (Lebesgue_outer_measure.mono hsub) (le_of_eq hS_zero))
          (Lebesgue_outer_measure.nonneg _)
      have h_int0 : hfg.integ = 0 := (UnsignedSimpleFunction.integral_eq_zero_iff hfg).mpr hfg_ae0
      rw [h_int0]
      exact add_nonneg (LowerUnsignedLebesgueIntegral.nonneg hf.1)
        (LowerUnsignedLebesgueIntegral.nonneg hg.1)
    have hS_pos : 0 < Lebesgue_measure S :=
      lt_of_le_of_ne (Lebesgue_outer_measure.nonneg _) (Ne.symm hS_zero)
    have hmS_pos : 0 < (Lebesgue_measure S).toReal :=
      EReal.toReal_pos hS_pos hS_fin.ne
    obtain ⟨M, hM⟩ := hbound
    have hfg_le_M : ∀ x, (f + g) x ≤ (M : EReal) := fun x =>
      le_coe_of_ereal_abs_le (add_nonneg (hf.1 x) (hg.1 x)) (hM x)
    obtain ⟨m, v, E, hE, _, huniq, hfg_eq⟩ := hfg.disjoint_representation
    apply EReal.le_of_forall_pos_le_add'
    intro ε hε
    let δ : ℝ := ε / (Lebesgue_measure S).toReal
    have hδ_pos : 0 < δ := _root_.div_pos hε hmS_pos
    obtain ⟨K, hK⟩ := exists_nat_gt ((M : ℝ) / δ)
    have hK_mul : (M : ℝ) < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hK
    let A : Fin K → Set (EuclideanSpace' d) := fun j =>
      S ∩ {x | ((((j : ℕ) : ℝ) * δ : ℝ) : EReal) ≤ f x} ∩ {x | f x < (((((j : ℕ) : ℝ) + 1) * δ : ℝ) : EReal)}
    have hf_ge_meas := ((UnsignedMeasurable.TFAE hf.1).out 1 6).mp hf
    have hf_lt_meas := ((UnsignedMeasurable.TFAE hf.1).out 1 7).mp hf
    have hA_meas : ∀ j, LebesgueMeasurable (A j) := fun j =>
      LebesgueMeasurable.inter (LebesgueMeasurable.inter hS_meas (hf_ge_meas _)) (hf_lt_meas _)
    let φ : EuclideanSpace' d → EReal :=
      ∑ j : Fin K, ((((j : ℕ) : ℝ) * δ : ℝ) : EReal) • EReal.indicator (A j)
    have hφ_simple : UnsignedSimpleFunction φ :=
      ⟨K, fun j => ((((j : ℕ) : ℝ) * δ : ℝ) : EReal), A,
        fun j => ⟨hA_meas j, EReal.coe_nonneg.mpr (mul_nonneg (Nat.cast_nonneg j) hδ_pos.le)⟩, rfl⟩
    have hA_disj : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → Disjoint (A j₁) (A j₂) := by
      intro j₁ j₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : ((j₁ : ℕ) : ℝ) + 1 ≤ (j₂ : ℕ) := by exact_mod_cast hlt
        have h1 : (((j₁ : ℕ) : ℝ) + 1) * δ ≤ (j₂ : ℕ) * δ :=
          mul_le_mul_of_nonneg_right hle hδ_pos.le
        have hx1_lt : f x < (((((j₁ : ℕ) : ℝ) + 1) * δ : ℝ) : EReal) := hx₁.2
        have hx2_ge : ((((j₂ : ℕ) : ℝ) * δ : ℝ) : EReal) ≤ f x := hx₂.1.2
        exact not_le.mpr (EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hx2_ge hx1_lt)) h1
      · have hle : ((j₂ : ℕ) : ℝ) + 1 ≤ (j₁ : ℕ) := by exact_mod_cast hgt
        have h1 : (((j₂ : ℕ) : ℝ) + 1) * δ ≤ (j₁ : ℕ) * δ :=
          mul_le_mul_of_nonneg_right hle hδ_pos.le
        have hx2_lt : f x < (((((j₂ : ℕ) : ℝ) + 1) * δ : ℝ) : EReal) := hx₂.2
        have hx1_ge : ((((j₁ : ℕ) : ℝ) * δ : ℝ) : EReal) ≤ f x := hx₁.1.2
        exact not_le.mpr (EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hx1_ge hx2_lt)) h1
    have hS_cover : ∀ x ∈ S, ∃ j : Fin K, x ∈ A j := by
      intro x hxS
      have hfx_le_M : f x ≤ (M : EReal) :=
        le_trans (le_add_of_nonneg_right (hg.1 x)) (hfg_le_M x)
      have hfx_top : f x ≠ ⊤ := fun ht =>
        EReal.coe_ne_top (M : ℝ) (top_le_iff.mp (ht ▸ hfx_le_M))
      have hfx_nb : f x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hf.1 x))
      have hfx_nn : 0 ≤ (f x).toReal := EReal.toReal_nonneg (hf.1 x)
      have hfx_real_lt : (f x).toReal < (K : ℝ) * δ := by
        have h1 : (f x).toReal ≤ M := by
          rw [← EReal.coe_toReal hfx_top hfx_nb] at hfx_le_M
          exact EReal.coe_le_coe_iff.mp hfx_le_M
        exact lt_of_le_of_lt h1 hK_mul
      let j_nat := Nat.floor ((f x).toReal / δ)
      have hj_lt : j_nat < K := by
        have hle : (j_nat : ℝ) ≤ (f x).toReal / δ := Nat.floor_le (div_nonneg hfx_nn hδ_pos.le)
        have hlt : (j_nat : ℝ) < K := lt_of_le_of_lt hle ((div_lt_iff₀ hδ_pos).mpr hfx_real_lt)
        exact_mod_cast hlt
      refine ⟨⟨j_nat, hj_lt⟩, ⟨hxS, ?_⟩, ?_⟩
      · change (((j_nat : ℝ) * δ : ℝ) : EReal) ≤ f x
        rw [← EReal.coe_toReal hfx_top hfx_nb]
        exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hfx_nn hδ_pos.le)))
      · change f x < (((j_nat : ℝ) + 1) * δ : ℝ)
        rw [← EReal.coe_toReal hfx_top hfx_nb]
        exact EReal.coe_lt_coe_iff.mpr ((div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one _))
    have hφ_on_S : ∀ {x} {j : Fin K}, x ∈ A j → φ x = ((((j : ℕ) : ℝ) * δ : ℝ) : EReal) := by
      intro x j hj
      simp only [φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · rw [EReal.indicator_of_mem hj, mul_one]
      · intro j' _ hj'
        have hnot : x ∉ A j' := fun h => (Set.disjoint_left.mp (hA_disj j j' hj'.symm)) hj h
        rw [EReal.indicator_of_notMem hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hφ_le_f : ∀ x, φ x ≤ f x := by
      intro x
      by_cases hxS : x ∈ S
      · obtain ⟨j, hj⟩ := hS_cover x hxS
        rw [hφ_on_S hj]
        exact hj.1.2
      · have hφx : φ x = 0 := by
          simp only [φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          apply Finset.sum_eq_zero
          intro j _
          rw [EReal.indicator_of_notMem (fun h => hxS (Set.mem_of_mem_inter_left (Set.mem_of_mem_inter_left h))), mul_zero]
        rw [hφx]
        exact hf.1 x
    let c_χ : Fin m × Fin K → EReal := fun p =>
      ((max ((min (v p.1) (M : EReal)).toReal - (((p.2 : ℕ) : ℝ) + 1) * δ) 0 : ℝ) : EReal)
    let E_χ : Fin m × Fin K → Set (EuclideanSpace' d) := fun p => E p.1 ∩ A p.2
    let χ : EuclideanSpace' d → EReal :=
      ∑ p : Fin m × Fin K, c_χ p • EReal.indicator (E_χ p)
    have hχ_simple : UnsignedSimpleFunction χ := by
      use m * K, c_χ ∘ finProdFinEquiv.symm, E_χ ∘ finProdFinEquiv.symm
      refine ⟨fun idx => ⟨LebesgueMeasurable.inter (hE _).1 (hA_meas _),
        EReal.coe_nonneg.mpr (le_max_right _ _)⟩, ?_⟩
      dsimp [χ]
      exact (Equiv.sum_comp finProdFinEquiv.symm
        (fun p => c_χ p • EReal.indicator (E_χ p))).symm
    have h_val_on_S : ∀ {x} (_hxS : x ∈ S) {i : Fin m} {j : Fin K},
        x ∈ E i → x ∈ A j →
        (f + g) x = v i ∧ v i ≤ (M : EReal) ∧ v i ≠ ⊤ ∧ v i ≠ ⊥ ∧
        χ x = ((max ((v i).toReal - (((j : ℕ) : ℝ) + 1) * δ) 0 : ℝ) : EReal) := by
      intro x _ i j hi_mem hj
      have hi_uniq : ∀ i', x ∈ E i' → i' = i := fun i' hi' =>
        (huniq x).unique hi' hi_mem
      have hfg_x : (f + g) x = v i := by
        rw [hfg_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · rw [EReal.indicator_of_mem hi_mem, mul_one]
        · intro i' _ hi'; rw [EReal.indicator_of_notMem (fun h => hi' (hi_uniq i' h)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hvi_le_M : v i ≤ (M : EReal) := hfg_x ▸ hfg_le_M x
      have hmin_v : min (v i) (M : EReal) = v i := min_eq_left hvi_le_M
      have hvi_top : v i ≠ ⊤ := fun ht =>
        EReal.coe_ne_top (M : ℝ) (top_le_iff.mp (ht ▸ hvi_le_M))
      have hvi_nb : v i ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hE i).2)
      have hχx : χ x = ((max ((v i).toReal - (((j : ℕ) : ℝ) + 1) * δ) 0 : ℝ) : EReal) := by
        simp only [χ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single (i, j)]
        · simp only [c_χ, E_χ, EReal.indicator_of_mem (Set.mem_inter hi_mem hj), mul_one, hmin_v]
        · intro p _ hp
          have hnot : x ∉ E_χ p := by
            rintro ⟨hx1, hx2⟩
            apply hp
            exact Prod.ext (hi_uniq p.1 hx1) (by
              by_contra hne
              exact (Set.disjoint_left.mp (hA_disj j p.2 (fun h => hne h.symm))) hj hx2)
          rw [EReal.indicator_of_notMem hnot, mul_zero]
        · intro h; exact absurd (Finset.mem_univ (i, j)) h
      exact ⟨hfg_x, hvi_le_M, hvi_top, hvi_nb, hχx⟩
    have hχ_le_g : ∀ x, χ x ≤ g x := by
      intro x
      by_cases hxS : x ∈ S
      · obtain ⟨j, hj⟩ := hS_cover x hxS
        obtain ⟨i, hi_mem, _⟩ := huniq x
        obtain ⟨hfg_x, _, hvi_top, hvi_nb, hχx⟩ := h_val_on_S hxS hi_mem hj
        rw [hχx]
        rcases le_total ((v i).toReal - (((j : ℕ) : ℝ) + 1) * δ) 0 with hle0 | hge0
        · rw [max_eq_right hle0, EReal.coe_zero]
          exact hg.1 x
        · rw [max_eq_left hge0]
          have hfx_top : f x ≠ ⊤ := fun ht =>
            EReal.coe_ne_top (M : ℝ) (top_le_iff.mp (ht ▸ le_trans (le_add_of_nonneg_right (hg.1 x)) (hfg_le_M x)))
          have hfx_nb : f x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hf.1 x))
          have hgx_top : g x ≠ ⊤ := fun ht =>
            EReal.coe_ne_top (M : ℝ) (top_le_iff.mp (ht ▸ le_trans (le_add_of_nonneg_left (hf.1 x)) (hfg_le_M x)))
          have hgx_nb : g x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hg.1 x))
          have h_sum_real : (f x).toReal + (g x).toReal = (v i).toReal := by
            have h1 : f x + g x = v i := hfg_x
            rw [← EReal.coe_toReal hfx_top hfx_nb, ← EReal.coe_toReal hgx_top hgx_nb,
              ← EReal.coe_toReal hvi_top hvi_nb, ← EReal.coe_add] at h1
            exact EReal.coe_injective h1
          have hfx_lt_real : (f x).toReal < (((j : ℕ) : ℝ) + 1) * δ := by
            have h1 : f x < (((((j : ℕ) : ℝ) + 1) * δ : ℝ) : EReal) := hj.2
            rw [← EReal.coe_toReal hfx_top hfx_nb] at h1
            exact EReal.coe_lt_coe_iff.mp h1
          rw [← EReal.coe_toReal hgx_top hgx_nb]
          exact EReal.coe_le_coe_iff.mpr (by linarith)
      · have hχx : χ x = 0 := by
          simp only [χ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          apply Finset.sum_eq_zero
          intro p _
          rw [EReal.indicator_of_notMem (fun h => hxS (Set.mem_of_mem_inter_left (Set.mem_of_mem_inter_left (Set.mem_of_mem_inter_right h)))), mul_zero]
        rw [hχx]
        exact hg.1 x
    let err : EuclideanSpace' d → EReal := (δ : EReal) • EReal.indicator S
    have herr_simple : UnsignedSimpleFunction err :=
      (UnsignedSimpleFunction.indicator hS_meas).smul (EReal.coe_nonneg.mpr hδ_pos.le)
    have hfg_le_sum : ∀ x, (f + g) x ≤ φ x + χ x + err x := by
      intro x
      by_cases hxS : x ∈ S
      · obtain ⟨j, hj⟩ := hS_cover x hxS
        obtain ⟨i, hi_mem, _⟩ := huniq x
        obtain ⟨hfg_x, _, hvi_top, hvi_nb, hχx⟩ := h_val_on_S hxS hi_mem hj
        have hφx : φ x = ((((j : ℕ) : ℝ) * δ : ℝ) : EReal) := hφ_on_S hj
        have herrx : err x = (δ : EReal) := by
          simp [err, Pi.smul_apply, smul_eq_mul, EReal.indicator_of_mem hxS]
        conv_lhs => rw [hfg_x, ← EReal.coe_toReal hvi_top hvi_nb]
        conv_rhs => rw [hφx, hχx, herrx]
        simp only [← EReal.coe_add]
        apply EReal.coe_le_coe_iff.mpr
        have hmax : (v i).toReal - (((j : ℕ) : ℝ) + 1) * δ ≤
            max ((v i).toReal - (((j : ℕ) : ℝ) + 1) * δ) 0 := le_max_left _ _
        linarith
      · have h0 : (f + g) x = 0 := by
          by_contra hne
          exact hxS hne
        rw [h0]
        exact add_nonneg (add_nonneg (hφ_simple.unsigned x) (hχ_simple.unsigned x)) (herr_simple.unsigned x)
    have h_int_le : hfg.integ ≤ hφ_simple.integ + hχ_simple.integ + herr_simple.integ := by
      rw [← hφ_simple.integral_add hχ_simple, ← (hφ_simple.add hχ_simple).integral_add herr_simple]
      exact UnsignedSimpleFunction.integral_le_integral_of_aeLe hfg
        ((hφ_simple.add hχ_simple).add herr_simple) (AlmostAlways.ofAlways hfg_le_sum)
    have hφ_le_L : hφ_simple.integ ≤ LowerUnsignedLebesgueIntegral f := by
      unfold LowerUnsignedLebesgueIntegral
      exact le_sSup ⟨φ, hφ_simple, fun x => ⟨hφ_le_f x, rfl⟩⟩
    have hχ_le_L : hχ_simple.integ ≤ LowerUnsignedLebesgueIntegral g := by
      unfold LowerUnsignedLebesgueIntegral
      exact le_sSup ⟨χ, hχ_simple, fun x => ⟨hχ_le_g x, rfl⟩⟩
    have herr_eq : herr_simple.integ = (ε : EReal) := by
      have h_eq : err = ∑ _ : Fin 1, (δ : EReal) • EReal.indicator S := by
        ext x; simp [err]
      have h := herr_simple.integral_eq (fun _ : Fin 1 => hS_meas)
        (fun _ : Fin 1 => EReal.coe_nonneg.mpr hδ_pos.le) h_eq
      simp only [Fin.sum_univ_one] at h
      rw [h, ← EReal.coe_toReal hS_fin.ne hS_nb, ← EReal.coe_mul]
      congr 1
      dsimp [δ]
      exact div_mul_cancel₀ ε hmS_pos.ne'
    calc hfg.integ
        ≤ hφ_simple.integ + hχ_simple.integ + herr_simple.integ := h_int_le
      _ ≤ LowerUnsignedLebesgueIntegral f + LowerUnsignedLebesgueIntegral g + (ε : EReal) := by
          rw [herr_eq]
          exact add_le_add (add_le_add hφ_le_L hχ_le_L) le_rfl
  · rw [← LowerUnsignedLebesgueIntegral.eq_simpleIntegral hfg]
    exact LowerUnsignedLebesgueIntegral.superadditive hf hg

/-- Definition 1.3.13 (Unsigned Lebesgue integral).  For Lean purposes it is convenient to assign a "junk" value to this integral when f is not unsigned measurable. -/
noncomputable def UnsignedLebesgueIntegral {d:ℕ} (f: EuclideanSpace' d → EReal): EReal := LowerUnsignedLebesgueIntegral f

noncomputable def UnsignedMeasurable.integ {d:ℕ} (f: EuclideanSpace' d → EReal) (_: UnsignedMeasurable f) : EReal := UnsignedLebesgueIntegral f

private lemma outer_measure_union_le {d : ℕ} (A B : Set (EuclideanSpace' d)) :
    Lebesgue_outer_measure (A ∪ B) ≤ Lebesgue_outer_measure A + Lebesgue_outer_measure B := by
  have h_eq : A ∪ B = ⋃ i : Fin 2, ![A, B] i := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_two]
    rfl
  rw [h_eq]
  have h := Lebesgue_outer_measure.finite_union_le ![A, B]
  simpa [Fin.sum_univ_two] using h

private lemma LowerUnsignedLebesgueIntegral.le_upperIntegral {d : ℕ} (f : EuclideanSpace' d → EReal) :
    LowerUnsignedLebesgueIntegral f ≤ UpperUnsignedLebesgueIntegral f := by
  unfold LowerUnsignedLebesgueIntegral UpperUnsignedLebesgueIntegral
  apply sSup_le
  rintro R₁ ⟨g, hg, hcond₁⟩
  apply le_sInf
  rintro R₂ ⟨h, hh, hcond₂⟩
  have : Nonempty (EuclideanSpace' d) := inferInstance
  rw [(hcond₁ (Classical.arbitrary _)).2, (hcond₂ (Classical.arbitrary _)).2]
  exact UnsignedSimpleFunction.integral_le_integral_of_aeLe hg hh
    (AlmostAlways.ofAlways fun x => le_trans (hcond₁ x).1 (hcond₂ x).1)

private lemma Ici0_measure_eq_top :
    Lebesgue_measure (Real.equiv_EuclideanSpace' '' Set.Ici (0 : ℝ)) = ⊤ := by
  rw [← top_le_iff]
  by_contra hlt
  have h_ne_top : Lebesgue_measure (Real.equiv_EuclideanSpace' '' Set.Ici (0 : ℝ)) ≠ ⊤ :=
    fun h => hlt (h ▸ le_rfl)
  have h_nb : Lebesgue_measure (Real.equiv_EuclideanSpace' '' Set.Ici (0 : ℝ)) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
  obtain ⟨N, hN⟩ := exists_nat_gt (Lebesgue_measure (Real.equiv_EuclideanSpace' '' Set.Ici (0 : ℝ))).toReal
  have hsub : Real.equiv_EuclideanSpace' '' Set.Icc 0 (N : ℝ) ⊆
      Real.equiv_EuclideanSpace' '' Set.Ici (0 : ℝ) := by
    rintro x ⟨r, hr, rfl⟩
    exact ⟨r, hr.1, rfl⟩
  have hle : (N : EReal) ≤ Lebesgue_measure (Real.equiv_EuclideanSpace' '' Set.Ici (0 : ℝ)) := by
    calc (N : EReal) = ((N - 0 : ℝ) : EReal) := by norm_num
      _ = Lebesgue_measure (Real.equiv_EuclideanSpace' '' Set.Icc 0 (N : ℝ)) :=
          (Lebesgue_measure.Icc_eq 0 N (Nat.cast_nonneg N)).symm
      _ ≤ Lebesgue_measure (Real.equiv_EuclideanSpace' '' Set.Ici (0 : ℝ)) :=
          Lebesgue_outer_measure.mono hsub
  rw [← EReal.coe_toReal h_ne_top h_nb] at hle
  exact not_lt.mpr (EReal.coe_le_coe_iff.mp hle) hN

/-- Exercise 1.3.11 -/
theorem LowerUnsignedLebesgueIntegral.eq_upperIntegral {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) (hbound: EReal.BoundedFunction f) (hsupp: FiniteMeasureSupport f) :
    LowerUnsignedLebesgueIntegral f = UpperUnsignedLebesgueIntegral f := by
  -- [Exercise solution]
  classical
  apply le_antisymm (LowerUnsignedLebesgueIntegral.le_upperIntegral f)
  obtain ⟨M, hM⟩ := hbound
  have hf_le_M : ∀ x, f x ≤ (M : EReal) := fun x =>
    le_coe_of_ereal_abs_le (hf.1 x) (hM x)
  let S := Support f
  have hS_eq : S = {x | (0 : EReal) < f x} := by
    ext x
    simp only [S, Support, Set.mem_ofPred_eq]
    constructor
    · intro hne
      exact lt_of_le_of_ne (hf.1 x) (Ne.symm hne)
    · intro hpos
      exact ne_of_gt hpos
  have hf_gt_meas : ∀ t : EReal, LebesgueMeasurable {x | f x > t} :=
    ((UnsignedMeasurable.TFAE hf.1).out 1 5).mp hf
  have hS_meas : LebesgueMeasurable S := by
    rw [hS_eq]
    exact hf_gt_meas 0
  have hS_fin : Lebesgue_measure S < ⊤ := hsupp
  let h : EuclideanSpace' d → EReal := (M : EReal) • EReal.indicator S
  have hh_simple : UnsignedSimpleFunction h :=
    (UnsignedSimpleFunction.indicator hS_meas).smul (EReal.coe_nonneg.mpr M.coe_nonneg)
  have hh_bound : EReal.BoundedFunction h := by
    refine ⟨M, fun x => ?_⟩
    apply ereal_abs_le_of_nonneg_le (hh_simple.unsigned x)
    simp only [h, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ S
    · rw [EReal.indicator_of_mem hx, mul_one]
    · rw [EReal.indicator_of_notMem hx, mul_zero]
      exact EReal.coe_nonneg.mpr M.coe_nonneg
  have hh_supp : FiniteMeasureSupport h := by
    have hsub : Support h ⊆ S := by
      intro x hx
      by_contra hxS
      apply hx
      simp only [h, Pi.smul_apply, smul_eq_mul, EReal.indicator_of_notMem hxS, mul_zero]
    exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub) hS_fin
  let g : EuclideanSpace' d → EReal := fun x =>
    if x ∈ S then (((M : ℝ) - (f x).toReal : ℝ) : EReal) else 0
  have hg_nn : Unsigned g := by
    intro x
    dsimp only [g]
    split_ifs with hx
    · apply EReal.coe_nonneg.mpr
      have hfx_top : f x ≠ ⊤ := fun ht =>
        EReal.coe_ne_top (M : ℝ) (top_le_iff.mp (ht ▸ hf_le_M x))
      have hfx_nb : f x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hf.1 x))
      have h1 : (f x).toReal ≤ M := by
        have := hf_le_M x
        rw [← EReal.coe_toReal hfx_top hfx_nb] at this
        exact EReal.coe_le_coe_iff.mp this
      linarith
    · exact le_rfl
  have hg_meas : UnsignedMeasurable g := by
    have hg_iff : UnsignedMeasurable g ↔ ∀ t, LebesgueMeasurable {x | g x > t} :=
      (UnsignedMeasurable.TFAE hg_nn).out 1 5
    rw [hg_iff]
    intro t
    by_cases ht_lt0 : t < 0
    · have h_univ : {x | g x > t} = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact lt_of_lt_of_le ht_lt0 (hg_nn x)
      rw [h_univ]
      exact IsOpen.measurable isOpen_univ
    push Not at ht_lt0
    by_cases ht_ge_M : (M : EReal) ≤ t
    · have h_empty : {x | g x > t} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hgx_le_M : g x ≤ (M : EReal) := by
          dsimp only [g]
          split_ifs
          · exact EReal.coe_le_coe_iff.mpr (sub_le_self (M : ℝ) (EReal.toReal_nonneg (hf.1 x)))
          · exact EReal.coe_nonneg.mpr M.coe_nonneg
        exact le_trans hgx_le_M ht_ge_M
      rw [h_empty]
      exact LebesgueMeasurable.empty
    push Not at ht_ge_M
    have ht_top : t ≠ ⊤ := ne_of_lt (lt_of_lt_of_le ht_ge_M (EReal.coe_lt_top (M : ℝ)).le)
    have ht_nb : t ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ht_lt0)
    have h_eq : {x | g x > t} = S ∩ {x | f x < (((M : ℝ) - t.toReal : ℝ) : EReal)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      dsimp only [g]
      split_ifs with hxS
      · have hfx_top : f x ≠ ⊤ := fun ht =>
          EReal.coe_ne_top (M : ℝ) (top_le_iff.mp (ht ▸ hf_le_M x))
        have hfx_nb : f x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hf.1 x))
        constructor
        · intro hgt
          refine ⟨hxS, ?_⟩
          rw [← EReal.coe_toReal ht_top ht_nb] at hgt
          rw [← EReal.coe_toReal hfx_top hfx_nb]
          apply EReal.coe_lt_coe_iff.mpr
          have hgt_r := EReal.coe_lt_coe_iff.mp hgt
          linarith
        · rintro ⟨_, hlt⟩
          rw [← EReal.coe_toReal hfx_top hfx_nb] at hlt
          rw [← EReal.coe_toReal ht_top ht_nb]
          apply EReal.coe_lt_coe_iff.mpr
          have hlt_r := EReal.coe_lt_coe_iff.mp hlt
          linarith
      · constructor
        · intro hgt
          exact absurd (lt_of_le_of_lt ht_lt0 hgt) (lt_irrefl 0)
        · rintro ⟨hx, _⟩
          exact absurd hx hxS
    rw [h_eq]
    have hf_lt_meas : ∀ s : EReal, LebesgueMeasurable {x | f x < s} :=
      ((UnsignedMeasurable.TFAE hf.1).out 1 7).mp hf
    exact LebesgueMeasurable.inter hS_meas (hf_lt_meas _)
  have h_sum_eq : f + g = h := by
    ext x
    simp only [Pi.add_apply, g, h, Pi.smul_apply, smul_eq_mul]
    by_cases hxS : x ∈ S
    · simp only [if_pos hxS, EReal.indicator_of_mem hxS, mul_one]
      have hfx_top : f x ≠ ⊤ := fun ht =>
        EReal.coe_ne_top (M : ℝ) (top_le_iff.mp (ht ▸ hf_le_M x))
      have hfx_nb : f x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hf.1 x))
      conv_lhs => lhs; rw [← EReal.coe_toReal hfx_top hfx_nb]
      rw [← EReal.coe_add]
      exact EReal.coe_eq_coe_iff.mpr (add_sub_cancel _ _)
    · have hfx0 : f x = 0 := by
        by_contra hne
        exact hxS hne
      simp only [if_neg hxS, EReal.indicator_of_notMem hxS, mul_zero, hfx0, add_zero]
  have h_reflect : hh_simple.integ = LowerUnsignedLebesgueIntegral f + LowerUnsignedLebesgueIntegral g := by
    have hfg_simp : UnsignedSimpleFunction (f + g) := h_sum_eq ▸ hh_simple
    have hfg_bound : EReal.BoundedFunction (f + g) := h_sum_eq ▸ hh_bound
    have hfg_supp : FiniteMeasureSupport (f + g) := h_sum_eq ▸ hh_supp
    have h_eq := LowerUnsignedLebesgueIntegral.sum_of_reflect_eq hf hg_meas hfg_simp hfg_bound hfg_supp
    have h_integ_eq : hfg_simp.integ = hh_simple.integ :=
      UnsignedSimpleFunction.integral_eq_integral_of_aeEqual hfg_simp hh_simple
        (AlmostAlways.ofAlways fun x => congrFun h_sum_eq x)
    rwa [h_integ_eq] at h_eq
  have hh_fin : hh_simple.integ < ⊤ := by
    have h_eq_sum : h = ∑ _ : Fin 1, (M : EReal) • EReal.indicator S := by
      ext x; simp [h]
    rw [hh_simple.integral_eq (fun _ : Fin 1 => hS_meas)
      (fun _ : Fin 1 => EReal.coe_nonneg.mpr M.coe_nonneg) h_eq_sum]
    simp only [Fin.sum_univ_one]
    have hS_nb : Lebesgue_measure S ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
    rw [← EReal.coe_toReal hS_fin.ne hS_nb, ← EReal.coe_mul]
    exact EReal.coe_lt_top _
  have hLg_nn : 0 ≤ LowerUnsignedLebesgueIntegral g := LowerUnsignedLebesgueIntegral.nonneg hg_nn
  have hLg_top : LowerUnsignedLebesgueIntegral g ≠ ⊤ := by
    intro htop
    have hle : LowerUnsignedLebesgueIntegral g ≤ hh_simple.integ := by
      rw [h_reflect]
      exact le_add_of_nonneg_left (LowerUnsignedLebesgueIntegral.nonneg hf.1)
    rw [htop] at hle
    exact (ne_of_lt hh_fin) (top_le_iff.mp hle)
  have hLg_nb : LowerUnsignedLebesgueIntegral g ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hLg_nn)
  have h_sum_le : UpperUnsignedLebesgueIntegral f + LowerUnsignedLebesgueIntegral g ≤ hh_simple.integ := by
    apply EReal.le_of_forall_pos_le_add'
    intro ε hε
    have hLg_lt : LowerUnsignedLebesgueIntegral g - (ε : EReal) < LowerUnsignedLebesgueIntegral g := by
      rw [← EReal.coe_toReal hLg_top hLg_nb]
      norm_cast
      linarith
    obtain ⟨R, hR_mem, hR_gt⟩ := lt_sSup_iff.mp hLg_lt
    obtain ⟨φ, hφ, hφ_cond⟩ := hR_mem
    have : Nonempty (EuclideanSpace' d) := inferInstance
    have hReq : R = hφ.integ := (hφ_cond (Classical.arbitrary _)).2
    have hLg_le : LowerUnsignedLebesgueIntegral g ≤ hφ.integ + (ε : EReal) := by
      rw [← hReq]
      rw [← EReal.coe_toReal hLg_top hLg_nb] at hR_gt ⊢
      cases R with
      | bot => simp at hR_gt
      | top => exact le_top
      | coe r =>
        have hr : (LowerUnsignedLebesgueIntegral g).toReal - ε < r := by exact_mod_cast hR_gt
        exact_mod_cast (show (LowerUnsignedLebesgueIntegral g).toReal ≤ r + ε by linarith)
    obtain ⟨m, v, A, hA, _, huniq, hφ_eq⟩ := hφ.disjoint_representation
    let ψ : EuclideanSpace' d → EReal :=
      ∑ i : Fin m, (((M : ℝ) - (min (v i) (M : EReal)).toReal : ℝ) : EReal) •
        EReal.indicator (A i ∩ S)
    have hψ_simple : UnsignedSimpleFunction ψ := by
      refine ⟨m, fun i => (((M : ℝ) - (min (v i) (M : EReal)).toReal : ℝ) : EReal),
        fun i => A i ∩ S, fun i => ⟨LebesgueMeasurable.inter (hA i).1 hS_meas, ?_⟩, rfl⟩
      apply EReal.coe_nonneg.mpr
      have hmin_le : min (v i) (M : EReal) ≤ (M : EReal) := min_le_right _ _
      have hmin_nn : 0 ≤ min (v i) (M : EReal) := le_min (hA i).2 (EReal.coe_nonneg.mpr M.coe_nonneg)
      have hmin_top : min (v i) (M : EReal) ≠ ⊤ := fun ht =>
        EReal.coe_ne_top (M : ℝ) (top_le_iff.mp (ht ▸ hmin_le))
      have hmin_nb : min (v i) (M : EReal) ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hmin_nn)
      have h1 : (min (v i) (M : EReal)).toReal ≤ M := by
        rw [← EReal.coe_toReal hmin_top hmin_nb] at hmin_le
        exact EReal.coe_le_coe_iff.mp hmin_le
      linarith
    have hψ_ge_f : ∀ x, f x ≤ ψ x := by
      intro x
      by_cases hxS : x ∈ S
      · obtain ⟨i, hi_mem, hi_uniq⟩ := huniq x
        have hφx : φ x = v i := by
          rw [hφ_eq]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · rw [EReal.indicator_of_mem hi_mem, mul_one]
          · intro j _ hj; rw [EReal.indicator_of_notMem (fun h => hj (hi_uniq j h)), mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hψx : ψ x = (((M : ℝ) - (min (v i) (M : EReal)).toReal : ℝ) : EReal) := by
          simp only [ψ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · rw [EReal.indicator_of_mem (Set.mem_inter hi_mem hxS), mul_one]
          · intro j _ hj
            rw [EReal.indicator_of_notMem (fun h => hj (hi_uniq j (Set.mem_of_mem_inter_left h))), mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hψx]
        have hφ_le_g : φ x ≤ g x := (hφ_cond x).1
        rw [hφx] at hφ_le_g
        have hg_val : g x = (((M : ℝ) - (f x).toReal : ℝ) : EReal) := if_pos hxS
        rw [hg_val] at hφ_le_g
        have hvi_le_M : v i ≤ (M : EReal) :=
          le_trans hφ_le_g (EReal.coe_le_coe_iff.mpr (sub_le_self (M : ℝ) (EReal.toReal_nonneg (hf.1 x))))
        have hmin_eq : min (v i) (M : EReal) = v i := min_eq_left hvi_le_M
        have hvi_top : v i ≠ ⊤ := fun ht =>
          EReal.coe_ne_top (M : ℝ) (top_le_iff.mp (ht ▸ hvi_le_M))
        have hvi_nb : v i ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hA i).2)
        have hfx_top : f x ≠ ⊤ := fun ht =>
          EReal.coe_ne_top (M : ℝ) (top_le_iff.mp (ht ▸ hf_le_M x))
        have hfx_nb : f x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hf.1 x))
        rw [hmin_eq]
        rw [← EReal.coe_toReal hvi_top hvi_nb] at hφ_le_g
        have h_real : (v i).toReal ≤ M - (f x).toReal := EReal.coe_le_coe_iff.mp hφ_le_g
        rw [← EReal.coe_toReal hfx_top hfx_nb]
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      · have hfx0 : f x = 0 := by
          by_contra hne
          exact hxS hne
        rw [hfx0]
        exact hψ_simple.unsigned x
    have h_upper_le : UpperUnsignedLebesgueIntegral f ≤ hψ_simple.integ := by
      unfold UpperUnsignedLebesgueIntegral
      exact sInf_le ⟨ψ, hψ_simple, fun x => ⟨hψ_ge_f x, rfl⟩⟩
    have h_sum_le_h : ∀ x, (φ + ψ) x ≤ h x := by
      intro x
      simp only [Pi.add_apply]
      by_cases hxS : x ∈ S
      · obtain ⟨i, hi_mem, hi_uniq⟩ := huniq x
        have hφx : φ x = v i := by
          rw [hφ_eq]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · rw [EReal.indicator_of_mem hi_mem, mul_one]
          · intro j _ hj; rw [EReal.indicator_of_notMem (fun h => hj (hi_uniq j h)), mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hψx : ψ x = (((M : ℝ) - (min (v i) (M : EReal)).toReal : ℝ) : EReal) := by
          simp only [ψ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · rw [EReal.indicator_of_mem (Set.mem_inter hi_mem hxS), mul_one]
          · intro j _ hj
            rw [EReal.indicator_of_notMem (fun h => hj (hi_uniq j (Set.mem_of_mem_inter_left h))), mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hhx : h x = (M : EReal) := by simp [h, EReal.indicator_of_mem hxS]
        have hφ_le_M : v i ≤ (M : EReal) := by
          have h1 : φ x ≤ g x := (hφ_cond x).1
          rw [hφx] at h1
          have hg_val : g x = (((M : ℝ) - (f x).toReal : ℝ) : EReal) := if_pos hxS
          rw [hg_val] at h1
          exact le_trans h1 (EReal.coe_le_coe_iff.mpr (sub_le_self (M : ℝ) (EReal.toReal_nonneg (hf.1 x))))
        have hvi_top : v i ≠ ⊤ := fun ht =>
          EReal.coe_ne_top (M : ℝ) (top_le_iff.mp (ht ▸ hφ_le_M))
        have hvi_nb : v i ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hA i).2)
        rw [hφx, hψx, hhx, min_eq_left hφ_le_M]
        conv_lhs => lhs; rw [← EReal.coe_toReal hvi_top hvi_nb]
        rw [← EReal.coe_add]
        exact EReal.coe_le_coe_iff.mpr (le_of_eq (add_sub_cancel _ _))
      · have hφx0 : φ x = 0 := by
          have h1 : φ x ≤ g x := (hφ_cond x).1
          have hg0 : g x = 0 := if_neg hxS
          rw [hg0] at h1
          exact le_antisymm h1 (hφ.unsigned x)
        have hψx0 : ψ x = 0 := by
          simp only [ψ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          apply Finset.sum_eq_zero
          intro i _
          rw [EReal.indicator_of_notMem (fun h => hxS (Set.mem_of_mem_inter_right h)), mul_zero]
        have hhx0 : h x = 0 := by simp [h, EReal.indicator_of_notMem hxS]
        rw [hφx0, hψx0, hhx0, add_zero]
    have h_integ_sum : hφ.integ + hψ_simple.integ ≤ hh_simple.integ := by
      rw [← hφ.integral_add hψ_simple]
      exact UnsignedSimpleFunction.integral_le_integral_of_aeLe (hφ.add hψ_simple) hh_simple
        (AlmostAlways.ofAlways h_sum_le_h)
    calc UpperUnsignedLebesgueIntegral f + LowerUnsignedLebesgueIntegral g
        ≤ hψ_simple.integ + (hφ.integ + (ε : EReal)) := add_le_add h_upper_le hLg_le
      _ = (hφ.integ + hψ_simple.integ) + (ε : EReal) := by abel
      _ ≤ hh_simple.integ + (ε : EReal) := add_le_add h_integ_sum le_rfl
  rw [h_reflect] at h_sum_le
  have hUf_nn : 0 ≤ UpperUnsignedLebesgueIntegral f := UpperUnsignedLebesgueIntegral.nonneg f
  have hUf_top : UpperUnsignedLebesgueIntegral f ≠ ⊤ := by
    intro htop
    have hle : UpperUnsignedLebesgueIntegral f ≤ hh_simple.integ := by
      calc UpperUnsignedLebesgueIntegral f
          ≤ UpperUnsignedLebesgueIntegral f + LowerUnsignedLebesgueIntegral g := le_add_of_nonneg_right hLg_nn
        _ ≤ LowerUnsignedLebesgueIntegral f + LowerUnsignedLebesgueIntegral g := h_sum_le
        _ = hh_simple.integ := h_reflect.symm
    rw [htop] at hle
    exact (ne_of_lt hh_fin) (top_le_iff.mp hle)
  have hUf_nb : UpperUnsignedLebesgueIntegral f ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hUf_nn)
  have hLf_nn : 0 ≤ LowerUnsignedLebesgueIntegral f := LowerUnsignedLebesgueIntegral.nonneg hf.1
  have hLf_top : LowerUnsignedLebesgueIntegral f ≠ ⊤ := by
    intro htop
    have hle : LowerUnsignedLebesgueIntegral f ≤ hh_simple.integ := by
      calc LowerUnsignedLebesgueIntegral f
          ≤ LowerUnsignedLebesgueIntegral f + LowerUnsignedLebesgueIntegral g := le_add_of_nonneg_right hLg_nn
        _ = hh_simple.integ := h_reflect.symm
    rw [htop] at hle
    exact (ne_of_lt hh_fin) (top_le_iff.mp hle)
  have hLf_nb : LowerUnsignedLebesgueIntegral f ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hLf_nn)
  rw [← EReal.coe_toReal hUf_top hUf_nb, ← EReal.coe_toReal hLf_top hLf_nb,
    ← EReal.coe_toReal hLg_top hLg_nb, ← EReal.coe_add, ← EReal.coe_add] at h_sum_le
  have h_real_le : (UpperUnsignedLebesgueIntegral f).toReal + (LowerUnsignedLebesgueIntegral g).toReal ≤
      (LowerUnsignedLebesgueIntegral f).toReal + (LowerUnsignedLebesgueIntegral g).toReal :=
    EReal.coe_le_coe_iff.mp h_sum_le
  rw [← EReal.coe_toReal hUf_top hUf_nb, ← EReal.coe_toReal hLf_top hLf_nb]
  exact EReal.coe_le_coe_iff.mpr (by linarith)

def LowerUnsignedLebesgueIntegral.eq_upperIntegral_unbounded : Decidable (∀ (d:ℕ) (f: EuclideanSpace' d → EReal) (hf: UnsignedMeasurable f) (hsupp: FiniteMeasureSupport f), LowerUnsignedLebesgueIntegral f = UpperUnsignedLebesgueIntegral f) := by
  -- [Exercise solution]
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`.
  apply isFalse
  intro h
  have hsupp : FiniteMeasureSupport vertCounterexample := by
    have hsub : Support vertCounterexample ⊆ Real.equiv_EuclideanSpace' '' Set.Icc (0 : ℝ) 1 := by
      intro x hx
      by_contra hnot
      apply hx
      have hnot_k : ∀ k : ℕ, x ∉ vertI k := by
        intro k ⟨r, hr, hrx⟩
        apply hnot
        refine ⟨r, ⟨?_, ?_⟩, hrx⟩
        · exact le_trans (by positivity) hr.1
        · exact le_trans (le_of_lt hr.2) (pow_le_one₀ (by norm_num) (by norm_num))
      apply le_antisymm
      · apply iSup_le; intro k; rw [EReal.indicator_of_notMem (hnot_k k), mul_zero]
      · exact le_iSup_of_le 0 (by simp [EReal.indicator_of_notMem (hnot_k 0)])
    calc Lebesgue_measure (Support vertCounterexample)
        ≤ Lebesgue_measure (Real.equiv_EuclideanSpace' '' Set.Icc (0 : ℝ) 1) :=
          Lebesgue_outer_measure.mono hsub
      _ = ((1 - 0 : ℝ) : EReal) := Lebesgue_measure.Icc_eq 0 1 zero_le_one
      _ < ⊤ := EReal.coe_lt_top _
  have heq := h 1 vertCounterexample vertCounterexample_measurable hsupp
  rw [vertCounterexample_upper_eq_top] at heq
  have h_tend := LowerUnsignedLebesgueIntegral.eq_lim_vert_trunc vertCounterexample_measurable
  have h_le : ∀ n : ℕ, LowerUnsignedLebesgueIntegral (fun x => min (vertCounterexample x) (n : EReal)) ≤ 1 :=
    fun n => le_trans (LowerUnsignedLebesgueIntegral.le_upperIntegral _) (vertCounterexample_trunc_le n)
  have h_low_le : LowerUnsignedLebesgueIntegral vertCounterexample ≤ 1 := le_of_tendsto' h_tend h_le
  rw [heq] at h_low_le
  exact EReal.coe_ne_top 1 (top_le_iff.mp h_low_le)

def LowerUnsignedLebesgueIntegral.eq_upperIntegral_infinite_supp : Decidable (∀ (d:ℕ) (f: EuclideanSpace' d → EReal) (hf: UnsignedMeasurable f) (hbound: EReal.BoundedFunction f), LowerUnsignedLebesgueIntegral f = UpperUnsignedLebesgueIntegral f) := by
  -- [Exercise solution]
  -- the first line of this construction should be either `apply isTrue` or `apply isFalse`.
  apply isFalse
  intro h
  have heq := h 1 horizCounterexample horizCounterexample_measurable horizCounterexample_bounded
  rw [horizCounterexample_upper_eq_top] at heq
  have h_tend := LowerUnsignedLebesgueIntegral.eq_lim_horiz_trunc horizCounterexample_measurable
  have h_le : ∀ n : ℕ, LowerUnsignedLebesgueIntegral
      (horizCounterexample * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' 1) n).indicator') ≤ 2 :=
    fun n => le_trans (LowerUnsignedLebesgueIntegral.le_upperIntegral _) (horizCounterexample_trunc_le n)
  have h_low_le : LowerUnsignedLebesgueIntegral horizCounterexample ≤ 2 := le_of_tendsto' h_tend h_le
  rw [heq] at h_low_le
  exact EReal.coe_ne_top 2 (top_le_iff.mp h_low_le)

/-- Multiplying an unsigned measurable function by a ball indicator preserves measurability.
    This is a key helper for the horizontal truncation argument in Corollary 1.3.14. -/
lemma UnsignedMeasurable.mul_indicator_ball {d : ℕ} {f : EuclideanSpace' d → EReal}
    (hf : UnsignedMeasurable f) (n : ℕ) :
    UnsignedMeasurable (f * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' d) n).indicator') := by
  -- The indicator of a ball is measurable (balls are open, hence measurable)
  -- Multiplication of measurable functions is measurable
  -- The product of nonnegative functions is nonnegative
  constructor
  · -- Unsigned: f x * ind x ≥ 0 since f x ≥ 0 and ind x ∈ {0, 1}
    intro x
    simp only [Pi.mul_apply, Function.comp_apply]
    apply mul_nonneg (hf.1 x)
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace' d) n
    · simp [Set.indicator'_of_mem hx]
    · simp [Set.indicator'_of_notMem hx]
  · -- Measurable: follows from closure of measurable functions under multiplication
    -- and measurability of indicator functions
    -- [Exercise solution]
    exact (hf.mul_indicator Metric.isOpen_ball.measurable).2

/-- Helper: horizontal truncation produces functions with finite measure support. -/
lemma FiniteMeasureSupport.mul_indicator_ball {d : ℕ} {f : EuclideanSpace' d → EReal}
    (n : ℕ) : FiniteMeasureSupport (f * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' d) n).indicator') := by
  -- Support of f * ind is contained in ball 0 n, which has finite Lebesgue measure
  -- The key facts are:
  -- 1. If x ∉ ball 0 n, then ind x = 0, so f x * ind x = 0
  -- 2. So support ⊆ ball 0 n
  -- 3. Balls have finite Lebesgue measure
  -- [Exercise solution]
  let B : Box d := ⟨fun _ => BoundedInterval.Icc (-(n : ℝ)) (n : ℝ)⟩
  have hsub : Support (f * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' d) n).indicator') ⊆ B.toSet := by
    intro x hx
    have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace' d) n := by
      by_contra hnot
      apply hx
      simp [Pi.mul_apply, Function.comp_apply, Set.indicator'_of_notMem hnot]
    intro i
    have h1 := EuclideanSpace'.coord_le_norm x i
    have h2 : ‖x‖ < (n : ℝ) := by simpa [dist_zero_right] using Metric.mem_ball.mp hx_ball
    have h_abs : |x i| ≤ (n : ℝ) := le_of_lt (lt_of_le_of_lt h1 h2)
    have h_mem : x i ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := abs_le.mp h_abs
    simpa [B] using h_mem
  have hB_meas : Lebesgue_measure B.toSet = (B.volume : EReal) := by
    unfold Lebesgue_measure
    rw [Lebesgue_outer_measure.elementary _ (IsElementary.box B), IsElementary.measure_of_box]
  calc Lebesgue_measure (Support (f * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' d) n).indicator'))
      ≤ Lebesgue_measure B.toSet := Lebesgue_outer_measure.mono hsub
    _ = (B.volume : EReal) := hB_meas
    _ < ⊤ := EReal.coe_lt_top _

/-- Additivity of lower integral for finite-support functions.
    This is the key step where we can apply {name}`eq_upperIntegral` and use the sandwich argument. -/
lemma LowerUnsignedLebesgueIntegral.add_of_finiteSupport {d : ℕ}
    {f g : EuclideanSpace' d → EReal}
    (hf : UnsignedMeasurable f) (hg : UnsignedMeasurable g)
    (hfg : UnsignedMeasurable (f + g))
    (hf_supp : FiniteMeasureSupport f) (hg_supp : FiniteMeasureSupport g) :
    LowerUnsignedLebesgueIntegral (f + g) =
      LowerUnsignedLebesgueIntegral f + LowerUnsignedLebesgueIntegral g := by
  -- For finite-support functions, use vertical truncation to reduce to bounded case,
  -- then apply eq_upperIntegral to show Lower = Upper, then sandwich:
  --   Lower(f+g) ≥ Lower(f) + Lower(g)  [superadditive]
  --   Lower(f+g) = Upper(f+g) ≤ Upper(f) + Upper(g) = Lower(f) + Lower(g)  [eq_upperIntegral + subadditive]
  apply le_antisymm
  · -- ≤ direction: use vertical truncation + eq_upperIntegral + subadditive
    -- For bounded finite-support: Lower = Upper by eq_upperIntegral
    -- Then Upper(f+g) ≤ Upper(f) + Upper(g) by subadditive
    -- Take vertical truncation limit to handle unbounded case
    -- [Exercise solution]
    have h_lim := LowerUnsignedLebesgueIntegral.eq_lim_vert_trunc hfg
    apply le_of_tendsto' h_lim
    intro n
    let f_n : EuclideanSpace' d → EReal := fun x => min (f x) (n : EReal)
    let g_n : EuclideanSpace' d → EReal := fun x => min (g x) (n : EReal)
    have hf_n_meas : UnsignedMeasurable f_n := hf.min_nat n
    have hg_n_meas : UnsignedMeasurable g_n := hg.min_nat n
    have hf_n_bound : EReal.BoundedFunction f_n := by
      refine ⟨n, fun x => ?_⟩
      exact ereal_abs_le_of_nonneg_le (hf_n_meas.1 x) (min_le_right _ _)
    have hg_n_bound : EReal.BoundedFunction g_n := by
      refine ⟨n, fun x => ?_⟩
      exact ereal_abs_le_of_nonneg_le (hg_n_meas.1 x) (min_le_right _ _)
    have hf_n_supp : FiniteMeasureSupport f_n := by
      have hsub : Support f_n ⊆ Support f := by
        intro x hx
        by_contra hx0
        have hfx0 : f x = 0 := by simpa [Support] using hx0
        apply hx
        simp [f_n, hfx0]
      exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub) hf_supp
    have hg_n_supp : FiniteMeasureSupport g_n := by
      have hsub : Support g_n ⊆ Support g := by
        intro x hx
        by_contra hx0
        have hgx0 : g x = 0 := by simpa [Support] using hx0
        apply hx
        simp [g_n, hgx0]
      exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub) hg_supp
    have hfg_n_meas : UnsignedMeasurable (f_n + g_n) := hf_n_meas.add hg_n_meas
    have hfg_n_bound : EReal.BoundedFunction (f_n + g_n) := by
      refine ⟨(n : NNReal) + (n : NNReal), fun x => ?_⟩
      apply ereal_abs_le_of_nonneg_le (hfg_n_meas.1 x)
      have h1 : f_n x ≤ (n : EReal) := min_le_right _ _
      have h2 : g_n x ≤ (n : EReal) := min_le_right _ _
      have h_sum_le : (n : EReal) + (n : EReal) ≤ (((n : NNReal) + (n : NNReal) : NNReal) : EReal) := by
        norm_cast
      exact le_trans (add_le_add h1 h2) h_sum_le
    have hfg_n_supp : FiniteMeasureSupport (f_n + g_n) := by
      have hsub : Support (f_n + g_n) ⊆ Support f ∪ Support g := by
        intro x hx
        by_contra hnot
        simp only [Set.mem_union, Support, Set.mem_ofPred_eq, not_or, not_not] at hnot
        apply hx
        simp [Pi.add_apply, f_n, g_n, hnot.1, hnot.2]
      have h_sum_lt : Lebesgue_measure (Support f) + Lebesgue_measure (Support g) < ⊤ :=
        EReal.add_lt_top hf_supp.ne hg_supp.ne
      calc Lebesgue_measure (Support (f_n + g_n))
          ≤ Lebesgue_measure (Support f ∪ Support g) := Lebesgue_outer_measure.mono hsub
        _ ≤ Lebesgue_measure (Support f) + Lebesgue_measure (Support g) :=
            outer_measure_union_le _ _
        _ < ⊤ := h_sum_lt
    have h_trunc_le : ∀ x, min ((f + g) x) (n : EReal) ≤ (f_n + g_n) x := by
      intro x
      simp only [Pi.add_apply, f_n, g_n]
      rcases le_total (f x) (n : EReal) with hfn | hnf
      · rcases le_total (g x) (n : EReal) with hgn | hng
        · rw [min_eq_left hfn, min_eq_left hgn]
          exact min_le_left _ _
        · rw [min_eq_right hng]
          exact le_trans (min_le_right _ _)
            (le_add_of_nonneg_left (le_min (hf.1 x) (EReal.coe_nonneg.mpr (Nat.cast_nonneg n))))
      · rw [min_eq_right hnf]
        exact le_trans (min_le_right _ _)
          (le_add_of_nonneg_right (le_min (hg.1 x) (EReal.coe_nonneg.mpr (Nat.cast_nonneg n))))
    have h_mono1 : LowerUnsignedLebesgueIntegral (fun x => min ((f + g) x) (n : EReal)) ≤
        LowerUnsignedLebesgueIntegral (f_n + g_n) :=
      LowerUnsignedLebesgueIntegral.mono (hfg.min_nat n) hfg_n_meas (AlmostAlways.ofAlways h_trunc_le)
    have h_mono2 : LowerUnsignedLebesgueIntegral f_n ≤ LowerUnsignedLebesgueIntegral f :=
      LowerUnsignedLebesgueIntegral.mono hf_n_meas hf (AlmostAlways.ofAlways fun x => min_le_left _ _)
    have h_mono3 : LowerUnsignedLebesgueIntegral g_n ≤ LowerUnsignedLebesgueIntegral g :=
      LowerUnsignedLebesgueIntegral.mono hg_n_meas hg (AlmostAlways.ofAlways fun x => min_le_left _ _)
    calc LowerUnsignedLebesgueIntegral (fun x => min ((f + g) x) (n : EReal))
        ≤ LowerUnsignedLebesgueIntegral (f_n + g_n) := h_mono1
      _ = UpperUnsignedLebesgueIntegral (f_n + g_n) :=
          LowerUnsignedLebesgueIntegral.eq_upperIntegral hfg_n_meas hfg_n_bound hfg_n_supp
      _ ≤ UpperUnsignedLebesgueIntegral f_n + UpperUnsignedLebesgueIntegral g_n :=
          UpperUnsignedLebesgueIntegral.subadditive hf_n_meas hg_n_meas
      _ = LowerUnsignedLebesgueIntegral f_n + LowerUnsignedLebesgueIntegral g_n := by
          rw [LowerUnsignedLebesgueIntegral.eq_upperIntegral hf_n_meas hf_n_bound hf_n_supp,
            LowerUnsignedLebesgueIntegral.eq_upperIntegral hg_n_meas hg_n_bound hg_n_supp]
      _ ≤ LowerUnsignedLebesgueIntegral f + LowerUnsignedLebesgueIntegral g :=
          add_le_add h_mono2 h_mono3
  · -- ≥ direction: direct from superadditivity
    exact LowerUnsignedLebesgueIntegral.superadditive hf hg

/-- Corollary 1.3.14 (Finite additivity of Lebesgue integral ). -/
theorem LowerUnsignedLebesgueIntegral.add {d:ℕ} {f g: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) (hg: UnsignedMeasurable g)
    (hfg: UnsignedMeasurable (f + g)) :
    LowerUnsignedLebesgueIntegral (f + g) = LowerUnsignedLebesgueIntegral f + LowerUnsignedLebesgueIntegral g := by
  apply le_antisymm
  · -- ≤: horizontal truncation → finite support → additivity → limit
    let f_h := fun n : ℕ ↦ f * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' d) n).indicator'
    let g_h := fun n : ℕ ↦ g * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' d) n).indicator'
    let fg_h := fun n : ℕ ↦ (f + g) * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' d) n).indicator'

    have hfg_lim := eq_lim_horiz_trunc hfg

    -- (f+g) * ind = f * ind + g * ind by right_distrib for nonneg
    have heq : ∀ n, fg_h n = f_h n + g_h n := by
      intro n; funext x
      simp only [f_h, g_h, fg_h, Pi.add_apply, Pi.mul_apply]
      exact EReal.right_distrib_of_nonneg (hf.1 x) (hg.1 x)

    -- Additivity for finite-support truncations
    have heq_integ : ∀ n, LowerUnsignedLebesgueIntegral (fg_h n) =
        LowerUnsignedLebesgueIntegral (f_h n) + LowerUnsignedLebesgueIntegral (g_h n) := by
      intro n
      rw [heq n]
      apply LowerUnsignedLebesgueIntegral.add_of_finiteSupport
      · exact UnsignedMeasurable.mul_indicator_ball hf n
      · exact UnsignedMeasurable.mul_indicator_ball hg n
      · exact UnsignedMeasurable.add (UnsignedMeasurable.mul_indicator_ball hf n)
            (UnsignedMeasurable.mul_indicator_ball hg n)
      · exact FiniteMeasureSupport.mul_indicator_ball n
      · exact FiniteMeasureSupport.mul_indicator_ball n

    conv at hfg_lim => arg 1; ext n; rw [heq_integ n]

    -- Use le_of_tendsto': Lower(f_h n) + Lower(g_h n) → Lower(f+g) and each term ≤ limit
    apply le_of_tendsto' hfg_lim
    intro n
    apply add_le_add
    · -- Lower(f_h n) ≤ Lower(f) by monotonicity (f_h n ≤ f pointwise)
      apply LowerUnsignedLebesgueIntegral.mono (UnsignedMeasurable.mul_indicator_ball hf n) hf
      apply AlmostAlways.ofAlways; intro x
      simp only [Pi.mul_apply, Function.comp_apply]
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace' d) n
      · simp [Set.indicator'_of_mem hx]
      · simp [Set.indicator'_of_notMem hx]; exact hf.1 x
    · -- Lower(g_h n) ≤ Lower(g) by monotonicity
      apply LowerUnsignedLebesgueIntegral.mono (UnsignedMeasurable.mul_indicator_ball hg n) hg
      apply AlmostAlways.ofAlways; intro x
      simp only [Pi.mul_apply, Function.comp_apply]
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace' d) n
      · simp [Set.indicator'_of_mem hx]
      · simp [Set.indicator'_of_notMem hx]; exact hg.1 x
  · -- ≥: from superadditivity
    exact LowerUnsignedLebesgueIntegral.superadditive hf hg

private lemma UpperUnsignedLebesgueIntegral.eq_outer_measure_indicator {d : ℕ}
    (E : Set (EuclideanSpace' d)) :
    UpperUnsignedLebesgueIntegral (Real.toEReal ∘ E.indicator') = Lebesgue_outer_measure E := by
  apply le_antisymm
  · rw [Lebesgue_outer_measure.eq E]
    apply le_sInf
    rintro M ⟨U, hEU, hU_open, rfl⟩
    unfold UpperUnsignedLebesgueIntegral
    apply sInf_le
    refine ⟨Real.toEReal ∘ U.indicator', UnsignedSimpleFunction.indicator hU_open.measurable,
      fun x => ⟨?_, ?_⟩⟩
    · simp only [Function.comp_apply]
      by_cases hxE : x ∈ E
      · rw [Set.indicator'_of_mem hxE, Set.indicator'_of_mem (hEU hxE)]
      · rw [Set.indicator'_of_notMem hxE, EReal.coe_zero]
        exact EReal.coe_nonneg.mpr (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    · exact (UnsignedSimpleFunction.integral_indicator hU_open.measurable).symm
  · have h_scaled : ∀ ε : ℝ, 0 < ε → ε < 1 →
        ((1 - ε : ℝ) : EReal) * Lebesgue_outer_measure E ≤
          UpperUnsignedLebesgueIntegral (Real.toEReal ∘ E.indicator') := by
      intro ε hε0 hε1
      unfold UpperUnsignedLebesgueIntegral
      apply le_sInf
      rintro R ⟨g, hg, hcond⟩
      have : Nonempty (EuclideanSpace' d) := inferInstance
      have hReq : R = hg.integ := (hcond (Classical.arbitrary _)).2
      have hg_ge : ∀ t : EReal, LebesgueMeasurable {x | g x ≥ t} :=
        ((UnsignedMeasurable.TFAE hg.unsigned).out 1 6).mp hg.unsignedMeasurable
      let A := {x | ((1 - ε : ℝ) : EReal) ≤ g x}
      have hA_meas : LebesgueMeasurable A := hg_ge _
      have hEA : E ⊆ A := by
        intro x hxE
        change ((1 - ε : ℝ) : EReal) ≤ g x
        have h1 : Real.toEReal (E.indicator' x) ≤ g x := (hcond x).1
        rw [Set.indicator'_of_mem hxE, EReal.coe_one] at h1
        exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) h1
      let φ : EuclideanSpace' d → EReal := ((1 - ε : ℝ) : EReal) • EReal.indicator A
      have hφ_simple : UnsignedSimpleFunction φ :=
        (UnsignedSimpleFunction.indicator hA_meas).smul (EReal.coe_nonneg.mpr (by linarith))
      have hφ_le : ∀ x, φ x ≤ g x := by
        intro x
        simp only [φ, Pi.smul_apply, smul_eq_mul]
        by_cases hxA : x ∈ A
        · rw [EReal.indicator_of_mem hxA, mul_one]
          exact hxA
        · rw [EReal.indicator_of_notMem hxA, mul_zero]
          exact hg.unsigned x
      have hφ_integ : hφ_simple.integ = ((1 - ε : ℝ) : EReal) * Lebesgue_measure A := by
        have h_eq : φ = ∑ _ : Fin 1, ((1 - ε : ℝ) : EReal) • EReal.indicator A := by
          ext x; simp [φ]
        have h := hφ_simple.integral_eq (fun _ : Fin 1 => hA_meas)
          (fun _ : Fin 1 => EReal.coe_nonneg.mpr (by linarith)) h_eq
        simpa using h
      calc ((1 - ε : ℝ) : EReal) * Lebesgue_outer_measure E
          ≤ ((1 - ε : ℝ) : EReal) * Lebesgue_measure A :=
            mul_le_mul_of_nonneg_left (Lebesgue_outer_measure.mono hEA)
              (EReal.coe_nonneg.mpr (by linarith))
        _ = hφ_simple.integ := hφ_integ.symm
        _ ≤ hg.integ := UnsignedSimpleFunction.integral_le_integral_of_aeLe hφ_simple hg
              (AlmostAlways.ofAlways hφ_le)
        _ = R := hReq.symm
    by_cases htop : Lebesgue_outer_measure E = ⊤
    · have h12 := h_scaled (1 / 2) (by norm_num) (by norm_num)
      rw [htop, EReal.mul_top_of_pos (EReal.coe_pos.mpr (by norm_num))] at h12
      rw [htop]
      exact h12
    have h_nb : Lebesgue_outer_measure E ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
    apply EReal.le_of_forall_pos_le_add'
    intro δ hδ
    let mE := (Lebesgue_outer_measure E).toReal
    have hmE_nn : 0 ≤ mE := EReal.toReal_nonneg (Lebesgue_outer_measure.nonneg _)
    let ε : ℝ := min (1 / 2) (δ / (mE + 1))
    have hε0 : 0 < ε := lt_min (by norm_num) (_root_.div_pos hδ (by linarith))
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h_s := h_scaled ε hε0 hε1
    have hmE_eq : (mE : EReal) = Lebesgue_outer_measure E := EReal.coe_toReal htop h_nb
    have h_real_le : mE ≤ (1 - ε) * mE + δ := by
      have hε_le : ε ≤ δ / (mE + 1) := min_le_right _ _
      have h1 : ε * mE ≤ ε * (mE + 1) := mul_le_mul_of_nonneg_left (by linarith) hε0.le
      have h2 : ε * (mE + 1) ≤ δ := (le_div_iff₀ (by linarith)).mp hε_le
      linarith
    calc Lebesgue_outer_measure E = (mE : EReal) := hmE_eq.symm
      _ ≤ ((1 - ε) * mE + δ : ℝ) := EReal.coe_le_coe_iff.mpr h_real_le
      _ = ((1 - ε : ℝ) : EReal) * Lebesgue_outer_measure E + (δ : EReal) := by
          rw [EReal.coe_add, EReal.coe_mul, hmE_eq]
      _ ≤ UpperUnsignedLebesgueIntegral (Real.toEReal ∘ E.indicator') + (δ : EReal) :=
          add_le_add h_s le_rfl

/-- Exercise 1.3.12 (Upper Lebesgue integral and outer measure). -/
theorem UpperUnsignedLebesgueIntegral.eq_outer_measure_integral {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: LebesgueMeasurable E) :
    UpperUnsignedLebesgueIntegral (Real.toEReal ∘ E.indicator') = Lebesgue_outer_measure E := by
  -- [Exercise solution]
  have _ := hE
  exact UpperUnsignedLebesgueIntegral.eq_outer_measure_indicator E

theorem LowerUnsignedLebesgueIntegral.not_additive : ∃ (d:ℕ) (f g: EuclideanSpace' d → EReal) (hf: Unsigned f) (hg: Unsigned g), (LowerUnsignedLebesgueIntegral (f + g) ≠ LowerUnsignedLebesgueIntegral f + LowerUnsignedLebesgueIntegral g) := by
  -- [Exercise solution]
  let V : Set (EuclideanSpace' 1) := Real.equiv_EuclideanSpace' '' VitaliSet
  let I : Set (EuclideanSpace' 1) := Real.equiv_EuclideanSpace' '' Set.Icc 0 1
  have hVI : V ⊆ I := by
    rintro x ⟨r, hr, rfl⟩
    exact ⟨r, VitaliSet_subset_unit_interval hr, rfl⟩
  have hI_meas : LebesgueMeasurable I := by
    have h_eq : I = EuclideanSpace'.equiv_Real ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [I, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨r, hr, rfl⟩; simpa using hr
      · intro hx; exact ⟨EuclideanSpace'.equiv_Real x, hx, EuclideanSpace'.equiv_Real.symm_apply_apply x⟩
    rw [h_eq]
    exact IsClosed.measurable (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0))
  have hI_m : Lebesgue_measure I = 1 := by
    simpa [I] using Lebesgue_measure.Icc_eq 0 1 zero_le_one
  let f : EuclideanSpace' 1 → EReal := Real.toEReal ∘ V.indicator'
  let g : EuclideanSpace' 1 → EReal := Real.toEReal ∘ (I \ V).indicator'
  have hf_nn : Unsigned f := fun x =>
    EReal.coe_nonneg.mpr (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  have hg_nn : Unsigned g := fun x =>
    EReal.coe_nonneg.mpr (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  refine ⟨1, f, g, hf_nn, hg_nn, ?_⟩
  have hfg_eq : f + g = Real.toEReal ∘ I.indicator' := by
    ext x
    simp only [f, g, Pi.add_apply, Function.comp_apply]
    by_cases hxI : x ∈ I
    · by_cases hxV : x ∈ V
      · have hnot : x ∉ I \ V := fun h => h.2 hxV
        rw [Set.indicator'_of_mem hxV, Set.indicator'_of_notMem hnot, Set.indicator'_of_mem hxI,
          EReal.coe_one, EReal.coe_zero, add_zero]
      · have hmem : x ∈ I \ V := ⟨hxI, hxV⟩
        rw [Set.indicator'_of_notMem hxV, Set.indicator'_of_mem hmem, Set.indicator'_of_mem hxI,
          EReal.coe_zero, EReal.coe_one, zero_add]
    · have hxV : x ∉ V := fun h => hxI (hVI h)
      have hnot : x ∉ I \ V := fun h => hxI h.1
      rw [Set.indicator'_of_notMem hxV, Set.indicator'_of_notMem hnot, Set.indicator'_of_notMem hxI,
        EReal.coe_zero, add_zero]
  have hfg_int : LowerUnsignedLebesgueIntegral (f + g) = 1 := by
    rw [hfg_eq, LowerUnsignedLebesgueIntegral.eq_simpleIntegral (UnsignedSimpleFunction.indicator hI_meas),
      UnsignedSimpleFunction.integral_indicator hI_meas, hI_m]
  intro heq
  rw [hfg_int] at heq
  have h_le1 : ∀ h : EuclideanSpace' 1 → EReal, (∀ x, h x ≤ (Real.toEReal ∘ I.indicator') x) →
      LowerUnsignedLebesgueIntegral h ≤ 1 := by
    intro h hh
    unfold LowerUnsignedLebesgueIntegral
    apply sSup_le
    rintro R ⟨φ, hφ, hcond⟩
    have : Nonempty (EuclideanSpace' 1) := inferInstance
    rw [(hcond (Classical.arbitrary _)).2, ← hI_m, ← UnsignedSimpleFunction.integral_indicator hI_meas]
    exact UnsignedSimpleFunction.integral_le_integral_of_aeLe hφ (UnsignedSimpleFunction.indicator hI_meas)
      (AlmostAlways.ofAlways fun x => le_trans (hcond x).1 (hh x))
  have hf_le1 : LowerUnsignedLebesgueIntegral f ≤ 1 := by
    apply h_le1
    intro x
    simp only [f, Function.comp_apply]
    by_cases hxV : x ∈ V
    · rw [Set.indicator'_of_mem hxV, Set.indicator'_of_mem (hVI hxV)]
    · rw [Set.indicator'_of_notMem hxV, EReal.coe_zero]
      exact EReal.coe_nonneg.mpr (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  have hg_le1 : LowerUnsignedLebesgueIntegral g ≤ 1 := by
    apply h_le1
    intro x
    simp only [g, Function.comp_apply]
    by_cases hxIV : x ∈ I \ V
    · rw [Set.indicator'_of_mem hxIV, Set.indicator'_of_mem hxIV.1]
    · rw [Set.indicator'_of_notMem hxIV, EReal.coe_zero]
      exact EReal.coe_nonneg.mpr (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  have hf_nn' : 0 ≤ LowerUnsignedLebesgueIntegral f := LowerUnsignedLebesgueIntegral.nonneg hf_nn
  have hg_nn' : 0 ≤ LowerUnsignedLebesgueIntegral g := LowerUnsignedLebesgueIntegral.nonneg hg_nn
  have hf_top : LowerUnsignedLebesgueIntegral f ≠ ⊤ := fun ht =>
    EReal.coe_ne_top 1 (top_le_iff.mp (ht ▸ hf_le1))
  have hg_top : LowerUnsignedLebesgueIntegral g ≠ ⊤ := fun ht =>
    EReal.coe_ne_top 1 (top_le_iff.mp (ht ▸ hg_le1))
  have hf_nb : LowerUnsignedLebesgueIntegral f ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hf_nn')
  have hg_nb : LowerUnsignedLebesgueIntegral g ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hg_nn')
  have h_approx_set : ∀ {S : Set (EuclideanSpace' 1)},
      LowerUnsignedLebesgueIntegral (Real.toEReal ∘ S.indicator') ≠ ⊤ →
      ∀ n : ℕ, ∃ A : Set (EuclideanSpace' 1), LebesgueMeasurable A ∧ A ⊆ S ∧
        LowerUnsignedLebesgueIntegral (Real.toEReal ∘ S.indicator') - ((1 / ((n : ℝ) + 1) : ℝ) : EReal) ≤
          Lebesgue_measure A := by
    intro S hS_top n
    have hS_nn : 0 ≤ LowerUnsignedLebesgueIntegral (Real.toEReal ∘ S.indicator') :=
      LowerUnsignedLebesgueIntegral.nonneg fun x =>
        EReal.coe_nonneg.mpr (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    have hS_nb : LowerUnsignedLebesgueIntegral (Real.toEReal ∘ S.indicator') ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hS_nn)
    have hlt : LowerUnsignedLebesgueIntegral (Real.toEReal ∘ S.indicator') - ((1 / ((n : ℝ) + 1) : ℝ) : EReal) <
        LowerUnsignedLebesgueIntegral (Real.toEReal ∘ S.indicator') := by
      rw [← EReal.coe_toReal hS_top hS_nb]
      norm_cast
      have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      push_cast at hpos ⊢
      linarith
    obtain ⟨R, hR_mem, hR_gt⟩ := lt_sSup_iff.mp hlt
    obtain ⟨φ, hφ, hφ_cond⟩ := hR_mem
    have : Nonempty (EuclideanSpace' 1) := inferInstance
    have hReq : R = hφ.integ := (hφ_cond (Classical.arbitrary _)).2
    have hφ_gt_meas : ∀ t : EReal, LebesgueMeasurable {x | φ x > t} :=
      ((UnsignedMeasurable.TFAE hφ.unsigned).out 1 5).mp hφ.unsignedMeasurable
    let A := {x | (0 : EReal) < φ x}
    have hA_meas : LebesgueMeasurable A := hφ_gt_meas 0
    have hAS : A ⊆ S := by
      intro x hxA
      by_contra hxS
      have h1 : φ x ≤ Real.toEReal (S.indicator' x) := (hφ_cond x).1
      rw [Set.indicator'_of_notMem hxS, EReal.coe_zero] at h1
      exact not_le.mpr hxA h1
    have hφ_le_ind : ∀ x, φ x ≤ (Real.toEReal ∘ A.indicator') x := by
      intro x
      simp only [Function.comp_apply]
      by_cases hxA : x ∈ A
      · rw [Set.indicator'_of_mem hxA, EReal.coe_one]
        by_cases hxS : x ∈ S
        · have h1 := (hφ_cond x).1
          simp only [Function.comp_apply, Set.indicator'_of_mem hxS, EReal.coe_one] at h1
          exact h1
        · exact absurd (hAS hxA) hxS
      · have hle0 : φ x ≤ 0 := le_of_not_gt hxA
        rw [Set.indicator'_of_notMem hxA, EReal.coe_zero]
        exact hle0
    have h_mA : R ≤ Lebesgue_measure A := by
      rw [hReq, ← UnsignedSimpleFunction.integral_indicator hA_meas]
      exact UnsignedSimpleFunction.integral_le_integral_of_aeLe hφ (UnsignedSimpleFunction.indicator hA_meas)
        (AlmostAlways.ofAlways hφ_le_ind)
    exact ⟨A, hA_meas, hAS, le_trans hR_gt.le h_mA⟩
  have hA_seq : ∀ n : ℕ, ∃ A : Set (EuclideanSpace' 1), LebesgueMeasurable A ∧ A ⊆ V ∧
      LowerUnsignedLebesgueIntegral f - ((1 / ((n : ℝ) + 1) : ℝ) : EReal) ≤ Lebesgue_measure A :=
    h_approx_set hf_top
  have hC_seq : ∀ n : ℕ, ∃ C : Set (EuclideanSpace' 1), LebesgueMeasurable C ∧ C ⊆ I \ V ∧
      LowerUnsignedLebesgueIntegral g - ((1 / ((n : ℝ) + 1) : ℝ) : EReal) ≤ Lebesgue_measure C :=
    h_approx_set hg_top
  choose A hA_meas hAV hA_m using hA_seq
  choose C hC_meas hCIV hC_m using hC_seq
  let A_un := ⋃ n : ℕ, A n
  let C_un := ⋃ n : ℕ, C n
  have hA_un_meas : LebesgueMeasurable A_un := LebesgueMeasurable.countable_union hA_meas
  have hC_un_meas : LebesgueMeasurable C_un := LebesgueMeasurable.countable_union hC_meas
  have hA_un_sub : A_un ⊆ V := Set.iUnion_subset hAV
  have hC_un_sub : C_un ⊆ I \ V := Set.iUnion_subset hCIV
  have hAC_disj : A_un ∩ C_un = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hxA, hxC⟩
    exact (hC_un_sub hxC).2 (hA_un_sub hxA)
  have hAC_sub_I : A_un ∪ C_un ⊆ I :=
    Set.union_subset (Set.Subset.trans hA_un_sub hVI) (Set.Subset.trans hC_un_sub Set.sdiff_subset)
  have hLf_le_A : LowerUnsignedLebesgueIntegral f ≤ Lebesgue_measure A_un := by
    apply EReal.le_of_forall_pos_le_add'
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have h_m_le : Lebesgue_measure (A n) ≤ Lebesgue_measure A_un :=
      Lebesgue_outer_measure.mono (Set.subset_iUnion A n)
    have h1 := le_trans (hA_m n) h_m_le
    rw [← EReal.coe_toReal hf_top hf_nb] at h1 ⊢
    have h_eps : ((1 / ((n : ℝ) + 1) : ℝ) : EReal) ≤ (ε : EReal) :=
      EReal.coe_le_coe_iff.mpr hn.le
    calc ((LowerUnsignedLebesgueIntegral f).toReal : EReal)
        = (((LowerUnsignedLebesgueIntegral f).toReal - 1 / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) : ℝ) := by
          congr 1; ring
      _ = (((LowerUnsignedLebesgueIntegral f).toReal : EReal) - ((1 / ((n : ℝ) + 1) : ℝ) : EReal)) +
            ((1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
          rw [EReal.coe_add, EReal.coe_sub]
      _ ≤ Lebesgue_measure A_un + (ε : EReal) := add_le_add h1 h_eps
  have hLg_le_C : LowerUnsignedLebesgueIntegral g ≤ Lebesgue_measure C_un := by
    apply EReal.le_of_forall_pos_le_add'
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have h_m_le : Lebesgue_measure (C n) ≤ Lebesgue_measure C_un :=
      Lebesgue_outer_measure.mono (Set.subset_iUnion C n)
    have h1 := le_trans (hC_m n) h_m_le
    rw [← EReal.coe_toReal hg_top hg_nb] at h1 ⊢
    have h_eps : ((1 / ((n : ℝ) + 1) : ℝ) : EReal) ≤ (ε : EReal) :=
      EReal.coe_le_coe_iff.mpr hn.le
    calc ((LowerUnsignedLebesgueIntegral g).toReal : EReal)
        = (((LowerUnsignedLebesgueIntegral g).toReal - 1 / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) : ℝ) := by
          congr 1; ring
      _ = (((LowerUnsignedLebesgueIntegral g).toReal : EReal) - ((1 / ((n : ℝ) + 1) : ℝ) : EReal)) +
            ((1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
          rw [EReal.coe_add, EReal.coe_sub]
      _ ≤ Lebesgue_measure C_un + (ε : EReal) := add_le_add h1 h_eps
  have hAC_eq_one : Lebesgue_measure (A_un ∪ C_un) = 1 := by
    apply le_antisymm
    · rw [← hI_m]
      exact Lebesgue_outer_measure.mono hAC_sub_I
    · rw [Lebesgue_measure.union hA_un_meas hC_un_meas hAC_disj, heq]
      exact add_le_add hLf_le_A hLg_le_C
  have h_diff_null : IsNull (I \ (A_un ∪ C_un)) := by
    have h_un_eq : I = (A_un ∪ C_un) ∪ (I \ (A_un ∪ C_un)) := (Set.union_sdiff_cancel hAC_sub_I).symm
    have h_m_I : Lebesgue_measure I =
        Lebesgue_measure (A_un ∪ C_un) + Lebesgue_measure (I \ (A_un ∪ C_un)) := by
      conv_lhs => rw [h_un_eq]
      exact Lebesgue_measure.union (LebesgueMeasurable.union hA_un_meas hC_un_meas)
        (LebesgueMeasurable.inter hI_meas (LebesgueMeasurable.complement (LebesgueMeasurable.union hA_un_meas hC_un_meas)))
        (Set.inter_sdiff_self _ _)
    rw [hI_m, hAC_eq_one] at h_m_I
    have h_diff_nn : 0 ≤ Lebesgue_measure (I \ (A_un ∪ C_un)) := Lebesgue_outer_measure.nonneg _
    have h_diff_top : Lebesgue_measure (I \ (A_un ∪ C_un)) ≠ ⊤ := by
      intro ht
      rw [← EReal.coe_one, ht, EReal.add_top_of_ne_bot (EReal.coe_ne_bot 1)] at h_m_I
      exact EReal.coe_ne_top 1 h_m_I
    have h_diff_nb : Lebesgue_measure (I \ (A_un ∪ C_un)) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero h_diff_nn)
    unfold IsNull
    change Lebesgue_measure (I \ (A_un ∪ C_un)) = 0
    rw [← EReal.coe_toReal h_diff_top h_diff_nb] at h_m_I ⊢
    norm_cast at h_m_I ⊢
    linarith
  have hVA_null : IsNull (V \ A_un) := by
    apply IsNull.subset h_diff_null
    intro x ⟨hxV, hxnotA⟩
    refine ⟨hVI hxV, ?_⟩
    rintro (hxA | hxC)
    · exact hxnotA hxA
    · exact (hC_un_sub hxC).2 hxV
  have hV_eq : V = A_un ∪ (V \ A_un) := (Set.union_sdiff_cancel hA_un_sub).symm
  have hV_meas : LebesgueMeasurable V := by
    rw [hV_eq]
    exact LebesgueMeasurable.union hA_un_meas hVA_null.measurable
  exact VitaliSet.nonmeasurable hV_meas

theorem UpperUnsignedLebesgueIntegral.not_additive : ∃ (d:ℕ) (f g: EuclideanSpace' d → EReal) (hf: Unsigned f) (hg: Unsigned g), (UpperUnsignedLebesgueIntegral (f + g) ≠ UpperUnsignedLebesgueIntegral f + UpperUnsignedLebesgueIntegral g) := by
  -- [Exercise solution]
  let V : Set (EuclideanSpace' 1) := Real.equiv_EuclideanSpace' '' VitaliSet
  have hV_nonmeas : ¬ LebesgueMeasurable V := VitaliSet.nonmeasurable
  have h_caratheodory := (LebesgueMeasurable.caratheodory V).out 1 3
  rw [h_caratheodory] at hV_nonmeas
  obtain ⟨B, hB⟩ := not_forall.mp hV_nonmeas
  let E := B.toSet ∩ V
  let F := B.toSet \ V
  let f : EuclideanSpace' 1 → EReal := Real.toEReal ∘ E.indicator'
  let g : EuclideanSpace' 1 → EReal := Real.toEReal ∘ F.indicator'
  have hf_nn : Unsigned f := fun x =>
    EReal.coe_nonneg.mpr (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  have hg_nn : Unsigned g := fun x =>
    EReal.coe_nonneg.mpr (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  refine ⟨1, f, g, hf_nn, hg_nn, ?_⟩
  have hfg_eq : f + g = Real.toEReal ∘ B.toSet.indicator' := by
    ext x
    simp only [f, g, Pi.add_apply, Function.comp_apply]
    by_cases hxB : x ∈ B.toSet
    · by_cases hxV : x ∈ V
      · have hxE : x ∈ E := ⟨hxB, hxV⟩
        have hxF : x ∉ F := fun h => h.2 hxV
        rw [Set.indicator'_of_mem hxE, Set.indicator'_of_notMem hxF, Set.indicator'_of_mem hxB,
          EReal.coe_one, EReal.coe_zero, add_zero]
      · have hxE : x ∉ E := fun h => hxV h.2
        have hxF : x ∈ F := ⟨hxB, hxV⟩
        rw [Set.indicator'_of_notMem hxE, Set.indicator'_of_mem hxF, Set.indicator'_of_mem hxB,
          EReal.coe_zero, EReal.coe_one, zero_add]
    · have hxE : x ∉ E := fun h => hxB h.1
      have hxF : x ∉ F := fun h => hxB h.1
      rw [Set.indicator'_of_notMem hxE, Set.indicator'_of_notMem hxF, Set.indicator'_of_notMem hxB,
        EReal.coe_zero, add_zero]
  rw [hfg_eq, UpperUnsignedLebesgueIntegral.eq_outer_measure_indicator B.toSet,
    UpperUnsignedLebesgueIntegral.eq_outer_measure_indicator E,
    UpperUnsignedLebesgueIntegral.eq_outer_measure_indicator F]
  change Lebesgue_outer_measure B.toSet ≠ Lebesgue_outer_measure E + Lebesgue_outer_measure F at hB
  exact hB

private noncomputable def underGraph {d : ℕ} (f : EuclideanSpace' d → EReal) :
    Set (EuclideanSpace' (d + 1)) :=
  { p | ∃ x, ∃ t : ℝ, EuclideanSpace'.prod_equiv d 1 p = ⟨x, t⟩ ∧ 0 ≤ t ∧ (t : EReal) ≤ f x }

private lemma simple_underGraph_measurable_and_measure {d : ℕ} {g : EuclideanSpace' d → EReal}
    (hg : UnsignedSimpleFunction g) :
    LebesgueMeasurable (underGraph g) ∧ Lebesgue_measure (underGraph g) = hg.integ := by
  obtain ⟨m, v, A, hA, hdisj, huniq, hg_eq⟩ := hg.disjoint_representation
  let B : Fin m → Set (EuclideanSpace' 1) := fun i =>
    if v i = ⊤ then Real.equiv_EuclideanSpace' '' Set.Ici (0 : ℝ)
    else Real.equiv_EuclideanSpace' '' Set.Icc (0 : ℝ) (v i).toReal
  have hB_meas : ∀ i : Fin m, LebesgueMeasurable (B i) := by
    intro i
    dsimp only [B]
    split_ifs with hvi
    · have h_eq : Real.equiv_EuclideanSpace' '' Set.Ici (0 : ℝ) =
          EuclideanSpace'.equiv_Real ⁻¹' Set.Ici (0 : ℝ) := by
        ext y; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨r, hr, rfl⟩; simpa using hr
        · intro hy; exact ⟨EuclideanSpace'.equiv_Real y, hy, EuclideanSpace'.equiv_Real.symm_apply_apply y⟩
      rw [h_eq]
      exact IsClosed.measurable (isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0))
    · have h_eq : Real.equiv_EuclideanSpace' '' Set.Icc (0 : ℝ) (v i).toReal =
          EuclideanSpace'.equiv_Real ⁻¹' Set.Icc (0 : ℝ) (v i).toReal := by
        ext y; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨r, hr, rfl⟩; simpa using hr
        · intro hy; exact ⟨EuclideanSpace'.equiv_Real y, hy, EuclideanSpace'.equiv_Real.symm_apply_apply y⟩
      rw [h_eq]
      exact IsClosed.measurable (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0))
  have hB_m : ∀ i : Fin m, Lebesgue_measure (B i) = v i := by
    intro i
    dsimp only [B]
    split_ifs with hvi
    · rw [hvi, Ici0_measure_eq_top]
    · have hvi_nb : v i ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hA i).2)
      have hvi_nn : 0 ≤ (v i).toReal := EReal.toReal_nonneg (hA i).2
      rw [Lebesgue_measure.Icc_eq 0 (v i).toReal hvi_nn]
      simpa using EReal.coe_toReal hvi hvi_nb
  let P : Fin m → Set (EuclideanSpace' (d + 1)) := fun i => EuclideanSpace'.prod (A i) (B i)
  have hP_meas : ∀ i : Fin m, LebesgueMeasurable (P i) := fun i =>
    LebesgueMeasurable.prod (hA i).1 (hB_meas i)
  have hP_disj : Set.univ.PairwiseDisjoint P := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    rintro p ⟨⟨x₁, t₁⟩, ⟨hx₁, _⟩, rfl⟩ ⟨⟨x₂, t₂⟩, ⟨hx₂, _⟩, heq⟩
    have h_eq := (EuclideanSpace'.prod_equiv d 1).symm.injective heq
    obtain ⟨rfl, _⟩ := h_eq
    exact Set.disjoint_left.mp (hdisj (Set.mem_univ i) (Set.mem_univ j) hij) hx₁ hx₂
  have h_graph_eq : underGraph g = ⋃ i : Fin m, P i := by
    ext p
    simp only [underGraph, Set.mem_ofPred_eq, Set.mem_iUnion, P, EuclideanSpace'.prod,
      Set.mem_image, Set.mem_prod]
    constructor
    · rintro ⟨x, t, hp_eq, ht0, htg⟩
      obtain ⟨i, hi_mem, hi_uniq⟩ := huniq x
      have hgx : g x = v i := by
        rw [hg_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · rw [EReal.indicator_of_mem hi_mem, mul_one]
        · intro j _ hj; rw [EReal.indicator_of_notMem (fun h => hj (hi_uniq j h)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hgx] at htg
      refine ⟨i, ⟨x, Real.equiv_EuclideanSpace' t⟩, ⟨hi_mem, ?_⟩, ?_⟩
      · dsimp only [B]
        split_ifs with hvi
        · exact ⟨t, ht0, rfl⟩
        · have hvi_nb : v i ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hA i).2)
          rw [← EReal.coe_toReal hvi hvi_nb] at htg
          exact ⟨t, ⟨ht0, EReal.coe_le_coe_iff.mp htg⟩, rfl⟩
      · have h_symm := congrArg (EuclideanSpace'.prod_equiv d 1).symm hp_eq
        simpa using h_symm.symm
    · rintro ⟨i, ⟨x, y⟩, ⟨hxAi, hyBi⟩, rfl⟩
      have hgx : g x = v i := by
        rw [hg_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · rw [EReal.indicator_of_mem hxAi, mul_one]
        · intro j _ hj; rw [EReal.indicator_of_notMem (fun h => hj ((huniq x).unique h hxAi)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      have ht_mem : ∃ t : ℝ, y = Real.equiv_EuclideanSpace' t ∧ 0 ≤ t ∧ (t : EReal) ≤ v i := by
        dsimp only [B] at hyBi
        split_ifs at hyBi with hvi
        · obtain ⟨t, ht0, rfl⟩ := hyBi
          exact ⟨t, rfl, ht0, hvi ▸ le_top⟩
        · obtain ⟨t, ⟨ht0, htle⟩, rfl⟩ := hyBi
          have hvi_nb : v i ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hA i).2)
          refine ⟨t, rfl, ht0, ?_⟩
          rw [← EReal.coe_toReal hvi hvi_nb]
          exact EReal.coe_le_coe_iff.mpr htle
      obtain ⟨t, rfl, ht0, htle⟩ := ht_mem
      refine ⟨x, t, ?_, ht0, hgx ▸ htle⟩
      simp
  rw [h_graph_eq]
  refine ⟨LebesgueMeasurable.finite_union hP_meas, ?_⟩
  rw [Lebesgue_measure.finite_union hP_meas hP_disj, tsum_fintype]
  have h_prod_m : ∀ i : Fin m, Lebesgue_measure (P i) = v i * Lebesgue_measure (A i) := by
    intro i
    dsimp only [P]
    rw [Lebesgue_measure.prod (hA i).1 (hB_meas i), hB_m i, mul_comm]
  simp_rw [h_prod_m]
  exact (hg.integral_eq (fun i => (hA i).1) (fun i => (hA i).2) hg_eq).symm

/-- Exercise 1.3.13 (Area interpretation of integral). -/
theorem LowerUnsignedLebesgueIntegral.eq_area {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) :
    LowerUnsignedLebesgueIntegral f = Lebesgue_measure { p | ∃ x, ∃ t:ℝ, EuclideanSpace'.prod_equiv d 1 p = ⟨ x, t ⟩ ∧ 0 ≤ t ∧ t ≤ f x } := by
  -- [Exercise solution]
  change LowerUnsignedLebesgueIntegral f = Lebesgue_measure (underGraph f)
  apply le_antisymm
  · unfold LowerUnsignedLebesgueIntegral
    apply sSup_le
    rintro R ⟨g, hg, hcond⟩
    have : Nonempty (EuclideanSpace' d) := inferInstance
    rw [(hcond (Classical.arbitrary _)).2, ← (simple_underGraph_measurable_and_measure hg).2]
    apply Lebesgue_outer_measure.mono
    rintro p ⟨x, t, hp, ht0, htg⟩
    exact ⟨x, t, hp, ht0, le_trans htg (hcond x).1⟩
  · by_cases hL_top : LowerUnsignedLebesgueIntegral f = ⊤
    · rw [hL_top]; exact le_top
    have hL_nn : 0 ≤ LowerUnsignedLebesgueIntegral f := LowerUnsignedLebesgueIntegral.nonneg hf.1
    have hL_nb : LowerUnsignedLebesgueIntegral f ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hL_nn)
    obtain ⟨g, hg_props, hg_mono, hg_sup⟩ := ((UnsignedMeasurable.TFAE hf.1).out 1 4).mp hf
    let U : Set (EuclideanSpace' (d + 1)) := ⋃ k : ℕ, underGraph (g k)
    have hU_meas : LebesgueMeasurable U :=
      LebesgueMeasurable.countable_union fun k => (simple_underGraph_measurable_and_measure (hg_props k).1).1
    have hU_mono : ∀ k : ℕ, underGraph (g k) ⊆ underGraph (g (k + 1)) := by
      intro k p ⟨x, t, hp, ht0, htg⟩
      exact ⟨x, t, hp, ht0, le_trans htg (hg_mono x (Nat.le_succ k))⟩
    have hU_conv := Lebesgue_measure.upward_monotone_convergence
      (fun k => (simple_underGraph_measurable_and_measure (hg_props k).1).1) hU_mono
    have hU_le_L : Lebesgue_measure U ≤ LowerUnsignedLebesgueIntegral f := by
      apply le_of_tendsto' hU_conv
      intro k
      rw [(simple_underGraph_measurable_and_measure (hg_props k).1).2,
        ← LowerUnsignedLebesgueIntegral.eq_simpleIntegral (hg_props k).1]
      apply LowerUnsignedLebesgueIntegral.mono (hg_props k).1.unsignedMeasurable hf
      apply AlmostAlways.ofAlways
      intro x
      rw [hg_sup x]
      exact le_iSup (fun n => g n x) k
    let Z : Set (EuclideanSpace' (d + 1)) :=
      EuclideanSpace'.prod Set.univ (Real.equiv_EuclideanSpace' '' {(0 : ℝ)})
    have hZ_null : Lebesgue_measure Z = 0 := by
      have h0_meas : LebesgueMeasurable (Real.equiv_EuclideanSpace' '' {(0 : ℝ)}) := by
        have h_eq : Real.equiv_EuclideanSpace' '' {(0 : ℝ)} =
            Real.equiv_EuclideanSpace' '' Set.Icc (0 : ℝ) 0 := by
          simp
        rw [h_eq]
        have h_pre : Real.equiv_EuclideanSpace' '' Set.Icc (0 : ℝ) 0 =
            EuclideanSpace'.equiv_Real ⁻¹' Set.Icc (0 : ℝ) 0 := by
          ext y; simp only [Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨r, hr, rfl⟩; simpa using hr
          · intro hy; exact ⟨EuclideanSpace'.equiv_Real y, hy, EuclideanSpace'.equiv_Real.symm_apply_apply y⟩
        rw [h_pre]
        exact IsClosed.measurable (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0))
      have h0_m : Lebesgue_measure (Real.equiv_EuclideanSpace' '' {(0 : ℝ)}) = 0 := by
        have h_eq : Real.equiv_EuclideanSpace' '' {(0 : ℝ)} =
            Real.equiv_EuclideanSpace' '' Set.Icc (0 : ℝ) 0 := by simp
        rw [h_eq, Lebesgue_measure.Icc_eq 0 0 le_rfl]
        norm_num
      rw [Lebesgue_measure.prod (IsOpen.measurable isOpen_univ) h0_meas, h0_m, mul_zero]
    have h_scaled_bound : ∀ n : ℕ, 1 ≤ n →
        Lebesgue_measure (underGraph f) ≤
          ((((n : ℝ) + 1) / (n : ℝ) : ℝ) : EReal) * Lebesgue_measure U := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      let r : ℝ := (n : ℝ) / ((n : ℝ) + 1)
      have hr_pos : 0 < r := by positivity
      have hr_lt1 : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      let D : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
        Matrix.diagonal (fun i : Fin (d + 1) => if (i : ℕ) < d then 1 else r⁻¹)
      let D_inv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
        Matrix.diagonal (fun i : Fin (d + 1) => if (i : ℕ) < d then 1 else r)
      have hD_mul : D * D_inv = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        ext i
        split_ifs <;> simp [hr_pos.ne']
      have hD_inv_mul : D_inv * D = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        ext i
        split_ifs <;> simp [hr_pos.ne']
      let : Invertible D := ⟨D_inv, hD_inv_mul, hD_mul⟩
      have hD_det : D.det = r⁻¹ := by
        rw [Matrix.det_diagonal, Fin.prod_univ_castSucc]
        have h_prod1 : ∏ i : Fin d, (if ((i.castSucc : Fin (d + 1)) : ℕ) < d then (1 : ℝ) else r⁻¹) = 1 := by
          apply Finset.prod_eq_one
          intro i _
          simp [i.isLt]
        have h_last : (if ((Fin.last d : Fin (d + 1)) : ℕ) < d then (1 : ℝ) else r⁻¹) = r⁻¹ := by
          simp
        rw [h_prod1, h_last, one_mul]
      have h_sub_img : underGraph f \ Z ⊆ D.linear_equiv '' U := by
        rintro p ⟨⟨x, t, hp_eq, ht0, htf⟩, hpZ⟩
        have ht_pos : 0 < t := by
          rcases eq_or_lt_of_le ht0 with rfl | ht_p
          · exfalso
            apply hpZ
            refine ⟨(x, Real.equiv_EuclideanSpace' 0), ⟨Set.mem_univ _, ⟨0, rfl, rfl⟩⟩, ?_⟩
            have := congrArg (EuclideanSpace'.prod_equiv d 1).symm hp_eq
            simpa using this.symm
          · exact ht_p
        have hrt_lt : ((r * t : ℝ) : EReal) < f x := by
          have hrt_lt_t : r * t < t := mul_lt_of_lt_one_left ht_pos hr_lt1
          exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hrt_lt_t) htf
        rw [hg_sup x] at hrt_lt
        obtain ⟨k, hk⟩ := lt_iSup_iff.mp hrt_lt
        let q : EuclideanSpace' (d + 1) := (EuclideanSpace'.prod_equiv d 1).symm ⟨x, r * t⟩
        have hq_mem : q ∈ U := by
          refine Set.mem_iUnion.mpr ⟨k, x, r * t, ?_, mul_nonneg hr_pos.le ht0, hk.le⟩
          simp [q]
        refine ⟨q, hq_mem, ?_⟩
        apply PiLp.ext
        intro ⟨i, hi⟩
        have hp_coord : p ⟨i, hi⟩ = if h : i < d then x ⟨i, h⟩ else t := by
          have hp_symm : p = (EuclideanSpace'.prod_equiv d 1).symm ⟨x, t⟩ := by
            have := congrArg (EuclideanSpace'.prod_equiv d 1).symm hp_eq
            simpa using this
          rw [hp_symm]
          simp only [EuclideanSpace'.prod_equiv, Equiv.coe_fn_symm_mk]
        have hq_coord : q ⟨i, hi⟩ = if h : i < d then x ⟨i, h⟩ else r * t := by
          simp only [q, EuclideanSpace'.prod_equiv, Equiv.coe_fn_symm_mk]
        simp only [Matrix.linear_equiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.toLin'_apply, Matrix.mulVec_diagonal, D, hq_coord, hp_coord]
        split_ifs with h
        · simp
        · field_simp [hr_pos.ne']
      have h_lin := Lebesgue_measure.linear D hU_meas
      rw [hD_det, abs_of_pos (inv_pos.mpr hr_pos)] at h_lin
      have hr_inv_eq : r⁻¹ = ((n : ℝ) + 1) / (n : ℝ) := by
        dsimp [r]; rw [inv_div]
      rw [hr_inv_eq] at h_lin
      calc Lebesgue_measure (underGraph f)
          ≤ Lebesgue_measure (Z ∪ (underGraph f \ Z)) :=
            Lebesgue_outer_measure.mono (fun p hp => by
              by_cases hpZ : p ∈ Z
              · exact Or.inl hpZ
              · exact Or.inr ⟨hp, hpZ⟩)
        _ ≤ Lebesgue_measure Z + Lebesgue_measure (underGraph f \ Z) :=
            outer_measure_union_le _ _
        _ = Lebesgue_measure (underGraph f \ Z) := by rw [hZ_null, zero_add]
        _ ≤ Lebesgue_measure (D.linear_equiv '' U) := Lebesgue_outer_measure.mono h_sub_img
        _ = ((((n : ℝ) + 1) / (n : ℝ) : ℝ) : EReal) * Lebesgue_measure U := h_lin
    have h_mU_top : Lebesgue_measure U ≠ ⊤ := fun ht =>
      hL_top (top_le_iff.mp (ht ▸ hU_le_L))
    have h_mU_nn : 0 ≤ Lebesgue_measure U := Lebesgue_outer_measure.nonneg _
    have h_mU_nb : Lebesgue_measure U ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero h_mU_nn)
    have h_gf_le_U : Lebesgue_measure (underGraph f) ≤ Lebesgue_measure U := by
      apply EReal.le_of_forall_pos_le_add'
      intro ε hε
      let mU := (Lebesgue_measure U).toReal
      have hmU_nn : 0 ≤ mU := EReal.toReal_nonneg h_mU_nn
      obtain ⟨n, hn⟩ := exists_nat_gt (mU / ε)
      have hn1 : 1 ≤ max n 1 := le_max_right n 1
      have h_s := h_scaled_bound (max n 1) hn1
      have hmU_eq : (mU : EReal) = Lebesgue_measure U := EReal.coe_toReal h_mU_top h_mU_nb
      have hn_pos : (0 : ℝ) < (max n 1 : ℕ) := by positivity
      have h_eps_ineq : mU / (max n 1 : ℕ) ≤ ε := by
        have h1 : mU / ε < (max n 1 : ℕ) := lt_of_lt_of_le hn (Nat.cast_le.mpr (le_max_left n 1))
        exact (div_le_iff₀ hn_pos).mpr (by
          have := (div_lt_iff₀ hε).mp h1
          linarith)
      have h_real_le : ((((max n 1 : ℕ) : ℝ) + 1) / ((max n 1 : ℕ) : ℝ)) * mU ≤ mU + ε := by
        have h_eq : ((((max n 1 : ℕ) : ℝ) + 1) / ((max n 1 : ℕ) : ℝ)) * mU =
            mU + mU / ((max n 1 : ℕ) : ℝ) := by
          field_simp [hn_pos.ne']
        linarith
      calc Lebesgue_measure (underGraph f)
          ≤ (((((max n 1 : ℕ) : ℝ) + 1) / ((max n 1 : ℕ) : ℝ) : ℝ) : EReal) * Lebesgue_measure U := by
              convert h_s using 2
        _ = ((((((max n 1 : ℕ) : ℝ) + 1) / ((max n 1 : ℕ) : ℝ)) * mU : ℝ) : EReal) := by
            rw [← hmU_eq, ← EReal.coe_mul]
        _ ≤ ((mU + ε : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr h_real_le
        _ = Lebesgue_measure U + (ε : EReal) := by rw [EReal.coe_add, hmU_eq]
    exact le_trans h_gf_le_U hU_le_L

private lemma hyperplane_null {d : ℕ} (hd : 0 < d) (c : ℝ) :
    Lebesgue_measure {x : EuclideanSpace' d | x ⟨0, hd⟩ = c} = 0 := by
  let H : Set (EuclideanSpace' d) := {x | x ⟨0, hd⟩ = c}
  let P : ℕ → Set (EuclideanSpace' d) := fun N => {x | x ⟨0, hd⟩ = c ∧ ∀ i : Fin d, |x i| ≤ N}
  have h_cover : H ⊆ ⋃ N : ℕ, P N := by
    intro x hx
    obtain ⟨N, hN⟩ := exists_nat_gt (∑ i : Fin d, |x i|)
    refine Set.mem_iUnion.mpr ⟨N, hx, fun i => ?_⟩
    have hi_le : |x i| ≤ ∑ j : Fin d, |x j| :=
      Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact le_trans hi_le hN.le
  have h_piece_zero : ∀ N : ℕ, Lebesgue_outer_measure (P N) = 0 := by
    intro N
    have h_le : Lebesgue_outer_measure (P N) ≤ 0 := by
      apply EReal.le_of_forall_pos_le_add'
      intro ε hε
      let K : ℝ := 2 * (N : ℝ) + 1
      have hK_pos : 0 < K := by positivity
      have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) N]
      let δ : ℝ := ε / (2 * K ^ d)
      have hδ_pos : 0 < δ := by positivity
      let B : Box d :=
        { side := fun i =>
            if i = ⟨0, hd⟩ then BoundedInterval.Icc (c - δ) (c + δ)
            else BoundedInterval.Icc (-(N : ℝ)) (N : ℝ) }
      have h_sub_B : P N ⊆ B.toSet := by
        intro x hx i
        by_cases hi : i = ⟨0, hd⟩
        · subst hi
          simp only [B, ite_true, BoundedInterval.toSet, BoundedInterval.Icc, Set.mem_Icc]
          have hxc : x ⟨0, hd⟩ = c := hx.1
          rw [hxc]
          constructor <;> linarith
        · simp only [B, hi, ite_false, BoundedInterval.toSet, BoundedInterval.Icc, Set.mem_Icc]
          exact abs_le.mp (hx.2 i)
      have hB_side0 : |B.side ⟨0, hd⟩|ₗ = 2 * δ := by
        simp only [B, ite_true, BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
        rw [show (c + δ) - (c - δ) = 2 * δ by ring, max_eq_left (by linarith)]
      have hB_side_other : ∀ i ≠ (⟨0, hd⟩ : Fin d), |B.side i|ₗ = 2 * (N : ℝ) := by
        intro i hi
        simp only [B, hi, ite_false, BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
        rw [show (N : ℝ) - -(N : ℝ) = 2 * (N : ℝ) by ring, max_eq_left (by positivity)]
      have hB_vol : B.volume ≤ ε := by
        dsimp only [Box.volume]
        rw [← Finset.mul_prod_erase Finset.univ (fun i => |B.side i|ₗ) (Finset.mem_univ (⟨0, hd⟩ : Fin d))]
        rw [hB_side0]
        have h_prod_le : ∏ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), |B.side i|ₗ ≤ K ^ d := by
          have h_ind : ∀ s : Finset (Fin d),
              (∀ i ∈ s, 0 ≤ |B.side i|ₗ ∧ |B.side i|ₗ ≤ K) →
              ∏ i ∈ s, |B.side i|ₗ ≤ ∏ _i ∈ s, K := by
            intro s hs
            induction s using Finset.induction with
            | empty => simp
            | insert a s has ih =>
              rw [Finset.prod_insert has, Finset.prod_insert has]
              have ha := hs a (Finset.mem_insert_self a s)
              have ih' := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
              have hprod_nn : 0 ≤ ∏ i ∈ s, |B.side i|ₗ :=
                Finset.prod_nonneg fun i hi => (hs i (Finset.mem_insert_of_mem hi)).1
              exact mul_le_mul ha.2 ih' hprod_nn hK_pos.le
          calc ∏ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), |B.side i|ₗ
              ≤ ∏ _i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), K := h_ind _ (fun i hi => by
                have hne : i ≠ ⟨0, hd⟩ := (Finset.mem_erase.mp hi).1
                refine ⟨BoundedInterval.length_nonneg _, ?_⟩
                rw [hB_side_other i hne]
                dsimp [K]
                linarith)
            _ = K ^ (Finset.univ.erase (⟨0, hd⟩ : Fin d)).card := Finset.prod_const _
            _ ≤ K ^ d := by
                apply pow_le_pow_right₀ hK_ge1
                have hcard : (Finset.univ.erase (⟨0, hd⟩ : Fin d)).card = d - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
                omega
        calc (2 * δ) * ∏ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), |B.side i|ₗ
            ≤ (2 * δ) * K ^ d := mul_le_mul_of_nonneg_left h_prod_le (by positivity)
          _ = ε := by dsimp [δ]; field_simp
      calc Lebesgue_outer_measure (P N)
          ≤ Lebesgue_outer_measure B.toSet := Lebesgue_outer_measure.mono h_sub_B
        _ = (B.volume : EReal) := by
            rw [Lebesgue_outer_measure.elementary _ (IsElementary.box B), IsElementary.measure_of_box]
        _ ≤ (ε : EReal) := EReal.coe_le_coe_iff.mpr hB_vol
        _ = 0 + (ε : EReal) := (zero_add _).symm
    exact le_antisymm h_le (Lebesgue_outer_measure.nonneg _)
  have h_zero : Lebesgue_outer_measure H ≤ 0 := by
    calc Lebesgue_outer_measure H
        ≤ Lebesgue_outer_measure (⋃ N : ℕ, P N) := Lebesgue_outer_measure.mono h_cover
      _ ≤ ∑' N : ℕ, Lebesgue_outer_measure (P N) := Lebesgue_outer_measure.union_le P
      _ = 0 := by simp [h_piece_zero]
  exact le_antisymm h_zero (Lebesgue_outer_measure.nonneg _)

private lemma measurable_bisect {d : ℕ} (hd : 0 < d) {S : Set (EuclideanSpace' d)}
    (hS_meas : LebesgueMeasurable S) (hS_pos : 0 < Lebesgue_measure S) (hS_fin : Lebesgue_measure S < ⊤) :
    ∃ A B : Set (EuclideanSpace' d), LebesgueMeasurable A ∧ LebesgueMeasurable B ∧
      A ∪ B = S ∧ A ∩ B = ∅ ∧
      Lebesgue_measure A = (((Lebesgue_measure S).toReal / 2 : ℝ) : EReal) ∧
      Lebesgue_measure B = (((Lebesgue_measure S).toReal / 2 : ℝ) : EReal) := by
  have hS_nn : 0 ≤ Lebesgue_measure S := hS_pos.le
  have hS_nb : Lebesgue_measure S ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hS_nn)
  let mS : ℝ := (Lebesgue_measure S).toReal
  have hmS_eq : (mS : EReal) = Lebesgue_measure S := EReal.coe_toReal hS_fin.ne hS_nb
  have hmS_pos : 0 < mS := by
    rw [← hmS_eq] at hS_pos
    exact EReal.coe_pos.mp hS_pos
  let H : ℝ → Set (EuclideanSpace' d) := fun t => {x | x ⟨0, hd⟩ ≤ t}
  have hH_meas : ∀ t : ℝ, LebesgueMeasurable (H t) := fun t =>
    IsClosed.measurable (isClosed_Iic.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) (⟨0, hd⟩ : Fin d)))
  let g : ℝ → ℝ := fun t => (Lebesgue_measure (S ∩ H t)).toReal
  have hg_meas_le : ∀ t : ℝ, Lebesgue_measure (S ∩ H t) ≤ Lebesgue_measure S := fun t =>
    Lebesgue_outer_measure.mono Set.inter_subset_left
  have hg_meas_fin : ∀ t : ℝ, Lebesgue_measure (S ∩ H t) ≠ ⊤ := fun t =>
    (lt_of_le_of_lt (hg_meas_le t) hS_fin).ne
  have hg_meas_nb : ∀ t : ℝ, Lebesgue_measure (S ∩ H t) ≠ ⊥ := fun t =>
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
  have hg_coe : ∀ t : ℝ, (g t : EReal) = Lebesgue_measure (S ∩ H t) := fun t =>
    EReal.coe_toReal (hg_meas_fin t) (hg_meas_nb t)
  have hg_mono : Monotone g := by
    intro s t hst
    rw [← EReal.coe_le_coe_iff, hg_coe s, hg_coe t]
    exact Lebesgue_outer_measure.mono (Set.inter_subset_inter_right S fun x hx => le_trans hx hst)
  let T : Set ℝ := {t | mS / 2 ≤ g t}
  have h_tend_top : Filter.atTop.Tendsto (fun n : ℕ => Lebesgue_measure (S ∩ H (n : ℝ))) (nhds (Lebesgue_measure S)) := by
    have h_un : (⋃ n : ℕ, S ∩ H (n : ℝ)) = S := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, H, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, hxS, _⟩; exact hxS
      · intro hxS
        obtain ⟨n, hn⟩ := exists_nat_ge (x ⟨0, hd⟩)
        exact ⟨n, hxS, hn⟩
    conv_rhs => rw [← h_un]
    exact Lebesgue_measure.upward_monotone_convergence
      (fun n => LebesgueMeasurable.inter hS_meas (hH_meas n))
      (fun n x hx => ⟨hx.1, show x ⟨0, hd⟩ ≤ ((n + 1 : ℕ) : ℝ) from le_trans hx.2 (Nat.cast_le.mpr (Nat.le_succ n))⟩)
  have hT_ne : T.Nonempty := by
    have hlt : ((mS / 2 : ℝ) : EReal) < Lebesgue_measure S := by
      rw [← hmS_eq, EReal.coe_lt_coe_iff]
      linarith
    have hev := (tendsto_order.mp h_tend_top).1 _ hlt
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨(N : ℝ), ?_⟩
    have h1 := (hN N le_rfl).le
    rw [← hg_coe N, EReal.coe_le_coe_iff] at h1
    exact h1
  have h_tend_bot : Filter.atTop.Tendsto (fun n : ℕ => Lebesgue_measure (S ∩ H (-(n : ℝ)))) (nhds 0) := by
    have h_inter : (⋂ n : ℕ, S ∩ H (-(n : ℝ))) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff, H, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hall
      obtain ⟨n, hn⟩ := exists_nat_gt (-x ⟨0, hd⟩)
      have h1 := (hall n).2
      linarith
    have hconv := Lebesgue_measure.downward_monotone_convergence
      (fun n => LebesgueMeasurable.inter hS_meas (hH_meas (-(n : ℝ))))
      (fun n x hx => ⟨hx.1, show x ⟨0, hd⟩ ≤ -(n : ℝ) from le_trans (hx.2 : x ⟨0, hd⟩ ≤ -((n + 1 : ℕ) : ℝ)) (by push_cast; linarith)⟩)
      ⟨0, lt_of_le_of_lt (hg_meas_le 0) hS_fin⟩
    rw [h_inter] at hconv
    have h0 : Lebesgue_measure (∅ : Set (EuclideanSpace' d)) = 0 := by
      have hE : IsElementary (∅ : Set (EuclideanSpace' d)) := ⟨∅, by simp⟩
      unfold Lebesgue_measure
      rw [Lebesgue_outer_measure.elementary ∅ hE]
      simp [IsElementary.measure]
    rwa [h0] at hconv
  have hT_bdd : BddBelow T := by
    have hlt : (0 : EReal) < ((mS / 2 : ℝ) : EReal) := EReal.coe_pos.mpr (by linarith)
    have hev := (tendsto_order.mp h_tend_bot).2 _ hlt
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨-(N : ℝ), fun t ht => ?_⟩
    by_contra hlt_t
    push_neg at hlt_t
    have h1 := hN N le_rfl
    rw [← hg_coe (-(N : ℝ)), EReal.coe_lt_coe_iff] at h1
    have h2 : g t ≤ g (-(N : ℝ)) := hg_mono hlt_t.le
    have h3 : mS / 2 ≤ g t := ht
    linarith
  let t₀ : ℝ := sInf T
  have h_ge_half : ((mS / 2 : ℝ) : EReal) ≤ Lebesgue_measure (S ∩ H t₀) := by
    have h_inter : (⋂ k : ℕ, S ∩ H (t₀ + 1 / ((k : ℝ) + 1))) = S ∩ H t₀ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff, H, Set.mem_ofPred_eq]
      constructor
      · intro hall
        refine ⟨(hall 0).1, le_of_forall_pos_le_add fun ε hε => ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        exact le_trans (hall k).2 (by linarith)
      · rintro ⟨hxS, hxt⟩ k
        exact ⟨hxS, le_trans hxt (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩
    have hconv := Lebesgue_measure.downward_monotone_convergence
      (fun k => LebesgueMeasurable.inter hS_meas (hH_meas (t₀ + 1 / ((k : ℝ) + 1))))
      (fun k x hx => by
        have h_le : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
          gcongr; norm_cast; omega
        have h_add : t₀ + 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ t₀ + 1 / ((k : ℝ) + 1) := by gcongr
        exact ⟨hx.1, le_trans (hx.2 : x ⟨0, hd⟩ ≤ _) h_add⟩)
      ⟨0, lt_of_le_of_lt (hg_meas_le (t₀ + 1 / ((0 : ℝ) + 1))) hS_fin⟩
    rw [h_inter] at hconv
    apply ge_of_tendsto hconv
    filter_upwards with k
    have hlt_eps : t₀ < t₀ + 1 / ((k : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    obtain ⟨t, htT, ht_lt⟩ := exists_lt_of_csInf_lt hT_ne hlt_eps
    rw [← hg_coe, EReal.coe_le_coe_iff]
    exact le_trans htT (hg_mono ht_lt.le)
  let L : Set (EuclideanSpace' d) := {x | x (⟨0, hd⟩ : Fin d) < t₀}
  have hL_meas : LebesgueMeasurable L :=
    IsOpen.measurable (isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) (⟨0, hd⟩ : Fin d)))
  have h_le_half_L : Lebesgue_measure (S ∩ L) ≤ ((mS / 2 : ℝ) : EReal) := by
    have h_un : (⋃ k : ℕ, S ∩ H (t₀ - 1 / ((k : ℝ) + 1))) = S ∩ L := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, H, L, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hxS, hxk⟩
        exact ⟨hxS, lt_of_le_of_lt hxk (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩
      · rintro ⟨hxS, hx_lt⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx_lt)
        exact ⟨k, hxS, by linarith⟩
    have hconv := Lebesgue_measure.upward_monotone_convergence
      (fun k => LebesgueMeasurable.inter hS_meas (hH_meas (t₀ - 1 / ((k : ℝ) + 1))))
      (fun k x hx => by
        have h_le : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
          gcongr; norm_cast; omega
        exact ⟨hx.1, le_trans hx.2 (sub_le_sub_left h_le t₀)⟩)
    conv_lhs => rw [← h_un]
    apply le_of_tendsto hconv
    filter_upwards with k
    have h_not_mem : t₀ - 1 / ((k : ℝ) + 1) ∉ T := by
      intro hmem
      have h_le := csInf_le hT_bdd hmem
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hlt_g : g (t₀ - 1 / ((k : ℝ) + 1)) < mS / 2 := lt_of_not_ge h_not_mem
    rw [← hg_coe, EReal.coe_le_coe_iff]
    exact hlt_g.le
  let E₀ : Set (EuclideanSpace' d) := {x | x ⟨0, hd⟩ = t₀}
  have hE₀_zero : Lebesgue_measure (S ∩ E₀) = 0 := by
    have h_le : Lebesgue_outer_measure (S ∩ E₀) ≤ 0 :=
      (Lebesgue_outer_measure.mono Set.inter_subset_right).trans (hyperplane_null hd t₀).le
    exact le_antisymm h_le (Lebesgue_outer_measure.nonneg _)
  have h_split_H : S ∩ H t₀ = (S ∩ L) ∪ (S ∩ E₀) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, H, L, E₀, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxS, hle⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hxS, hlt⟩
      · exact Or.inr ⟨hxS, heq⟩
    · rintro (⟨hxS, hlt⟩ | ⟨hxS, heq⟩)
      · exact ⟨hxS, hlt.le⟩
      · exact ⟨hxS, heq.le⟩
  have h_le_half : Lebesgue_measure (S ∩ H t₀) ≤ ((mS / 2 : ℝ) : EReal) := by
    calc Lebesgue_measure (S ∩ H t₀)
        = Lebesgue_measure ((S ∩ L) ∪ (S ∩ E₀)) := by rw [h_split_H]
      _ ≤ Lebesgue_measure (S ∩ L) + Lebesgue_measure (S ∩ E₀) := outer_measure_union_le _ _
      _ = Lebesgue_measure (S ∩ L) := by rw [hE₀_zero, add_zero]
      _ ≤ ((mS / 2 : ℝ) : EReal) := h_le_half_L
  let A := S ∩ H t₀
  let B := S \ A
  have hA_meas : LebesgueMeasurable A := LebesgueMeasurable.inter hS_meas (hH_meas t₀)
  have hB_meas : LebesgueMeasurable B := LebesgueMeasurable.inter hS_meas hA_meas.complement
  have hA_eq : Lebesgue_measure A = ((mS / 2 : ℝ) : EReal) := le_antisymm h_le_half h_ge_half
  have hAB_union : A ∪ B = S := by
    ext x; simp only [A, B, Set.mem_union, Set.mem_diff, Set.mem_inter_iff]; tauto
  have hAB_disj : A ∩ B = ∅ := by
    ext x; simp only [A, B, Set.mem_inter_iff, Set.mem_diff, Set.mem_empty_iff_false]; tauto
  have h_add := Lebesgue_measure.union hA_meas hB_meas hAB_disj
  rw [hAB_union, hA_eq, ← hmS_eq] at h_add
  have hB_top : Lebesgue_measure B ≠ ⊤ := fun ht => by
    rw [ht, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at h_add
    exact EReal.coe_ne_top mS h_add
  have hB_nb : Lebesgue_measure B ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
  have hB_eq : Lebesgue_measure B = ((mS / 2 : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hB_top hB_nb] at h_add ⊢
    rw [← EReal.coe_add] at h_add
    have h_real := EReal.coe_eq_coe_iff.mp h_add
    exact EReal.coe_eq_coe_iff.mpr (by linarith)
  exact ⟨A, B, hA_meas, hB_meas, hAB_union, hAB_disj, hA_eq, hB_eq⟩

private lemma LebesgueMeasurable.split_into {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∀ (S : Set (EuclideanSpace' d)), LebesgueMeasurable S → 0 < Lebesgue_measure S →
      Lebesgue_measure S < ⊤ →
      ∃ (T : Fin (2 ^ n) → Set (EuclideanSpace' d)),
        (∀ i, LebesgueMeasurable (T i)) ∧
        Set.univ.PairwiseDisjoint T ∧
        (⋃ i, T i) = S ∧
        (∀ i, Lebesgue_measure (T i) = (((Lebesgue_measure S).toReal / (2 ^ n : ℕ) : ℝ) : EReal)) := by
  induction n with
  | zero =>
    intro S hS _ hS_fin
    have hS_nn : 0 ≤ Lebesgue_measure S := Lebesgue_outer_measure.nonneg _
    have hS_nb : Lebesgue_measure S ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hS_nn)
    refine ⟨fun _ => S, fun _ => hS, ?_, ?_, ?_⟩
    · intro i _ j _ hij
      exact absurd (Fin.ext (by omega : i.val = j.val)) hij
    · ext x
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨⟨0, by simp⟩, hx⟩⟩
    · intro _; simpa using (EReal.coe_toReal hS_fin.ne hS_nb).symm
  | succ k ih =>
    intro S hS hS_pos hS_fin
    obtain ⟨A, B, hA_meas, hB_meas, hAB_un, hAB_disj, hA_m, hB_m⟩ :=
      measurable_bisect hd hS hS_pos hS_fin
    have hmS_pos : 0 < (Lebesgue_measure S).toReal := by
      have hS_nb : Lebesgue_measure S ≠ ⊥ :=
        ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hS_pos.le)
      rw [← EReal.coe_toReal hS_fin.ne hS_nb] at hS_pos
      exact EReal.coe_pos.mp hS_pos
    have hA_pos : 0 < Lebesgue_measure A := by rw [hA_m]; exact EReal.coe_pos.mpr (by linarith)
    have hA_fin : Lebesgue_measure A < ⊤ := by rw [hA_m]; exact EReal.coe_lt_top _
    have hB_pos : 0 < Lebesgue_measure B := by rw [hB_m]; exact EReal.coe_pos.mpr (by linarith)
    have hB_fin : Lebesgue_measure B < ⊤ := by rw [hB_m]; exact EReal.coe_lt_top _
    obtain ⟨TA, hTA_m, hTA_d, hTA_u, hTA_v⟩ := ih A hA_meas hA_pos hA_fin
    obtain ⟨TB, hTB_m, hTB_d, hTB_u, hTB_v⟩ := ih B hB_meas hB_pos hB_fin
    have hk_sub : ∀ m, m < 2 ^ (k + 1) → ¬ m < 2 ^ k → m - 2 ^ k < 2 ^ k := by
      intro m hm hnot; rw [pow_succ', two_mul] at hm; omega
    let T : Fin (2 ^ (k + 1)) → Set (EuclideanSpace' d) := fun i =>
      if h : i.val < 2 ^ k then TA ⟨i.val, h⟩
      else TB ⟨i.val - 2 ^ k, hk_sub i.val i.isLt h⟩
    refine ⟨T, fun i => ?_, ?_, ?_, fun i => ?_⟩
    · dsimp [T]; split_ifs; exact hTA_m _; exact hTB_m _
    · intro i _ j _ hij
      rw [Function.onFun]
      dsimp [T]
      by_cases hi : i.val < 2 ^ k <;> by_cases hj : j.val < 2 ^ k
      · rw [dif_pos hi, dif_pos hj]
        apply hTA_d (Set.mem_univ _) (Set.mem_univ _)
        intro heq; apply hij
        exact Fin.ext (congrArg (Fin.val : Fin (2 ^ k) → ℕ) heq)
      · rw [dif_pos hi, dif_neg hj]
        rw [Set.disjoint_left]
        intro x hxA hxB
        have h1 : x ∈ A := by rw [← hTA_u]; exact Set.mem_iUnion.mpr ⟨_, hxA⟩
        have h2 : x ∈ B := by rw [← hTB_u]; exact Set.mem_iUnion.mpr ⟨_, hxB⟩
        have hmem : x ∈ A ∩ B := ⟨h1, h2⟩
        rw [hAB_disj] at hmem
        exact hmem
      · rw [dif_neg hi, dif_pos hj]
        rw [Set.disjoint_left]
        intro x hxB hxA
        have h1 : x ∈ A := by rw [← hTA_u]; exact Set.mem_iUnion.mpr ⟨_, hxA⟩
        have h2 : x ∈ B := by rw [← hTB_u]; exact Set.mem_iUnion.mpr ⟨_, hxB⟩
        have hmem : x ∈ A ∩ B := ⟨h1, h2⟩
        rw [hAB_disj] at hmem
        exact hmem
      · rw [dif_neg hi, dif_neg hj]
        apply hTB_d (Set.mem_univ _) (Set.mem_univ _)
        intro heq; apply hij
        have h_val : i.val - 2 ^ k = j.val - 2 ^ k := congrArg Fin.val heq
        exact Fin.ext (by omega)
    · ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hx⟩
        dsimp [T] at hx
        split_ifs at hx
        · rw [← hAB_un]; left; rw [← hTA_u]; exact Set.mem_iUnion.mpr ⟨_, hx⟩
        · rw [← hAB_un]; right; rw [← hTB_u]; exact Set.mem_iUnion.mpr ⟨_, hx⟩
      · intro hx
        rw [← hAB_un] at hx
        rcases hx with hxA | hxB
        · rw [← hTA_u] at hxA
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxA
          refine ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩, ?_⟩
          dsimp [T]; rw [dif_pos j.isLt]; exact hj
        · rw [← hTB_u] at hxB
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxB
          have hj_lt : j.val + 2 ^ k < 2 ^ (k + 1) := by
            have := j.isLt; rw [pow_succ']; omega
          refine ⟨⟨j.val + 2 ^ k, hj_lt⟩, ?_⟩
          have hnot : ¬(j.val + 2 ^ k < 2 ^ k) := by omega
          dsimp [T]; rw [dif_neg hnot]
          convert hj using 2
          ext; simp
    · dsimp [T]
      split_ifs with hi
      · rw [hTA_v, hA_m, EReal.toReal_coe]
        congr 1; push_cast; ring
      · rw [hTB_v, hB_m, EReal.toReal_coe]
        congr 1; push_cast; ring

private lemma UnsignedMeasurable.const_mul {d : ℕ} {f : EuclideanSpace' d → EReal}
    {c : ℝ} (hc : 0 ≤ c) (hf : UnsignedMeasurable f) :
    UnsignedMeasurable (fun x => (c : EReal) * f x) := by
  have hnn : Unsigned (fun x => (c : EReal) * f x) :=
    fun x => mul_nonneg (EReal.coe_nonneg.mpr hc) (hf.1 x)
  apply ((UnsignedMeasurable.TFAE hnn).out 1 5).mpr
  intro t
  have h_gt : ∀ s : EReal, LebesgueMeasurable {x | f x > s} :=
    ((UnsignedMeasurable.TFAE hf.1).out 1 5).mp hf
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · by_cases ht0 : t < 0
    · have heq : {x | ((0 : ℝ) : EReal) * f x > t} = Set.univ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, EReal.coe_zero, zero_mul]
        exact ht0
      rw [heq]; exact IsOpen.measurable isOpen_univ
    · have heq : {x | ((0 : ℝ) : EReal) * f x > t} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, EReal.coe_zero,
          zero_mul, not_lt]
        exact not_lt.mp ht0
      rw [heq]; exact LebesgueMeasurable.empty
  · by_cases ht0 : t < 0
    · have heq : {x | (c : EReal) * f x > t} = Set.univ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact lt_of_lt_of_le ht0 (hnn x)
      rw [heq]; exact IsOpen.measurable isOpen_univ
    · push_neg at ht0
      by_cases htop : t = ⊤
      · have heq : {x | (c : EReal) * f x > t} = ∅ := by
          ext x; simp [htop, Set.mem_ofPred_eq]
        rw [heq]; exact LebesgueMeasurable.empty
      · have ht_nb : t ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ht0)
        let s : ℝ := t.toReal / c
        have hs_eq : t = (c : EReal) * (s : EReal) := by
          rw [← EReal.coe_mul, mul_div_cancel₀ _ hc_pos.ne', EReal.coe_toReal htop ht_nb]
        have heq : {x | (c : EReal) * f x > t} = {x | f x > (s : EReal)} := by
          ext x; simp only [Set.mem_ofPred_eq]
          rw [hs_eq]
          constructor
          · intro hgt
            by_contra hle; push_neg at hle
            have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr hc_pos.le)
            exact absurd hgt (not_lt.mpr hmul)
          · intro hgt
            by_contra hle; push_neg at hle
            have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr (inv_pos.mpr hc_pos).le)
            simp only [← mul_assoc] at hmul
            have hinv : ((c⁻¹ : ℝ) : EReal) * (c : EReal) = 1 := by
              rw [← EReal.coe_mul, inv_mul_cancel₀ hc_pos.ne', EReal.coe_one]
            rw [hinv, one_mul, one_mul] at hmul
            exact absurd hgt (not_lt.mpr hmul)
        rw [heq]; exact h_gt (s : EReal)

private lemma unique_finite_on_bounded_supp {d : ℕ} (integ : (EuclideanSpace' d → EReal) → EReal)
    (hsimple : ∀ f (hf : UnsignedSimpleFunction f), integ f = hf.integ)
    (hadd : ∀ f g (hf : UnsignedMeasurable f) (hg : UnsignedMeasurable g), integ (f + g) = integ f + integ g)
    {u : EuclideanSpace' d → EReal} (hu : UnsignedMeasurable u)
    (hbound : EReal.BoundedFunction u) (hsupp : FiniteMeasureSupport u) :
    integ u ≠ ⊥ ∧ integ u ≠ ⊤ := by
  classical
  obtain ⟨M, hM⟩ := hbound
  let S := Support u
  have h_gt_meas : ∀ t : EReal, LebesgueMeasurable {x | u x > t} :=
    ((UnsignedMeasurable.TFAE hu.1).out 1 5).mp hu
  have hS_meas : LebesgueMeasurable S := by
    have heq : S = {x | u x > 0} := by
      ext x; simp only [S, Support, Set.mem_ofPred_eq, ne_eq]
      exact ⟨fun hne => lt_of_le_of_ne (hu.1 x) (Ne.symm hne), fun hgt => ne_of_gt hgt⟩
    rw [heq]; exact h_gt_meas 0
  have hS_fin : Lebesgue_measure S < ⊤ := hsupp
  let v : EuclideanSpace' d → EReal := fun x => if x ∈ S then ((M : ℝ) : EReal) - u x else 0
  have hv_nn : Unsigned v := by
    intro x
    dsimp [v]
    split_ifs
    · have hle : u x ≤ ((M : ℝ) : EReal) :=
        le_trans (le_coe_of_ereal_abs_le (hu.1 x) (hM x)) (by norm_cast)
      have hu_top : u x ≠ ⊤ := (lt_of_le_of_lt hle (EReal.coe_lt_top _)).ne
      have hu_nb : u x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hu.1 x))
      rw [← EReal.coe_toReal hu_top hu_nb, ← EReal.coe_sub]
      rw [← EReal.coe_toReal hu_top hu_nb, EReal.coe_le_coe_iff] at hle
      exact EReal.coe_nonneg.mpr (sub_nonneg.mpr hle)
    · exact le_rfl
  have hv_meas : UnsignedMeasurable v := by
    apply ((UnsignedMeasurable.TFAE hv_nn).out 1 5).mpr
    intro t
    by_cases ht : t < 0
    · have heq : {x | v x > t} = Set.univ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact lt_of_lt_of_le ht (hv_nn x)
      rw [heq]; exact IsOpen.measurable isOpen_univ
    · push_neg at ht
      by_cases hM_lt : ((M : ℝ) : EReal) ≤ t
      · have heq : {x | v x > t} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          dsimp [v]; split_ifs
          · have hle := le_coe_of_ereal_abs_le (hu.1 x) (hM x)
            have hu_top : u x ≠ ⊤ := (lt_of_le_of_lt hle (EReal.coe_lt_top _)).ne
            have hu_nb : u x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hu.1 x))
            have hsub_le : ((M : ℝ) : EReal) - u x ≤ ((M : ℝ) : EReal) := by
              rw [← EReal.coe_toReal hu_top hu_nb, ← EReal.coe_sub, EReal.coe_le_coe_iff]
              exact sub_le_self _ (EReal.toReal_nonneg (hu.1 x))
            exact le_trans hsub_le hM_lt
          · exact ht
        rw [heq]; exact LebesgueMeasurable.empty
      · have h_lt_M : t < ((M : ℝ) : EReal) := lt_of_not_ge hM_lt
        have heq : {x | v x > t} = S ∩ {x | u x < ((M : ℝ) : EReal) - t} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
          dsimp [v]
          split_ifs with hxS
          · have hu_top : u x ≠ ⊤ := (lt_of_le_of_lt (le_coe_of_ereal_abs_le (hu.1 x) (hM x)) (EReal.coe_lt_top _)).ne
            have hu_nb : u x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hu.1 x))
            have ht_top : t ≠ ⊤ := (lt_of_lt_of_le h_lt_M (le_of_lt (EReal.coe_lt_top _))).ne
            have ht_nb : t ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ht)
            constructor
            · intro hgt
              refine ⟨hxS, ?_⟩
              simp only [gt_iff_lt] at hgt
              rw [← EReal.coe_toReal hu_top hu_nb, ← EReal.coe_toReal ht_top ht_nb,
                  ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hgt ⊢
              linarith
            · intro ⟨_, hlt⟩
              simp only [gt_iff_lt]
              rw [← EReal.coe_toReal hu_top hu_nb, ← EReal.coe_toReal ht_top ht_nb,
                  ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hlt ⊢
              linarith
          · exact ⟨fun hgt => absurd hgt (not_lt.mpr ht), fun h => absurd h.1 hxS⟩
        rw [heq]
        have h_ge_meas : ∀ s : EReal, LebesgueMeasurable {x | u x ≥ s} :=
          ((UnsignedMeasurable.TFAE hu.1).out 1 6).mp hu
        have hlt_meas : LebesgueMeasurable {x | u x < ((M : ℝ) : EReal) - t} := by
          have hcomp : {x | u x < ((M : ℝ) : EReal) - t} = {x | u x ≥ ((M : ℝ) : EReal) - t}ᶜ := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
          rw [hcomp]; exact (h_ge_meas (((M : ℝ) : EReal) - t)).complement
        exact LebesgueMeasurable.inter hS_meas hlt_meas
  let s : EuclideanSpace' d → EReal := ((M : ℝ) : EReal) • EReal.indicator S
  have hs_simple : UnsignedSimpleFunction s :=
    (UnsignedSimpleFunction.indicator hS_meas).smul (EReal.coe_nonneg.mpr M.coe_nonneg)
  have huv_eq : u + v = s := by
    ext x
    simp only [Pi.add_apply, v, s, Pi.smul_apply, smul_eq_mul]
    by_cases hxS : x ∈ S
    · rw [if_pos hxS, EReal.indicator_of_mem hxS, mul_one]
      have hu_top : u x ≠ ⊤ := (lt_of_le_of_lt (le_coe_of_ereal_abs_le (hu.1 x) (hM x)) (EReal.coe_lt_top _)).ne
      have hu_nb : u x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hu.1 x))
      rw [← EReal.coe_toReal hu_top hu_nb, ← EReal.coe_sub, ← EReal.coe_add]
      congr 1; ring
    · rw [if_neg hxS, EReal.indicator_of_notMem hxS, mul_zero]
      have hx0 : u x = 0 := by
        by_contra hne
        exact hxS hne
      rw [hx0, add_zero]
  have hs_integ_top : hs_simple.integ ≠ ⊤ := by
    have heq : s = ∑ _ : Fin 1, ((M : ℝ) : EReal) • EReal.indicator S := by ext x; simp [s]
    rw [hs_simple.integral_eq (fun _ : Fin 1 => hS_meas)
      (fun _ : Fin 1 => EReal.coe_nonneg.mpr M.coe_nonneg) heq]
    simp only [Fin.sum_univ_one]
    have hS_nb : Lebesgue_measure S ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
    rw [← EReal.coe_toReal hS_fin.ne hS_nb, ← EReal.coe_mul]
    exact EReal.coe_ne_top _
  have hsum_eq : integ u + integ v = hs_simple.integ := by
    rw [← hsimple s hs_simple, ← huv_eq, hadd u v hu hv_meas]
  have hu_nb : integ u ≠ ⊥ := by
    intro hbot
    rw [hbot, EReal.bot_add] at hsum_eq
    have h_nn : 0 ≤ hs_simple.integ := hs_simple.integ_nonneg
    exact absurd hsum_eq (ne_of_lt (lt_of_lt_of_le EReal.bot_lt_zero h_nn))
  have hv_nb : integ v ≠ ⊥ := by
    intro hbot
    rw [hbot, EReal.add_bot] at hsum_eq
    have h_nn : 0 ≤ hs_simple.integ := hs_simple.integ_nonneg
    exact absurd hsum_eq (ne_of_lt (lt_of_lt_of_le EReal.bot_lt_zero h_nn))
  have hu_ntop : integ u ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_of_ne_bot hv_nb] at hsum_eq
    exact hs_integ_top hsum_eq.symm
  exact ⟨hu_nb, hu_ntop⟩

private lemma ereal_tendsto_toReal {a : ℕ → EReal} {L : ℝ}
    (hfin : ∀ n, a n ≠ ⊥ ∧ a n ≠ ⊤)
    (htend : Filter.atTop.Tendsto a (nhds (L : EReal))) :
    Filter.atTop.Tendsto (fun n => (a n).toReal) (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := (tendsto_order.mp htend).1 _ (EReal.coe_lt_coe_iff.mpr (by linarith : L - ε < L))
  have h2 := (tendsto_order.mp htend).2 _ (EReal.coe_lt_coe_iff.mpr (by linarith : L < L + ε))
  rw [Filter.eventually_atTop] at h1 h2
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hlt := hN₂ n (le_trans (le_max_right _ _) hn)
  have hgt := hN₁ n (le_trans (le_max_left _ _) hn)
  rw [← EReal.coe_toReal (hfin n).2 (hfin n).1, EReal.coe_lt_coe_iff] at hlt hgt
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma ereal_coe_tendsto_iff {a : ℕ → ℝ} {L : ℝ} :
    Filter.atTop.Tendsto (fun n => (a n : EReal)) (nhds (L : EReal)) ↔
      Filter.atTop.Tendsto a (nhds L) := by
  constructor
  · intro h
    simpa [EReal.toReal_coe] using ereal_tendsto_toReal (fun n => ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩) h
  · intro h
    rw [tendsto_order]
    rw [Metric.tendsto_atTop] at h
    constructor
    · intro b hb
      cases b with
      | bot => exact Filter.Eventually.of_forall fun _ => EReal.bot_lt_coe _
      | top => exact absurd hb (not_lt_of_ge le_top)
      | coe r =>
        obtain ⟨N, hN⟩ := h (L - r) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hb))
        rw [Filter.eventually_atTop]
        refine ⟨N, fun n hn => EReal.coe_lt_coe_iff.mpr ?_⟩
        have := abs_lt.mp (hN n hn)
        linarith
    · intro b hb
      cases b with
      | bot => exact absurd hb (not_lt_of_ge bot_le)
      | top => exact Filter.Eventually.of_forall fun _ => EReal.coe_lt_top _
      | coe r =>
        obtain ⟨N, hN⟩ := h (r - L) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hb))
        rw [Filter.eventually_atTop]
        refine ⟨N, fun n hn => EReal.coe_lt_coe_iff.mpr ?_⟩
        have := abs_lt.mp (hN n hn)
        linarith

private lemma unique_nested_vanish {d : ℕ} (integ : (EuclideanSpace' d → EReal) → EReal)
    (hsimple : ∀ f (hf : UnsignedSimpleFunction f), integ f = hf.integ)
    (hadd : ∀ f g (hf : UnsignedMeasurable f) (hg : UnsignedMeasurable g), integ (f + g) = integ f + integ g)
    (hvert : ∀ f (hf : UnsignedMeasurable f), Filter.atTop.Tendsto (fun n : ℕ ↦ integ (fun x ↦ min (f x) n)) (nhds (integ f)))
    {B : ℕ → Set (EuclideanSpace' d)} (hB_meas : ∀ k, LebesgueMeasurable (B k))
    (hB_dec : ∀ k, B (k + 1) ⊆ B k)
    (hB_fin : ∀ k, Lebesgue_measure (B k) < ⊤)
    (hB_sum : Summable (fun k => (Lebesgue_measure (B k)).toReal))
    {u : EuclideanSpace' d → EReal} (hu : UnsignedMeasurable u)
    (hu_le1 : ∀ x, u x ≤ 1) (hu_supp : FiniteMeasureSupport u) :
    Filter.atTop.Tendsto (fun N : ℕ => (integ (u * EReal.indicator (B N))).toReal) (nhds 0) := by
  classical
  have hB_antitone : ∀ {a b}, a ≤ b → B b ⊆ B a := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.Subset.trans (hB_dec _) ih
  let F : EuclideanSpace' d → EReal :=
    fun x => ⨆ k : ℕ, ((k + 1 : ℕ) : EReal) * EReal.indicator (B k) x
  have hF_nn : Unsigned F := fun x =>
    le_trans (mul_nonneg (EReal.coe_nonneg.mpr (by positivity)) (EReal.indicator_nonneg_pt _ _))
      (le_iSup (fun k : ℕ => ((k + 1 : ℕ) : EReal) * EReal.indicator (B k) x) 0)
  have hF_meas : UnsignedMeasurable F := by
    apply ((UnsignedMeasurable.TFAE hF_nn).out 1 5).mpr
    intro t
    have heq : {x | F x > t} = ⋃ k : ℕ, {x | ((k + 1 : ℕ) : EReal) * EReal.indicator (B k) x > t} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, F, lt_iSup_iff]
    rw [heq]
    apply LebesgueMeasurable.countable_union
    intro k
    by_cases ht0 : t < 0
    · have hk : {x | ((k + 1 : ℕ) : EReal) * EReal.indicator (B k) x > t} = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact lt_of_lt_of_le ht0 (mul_nonneg (EReal.coe_nonneg.mpr (by positivity))
          (EReal.indicator_nonneg_pt _ _))
      rw [hk]; exact IsOpen.measurable isOpen_univ
    · push_neg at ht0
      by_cases hk_le : ((k + 1 : ℕ) : EReal) ≤ t
      · have hk : {x | ((k + 1 : ℕ) : EReal) * EReal.indicator (B k) x > t} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          by_cases hx : x ∈ B k
          · rw [EReal.indicator_of_mem hx, mul_one]; exact hk_le
          · rw [EReal.indicator_of_notMem hx, mul_zero]; exact ht0
        rw [hk]; exact LebesgueMeasurable.empty
      · have hk_lt : t < ((k + 1 : ℕ) : EReal) := lt_of_not_ge hk_le
        have hk : {x | ((k + 1 : ℕ) : EReal) * EReal.indicator (B k) x > t} = B k := by
          ext x
          simp only [Set.mem_ofPred_eq]
          by_cases hx : x ∈ B k
          · rw [EReal.indicator_of_mem hx, mul_one]; exact ⟨fun _ => hx, fun _ => hk_lt⟩
          · rw [EReal.indicator_of_notMem hx, mul_zero]; exact ⟨fun h => absurd h (not_lt.mpr ht0), fun h => absurd h hx⟩
        rw [hk]; exact hB_meas k
  have hF_trunc_eq : ∀ N : ℕ, (fun x => min (F x) (N : EReal)) =
      ∑ k : Fin N, (1 : EReal) • EReal.indicator (B k.val) := by
    intro N
    ext x
    cases N with
    | zero =>
      simp only [F, Nat.cast_zero, EReal.coe_zero]
      exact min_eq_right (hF_nn x)
    | succ m =>
      by_cases hxm : x ∈ B m
      · have hall : ∀ k : Fin (m + 1), x ∈ B k.val := fun k => hB_antitone (Nat.lt_succ_iff.mp k.isLt) hxm
        have hsum : (∑ k : Fin (m + 1), ((1 : EReal) • EReal.indicator (B k.val)) x) = ((m + 1 : ℕ) : EReal) := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
          have : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))), EReal.indicator (B k.val) x = 1 :=
            fun k _ => EReal.indicator_of_mem (hall k)
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_fin]
          simp [nsmul_eq_mul]
        have hF_ge : ((m + 1 : ℕ) : EReal) ≤ F x := by
          apply le_iSup_of_le m
          rw [EReal.indicator_of_mem hxm, mul_one]
        simp only [Finset.sum_apply]
        rw [hsum, min_eq_right hF_ge]
      · by_cases hx0 : x ∈ B 0
        · let S := Finset.filter (fun k : Fin (m + 1) => x ∈ B k.val) Finset.univ
          have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩⟩
          let p := S.max' hS_ne
          have hxp : x ∈ B p.val := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
          have hp_lt : p.val < m := by
            have hle := Nat.lt_succ_iff.mp p.isLt
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact hlt
            · exfalso; apply hxm; rw [← heq]; exact hxp
          have h_iff : ∀ k : ℕ, x ∈ B k ↔ k ≤ p.val := by
            intro k
            constructor
            · intro hxk
              by_contra hk_gt
              push_neg at hk_gt
              have hk1 : p.val + 1 ≤ k := hk_gt
              have hxp1 : x ∈ B (p.val + 1) := hB_antitone hk1 hxk
              let q : Fin (m + 1) := ⟨p.val + 1, by omega⟩
              have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp1⟩
              have hle : q ≤ p := Finset.le_max' S q hqS
              have hval : q.val ≤ p.val := Fin.val_le_of_le hle
              simp only [q] at hval
              omega
            · intro hkp
              exact hB_antitone hkp hxp
          have hF_eq : F x = ((p.val + 1 : ℕ) : EReal) := by
            apply le_antisymm
            · apply iSup_le
              intro k
              by_cases hxk : x ∈ B k
              · rw [EReal.indicator_of_mem hxk, mul_one]
                have hkp : k ≤ p.val := (h_iff k).mp hxk
                exact EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr (Nat.succ_le_succ hkp))
              · rw [EReal.indicator_of_notMem hxk, mul_zero]
                exact EReal.coe_nonneg.mpr (by positivity)
            · apply le_iSup_of_le p.val
              rw [EReal.indicator_of_mem hxp, mul_one]
          have h_sum_eq : (∑ k : Fin (m + 1), ((1 : EReal) • EReal.indicator (B k.val)) x) =
              ((p.val + 1 : ℕ) : EReal) := by
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
            have h_ite : ∀ k : Fin (m + 1), EReal.indicator (B k.val) x =
                if k.val ≤ p.val then (1 : EReal) else 0 := by
              intro k
              by_cases hk : k.val ≤ p.val
              · rw [if_pos hk, EReal.indicator_of_mem ((h_iff k.val).mpr hk)]
              · rw [if_neg hk, EReal.indicator_of_notMem (fun h => hk ((h_iff k.val).mp h))]
            simp_rw [h_ite, ← Finset.sum_filter]
            have hcard : (Finset.filter (fun k : Fin (m + 1) => k.val ≤ p.val) Finset.univ).card = p.val + 1 := by
              have hset : Finset.filter (fun k : Fin (m + 1) => k.val ≤ p.val) Finset.univ =
                  Finset.image (fun j : Fin (p.val + 1) => (⟨j.val, by omega⟩ : Fin (m + 1)))
                    (Finset.univ : Finset (Fin (p.val + 1))) := by
                ext ⟨k, hk⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
                constructor
                · intro hkp; exact ⟨⟨k, Nat.lt_succ_of_le hkp⟩, rfl⟩
                · rintro ⟨⟨j, hj⟩, rfl⟩; omega
              rw [hset, Finset.card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)),
                  Finset.card_fin]
            rw [Finset.sum_const, hcard]
            have hsum1 : ∀ n : ℕ, n • (1 : EReal) = (n : EReal) := fun n => by
              induction n with
              | zero => simp
              | succ n ih => rw [succ_nsmul, ih]; push_cast; rfl
            rw [hsum1 (p.val + 1)]
          have hF_le : F x ≤ ((m + 1 : ℕ) : EReal) := by
            rw [hF_eq]
            exact EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr (by omega : p.val + 1 ≤ m + 1))
          simp only [Finset.sum_apply]
          rw [min_eq_left hF_le, hF_eq, h_sum_eq]
        · have h_none : ∀ k : ℕ, x ∉ B k := fun k hxk => hx0 (hB_antitone (Nat.zero_le k) hxk)
          have hF_zero : F x = 0 := by
            apply le_antisymm _ (hF_nn x)
            apply iSup_le
            intro k
            rw [EReal.indicator_of_notMem (h_none k), mul_zero]
          have hsum_zero : (∑ k : Fin (m + 1), ((1 : EReal) • EReal.indicator (B k.val)) x) = 0 := by
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
            refine Finset.sum_eq_zero fun k _ => EReal.indicator_of_notMem (h_none k.val)
          simp only [Finset.sum_apply]
          rw [hF_zero, hsum_zero]
          exact min_eq_left (EReal.coe_nonneg.mpr (Nat.cast_nonneg (m + 1)))
  have hF_trunc_simple : ∀ N : ℕ, UnsignedSimpleFunction (fun x => min (F x) (N : EReal)) := by
    intro N
    exact ⟨N, fun _ => 1, fun k => B k.val, fun k => ⟨hB_meas k.val, zero_le_one⟩, hF_trunc_eq N⟩
  have hF_trunc_integ : ∀ N : ℕ, integ (fun x => min (F x) (N : EReal)) =
      ((∑ k ∈ Finset.range N, (Lebesgue_measure (B k)).toReal : ℝ) : EReal) := by
    intro N
    rw [hsimple _ (hF_trunc_simple N)]
    rw [(hF_trunc_simple N).integral_eq (fun k => hB_meas k.val) (fun _ => zero_le_one) (hF_trunc_eq N)]
    simp_rw [one_mul]
    have hB_coe : ∀ k : ℕ, Lebesgue_measure (B k) = ((Lebesgue_measure (B k)).toReal : EReal) := fun k =>
      (EReal.coe_toReal (hB_fin k).ne
        (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _)))).symm
    have hsum1 : (∑ k : Fin N, Lebesgue_measure (B k.val)) =
        ((∑ k : Fin N, (Lebesgue_measure (B k.val)).toReal : ℝ) : EReal) := by
      rw [Finset.sum_congr rfl (fun k _ => hB_coe k.val)]
      exact (EReal.coe_finset_sum (fun k _ => EReal.toReal_nonneg (Lebesgue_outer_measure.nonneg _))).symm
    rw [hsum1]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun k => (Lebesgue_measure (B k)).toReal) N
  let L_F : ℝ := ∑' k : ℕ, (Lebesgue_measure (B k)).toReal
  have h_sum_tend : Filter.atTop.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (Lebesgue_measure (B k)).toReal)
      (nhds L_F) := hB_sum.hasSum.tendsto_sum_nat
  have hF_lim_coe : Filter.atTop.Tendsto (fun N : ℕ => integ (fun x => min (F x) (N : EReal)))
      (nhds (L_F : EReal)) := by
    have h_eq : (fun N : ℕ => integ (fun x => min (F x) (N : EReal))) =
        (fun N : ℕ => ((∑ k ∈ Finset.range N, (Lebesgue_measure (B k)).toReal : ℝ) : EReal)) :=
      funext hF_trunc_integ
    rw [h_eq, ereal_coe_tendsto_iff]
    exact h_sum_tend
  have hF_integ_eq : integ F = (L_F : EReal) := tendsto_nhds_unique (hvert F hF_meas) hF_lim_coe
  have h_u_fin := unique_finite_on_bounded_supp integ hsimple hadd hu ⟨1, fun x =>
    ereal_abs_le_of_nonneg_le (hu.1 x) (by simpa using hu_le1 x)⟩ hu_supp
  have h_u_c : ∀ N : ℕ, UnsignedMeasurable (u * EReal.indicator (B N)ᶜ) := fun N =>
    UnsignedMeasurable.mul_indicator hu (hB_meas N).complement
  have h_u_in : ∀ N : ℕ, UnsignedMeasurable (u * EReal.indicator (B N)) := fun N =>
    UnsignedMeasurable.mul_indicator hu (hB_meas N)
  have h_u_c_fin : ∀ N : ℕ, integ (u * EReal.indicator (B N)ᶜ) ≠ ⊥ ∧ integ (u * EReal.indicator (B N)ᶜ) ≠ ⊤ := by
    intro N
    apply unique_finite_on_bounded_supp integ hsimple hadd (h_u_c N)
    · refine ⟨1, fun x => ereal_abs_le_of_nonneg_le ((h_u_c N).1 x) ?_⟩
      simp only [Pi.mul_apply]
      by_cases hx : x ∈ (B N)ᶜ
      · rw [EReal.indicator_of_mem hx, mul_one]; simpa using hu_le1 x
      · rw [EReal.indicator_of_notMem hx, mul_zero]; exact zero_le_one
    · have hsub : Support (u * EReal.indicator (B N)ᶜ) ⊆ Support u := by
        intro x hx; contrapose! hx
        simp only [Support, Set.mem_ofPred_eq, not_not] at hx
        simp only [Support, Set.mem_ofPred_eq, not_not, Pi.mul_apply, hx, zero_mul]
      exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub) hu_supp
  have h_u_in_fin : ∀ N : ℕ, integ (u * EReal.indicator (B N)) ≠ ⊥ ∧ integ (u * EReal.indicator (B N)) ≠ ⊤ := by
    intro N
    apply unique_finite_on_bounded_supp integ hsimple hadd (h_u_in N)
    · refine ⟨1, fun x => ereal_abs_le_of_nonneg_le ((h_u_in N).1 x) ?_⟩
      simp only [Pi.mul_apply]
      by_cases hx : x ∈ B N
      · rw [EReal.indicator_of_mem hx, mul_one]; simpa using hu_le1 x
      · rw [EReal.indicator_of_notMem hx, mul_zero]; exact zero_le_one
    · exact lt_of_le_of_lt (Lebesgue_outer_measure.mono (fun x hx => by
        by_contra hnot; apply hx; simp [Pi.mul_apply, EReal.indicator_of_notMem hnot])) (hB_fin N)
  have h_Fu_trunc : ∀ N : ℕ, (fun x => min (F x + u x) ((N + 1 : ℕ) : EReal)) =
      (fun x => min (F x) ((N + 1 : ℕ) : EReal)) + u * EReal.indicator (B N)ᶜ := by
    intro N
    ext x
    simp only [Pi.add_apply, Pi.mul_apply]
    by_cases hxN : x ∈ B N
    · have hF_ge : ((N + 1 : ℕ) : EReal) ≤ F x := by
        apply le_iSup_of_le N
        rw [EReal.indicator_of_mem hxN, mul_one]
      have hFu_ge : ((N + 1 : ℕ) : EReal) ≤ F x + u x :=
        le_trans hF_ge (le_add_of_nonneg_right (hu.1 x))
      rw [min_eq_right hFu_ge, min_eq_right hF_ge, EReal.indicator_of_notMem (Set.notMem_compl_iff.mpr hxN),
          mul_zero, add_zero]
    · have hF_le_N : F x ≤ (N : EReal) := by
        apply iSup_le
        intro k
        by_cases hxk : x ∈ B k
        · have hk_lt : k < N := by
            by_contra hk_ge; push_neg at hk_ge; exact hxN (hB_antitone hk_ge hxk)
          rw [EReal.indicator_of_mem hxk, mul_one]
          exact EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr hk_lt)
        · rw [EReal.indicator_of_notMem hxk, mul_zero]; exact EReal.coe_nonneg.mpr (Nat.cast_nonneg _)
      have hF_le_Np1 : F x ≤ ((N + 1 : ℕ) : EReal) :=
        le_trans hF_le_N (Nat.cast_le.mpr (Nat.le_succ N))
      have hFu_le : F x + u x ≤ ((N + 1 : ℕ) : EReal) := by
        calc F x + u x ≤ (N : EReal) + 1 := add_le_add hF_le_N (hu_le1 x)
          _ = ((N + 1 : ℕ) : EReal) := by push_cast; rfl
      rw [min_eq_left hFu_le, min_eq_left hF_le_Np1,
          EReal.indicator_of_mem (Set.mem_compl hxN), mul_one]
  have hFu_meas : UnsignedMeasurable (F + u) := UnsignedMeasurable.add hF_meas hu
  have hFu_lim : Filter.atTop.Tendsto (fun N : ℕ => integ (fun x => min (F x + u x) ((N + 1 : ℕ) : EReal)))
      (nhds ((L_F + (integ u).toReal : ℝ) : EReal)) := by
    have h1 := (hvert (F + u) hFu_meas).comp (Filter.tendsto_add_atTop_nat 1)
    have h_eq : integ (F + u) = ((L_F + (integ u).toReal : ℝ) : EReal) := by
      conv_lhs => rw [hadd F u hF_meas hu, hF_integ_eq, ← EReal.coe_toReal h_u_fin.2 h_u_fin.1, ← EReal.coe_add]
    rwa [h_eq] at h1
  have h_fin_sum : ∀ N : ℕ,
      integ (fun x => min (F x + u x) ((N + 1 : ℕ) : EReal)) ≠ ⊥ ∧
      integ (fun x => min (F x + u x) ((N + 1 : ℕ) : EReal)) ≠ ⊤ := by
    intro N
    rw [h_Fu_trunc N, hadd _ _ (hF_trunc_simple (N + 1)).unsignedMeasurable (h_u_c N)]
    have hFt := hF_trunc_integ (N + 1)
    change integ (fun x => min (F x) ((N + 1 : ℕ) : EReal)) = _ at hFt
    rw [hFt, ← EReal.coe_toReal (h_u_c_fin N).2 (h_u_c_fin N).1, ← EReal.coe_add]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have h_real_lim := ereal_tendsto_toReal h_fin_sum hFu_lim
  have h_real_eq : ∀ N : ℕ, (integ (fun x => min (F x + u x) ((N + 1 : ℕ) : EReal))).toReal =
      (∑ k ∈ Finset.range (N + 1), (Lebesgue_measure (B k)).toReal) +
      (integ (u * EReal.indicator (B N)ᶜ)).toReal := by
    intro N
    conv_lhs =>
      rw [h_Fu_trunc N, hadd _ _ (hF_trunc_simple (N + 1)).unsignedMeasurable (h_u_c N)]
      rw [hF_trunc_integ (N + 1)]
      rw [← EReal.coe_toReal (h_u_c_fin N).2 (h_u_c_fin N).1, ← EReal.coe_add, EReal.toReal_coe]
  simp_rw [h_real_eq] at h_real_lim
  have h_F_shift : Filter.atTop.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), (Lebesgue_measure (B k)).toReal) (nhds L_F) :=
    h_sum_tend.comp (Filter.tendsto_add_atTop_nat 1)
  have h_uc_lim : Filter.atTop.Tendsto (fun N : ℕ => (integ (u * EReal.indicator (B N)ᶜ)).toReal)
      (nhds (integ u).toReal) := by
    have hsub := h_real_lim.sub h_F_shift
    simp only [add_sub_cancel_left] at hsub
    exact hsub
  have h_u_split : ∀ N : ℕ, u * EReal.indicator (B N)ᶜ + u * EReal.indicator (B N) = u := by
    intro N
    ext x
    simp only [Pi.add_apply, Pi.mul_apply]
    by_cases hx : x ∈ B N
    · rw [EReal.indicator_of_mem hx, EReal.indicator_of_notMem (Set.notMem_compl_iff.mpr hx),
          mul_zero, mul_one, zero_add]
    · rw [EReal.indicator_of_notMem hx, EReal.indicator_of_mem (Set.mem_compl hx),
          mul_one, mul_zero, add_zero]
  have h_in_eq : ∀ N : ℕ, (integ (u * EReal.indicator (B N))).toReal =
      (integ u).toReal - (integ (u * EReal.indicator (B N)ᶜ)).toReal := by
    intro N
    have h := congrArg EReal.toReal (hadd _ _ (h_u_c N) (h_u_in N))
    rw [h_u_split N] at h
    rw [← EReal.coe_toReal (h_u_c_fin N).2 (h_u_c_fin N).1,
        ← EReal.coe_toReal (h_u_in_fin N).2 (h_u_in_fin N).1, ← EReal.coe_add, EReal.toReal_coe] at h
    linarith
  simp_rw [h_in_eq]
  have hsub := Filter.Tendsto.sub (tendsto_const_nhds (x := (integ u).toReal)) h_uc_lim
  rwa [sub_self] at hsub

private lemma unique_series_vanish {d : ℕ} (integ : (EuclideanSpace' d → EReal) → EReal)
    (hsimple : ∀ f (hf : UnsignedSimpleFunction f), integ f = hf.integ)
    (hadd : ∀ f g (hf : UnsignedMeasurable f) (hg : UnsignedMeasurable g), integ (f + g) = integ f + integ g)
    (hvert : ∀ f (hf : UnsignedMeasurable f), Filter.atTop.Tendsto (fun n : ℕ ↦ integ (fun x ↦ min (f x) n)) (nhds (integ f)))
    {E : ℕ → Set (EuclideanSpace' d)} (hE_meas : ∀ k, LebesgueMeasurable (E k))
    (hE_disj : Set.univ.PairwiseDisjoint E)
    (hE_bound : ∀ k, Lebesgue_measure (E k) ≤ (((1 / 4 : ℝ) ^ (k + 1) : ℝ) : EReal))
    {g : ℕ → (EuclideanSpace' d → EReal)} (hg_meas : ∀ k, UnsignedMeasurable (g k))
    (hg_le1 : ∀ k x, g k x ≤ 1)
    (hg_supp : ∀ k x, x ∉ E k → g k x = 0) :
    Filter.atTop.Tendsto (fun k : ℕ => (integ (g k)).toReal) (nhds 0) := by
  classical
  have hE_fin : ∀ k, Lebesgue_measure (E k) < ⊤ := fun k =>
    lt_of_le_of_lt (hE_bound k) (EReal.coe_lt_top _)
  have hE_nb : ∀ k, Lebesgue_measure (E k) ≠ ⊥ := fun k =>
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
  have hE_real_bound : ∀ k, (Lebesgue_measure (E k)).toReal ≤ (1 / 4 : ℝ) ^ (k + 1) := by
    intro k
    have hb := hE_bound k
    rw [← EReal.coe_toReal (hE_fin k).ne (hE_nb k), EReal.coe_le_coe_iff] at hb
    exact hb
  have h_k_le_pow : ∀ k : ℕ, (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [pow_succ']
      push_cast
      linarith
  have h_summable_k : Summable (fun k : ℕ => ((k : ℝ) + 1) * (Lebesgue_measure (E k)).toReal) := by
    apply Summable.of_nonneg_of_le
    · intro k; exact mul_nonneg (by positivity) (EReal.toReal_nonneg (Lebesgue_outer_measure.nonneg _))
    · intro k
      calc ((k : ℝ) + 1) * (Lebesgue_measure (E k)).toReal
          ≤ (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ (k + 1) :=
            mul_le_mul (h_k_le_pow k) (hE_real_bound k)
              (EReal.toReal_nonneg (Lebesgue_outer_measure.nonneg _)) (by positivity)
        _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
            rw [pow_succ, ← mul_assoc, ← mul_pow]
            norm_num; ring
    · exact (summable_geometric_two.mul_left (1 / 4 : ℝ)).congr (fun k => by ring)
  let F : EuclideanSpace' d → EReal :=
    fun x => ⨆ k : ℕ, ((k + 1 : ℕ) : EReal) * EReal.indicator (E k) x
  let H : EuclideanSpace' d → EReal :=
    fun x => ⨆ k : ℕ, g k x
  have hF_nn : Unsigned F := fun x =>
    le_trans (mul_nonneg (EReal.coe_nonneg.mpr (by positivity)) (EReal.indicator_nonneg_pt _ _))
      (le_iSup (fun k : ℕ => ((k + 1 : ℕ) : EReal) * EReal.indicator (E k) x) 0)
  have hH_nn : Unsigned H := fun x =>
    le_trans ((hg_meas 0).1 x) (le_iSup (fun k : ℕ => g k x) 0)
  have hF_meas : UnsignedMeasurable F := by
    apply ((UnsignedMeasurable.TFAE hF_nn).out 1 5).mpr
    intro t
    have heq : {x | F x > t} = ⋃ k : ℕ, {x | ((k + 1 : ℕ) : EReal) * EReal.indicator (E k) x > t} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, F, lt_iSup_iff]
    rw [heq]
    apply LebesgueMeasurable.countable_union
    intro k
    by_cases ht0 : t < 0
    · have hk : {x | ((k + 1 : ℕ) : EReal) * EReal.indicator (E k) x > t} = Set.univ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact lt_of_lt_of_le ht0 (mul_nonneg (EReal.coe_nonneg.mpr (by positivity))
          (EReal.indicator_nonneg_pt _ _))
      rw [hk]; exact IsOpen.measurable isOpen_univ
    · push_neg at ht0
      by_cases hk_le : ((k + 1 : ℕ) : EReal) ≤ t
      · have hk : {x | ((k + 1 : ℕ) : EReal) * EReal.indicator (E k) x > t} = ∅ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          by_cases hx : x ∈ E k
          · rw [EReal.indicator_of_mem hx, mul_one]; exact hk_le
          · rw [EReal.indicator_of_notMem hx, mul_zero]; exact ht0
        rw [hk]; exact LebesgueMeasurable.empty
      · have hk_lt : t < ((k + 1 : ℕ) : EReal) := lt_of_not_ge hk_le
        have hk : {x | ((k + 1 : ℕ) : EReal) * EReal.indicator (E k) x > t} = E k := by
          ext x; simp only [Set.mem_ofPred_eq]
          by_cases hx : x ∈ E k
          · rw [EReal.indicator_of_mem hx, mul_one]; exact ⟨fun _ => hx, fun _ => hk_lt⟩
          · rw [EReal.indicator_of_notMem hx, mul_zero]; exact ⟨fun h => absurd h (not_lt.mpr ht0), fun h => absurd h hx⟩
        rw [hk]; exact hE_meas k
  have hH_meas : UnsignedMeasurable H := by
    apply ((UnsignedMeasurable.TFAE hH_nn).out 1 5).mpr
    intro t
    have heq : {x | H x > t} = ⋃ k : ℕ, {x | g k x > t} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, H, lt_iSup_iff]
    rw [heq]
    apply LebesgueMeasurable.countable_union
    intro k
    have hgk : ∀ t : EReal, LebesgueMeasurable {x | g k x > t} :=
      ((UnsignedMeasurable.TFAE (hg_meas k).1).out 1 5).mp (hg_meas k)
    exact hgk t
  have h_tail_union_bound : ∀ N : ℕ,
      Lebesgue_measure (⋃ m : ℕ, E (m + N)) ≤ (((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (N + 1) : ℝ) : EReal) := by
    intro N
    have h_sum_tail : Summable (fun m : ℕ => (1 / 4 : ℝ) ^ (m + N + 1)) := by
      exact ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
        ((1 / 4 : ℝ) ^ (N + 1))).congr (fun m => by rw [← pow_add]; congr 1; omega)
    have h_tsum_le : ∑' m : ℕ, (Lebesgue_measure (E (m + N))).toReal ≤
        (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (N + 1) := by
      have h_le1 : ∑' m : ℕ, (Lebesgue_measure (E (m + N))).toReal ≤
          ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + N + 1) := by
        apply Summable.tsum_le_tsum (fun m => hE_real_bound (m + N))
        · apply Summable.of_nonneg_of_le (fun m => EReal.toReal_nonneg (Lebesgue_outer_measure.nonneg _))
            (fun m => hE_real_bound (m + N)) h_sum_tail
        · exact h_sum_tail
      have h_geom : ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + N + 1) = (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (N + 1) := by
        have hfact : (fun m : ℕ => (1 / 4 : ℝ) ^ (m + N + 1)) =
            fun m => (1 / 4 : ℝ) ^ (N + 1) * (1 / 4 : ℝ) ^ m := by
          ext m; rw [← pow_add]; congr 1; omega
        rw [hfact, tsum_mul_left, tsum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)]
        ring
      linarith
    have h_u := Lebesgue_outer_measure.union_le (fun m : ℕ => E (m + N))
    have h_tsum_coe : ∑' m : ℕ, Lebesgue_outer_measure (E (m + N)) =
        ((∑' m : ℕ, (Lebesgue_measure (E (m + N))).toReal : ℝ) : EReal) := by
      have h_s : Summable (fun m : ℕ => (Lebesgue_measure (E (m + N))).toReal) :=
        Summable.of_nonneg_of_le (fun m => EReal.toReal_nonneg (Lebesgue_outer_measure.nonneg _))
          (fun m => hE_real_bound (m + N)) h_sum_tail
      have h_rhs : ∑' m : ℕ, (((Lebesgue_measure (E (m + N))).toReal : ℝ) : EReal) =
          ((∑' m : ℕ, (Lebesgue_measure (E (m + N))).toReal : ℝ) : EReal) :=
        (EReal.coe_tsum_of_nonneg (fun m => EReal.toReal_nonneg (Lebesgue_outer_measure.nonneg _)) h_s).symm
      rw [← h_rhs]
      congr 1; ext m
      exact (EReal.coe_toReal (hE_fin _).ne (hE_nb _)).symm
    change Lebesgue_outer_measure (⋃ m : ℕ, E (m + N)) ≤ _
    calc Lebesgue_outer_measure (⋃ m : ℕ, E (m + N))
        ≤ ∑' m : ℕ, Lebesgue_outer_measure (E (m + N)) := h_u
      _ = ((∑' m : ℕ, (Lebesgue_measure (E (m + N))).toReal : ℝ) : EReal) := h_tsum_coe
      _ ≤ (((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (N + 1) : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr h_tsum_le
  have hF_on_Ek : ∀ k x, x ∈ E k → F x = ((k + 1 : ℕ) : EReal) := by
    intro k x hxk
    apply le_antisymm
    · apply iSup_le; intro j
      by_cases hjk : j = k
      · subst hjk; rw [EReal.indicator_of_mem hxk, mul_one]
      · have hnot : x ∉ E j := Set.disjoint_left.mp
          (hE_disj (Set.mem_univ k) (Set.mem_univ j) (Ne.symm hjk)) hxk
        rw [EReal.indicator_of_notMem hnot, mul_zero]
        exact EReal.coe_nonneg.mpr (Nat.cast_nonneg _)
    · apply le_iSup_of_le k
      rw [EReal.indicator_of_mem hxk, mul_one]
  have hF_off : ∀ x, (∀ k, x ∉ E k) → F x = 0 := by
    intro x hnone
    apply le_antisymm _ (hF_nn x)
    apply iSup_le; intro k
    rw [EReal.indicator_of_notMem (hnone k), mul_zero]
  have hH_on_Ek : ∀ k x, x ∈ E k → H x = g k x := by
    intro k x hxk
    apply le_antisymm
    · apply iSup_le; intro j
      by_cases hjk : j = k
      · subst hjk; exact le_rfl
      · have hnot : x ∉ E j := Set.disjoint_left.mp
          (hE_disj (Set.mem_univ k) (Set.mem_univ j) (Ne.symm hjk)) hxk
        rw [hg_supp j x hnot]
        exact (hg_meas k).1 x
    · exact le_iSup_of_le k le_rfl
  have hH_off : ∀ x, (∀ k, x ∉ E k) → H x = 0 := by
    intro x hnone
    apply le_antisymm _ (hH_nn x)
    apply iSup_le; intro k
    rw [hg_supp k x (hnone k)]
  have hF_trunc_eq : ∀ N : ℕ, (fun x => min (F x) ((N + 1 : ℕ) : EReal)) =
      ∑ i : Fin (N + 1),
        (if h : i.val < N then ((i.val + 1 : ℕ) : EReal) else ((N + 1 : ℕ) : EReal)) •
          EReal.indicator (if h : i.val < N then E i.val else ⋃ m : ℕ, E (m + N)) := by
    intro N
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h_cast : ∀ i : Fin N,
        (if h : i.val < N then ((i.val + 1 : ℕ) : EReal) else ((N + 1 : ℕ) : EReal)) *
          EReal.indicator (if h : i.val < N then E i.val else ⋃ m : ℕ, E (m + N)) x =
        ((i.val + 1 : ℕ) : EReal) * EReal.indicator (E i.val) x := by
      intro i; split_ifs <;> first | rfl | exact absurd i.isLt ‹_›
    have h_last :
        (if h : N < N then ((N + 1 : ℕ) : EReal) else ((N + 1 : ℕ) : EReal)) *
          EReal.indicator (if h : N < N then E N else ⋃ m : ℕ, E (m + N)) x =
        ((N + 1 : ℕ) : EReal) * EReal.indicator (⋃ m : ℕ, E (m + N)) x := by
      split_ifs <;> first | rfl | omega
    simp_rw [h_cast, h_last]
    by_cases hex : ∃ k : ℕ, x ∈ E k
    · obtain ⟨k, hxk⟩ := hex
      rw [hF_on_Ek k x hxk]
      by_cases hkN : k < N
      · have h_not_tail : x ∉ ⋃ m : ℕ, E (m + N) := by
          simp only [Set.mem_iUnion, not_exists]
          intro m hxm
          exact Set.disjoint_left.mp
            (hE_disj (Set.mem_univ k) (Set.mem_univ (m + N)) (by omega)) hxk hxm
        rw [EReal.indicator_of_notMem h_not_tail, mul_zero, add_zero]
        let k_fin : Fin N := ⟨k, hkN⟩
        rw [Finset.sum_eq_single k_fin]
        · rw [EReal.indicator_of_mem hxk, mul_one, min_eq_left]
          exact_mod_cast (by omega : k + 1 ≤ N + 1)
        · intro j _ hjk
          have hnot : x ∉ E j.val := Set.disjoint_left.mp
            (hE_disj (Set.mem_univ k) (Set.mem_univ j.val) (fun heq => hjk (Fin.ext heq.symm))) hxk
          rw [EReal.indicator_of_notMem hnot, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ k_fin) hmem
      · have h_in_tail : x ∈ ⋃ m : ℕ, E (m + N) := by
          simp only [Set.mem_iUnion]
          refine ⟨k - N, ?_⟩
          have heq : k - N + N = k := Nat.sub_add_cancel (Nat.not_lt.mp hkN)
          rwa [heq]
        have h_none_lt : ∀ j : Fin N, x ∉ E j.val := fun j hxj =>
          Set.disjoint_left.mp (hE_disj (Set.mem_univ k) (Set.mem_univ j.val) (by omega)) hxk hxj
        have hsum0 : (∑ j : Fin N, ((j.val + 1 : ℕ) : EReal) * EReal.indicator (E j.val) x) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [EReal.indicator_of_notMem (h_none_lt j), mul_zero]
        rw [hsum0, zero_add, EReal.indicator_of_mem h_in_tail, mul_one, min_eq_right]
        exact_mod_cast (by omega : N + 1 ≤ k + 1)
    · push_neg at hex
      rw [hF_off x hex]
      have h_not_tail : x ∉ ⋃ m : ℕ, E (m + N) := by
        simp only [Set.mem_iUnion, not_exists]; intro m; exact hex (m + N)
      have hsum0 : (∑ j : Fin N, ((j.val + 1 : ℕ) : EReal) * EReal.indicator (E j.val) x) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [EReal.indicator_of_notMem (hex j.val), mul_zero]
      rw [hsum0, zero_add, EReal.indicator_of_notMem h_not_tail, mul_zero,
          min_eq_left (show (0 : EReal) ≤ ((N + 1 : ℕ) : EReal) from by exact_mod_cast Nat.zero_le (N + 1))]
  have hF_trunc_simple : ∀ N : ℕ, UnsignedSimpleFunction (fun x => min (F x) ((N + 1 : ℕ) : EReal)) := by
    intro N
    refine ⟨N + 1,
      fun i => if h : i.val < N then ((i.val + 1 : ℕ) : EReal) else ((N + 1 : ℕ) : EReal),
      fun i => if h : i.val < N then E i.val else ⋃ m : ℕ, E (m + N),
      fun i => ⟨?_, ?_⟩, hF_trunc_eq N⟩
    · dsimp only; split_ifs
      · exact hE_meas _
      · exact LebesgueMeasurable.countable_union fun m => hE_meas (m + N)
    · dsimp only; split_ifs <;> exact EReal.coe_nonneg.mpr (by positivity)
  have hF_trunc_integ : ∀ N : ℕ, integ (fun x => min (F x) ((N + 1 : ℕ) : EReal)) =
      ((∑ k ∈ Finset.range N, (k + 1 : ℝ) * (Lebesgue_measure (E k)).toReal +
        ((N + 1 : ℝ) * (Lebesgue_measure (⋃ m : ℕ, E (m + N))).toReal) : ℝ) : EReal) := by
    intro N
    rw [hsimple _ (hF_trunc_simple N)]
    let cN : Fin (N + 1) → EReal :=
      fun i => if h : i.val < N then ((i.val + 1 : ℕ) : EReal) else ((N + 1 : ℕ) : EReal)
    let EN : Fin (N + 1) → Set (EuclideanSpace' d) :=
      fun i => if h : i.val < N then E i.val else ⋃ m : ℕ, E (m + N)
    rw [(hF_trunc_simple N).integral_eq (fun i => by
        dsimp [EN]; split_ifs
        · exact hE_meas _
        · exact LebesgueMeasurable.countable_union fun m => hE_meas (m + N))
      (fun i => by dsimp [cN]; split_ifs <;> exact EReal.coe_nonneg.mpr (by positivity))
      (hF_trunc_eq N)]
    rw [Fin.sum_univ_castSucc]
    have h_term : ∀ i : Fin N,
        (if h : i.castSucc.val < N then ((i.castSucc.val + 1 : ℕ) : EReal) else ((N + 1 : ℕ) : EReal)) *
          Lebesgue_measure (if h : i.castSucc.val < N then E i.castSucc.val else ⋃ m : ℕ, E (m + N)) =
        ((i.val + 1 : ℕ) : EReal) * Lebesgue_measure (E i.val) := by
      intro i
      dsimp only [Fin.val_castSucc]
      split_ifs <;> first | rfl | exact absurd i.isLt ‹_›
    have h_last_c : (if h : (Fin.last N).val < N then (((Fin.last N).val + 1 : ℕ) : EReal) else ((N + 1 : ℕ) : EReal)) =
        ((N + 1 : ℕ) : EReal) := by
      split_ifs with h; simp at h; rfl
    have h_last_E : (if h : (Fin.last N).val < N then E (Fin.last N).val else ⋃ m : ℕ, E (m + N)) =
        ⋃ m : ℕ, E (m + N) := by
      split_ifs with h; simp at h; rfl
    simp_rw [h_term, h_last_c, h_last_E]
    have h_tail_fin : Lebesgue_measure (⋃ m : ℕ, E (m + N)) < ⊤ :=
      lt_of_le_of_lt (h_tail_union_bound N) (EReal.coe_lt_top _)
    have h_tail_nb : Lebesgue_measure (⋃ m : ℕ, E (m + N)) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
    have h_sum_real : (∑ i : Fin N, ((i.val + 1 : ℕ) : EReal) * Lebesgue_measure (E i.val)) =
        ((∑ i : Fin N, (i.val + 1 : ℝ) * (Lebesgue_measure (E i.val)).toReal : ℝ) : EReal) := by
      have hterm : ∀ i : Fin N, ((i.val + 1 : ℕ) : EReal) * Lebesgue_measure (E i.val) =
          (((i.val + 1 : ℝ) * (Lebesgue_measure (E i.val)).toReal : ℝ) : EReal) := by
        intro i
        have hi_coe : ((i.val + 1 : ℕ) : EReal) = ((i.val + 1 : ℝ) : EReal) := by push_cast; rfl
        conv_lhs => rw [hi_coe, ← EReal.coe_toReal (hE_fin _).ne (hE_nb _)]
        rw [← EReal.coe_mul]
      simp_rw [hterm]
      exact (EReal.coe_finset_sum fun i _ =>
        mul_nonneg (by positivity) (EReal.toReal_nonneg (Lebesgue_outer_measure.nonneg _))).symm
    conv_lhs =>
      rw [h_sum_real]
      arg 2; arg 2; rw [← EReal.coe_toReal h_tail_fin.ne h_tail_nb]
    have hN1_coe : ((N + 1 : ℕ) : EReal) = ((N + 1 : ℝ) : EReal) := by push_cast; rfl
    rw [hN1_coe, ← EReal.coe_mul, ← EReal.coe_add]
    have h_rng : ∑ i : Fin N, ((i.val : ℝ) + 1) * (Lebesgue_measure (E i.val)).toReal =
        ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * (Lebesgue_measure (E k)).toReal :=
      Fin.sum_univ_eq_sum_range (fun k => ((k : ℝ) + 1) * (Lebesgue_measure (E k)).toReal) N
    congr 1
    push_cast
    rw [h_rng]
  have h_tail_real_tend : Filter.atTop.Tendsto
      (fun N : ℕ => (N + 1 : ℝ) * (Lebesgue_measure (⋃ m : ℕ, E (m + N))).toReal) (nhds 0) := by
    have h_dom : Filter.atTop.Tendsto (fun N : ℕ => (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ N) (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 3 : ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_dom
    · intro N; exact mul_nonneg (by positivity) (EReal.toReal_nonneg (Lebesgue_outer_measure.nonneg _))
    · intro N
      have hb := h_tail_union_bound N
      have h_fin : Lebesgue_measure (⋃ m : ℕ, E (m + N)) < ⊤ :=
        lt_of_le_of_lt hb (EReal.coe_lt_top _)
      have h_nb : Lebesgue_measure (⋃ m : ℕ, E (m + N)) ≠ ⊥ :=
        ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
      rw [← EReal.coe_toReal h_fin.ne h_nb, EReal.coe_le_coe_iff] at hb
      calc (N + 1 : ℝ) * (Lebesgue_measure (⋃ m : ℕ, E (m + N))).toReal
          ≤ (2 : ℝ) ^ N * ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (N + 1)) :=
            mul_le_mul (h_k_le_pow N) hb
              (EReal.toReal_nonneg (Lebesgue_outer_measure.nonneg _)) (by positivity)
        _ = (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ N := by
            calc (2 : ℝ) ^ N * ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (N + 1))
                = ((4 / 3 : ℝ) * (1 / 4 : ℝ)) * ((2 : ℝ) ^ N * (1 / 4 : ℝ) ^ N) := by
                    rw [pow_succ]; ring
              _ = ((4 / 3 : ℝ) * (1 / 4 : ℝ)) * ((2 : ℝ) * (1 / 4 : ℝ)) ^ N := by rw [← mul_pow]
              _ = (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ N := by norm_num
  let L_F : ℝ := ∑' k : ℕ, (k + 1 : ℝ) * (Lebesgue_measure (E k)).toReal
  have hF_real_tend : Filter.atTop.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, (k + 1 : ℝ) * (Lebesgue_measure (E k)).toReal +
        (N + 1 : ℝ) * (Lebesgue_measure (⋃ m : ℕ, E (m + N))).toReal) (nhds L_F) := by
    simpa using h_summable_k.hasSum.tendsto_sum_nat.add h_tail_real_tend
  have hF_lim_coe : Filter.atTop.Tendsto (fun N : ℕ => integ (fun x => min (F x) ((N + 1 : ℕ) : EReal)))
      (nhds (L_F : EReal)) := by
    have h_eq : (fun N : ℕ => integ (fun x => min (F x) ((N + 1 : ℕ) : EReal))) =
        (fun N : ℕ => ((∑ k ∈ Finset.range N, (k + 1 : ℝ) * (Lebesgue_measure (E k)).toReal +
          (N + 1 : ℝ) * (Lebesgue_measure (⋃ m : ℕ, E (m + N))).toReal : ℝ) : EReal)) :=
      funext hF_trunc_integ
    rw [h_eq, ereal_coe_tendsto_iff]
    exact hF_real_tend
  have hF_integ_eq : integ F = (L_F : EReal) :=
    tendsto_nhds_unique ((hvert F hF_meas).comp (Filter.tendsto_add_atTop_nat 1)) hF_lim_coe
  have hH_bound : EReal.BoundedFunction H := ⟨1, fun x => by
    apply ereal_abs_le_of_nonneg_le (hH_nn x)
    apply iSup_le; intro k; simpa using hg_le1 k x⟩
  have hH_supp : FiniteMeasureSupport H := by
    have hsub : Support H ⊆ ⋃ k : ℕ, E k := by
      intro x hx
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists] at hnot
      exact hx (hH_off x hnot)
    exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub)
      (lt_of_le_of_lt (h_tail_union_bound 0) (EReal.coe_lt_top _))
  have hH_fin := unique_finite_on_bounded_supp integ hsimple hadd hH_meas hH_bound hH_supp
  have hg_fin : ∀ k, integ (g k) ≠ ⊥ ∧ integ (g k) ≠ ⊤ := fun k =>
    unique_finite_on_bounded_supp integ hsimple hadd (hg_meas k)
      ⟨1, fun x => ereal_abs_le_of_nonneg_le ((hg_meas k).1 x) (by simpa using hg_le1 k x)⟩
      (lt_of_le_of_lt (Lebesgue_outer_measure.mono fun x hx => by
        by_contra hnot; exact hx (hg_supp k x hnot)) (hE_fin k))
  have h_sum_meas : ∀ N : ℕ, UnsignedMeasurable (∑ k : Fin N, g k) := by
    intro N
    induction N with
    | zero => simpa using UnsignedSimpleFunction.zero_fn.unsignedMeasurable
    | succ N ih =>
      rw [Fin.sum_univ_castSucc]
      exact UnsignedMeasurable.add ih (hg_meas _)
  have h_FH_trunc : ∀ N : ℕ, (fun x => min (F x + H x) ((N + 1 : ℕ) : EReal)) =
      (fun x => min (F x) ((N + 1 : ℕ) : EReal)) + (∑ k : Fin N, g k) := by
    intro N
    ext x
    simp only [Pi.add_apply, Finset.sum_apply]
    by_cases hex : ∃ k : ℕ, x ∈ E k
    · obtain ⟨k, hxk⟩ := hex
      rw [hF_on_Ek k x hxk, hH_on_Ek k x hxk]
      by_cases hkN : k < N
      · let k_fin : Fin N := ⟨k, hkN⟩
        have h_sum_eq : (∑ j : Fin N, g j.val x) = g k x := by
          rw [Finset.sum_eq_single k_fin]
          · intro j _ hjk
            have hnot : x ∉ E j.val := Set.disjoint_left.mp
              (hE_disj (Set.mem_univ k) (Set.mem_univ j.val) (fun heq => hjk (Fin.ext heq.symm))) hxk
            exact hg_supp j.val x hnot
          · intro hmem; exact absurd (Finset.mem_univ k_fin) hmem
        have hF_le : ((k + 1 : ℕ) : EReal) ≤ ((N + 1 : ℕ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by exact_mod_cast (by omega : k + 1 ≤ N + 1))
        have hFH_le : ((k + 1 : ℕ) : EReal) + g k x ≤ ((N + 1 : ℕ) : EReal) := by
          calc ((k + 1 : ℕ) : EReal) + g k x ≤ ((k + 1 : ℕ) : EReal) + 1 := add_le_add le_rfl (hg_le1 k x)
            _ ≤ ((N + 1 : ℕ) : EReal) := by
                have h12 : ((k + 1 : ℕ) : EReal) + 1 = ((k + 2 : ℕ) : EReal) := by
                  norm_cast
                rw [h12]
                exact EReal.coe_le_coe_iff.mpr (by exact_mod_cast (by omega : k + 2 ≤ N + 1))
        rw [h_sum_eq, min_eq_left hFH_le, min_eq_left hF_le]
      · have h_none : ∀ j : Fin N, x ∉ E j.val := fun j hxj =>
          Set.disjoint_left.mp (hE_disj (Set.mem_univ k) (Set.mem_univ j.val) (by omega)) hxk hxj
        have hsum0 : (∑ j : Fin N, g j.val x) = 0 :=
          Finset.sum_eq_zero fun j _ => hg_supp j.val x (h_none j)
        have hF_ge : ((N + 1 : ℕ) : EReal) ≤ ((k + 1 : ℕ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by exact_mod_cast (by omega : N + 1 ≤ k + 1))
        have hFH_ge : ((N + 1 : ℕ) : EReal) ≤ ((k + 1 : ℕ) : EReal) + g k x :=
          le_trans hF_ge (le_add_of_nonneg_right ((hg_meas k).1 x))
        rw [hsum0, add_zero, min_eq_right hFH_ge, min_eq_right hF_ge]
    · push_neg at hex
      rw [hF_off x hex, hH_off x hex]
      have hsum0 : (∑ j : Fin N, g j.val x) = 0 :=
        Finset.sum_eq_zero fun j _ => hg_supp j.val x (hex j.val)
      have h0le : (0 : EReal) ≤ ((N + 1 : ℕ) : EReal) :=
        EReal.coe_nonneg.mpr (Nat.cast_nonneg _)
      rw [hsum0, zero_add, add_zero, min_eq_left h0le]
  have h_integ_sum : ∀ N : ℕ, integ (∑ k : Fin N, g k) =
      ((∑ k ∈ Finset.range N, (integ (g k)).toReal : ℝ) : EReal) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, EReal.coe_zero]
      have h0 : (∑ k : Fin 0, g k) = 0 := by ext x; simp
      rw [h0, hsimple _ UnsignedSimpleFunction.zero_fn, UnsignedSimpleFunction.zero_integ]
    | succ N ih =>
      have h_eq : (∑ k : Fin (N + 1), g k) = (∑ k : Fin N, g k.castSucc) + g (Fin.last N) := by
        ext x; simp only [Finset.sum_apply, Pi.add_apply]; rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.val_last] at h_eq
      rw [h_eq, hadd _ _ (h_sum_meas N) (hg_meas N), ih, ← EReal.coe_toReal (hg_fin N).2 (hg_fin N).1,
          ← EReal.coe_add, Finset.sum_range_succ]
  have h_FH_lim : Filter.atTop.Tendsto (fun N : ℕ => integ (fun x => min (F x + H x) ((N + 1 : ℕ) : EReal)))
      (nhds ((L_F + (integ H).toReal : ℝ) : EReal)) := by
    have h1 := (hvert (F + H) (UnsignedMeasurable.add hF_meas hH_meas)).comp (Filter.tendsto_add_atTop_nat 1)
    have h_eq : integ (F + H) = ((L_F + (integ H).toReal : ℝ) : EReal) := by
      rw [hadd F H hF_meas hH_meas, hF_integ_eq]
      conv_lhs => arg 2; rw [← EReal.coe_toReal hH_fin.2 hH_fin.1]
      rw [EReal.coe_add]
    rwa [h_eq] at h1
  have h_fin_FH : ∀ N : ℕ,
      integ (fun x => min (F x + H x) ((N + 1 : ℕ) : EReal)) ≠ ⊥ ∧
      integ (fun x => min (F x + H x) ((N + 1 : ℕ) : EReal)) ≠ ⊤ := by
    intro N
    rw [h_FH_trunc N, hadd _ _ (hF_trunc_simple N).unsignedMeasurable (h_sum_meas N),
        hF_trunc_integ N, h_integ_sum N, ← EReal.coe_add]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have h_real_FH := ereal_tendsto_toReal h_fin_FH h_FH_lim
  have h_real_FH_eq : ∀ N : ℕ, (integ (fun x => min (F x + H x) ((N + 1 : ℕ) : EReal))).toReal =
      (∑ k ∈ Finset.range N, (k + 1 : ℝ) * (Lebesgue_measure (E k)).toReal +
        (N + 1 : ℝ) * (Lebesgue_measure (⋃ m : ℕ, E (m + N))).toReal) +
      ∑ k ∈ Finset.range N, (integ (g k)).toReal := by
    intro N
    rw [h_FH_trunc N, hadd _ _ (hF_trunc_simple N).unsignedMeasurable (h_sum_meas N),
        hF_trunc_integ N, h_integ_sum N, ← EReal.coe_add, EReal.toReal_coe]
  simp_rw [h_real_FH_eq] at h_real_FH
  have h_g_sum_tend : Filter.atTop.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, (integ (g k)).toReal) (nhds (integ H).toReal) := by
    have hsub := h_real_FH.sub hF_real_tend
    simp only [add_sub_cancel_left] at hsub
    exact hsub
  have h_g_shift : Filter.atTop.Tendsto
      (fun k : ℕ => ∑ j ∈ Finset.range (k + 1), (integ (g j)).toReal) (nhds (integ H).toReal) :=
    h_g_sum_tend.comp (Filter.tendsto_add_atTop_nat 1)
  have h_zero := h_g_shift.sub h_g_sum_tend
  simp only [sub_self] at h_zero
  exact h_zero.congr fun k => by rw [Finset.sum_range_succ]; ring

/-- Exercise 1.3.14 (Uniqueness) -/
theorem UnsignedLebesgueIntegral.unique {d:ℕ} (integ: (EuclideanSpace' d → EReal) → EReal)
  (hsimple : ∀ f (hf: UnsignedSimpleFunction f), integ f = hf.integ)
  (hadd: ∀ f g (hf: UnsignedMeasurable f) (hg: UnsignedMeasurable g), integ (f + g) = integ f + integ g)
  (hvert: ∀ f (hf: UnsignedMeasurable f), Filter.atTop.Tendsto (fun n:ℕ ↦ integ (fun x ↦ min (f x) n)) (nhds (integ f)))
  (hhoriz: ∀ f (hf: UnsignedMeasurable f), Filter.atTop.Tendsto (fun n:ℕ ↦ integ (f * Real.toEReal ∘ (Metric.ball 0 n).indicator')) (nhds (integ f)))
  : ∀ f, UnsignedMeasurable f → integ f = UnsignedLebesgueIntegral f := by
  -- [Exercise solution]
  classical
  have h_bounded_supp : ∀ (u : EuclideanSpace' d → EReal) (hu : UnsignedMeasurable u)
      (hbound : EReal.BoundedFunction u) (hsupp : FiniteMeasureSupport u),
      integ u = LowerUnsignedLebesgueIntegral u := by
    by_cases hd0 : d = 0
    · subst hd0
      intro u hu hbound _
      obtain ⟨M, hM⟩ := hbound
      let x0 : EuclideanSpace' 0 := 0
      have hx_eq : ∀ x : EuclideanSpace' 0, x = x0 := fun x => PiLp.ext fun i => Fin.elim0 i
      have hu_eq : u = ∑ _ : Fin 1, (u x0) • EReal.indicator (Set.univ : Set (EuclideanSpace' 0)) := by
        ext x
        rw [hx_eq x]
        simp [EReal.indicator_of_mem]
      have hu_simple : UnsignedSimpleFunction u :=
        ⟨1, fun _ => u x0, fun _ => Set.univ, fun _ => ⟨IsOpen.measurable isOpen_univ, hu.1 x0⟩, hu_eq⟩
      rw [hsimple u hu_simple, LowerUnsignedLebesgueIntegral.eq_simpleIntegral hu_simple]
    have hd : 0 < d := Nat.pos_of_ne_zero hd0
    let Φ : (EuclideanSpace' d → EReal) → ℝ :=
      fun w => (integ w).toReal - (LowerUnsignedLebesgueIntegral w).toReal
    have h_lower_fin : ∀ {w : EuclideanSpace' d → EReal} (hw : UnsignedMeasurable w)
        (hb : EReal.BoundedFunction w) (hs : FiniteMeasureSupport w),
        LowerUnsignedLebesgueIntegral w ≠ ⊥ ∧ LowerUnsignedLebesgueIntegral w ≠ ⊤ := by
      intro w hw hb hs
      have hnn : 0 ≤ LowerUnsignedLebesgueIntegral w := LowerUnsignedLebesgueIntegral.nonneg hw.1
      have hnb : LowerUnsignedLebesgueIntegral w ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hnn)
      obtain ⟨M, hM⟩ := hb
      let S := Support w
      have h_w_gt : ∀ t : EReal, LebesgueMeasurable {x | w x > t} :=
        ((UnsignedMeasurable.TFAE hw.1).out 1 5).mp hw
      have hS_meas : LebesgueMeasurable S := by
        have heq : S = {x | w x > 0} := by
          ext x; simp only [S, Support, Set.mem_ofPred_eq, ne_eq]
          exact ⟨fun hne => lt_of_le_of_ne (hw.1 x) (Ne.symm hne), fun hgt => ne_of_gt hgt⟩
        rw [heq]; exact h_w_gt 0
      let top_s := ((M : ℝ) : EReal) • EReal.indicator S
      have htop_simple : UnsignedSimpleFunction top_s :=
        (UnsignedSimpleFunction.indicator hS_meas).smul (EReal.coe_nonneg.mpr M.coe_nonneg)
      have hw_le_top : ∀ x, w x ≤ top_s x := by
        intro x
        simp only [top_s, Pi.smul_apply, smul_eq_mul]
        by_cases hxS : x ∈ S
        · rw [EReal.indicator_of_mem hxS, mul_one]; exact le_coe_of_ereal_abs_le (hw.1 x) (hM x)
        · rw [EReal.indicator_of_notMem hxS, mul_zero]
          have : w x = 0 := by by_contra hne; exact hxS hne
          rw [this]
      have hle := LowerUnsignedLebesgueIntegral.mono hw htop_simple.unsignedMeasurable (AlmostAlways.ofAlways hw_le_top)
      rw [LowerUnsignedLebesgueIntegral.eq_simpleIntegral htop_simple] at hle
      have htop_ntop : htop_simple.integ ≠ ⊤ := by
        have heq : top_s = ∑ _ : Fin 1, ((M : ℝ) : EReal) • EReal.indicator S := by ext x; simp [top_s]
        rw [htop_simple.integral_eq (fun _ : Fin 1 => hS_meas)
          (fun _ : Fin 1 => EReal.coe_nonneg.mpr M.coe_nonneg) heq]
        simp only [Fin.sum_univ_one]
        have hS_nb : Lebesgue_measure S ≠ ⊥ :=
          ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
        rw [← EReal.coe_toReal hs.ne hS_nb, ← EReal.coe_mul]
        exact EReal.coe_ne_top _
      have hntop : LowerUnsignedLebesgueIntegral w ≠ ⊤ := fun ht => by
        rw [ht, top_le_iff] at hle
        exact htop_ntop hle
      exact ⟨hnb, hntop⟩
    have hΦ_add : ∀ {w₁ w₂ : EuclideanSpace' d → EReal}
        (hw₁ : UnsignedMeasurable w₁) (hb₁ : EReal.BoundedFunction w₁) (hs₁ : FiniteMeasureSupport w₁)
        (hw₂ : UnsignedMeasurable w₂) (hb₂ : EReal.BoundedFunction w₂) (hs₂ : FiniteMeasureSupport w₂),
        Φ (w₁ + w₂) = Φ w₁ + Φ w₂ := by
      intro w₁ w₂ hw₁ hb₁ hs₁ hw₂ hb₂ hs₂
      have hw12 : UnsignedMeasurable (w₁ + w₂) := UnsignedMeasurable.add hw₁ hw₂
      obtain ⟨M₁, hM₁⟩ := hb₁
      obtain ⟨M₂, hM₂⟩ := hb₂
      have hb12 : EReal.BoundedFunction (w₁ + w₂) := by
        refine ⟨M₁ + M₂, fun x => ereal_abs_le_of_nonneg_le (hw12.1 x) ?_⟩
        have h1 := le_coe_of_ereal_abs_le (hw₁.1 x) (hM₁ x)
        have h2 := le_coe_of_ereal_abs_le (hw₂.1 x) (hM₂ x)
        have hsum : (((M₁ : ℝ) : EReal) + ((M₂ : ℝ) : EReal)) = (((↑(M₁ + M₂) : ℝ) : EReal)) := by
          push_cast; rfl
        exact le_trans (add_le_add h1 h2) (by exact_mod_cast hsum.le)
      have hs12 : FiniteMeasureSupport (w₁ + w₂) := by
        have hsub : Support (w₁ + w₂) ⊆ Support w₁ ∪ Support w₂ := by
          intro x hx
          by_contra hnot
          simp only [Set.mem_union, Support, Set.mem_ofPred_eq, not_or, not_not] at hnot
          apply hx
          simp [Pi.add_apply, hnot.1, hnot.2]
        exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub)
          (lt_of_le_of_lt (outer_measure_union_le _ _) (EReal.add_lt_top hs₁.ne hs₂.ne))
      have hi1 := unique_finite_on_bounded_supp integ hsimple hadd hw₁ ⟨M₁, hM₁⟩ hs₁
      have hi2 := unique_finite_on_bounded_supp integ hsimple hadd hw₂ ⟨M₂, hM₂⟩ hs₂
      have hl1 := h_lower_fin hw₁ ⟨M₁, hM₁⟩ hs₁
      have hl2 := h_lower_fin hw₂ ⟨M₂, hM₂⟩ hs₂
      have h_i_add : (integ (w₁ + w₂)).toReal = (integ w₁).toReal + (integ w₂).toReal := by
        have h := congrArg EReal.toReal (hadd w₁ w₂ hw₁ hw₂)
        rw [← EReal.coe_toReal hi1.2 hi1.1, ← EReal.coe_toReal hi2.2 hi2.1, ← EReal.coe_add,
            EReal.toReal_coe] at h
        exact h
      have h_l_add : (LowerUnsignedLebesgueIntegral (w₁ + w₂)).toReal =
          (LowerUnsignedLebesgueIntegral w₁).toReal + (LowerUnsignedLebesgueIntegral w₂).toReal := by
        have h := congrArg EReal.toReal (LowerUnsignedLebesgueIntegral.add_of_finiteSupport
          hw₁ hw₂ hw12 hs₁ hs₂)
        rw [← EReal.coe_toReal hl1.2 hl1.1, ← EReal.coe_toReal hl2.2 hl2.1, ← EReal.coe_add,
            EReal.toReal_coe] at h
        exact h
      dsimp only [Φ]
      rw [h_i_add, h_l_add]
      ring
    have hΦ_simple : ∀ {s : EuclideanSpace' d → EReal} (hs : UnsignedSimpleFunction s), Φ s = 0 := by
      intro s hs
      dsimp only [Φ]
      rw [hsimple s hs, LowerUnsignedLebesgueIntegral.eq_simpleIntegral hs, sub_self]
    have hΦ_nsmul : ∀ (K : ℕ) {w : EuclideanSpace' d → EReal}
        (hw : UnsignedMeasurable w) (hb : EReal.BoundedFunction w) (hs : FiniteMeasureSupport w),
        Φ ((K : EReal) • w) = (K : ℝ) * Φ w := by
      intro K w hw hb hs
      induction K with
      | zero =>
        have h0 : ((0 : ℕ) : EReal) • w = 0 := by ext x; simp
        rw [h0, hΦ_simple UnsignedSimpleFunction.zero_fn]
        simp
      | succ K ih =>
        have hwK : UnsignedMeasurable ((K : EReal) • w) := by
          have : ((K : EReal) • w) = fun x => ((K : ℝ) : EReal) * w x := by
            ext x; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; rfl
          rw [this]
          exact UnsignedMeasurable.const_mul (Nat.cast_nonneg K) hw
        obtain ⟨M, hM⟩ := hb
        have hbK : EReal.BoundedFunction ((K : EReal) • w) := by
          refine ⟨(K : NNReal) * M, fun x => ereal_abs_le_of_nonneg_le (hwK.1 x) ?_⟩
          have hle := le_coe_of_ereal_abs_le (hw.1 x) (hM x)
          calc ((K : EReal) • w) x = ((K : ℝ) : EReal) * w x := by
                simp only [Pi.smul_apply, smul_eq_mul]; push_cast; rfl
            _ ≤ ((K : ℝ) : EReal) * ((M : ℝ) : EReal) :=
              mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr (Nat.cast_nonneg K))
            _ = (((K : NNReal) * M : NNReal) : ℝ) := by rw [← EReal.coe_mul]; push_cast; rfl
        have hsK : FiniteMeasureSupport ((K : EReal) • w) := by
          have hsub : Support ((K : EReal) • w) ⊆ Support w := by
            intro x hx; contrapose! hx
            simp only [Support, Set.mem_ofPred_eq, not_not] at hx ⊢
            simp [Pi.smul_apply, smul_eq_mul, hx]
          exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub) hs
        have hsucc : (((K + 1 : ℕ) : EReal) • w) = (K : EReal) • w + w := by
          ext x
          simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
          have hw_top : w x ≠ ⊤ := (lt_of_le_of_lt (le_coe_of_ereal_abs_le (hw.1 x) (hM x)) (EReal.coe_lt_top _)).ne
          have hw_nb : w x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hw.1 x))
          rw [← EReal.coe_toReal hw_top hw_nb]
          have hK_coe : ((K + 1 : ℕ) : EReal) = ((K + 1 : ℝ) : EReal) := by push_cast; rfl
          have hK_coe' : ((K : ℕ) : EReal) = ((K : ℝ) : EReal) := by push_cast; rfl
          rw [hK_coe, hK_coe', ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
          congr 1; ring
        rw [hsucc, hΦ_add hwK hbK hsK hw ⟨M, hM⟩ hs, ih]
        push_cast; ring
    have hΦ_zero_of_le1 : ∀ {u : EuclideanSpace' d → EReal}
        (hu : UnsignedMeasurable u) (hu_le1 : ∀ x, u x ≤ 1) (hu_supp : FiniteMeasureSupport u),
        Φ u = 0 := by
      intro u hu hu_le1 hu_supp
      by_contra h_ne
      let S₀ := Support u
      have hu_gt : ∀ t : EReal, LebesgueMeasurable {x | u x > t} :=
        ((UnsignedMeasurable.TFAE hu.1).out 1 5).mp hu
      have hS₀_meas : LebesgueMeasurable S₀ := by
        have heq : S₀ = {x | u x > 0} := by
          ext x; simp only [S₀, Support, Set.mem_ofPred_eq, ne_eq]
          exact ⟨fun hne => lt_of_le_of_ne (hu.1 x) (Ne.symm hne), fun hgt => ne_of_gt hgt⟩
        rw [heq]; exact hu_gt 0
      have hS₀_fin : Lebesgue_measure S₀ < ⊤ := hu_supp
      have hΦ_null : ∀ (S : Set (EuclideanSpace' d)),
          LebesgueMeasurable S → Lebesgue_measure S = 0 → Φ (u * EReal.indicator S) = 0 := by
        intro S hS_meas hm0
        let F_inf : EuclideanSpace' d → EReal := fun x => if x ∈ S then ⊤ else 0
        have hFinf_nn : Unsigned F_inf := fun x => by dsimp [F_inf]; split_ifs <;> simp
        have hFinf_meas : UnsignedMeasurable F_inf := by
          apply ((UnsignedMeasurable.TFAE hFinf_nn).out 1 5).mpr
          intro t
          by_cases ht0 : t < 0
          · have heq : {x | F_inf x > t} = Set.univ := by
              ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
              exact lt_of_lt_of_le ht0 (hFinf_nn x)
            rw [heq]; exact IsOpen.measurable isOpen_univ
          · push_neg at ht0
            by_cases htop : t = ⊤
            · have heq : {x | F_inf x > t} = ∅ := by
                ext x; simp [htop, Set.mem_ofPred_eq]
              rw [heq]; exact LebesgueMeasurable.empty
            · have hlt_top : t < ⊤ := lt_top_iff_ne_top.mpr htop
              have heq : {x | F_inf x > t} = S := by
                ext x; simp only [Set.mem_ofPred_eq, F_inf]
                split_ifs with hx
                · exact ⟨fun _ => hx, fun _ => hlt_top⟩
                · exact ⟨fun h => absurd h (not_lt.mpr ht0), fun h => absurd h hx⟩
              rw [heq]; exact hS_meas
        have hFinf_trunc : ∀ n : ℕ, (fun x => min (F_inf x) (n : EReal)) =
            ∑ _ : Fin 1, (n : EReal) • EReal.indicator S := by
          intro n; ext x
          simp only [Finset.sum_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, F_inf]
          split_ifs with hx
          · rw [EReal.indicator_of_mem hx, mul_one, min_eq_right le_top]
          · rw [EReal.indicator_of_notMem hx, mul_zero,
                min_eq_left (show (0 : EReal) ≤ (n : EReal) from by exact_mod_cast Nat.zero_le n)]
        have hFinf_integ : integ F_inf = 0 := by
          have hconv : Filter.atTop.Tendsto (fun n : ℕ => integ (fun x => min (F_inf x) (n : EReal)))
              (nhds 0) := by
            have h0 : ∀ n : ℕ, integ (fun x => min (F_inf x) (n : EReal)) = 0 := by
              intro n
              let sn := fun x => min (F_inf x) (n : EReal)
              have hsn : UnsignedSimpleFunction sn := ⟨1, fun _ => (n : EReal), fun _ => S,
                fun _ => ⟨hS_meas, EReal.coe_nonneg.mpr (Nat.cast_nonneg n)⟩, hFinf_trunc n⟩
              rw [hsimple sn hsn, hsn.integral_eq (fun _ : Fin 1 => hS_meas)
                (fun _ : Fin 1 => EReal.coe_nonneg.mpr (Nat.cast_nonneg n)) (hFinf_trunc n)]
              simp [hm0]
            simp_rw [h0]
            exact tendsto_const_nhds
          exact tendsto_nhds_unique (hvert F_inf hFinf_meas) hconv
        have h_add_inf : F_inf + u * EReal.indicator S = F_inf := by
          ext x; simp only [Pi.add_apply, Pi.mul_apply, F_inf]
          by_cases hx : x ∈ S
          · rw [if_pos hx, EReal.indicator_of_mem hx, mul_one]
            exact EReal.top_add_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hu.1 x)))
          · rw [if_neg hx, EReal.indicator_of_notMem hx, mul_zero, add_zero]
        have h_ind_eq_S : EReal.indicator S = Real.toEReal ∘ S.indicator' := by
          ext x; by_cases hx : x ∈ S <;> simp [EReal.indicator_of_mem, EReal.indicator_of_notMem, hx]
        have h_uS_meas : UnsignedMeasurable (u * EReal.indicator S) :=
          h_ind_eq_S ▸ UnsignedMeasurable.mul_indicator hu hS_meas
        have h_uS_zero : integ (u * EReal.indicator S) = 0 := by
          have h := hadd F_inf (u * EReal.indicator S) hFinf_meas h_uS_meas
          rw [h_add_inf, hFinf_integ, zero_add] at h
          exact h.symm
        have h_lower_zero : LowerUnsignedLebesgueIntegral (u * EReal.indicator S) = 0 := by
          have h_ae : AlmostAlways (fun x => (u * EReal.indicator S) x = (0 : EuclideanSpace' d → EReal) x) := by
            unfold AlmostAlways IsNull
            have hsub : {x | ¬((u * EReal.indicator S) x = 0)} ⊆ S := by
              intro x hx; by_contra hnot; apply hx; simp [EReal.indicator_of_notMem hnot]
            exact le_antisymm ((Lebesgue_outer_measure.mono hsub).trans (hm0 ▸ le_rfl))
              (Lebesgue_outer_measure.nonneg _)
          rw [LowerUnsignedLebesgueIntegral.integral_eq_integral_of_aeEqual h_uS_meas
            UnsignedSimpleFunction.zero_fn.unsignedMeasurable h_ae]
          rw [LowerUnsignedLebesgueIntegral.eq_simpleIntegral UnsignedSimpleFunction.zero_fn]
          exact UnsignedSimpleFunction.zero_integ
        dsimp only [Φ]
        rw [h_uS_zero, h_lower_zero]
        simp
      have h_split_claim : ∀ (S : Set (EuclideanSpace' d)),
          LebesgueMeasurable S → Lebesgue_measure S < ⊤ →
          Φ (u * EReal.indicator S) ≠ 0 → ∀ ε : ℝ, 0 < ε →
          ∃ E ⊆ S, LebesgueMeasurable E ∧ Lebesgue_measure E ≤ (ε : EReal) ∧
            Φ (u * EReal.indicator E) ≠ 0 ∧ Φ (u * EReal.indicator (S \ E)) ≠ 0 := by
        intro S hS_meas hS_fin hS_ne ε hε
        have hS_pos : 0 < Lebesgue_measure S := by
          by_contra hle
          push_neg at hle
          exact hS_ne (hΦ_null S hS_meas (le_antisymm hle (Lebesgue_outer_measure.nonneg _)))
        have hS_nb : Lebesgue_measure S ≠ ⊥ :=
          ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
        let mS := (Lebesgue_measure S).toReal
        have hmS_pos : 0 < mS := by
          have := hS_pos
          rw [← EReal.coe_toReal hS_fin.ne hS_nb, EReal.coe_pos] at this
          exact this
        obtain ⟨n, hn⟩ := exists_nat_gt (mS / ε)
        have h_pow_gt : mS / ε < (2 ^ n : ℕ) := by
          have hn2 : (n : ℝ) ≤ (2 ^ n : ℕ) := by
            exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self))
          linarith
        obtain ⟨T, hT_m, hT_disj, hT_un, hT_val⟩ :=
          LebesgueMeasurable.split_into hd n S hS_meas hS_pos hS_fin
        have h_piece_le_eps : ∀ i : Fin (2 ^ n), Lebesgue_measure (T i) ≤ (ε : EReal) := by
          intro i
          rw [hT_val i, EReal.coe_le_coe_iff]
          have h2n_pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
          have := (div_lt_iff₀ hε).mp h_pow_gt
          exact (div_le_iff₀ h2n_pos).mpr (by linarith)
        have h_uT_props : ∀ i : Fin (2 ^ n),
            UnsignedMeasurable (u * EReal.indicator (T i)) ∧
            EReal.BoundedFunction (u * EReal.indicator (T i)) ∧
            FiniteMeasureSupport (u * EReal.indicator (T i)) := by
          intro i
          refine ⟨UnsignedMeasurable.mul_indicator hu (hT_m i), ?_, ?_⟩
          · refine ⟨1, fun x => ereal_abs_le_of_nonneg_le ((UnsignedMeasurable.mul_indicator hu (hT_m i)).1 x) ?_⟩
            simp only [Pi.mul_apply]
            by_cases hx : x ∈ T i
            · rw [EReal.indicator_of_mem hx, mul_one]; simpa using hu_le1 x
            · rw [EReal.indicator_of_notMem hx, mul_zero]; exact zero_le_one
          · exact lt_of_le_of_lt (Lebesgue_outer_measure.mono fun x hx => by
              by_contra hnot; exact hx (by simp [EReal.indicator_of_notMem hnot]))
              (lt_of_le_of_lt (h_piece_le_eps i) (EReal.coe_lt_top _))
        have h_u_part : ∀ (m : ℕ) (P : Fin m → Set (EuclideanSpace' d)),
            (∀ i, LebesgueMeasurable (P i)) → Set.univ.PairwiseDisjoint P →
            (⋃ i, P i) = S → (∀ i, Lebesgue_measure (P i) < ⊤) →
            u * EReal.indicator S = ∑ i : Fin m, u * EReal.indicator (P i) := by
          intro m P _ hP_disj hP_un _
          ext x
          simp only [Pi.mul_apply, Finset.sum_apply]
          by_cases hxS : x ∈ S
          · rw [EReal.indicator_of_mem hxS, mul_one]
            rw [← hP_un] at hxS
            obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxS
            rw [Finset.sum_eq_single i]
            · rw [EReal.indicator_of_mem hxi, mul_one]
            · intro j _ hij
              have hnot : x ∉ P j := Set.disjoint_left.mp
                (hP_disj (Set.mem_univ i) (Set.mem_univ j) hij.symm) hxi
              rw [EReal.indicator_of_notMem hnot, mul_zero]
            · intro hmem; exact absurd (Finset.mem_univ i) hmem
          · rw [EReal.indicator_of_notMem hxS, mul_zero]
            refine (Finset.sum_eq_zero fun i _ => ?_).symm
            have hnot : x ∉ P i := fun hxi => hxS (by rw [← hP_un]; exact Set.mem_iUnion.mpr ⟨i, hxi⟩)
            rw [EReal.indicator_of_notMem hnot, mul_zero]
        have h_sum_Φ : Φ (u * EReal.indicator S) =
            ∑ i : Fin (2 ^ n), Φ (u * EReal.indicator (T i)) := by
          have hsum_fn : ∀ (k : ℕ) (hk : k ≤ 2 ^ n),
              UnsignedMeasurable (∑ i : Fin k, u * EReal.indicator (T ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) ∧
              EReal.BoundedFunction (∑ i : Fin k, u * EReal.indicator (T ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) ∧
              FiniteMeasureSupport (∑ i : Fin k, u * EReal.indicator (T ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) ∧
              Φ (∑ i : Fin k, u * EReal.indicator (T ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) =
                ∑ i : Fin k, Φ (u * EReal.indicator (T ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) := by
            intro k hk
            induction k with
            | zero =>
              have hs0 : Support (0 : EuclideanSpace' d → EReal) = ∅ := by
                ext x; simp [Support, Set.mem_ofPred_eq]
              have hm0 : FiniteMeasureSupport (0 : EuclideanSpace' d → EReal) := by
                change Lebesgue_outer_measure (Support (0 : EuclideanSpace' d → EReal)) < ⊤
                rw [hs0]
                let B0 : Box d := { side := fun _ => BoundedInterval.Icc 0 0 }
                have hB0_m : Lebesgue_outer_measure B0.toSet = (B0.volume : EReal) := by
                  rw [Lebesgue_outer_measure.elementary _ (IsElementary.box B0), IsElementary.measure_of_box]
                exact lt_of_le_of_lt (Lebesgue_outer_measure.mono (Set.empty_subset B0.toSet))
                  (hB0_m ▸ EReal.coe_lt_top _)
              have h0 : (∑ i : Fin 0, u * EReal.indicator (T ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) = 0 := by
                ext x; simp
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [h0]; exact UnsignedSimpleFunction.zero_fn.unsignedMeasurable
              · rw [h0]; exact ⟨0, fun x => by simp⟩
              · rw [h0]; exact hm0
              · rw [h0, hΦ_simple UnsignedSimpleFunction.zero_fn, Finset.univ_eq_empty, Finset.sum_empty]
            | succ k ih =>
              obtain ⟨ih_m, ih_b, ih_s, ih_eq⟩ := ih (Nat.le_of_succ_le hk)
              let last_i : Fin (2 ^ n) := ⟨k, hk⟩
              have h_split_s : (∑ i : Fin (k + 1), u * EReal.indicator (T ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) =
                  (∑ i : Fin k, u * EReal.indicator (T ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩)) +
                    u * EReal.indicator (T last_i) := by
                ext x; simp only [Finset.sum_apply, Pi.add_apply]; rw [Fin.sum_univ_castSucc]; rfl
              rw [h_split_s]
              obtain ⟨lm, lb, ls⟩ := h_uT_props last_i
              refine ⟨UnsignedMeasurable.add ih_m lm, ?_, ?_, ?_⟩
              · obtain ⟨M₁, hM₁⟩ := ih_b
                obtain ⟨M₂, hM₂⟩ := lb
                refine ⟨M₁ + M₂, fun x => ereal_abs_le_of_nonneg_le ((UnsignedMeasurable.add ih_m lm).1 x) ?_⟩
                have hsum : (((M₁ : ℝ) : EReal) + ((M₂ : ℝ) : EReal)) = (((↑(M₁ + M₂) : ℝ) : EReal)) := by
                  push_cast; rfl
                exact le_trans (add_le_add (le_coe_of_ereal_abs_le (ih_m.1 x) (hM₁ x))
                  (le_coe_of_ereal_abs_le (lm.1 x) (hM₂ x))) (by exact_mod_cast hsum.le)
              · have hsub : Support ((∑ i : Fin k, u * EReal.indicator (T ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩)) +
                    u * EReal.indicator (T last_i)) ⊆
                    Support (∑ i : Fin k, u * EReal.indicator (T ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩)) ∪
                    Support (u * EReal.indicator (T last_i)) := by
                  intro x hx; by_contra hnot
                  simp only [Set.mem_union, Support, Set.mem_ofPred_eq, not_or, not_not] at hnot
                  apply hx; simp [Pi.add_apply, hnot.1, hnot.2]
                exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub)
                  (lt_of_le_of_lt (outer_measure_union_le _ _) (EReal.add_lt_top ih_s.ne ls.ne))
              · rw [hΦ_add ih_m ih_b ih_s lm lb ls, ih_eq, Fin.sum_univ_castSucc]; rfl
          have h_full := (hsum_fn (2 ^ n) le_rfl).2.2.2
          rw [h_u_part (2 ^ n) T hT_m hT_disj hT_un (fun i => lt_of_le_of_lt (h_piece_le_eps i) (EReal.coe_lt_top _))]
          exact h_full
        have h_split_S_E : ∀ E ⊆ S, LebesgueMeasurable E →
            Φ (u * EReal.indicator S) = Φ (u * EReal.indicator E) + Φ (u * EReal.indicator (S \ E)) := by
          intro E hES hE_meas
          have h_eq_fn : u * EReal.indicator S = u * EReal.indicator E + u * EReal.indicator (S \ E) := by
            ext x; simp only [Pi.mul_apply, Pi.add_apply]
            by_cases hxS : x ∈ S
            · rw [EReal.indicator_of_mem hxS, mul_one]
              by_cases hxE : x ∈ E
              · rw [EReal.indicator_of_mem hxE, EReal.indicator_of_notMem (by simp [hxE]), mul_one, mul_zero, add_zero]
              · rw [EReal.indicator_of_notMem hxE, EReal.indicator_of_mem (Set.mem_diff _ |>.mpr ⟨hxS, hxE⟩), mul_zero, mul_one, zero_add]
            · have hxE : x ∉ E := fun h => hxS (hES h)
              rw [EReal.indicator_of_notMem hxS, EReal.indicator_of_notMem hxE,
                  EReal.indicator_of_notMem (by simp [hxS]), mul_zero, add_zero]
          have h_ind_eq : ∀ R : Set (EuclideanSpace' d), EReal.indicator R = Real.toEReal ∘ R.indicator' :=
            fun R => by ext x; by_cases hx : x ∈ R <;> simp [EReal.indicator_of_mem, EReal.indicator_of_notMem, hx]
          have hmE : UnsignedMeasurable (u * EReal.indicator E) := h_ind_eq E ▸ UnsignedMeasurable.mul_indicator hu hE_meas
          have hmSE : UnsignedMeasurable (u * EReal.indicator (S \ E)) :=
            h_ind_eq (S \ E) ▸ UnsignedMeasurable.mul_indicator hu (LebesgueMeasurable.inter hS_meas hE_meas.complement)
          have hbE : EReal.BoundedFunction (u * EReal.indicator E) := ⟨1, fun x =>
            ereal_abs_le_of_nonneg_le (hmE.1 x) (by
              by_cases hx : x ∈ E
              · simp [EReal.indicator_of_mem hx]; simpa using hu_le1 x
              · simp [EReal.indicator_of_notMem hx])⟩
          have hbSE : EReal.BoundedFunction (u * EReal.indicator (S \ E)) := ⟨1, fun x =>
            ereal_abs_le_of_nonneg_le (hmSE.1 x) (by
              by_cases hx : x ∈ S \ E
              · simp [EReal.indicator_of_mem hx]; simpa using hu_le1 x
              · simp [EReal.indicator_of_notMem hx])⟩
          have hsE : FiniteMeasureSupport (u * EReal.indicator E) :=
            lt_of_le_of_lt (Lebesgue_outer_measure.mono fun x hx => by
              by_contra hnot; exact hx (by simp [EReal.indicator_of_notMem hnot]))
              (lt_of_le_of_lt (Lebesgue_outer_measure.mono hES) hS_fin)
          have hsSE : FiniteMeasureSupport (u * EReal.indicator (S \ E)) :=
            lt_of_le_of_lt (Lebesgue_outer_measure.mono fun x hx => by
              by_contra hnot
              exact hx (by simp [EReal.indicator_of_notMem fun (h : x ∈ S \ E) => hnot h.1]))
              hS_fin
          rw [h_eq_fn, hΦ_add hmE hbE hsE hmSE hbSE hsSE]
        by_cases hex_good : ∃ i : Fin (2 ^ n),
            Φ (u * EReal.indicator (T i)) ≠ 0 ∧ Φ (u * EReal.indicator (S \ T i)) ≠ 0
        · obtain ⟨i, hi1, hi2⟩ := hex_good
          refine ⟨T i, fun x hx => ?_, hT_m i, h_piece_le_eps i, hi1, hi2⟩
          rw [← hT_un]; exact Set.mem_iUnion.mpr ⟨i, hx⟩
        · push_neg at hex_good
          have hex_nz : ∃ i : Fin (2 ^ n), Φ (u * EReal.indicator (T i)) ≠ 0 := by
            by_contra hall0
            push_neg at hall0
            rw [h_sum_Φ] at hS_ne
            exact hS_ne (Finset.sum_eq_zero fun i _ => hall0 i)
          obtain ⟨i₀, hi₀⟩ := hex_nz
          have h_S_diff_0 : Φ (u * EReal.indicator (S \ T i₀)) = 0 := hex_good i₀ hi₀
          have hTi₀_sub : T i₀ ⊆ S := fun x hx => by rw [← hT_un]; exact Set.mem_iUnion.mpr ⟨i₀, hx⟩
          have h_eq_S : Φ (u * EReal.indicator (T i₀)) = Φ (u * EReal.indicator S) := by
            have := h_split_S_E (T i₀) hTi₀_sub (hT_m i₀)
            linarith
          by_contra h_none_good
          push_neg at h_none_good
          have h_no_split_inside : ∀ (A : Set (EuclideanSpace' d)),
              A ⊆ T i₀ → LebesgueMeasurable A → Φ (u * EReal.indicator A) = Φ (u * EReal.indicator S) →
              ∀ B ⊆ A, LebesgueMeasurable B →
              Φ (u * EReal.indicator B) = 0 ∨ Φ (u * EReal.indicator (A \ B)) = 0 := by
            intro A hAT hA_m hA_eq B hBA hB_m
            by_contra h_both
            push_neg at h_both
            have hAB_split : Φ (u * EReal.indicator A) =
                Φ (u * EReal.indicator B) + Φ (u * EReal.indicator (A \ B)) := by
              have h_eq_fn : u * EReal.indicator A = u * EReal.indicator B + u * EReal.indicator (A \ B) := by
                ext x; simp only [Pi.mul_apply, Pi.add_apply]
                by_cases hxA : x ∈ A
                · rw [EReal.indicator_of_mem hxA, mul_one]
                  by_cases hxB : x ∈ B
                  · rw [EReal.indicator_of_mem hxB, EReal.indicator_of_notMem (by simp [hxB]), mul_one, mul_zero, add_zero]
                  · rw [EReal.indicator_of_notMem hxB, EReal.indicator_of_mem (Set.mem_diff _ |>.mpr ⟨hxA, hxB⟩), mul_zero, mul_one, zero_add]
                · have hxB : x ∉ B := fun h => hxA (hBA h)
                  rw [EReal.indicator_of_notMem hxA, EReal.indicator_of_notMem hxB,
                      EReal.indicator_of_notMem (by simp [hxA]), mul_zero, add_zero]
              have hA_fin : Lebesgue_measure A < ⊤ :=
                lt_of_le_of_lt (Lebesgue_outer_measure.mono (Set.Subset.trans hAT hTi₀_sub)) hS_fin
              have h_ind_eq : ∀ R : Set (EuclideanSpace' d), EReal.indicator R = Real.toEReal ∘ R.indicator' :=
                fun R => by ext x; by_cases hx : x ∈ R <;> simp [EReal.indicator_of_mem, EReal.indicator_of_notMem, hx]
              have hmB : UnsignedMeasurable (u * EReal.indicator B) := h_ind_eq B ▸ UnsignedMeasurable.mul_indicator hu hB_m
              have hmAB : UnsignedMeasurable (u * EReal.indicator (A \ B)) :=
                h_ind_eq (A \ B) ▸ UnsignedMeasurable.mul_indicator hu (LebesgueMeasurable.inter hA_m hB_m.complement)
              have hbB : EReal.BoundedFunction (u * EReal.indicator B) := ⟨1, fun x =>
                ereal_abs_le_of_nonneg_le (hmB.1 x) (by
                  by_cases hx : x ∈ B
                  · simp [EReal.indicator_of_mem hx]; simpa using hu_le1 x
                  · simp [EReal.indicator_of_notMem hx])⟩
              have hbAB : EReal.BoundedFunction (u * EReal.indicator (A \ B)) := ⟨1, fun x =>
                ereal_abs_le_of_nonneg_le (hmAB.1 x) (by
                  by_cases hx : x ∈ A \ B
                  · simp [EReal.indicator_of_mem hx]; simpa using hu_le1 x
                  · simp [EReal.indicator_of_notMem hx])⟩
              have hsB : FiniteMeasureSupport (u * EReal.indicator B) :=
                lt_of_le_of_lt (Lebesgue_outer_measure.mono fun x hx => by
                  by_contra hnot; exact hx (by simp [EReal.indicator_of_notMem hnot]))
                  (lt_of_le_of_lt (Lebesgue_outer_measure.mono hBA) hA_fin)
              have hsAB : FiniteMeasureSupport (u * EReal.indicator (A \ B)) :=
                lt_of_le_of_lt (Lebesgue_outer_measure.mono fun x hx => by
                  by_contra hnot
                  exact hx (by simp [EReal.indicator_of_notMem fun (h : x ∈ A \ B) => hnot h.1]))
                  hA_fin
              rw [h_eq_fn, hΦ_add hmB hbB hsB hmAB hbAB hsAB]
            have hBS : B ⊆ S := Set.Subset.trans hBA (Set.Subset.trans hAT hTi₀_sub)
            have hB_m_eps : Lebesgue_measure B ≤ (ε : EReal) :=
              le_trans (Lebesgue_outer_measure.mono (Set.Subset.trans hBA hAT)) (h_piece_le_eps i₀)
            have hS_diff_zero : Φ (u * EReal.indicator (S \ B)) = 0 :=
              h_none_good B hBS hB_m hB_m_eps h_both.1
            have hS_split := h_split_S_E B hBS hB_m
            have h_eq1 : Φ (u * EReal.indicator B) = Φ (u * EReal.indicator S) := by linarith
            have h_eq2 : Φ (u * EReal.indicator (A \ B)) = 0 := by linarith
            exact h_both.2 h_eq2
          have h_step_chain : ∀ (k : ℕ) (A : Set (EuclideanSpace' d)),
              A ⊆ T i₀ → LebesgueMeasurable A →
              Lebesgue_measure A ≤ ((((Lebesgue_measure (T i₀)).toReal / (2 : ℝ) ^ k : ℝ)) : EReal) →
              Φ (u * EReal.indicator A) = Φ (u * EReal.indicator S) →
              ∃ A' ⊆ A, A' ⊆ T i₀ ∧ LebesgueMeasurable A' ∧
                Lebesgue_measure A' ≤ ((((Lebesgue_measure (T i₀)).toReal / (2 : ℝ) ^ (k + 1) : ℝ)) : EReal) ∧
                Φ (u * EReal.indicator A') = Φ (u * EReal.indicator S) := by
            intro k A hA_sub hA_meas hA_le hA_eq
            have hA_fin : Lebesgue_measure A < ⊤ :=
              lt_of_le_of_lt (Lebesgue_outer_measure.mono (Set.Subset.trans hA_sub hTi₀_sub)) hS_fin
            have hA_pos : 0 < Lebesgue_measure A := by
              by_contra hle; push_neg at hle
              exact hS_ne (hA_eq ▸ hΦ_null A hA_meas (le_antisymm hle (Lebesgue_outer_measure.nonneg _)))
            obtain ⟨P, Q, hP_meas, hQ_meas, hPQ_un, hPQ_disj, hP_m, hQ_m⟩ :=
              measurable_bisect hd hA_meas hA_pos hA_fin
            have hPA : P ⊆ A := fun x hx => by rw [← hPQ_un]; exact Or.inl hx
            have hQA : Q ⊆ A := fun x hx => by rw [← hPQ_un]; exact Or.inr hx
            have hQ_eq_diff : A \ P = Q := by
              ext x; simp only [Set.mem_diff]
              constructor
              · intro ⟨hxA, hxP⟩; rw [← hPQ_un] at hxA; exact hxA.resolve_left hxP
              · intro hxQ; refine ⟨hQA hxQ, fun hxP => ?_⟩
                have hmem : x ∈ P ∩ Q := ⟨hxP, hxQ⟩; rw [hPQ_disj] at hmem; exact hmem
            have hAP_split : Φ (u * EReal.indicator A) =
                Φ (u * EReal.indicator P) + Φ (u * EReal.indicator (A \ P)) := by
              have h_eq_fn : u * EReal.indicator A = u * EReal.indicator P + u * EReal.indicator (A \ P) := by
                ext x; simp only [Pi.mul_apply, Pi.add_apply]
                by_cases hxA : x ∈ A
                · rw [EReal.indicator_of_mem hxA, mul_one]
                  by_cases hxP : x ∈ P
                  · rw [EReal.indicator_of_mem hxP, EReal.indicator_of_notMem (by simp [hxP]), mul_one, mul_zero, add_zero]
                  · rw [EReal.indicator_of_notMem hxP, EReal.indicator_of_mem (Set.mem_diff _ |>.mpr ⟨hxA, hxP⟩), mul_zero, mul_one, zero_add]
                · have hxP : x ∉ P := fun h => hxA (hPA h)
                  rw [EReal.indicator_of_notMem hxA, EReal.indicator_of_notMem hxP,
                      EReal.indicator_of_notMem (by simp [hxA]), mul_zero, add_zero]
              have hmP := UnsignedMeasurable.mul_indicator hu hP_meas
              have hmQ := UnsignedMeasurable.mul_indicator hu (hQ_eq_diff ▸ hQ_meas)
              have hbP : EReal.BoundedFunction (u * EReal.indicator P) := ⟨1, fun x =>
                ereal_abs_le_of_nonneg_le (hmP.1 x) (by
                  by_cases hx : x ∈ P
                  · simp [EReal.indicator_of_mem hx]; simpa using hu_le1 x
                  · simp [EReal.indicator_of_notMem hx])⟩
              have hbQ : EReal.BoundedFunction (u * EReal.indicator (A \ P)) := ⟨1, fun x =>
                ereal_abs_le_of_nonneg_le (hmQ.1 x) (by
                  by_cases hx : x ∈ A \ P
                  · simp [EReal.indicator_of_mem hx]; simpa using hu_le1 x
                  · simp [EReal.indicator_of_notMem hx])⟩
              have hsP : FiniteMeasureSupport (u * EReal.indicator P) :=
                lt_of_le_of_lt (Lebesgue_outer_measure.mono fun x hx => by
                  by_contra hnot; exact hx (by simp [EReal.indicator_of_notMem hnot]))
                  (lt_of_le_of_lt (Lebesgue_outer_measure.mono hPA) hA_fin)
              have hsQ : FiniteMeasureSupport (u * EReal.indicator (A \ P)) :=
                lt_of_le_of_lt (Lebesgue_outer_measure.mono fun x hx => by
                  by_contra hnot
                  exact hx (by simp [EReal.indicator_of_notMem fun (h : x ∈ A \ P) => hnot h.1]))
                  hA_fin
              have h_ind_eq : ∀ T : Set (EuclideanSpace' d), EReal.indicator T = Real.toEReal ∘ T.indicator' :=
                fun T => by ext x; by_cases hx : x ∈ T <;> simp [EReal.indicator_of_mem, EReal.indicator_of_notMem, hx]
              rw [h_eq_fn]
              have hmP' : UnsignedMeasurable (u * EReal.indicator P) := h_ind_eq P ▸ hmP
              have hmQ' : UnsignedMeasurable (u * EReal.indicator (A \ P)) := h_ind_eq (A \ P) ▸ hmQ
              have hbP' : EReal.BoundedFunction (u * EReal.indicator P) := h_ind_eq P ▸ hbP
              have hbQ' : EReal.BoundedFunction (u * EReal.indicator (A \ P)) := h_ind_eq (A \ P) ▸ hbQ
              have hsP' : FiniteMeasureSupport (u * EReal.indicator P) := h_ind_eq P ▸ hsP
              have hsQ' : FiniteMeasureSupport (u * EReal.indicator (A \ P)) := h_ind_eq (A \ P) ▸ hsQ
              rw [hΦ_add hmP' hbP' hsP' hmQ' hbQ' hsQ']
            have h_disj_or := h_no_split_inside A hA_sub hA_meas hA_eq P hPA hP_meas
            have hA_nb : Lebesgue_measure A ≠ ⊥ :=
              ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hA_pos.le)
            have h_real_le : (Lebesgue_measure A).toReal / 2 ≤ (Lebesgue_measure (T i₀)).toReal / (2 : ℝ) ^ (k + 1) := by
              rw [← EReal.coe_toReal hA_fin.ne hA_nb, EReal.coe_le_coe_iff] at hA_le
              rw [pow_succ, ← div_div]
              exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr hA_le
            by_cases hP0 : Φ (u * EReal.indicator P) = 0
            · refine ⟨Q, hQA, Set.Subset.trans hQA hA_sub, hQ_meas,
                le_trans (hQ_m ▸ le_rfl) (EReal.coe_le_coe_iff.mpr h_real_le), ?_⟩
              rw [← hQ_eq_diff]; linarith
            · have hQ0 : Φ (u * EReal.indicator (A \ P)) = 0 := h_disj_or.resolve_left hP0
              refine ⟨P, hPA, Set.Subset.trans hPA hA_sub, hP_meas,
                le_trans (hP_m ▸ le_rfl) (EReal.coe_le_coe_iff.mpr h_real_le), ?_⟩
              linarith
          let buildChain : (k : ℕ) → {A : Set (EuclideanSpace' d) //
              A ⊆ T i₀ ∧ LebesgueMeasurable A ∧
              Lebesgue_measure A ≤ ((((Lebesgue_measure (T i₀)).toReal / (2 : ℝ) ^ k : ℝ)) : EReal) ∧
              Φ (u * EReal.indicator A) = Φ (u * EReal.indicator S)} :=
            Nat.rec
              ⟨T i₀, Set.Subset.rfl, hT_m i₀, by
                  have hfin : Lebesgue_measure (T i₀) < ⊤ := lt_of_le_of_lt (h_piece_le_eps i₀) (EReal.coe_lt_top _)
                  have hnb : Lebesgue_measure (T i₀) ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
                  simpa using (EReal.coe_toReal hfin.ne hnb).symm.le, h_eq_S⟩
              (fun k prev =>
                let ex := h_step_chain k prev.1 prev.2.1 prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2
                ⟨ex.choose, ex.choose_spec.2.1, ex.choose_spec.2.2.1,
                  ex.choose_spec.2.2.2.1, ex.choose_spec.2.2.2.2⟩)
          let B : ℕ → Set (EuclideanSpace' d) := fun k => (buildChain k).1
          have hB_dec : ∀ k, B (k + 1) ⊆ B k := fun k =>
            (h_step_chain k (buildChain k).1 (buildChain k).2.1 (buildChain k).2.2.1
              (buildChain k).2.2.2.1 (buildChain k).2.2.2.2).choose_spec.1
          have hB_meas : ∀ k, LebesgueMeasurable (B k) := fun k => (buildChain k).2.2.1
          have hB_fin : ∀ k, Lebesgue_measure (B k) < ⊤ := fun k =>
            lt_of_le_of_lt (Lebesgue_outer_measure.mono (Set.Subset.trans (buildChain k).2.1 hTi₀_sub)) hS_fin
          have hB_nb : ∀ k, Lebesgue_measure (B k) ≠ ⊥ := fun k =>
            ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (Lebesgue_outer_measure.nonneg _))
          have h_dom_sum : Summable (fun k : ℕ => (Lebesgue_measure (T i₀)).toReal / (2 : ℝ) ^ k) :=
            (summable_geometric_two.mul_left (Lebesgue_measure (T i₀)).toReal).congr
              (fun k => by rw [one_div, inv_pow, ← div_eq_mul_inv])
          have hB_sum : Summable (fun k => (Lebesgue_measure (B k)).toReal) :=
            Summable.of_nonneg_of_le
              (fun k => EReal.toReal_nonneg (Lebesgue_outer_measure.nonneg _))
              (fun k => by
                have hb := (buildChain k).2.2.2.1
                rw [← EReal.coe_toReal (hB_fin k).ne (hB_nb k), EReal.coe_le_coe_iff] at hb
                exact hb)
              h_dom_sum
          have h_nested := unique_nested_vanish integ hsimple hadd hvert
            hB_meas hB_dec hB_fin hB_sum hu hu_le1 hu_supp
          have h_low_tend : Filter.atTop.Tendsto
              (fun k : ℕ => (LowerUnsignedLebesgueIntegral (u * EReal.indicator (B k))).toReal) (nhds 0) := by
            have h_dom : Filter.atTop.Tendsto
                (fun k : ℕ => (Lebesgue_measure (T i₀)).toReal * (1 / 2 : ℝ) ^ k) (nhds 0) := by
              simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
                (Lebesgue_measure (T i₀)).toReal
            apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_dom
            · intro k
              exact EReal.toReal_nonneg (LowerUnsignedLebesgueIntegral.nonneg
                (UnsignedMeasurable.mul_indicator hu (hB_meas k)).1)
            · intro k
              have h_ind_eq : EReal.indicator (B k) = Real.toEReal ∘ (B k).indicator' := by
                ext x; by_cases hx : x ∈ B k <;> simp [EReal.indicator_of_mem, EReal.indicator_of_notMem, hx]
              have h_le_ind : ∀ x, (u * Real.toEReal ∘ (B k).indicator') x ≤ EReal.indicator (B k) x := by
                intro x; rw [← h_ind_eq]; simp only [Pi.mul_apply]
                by_cases hx : x ∈ B k
                · rw [EReal.indicator_of_mem hx, mul_one]; exact hu_le1 x
                · rw [EReal.indicator_of_notMem hx, mul_zero]
              have h_mono := LowerUnsignedLebesgueIntegral.mono (UnsignedMeasurable.mul_indicator hu (hB_meas k))
                (UnsignedSimpleFunction.indicator (hB_meas k)).unsignedMeasurable (AlmostAlways.ofAlways h_le_ind)
              rw [LowerUnsignedLebesgueIntegral.eq_simpleIntegral (UnsignedSimpleFunction.indicator (hB_meas k)),
                  UnsignedSimpleFunction.integral_indicator (hB_meas k), ← h_ind_eq] at h_mono
              have hm_ind : UnsignedMeasurable (u * EReal.indicator (B k)) :=
                h_ind_eq ▸ UnsignedMeasurable.mul_indicator hu (hB_meas k)
              have hb_ind : EReal.BoundedFunction (u * EReal.indicator (B k)) :=
                ⟨1, fun x => ereal_abs_le_of_nonneg_le (hm_ind.1 x)
                  (by by_cases hx : x ∈ B k <;> simp [EReal.indicator_of_mem, EReal.indicator_of_notMem, hx]; exact le_trans (hu_le1 x) le_rfl)⟩
              have hs_ind : FiniteMeasureSupport (u * EReal.indicator (B k)) :=
                lt_of_le_of_lt (Lebesgue_outer_measure.mono fun x hx => by
                  by_contra hnot
                  simp only [Support, Set.mem_ofPred_eq, Pi.mul_apply,
                    EReal.indicator_of_notMem hnot, mul_zero, ne_eq, not_true_eq_false] at hx) (hB_fin k)
              have h_l_fin := h_lower_fin hm_ind hb_ind hs_ind
              rw [← EReal.coe_toReal h_l_fin.2 h_l_fin.1, ← EReal.coe_toReal (hB_fin k).ne (hB_nb k),
                  EReal.coe_le_coe_iff] at h_mono
              have hb := (buildChain k).2.2.2.1
              rw [← EReal.coe_toReal (hB_fin k).ne (hB_nb k), EReal.coe_le_coe_iff] at hb
              calc (LowerUnsignedLebesgueIntegral (u * EReal.indicator (B k))).toReal
                  ≤ (Lebesgue_measure (B k)).toReal := h_mono
                _ ≤ (Lebesgue_measure (T i₀)).toReal / (2 : ℝ) ^ k := hb
                _ = (Lebesgue_measure (T i₀)).toReal * (1 / 2 : ℝ) ^ k := by rw [div_eq_mul_inv, one_div, inv_pow]
          have hΦ_tend : Filter.atTop.Tendsto (fun k : ℕ => Φ (u * EReal.indicator (B k))) (nhds 0) := by
            have h0 : (0 : ℝ) - 0 = 0 := sub_zero 0
            rw [← h0]
            exact h_nested.sub h_low_tend
          have hΦ_eq : (fun k : ℕ => Φ (u * EReal.indicator (B k))) = fun _ => Φ (u * EReal.indicator S) :=
            funext fun k => (buildChain k).2.2.2.2
          rw [hΦ_eq] at hΦ_tend
          exact hS_ne (tendsto_nhds_unique tendsto_const_nhds hΦ_tend)
      let stepDisj : ∀ (k : ℕ) (R : Set (EuclideanSpace' d)),
          R ⊆ S₀ → LebesgueMeasurable R → Φ (u * EReal.indicator R) ≠ 0 →
          ∃ E ⊆ R, ∃ R' ⊆ R, LebesgueMeasurable E ∧ LebesgueMeasurable R' ∧
            R' = R \ E ∧ Lebesgue_measure E ≤ (((1 / 4 : ℝ) ^ (k + 1) : ℝ) : EReal) ∧
            Φ (u * EReal.indicator E) ≠ 0 ∧ Φ (u * EReal.indicator R') ≠ 0 := by
        intro k R hR_sub hR_meas hR_ne
        have hR_fin : Lebesgue_measure R < ⊤ := lt_of_le_of_lt (Lebesgue_outer_measure.mono hR_sub) hS₀_fin
        obtain ⟨E, hER, hE_meas, hE_le, hE_ne, hRE_ne⟩ :=
          h_split_claim R hR_meas hR_fin hR_ne ((1 / 4 : ℝ) ^ (k + 1)) (by positivity)
        exact ⟨E, hER, R \ E, Set.diff_subset, hE_meas, LebesgueMeasurable.inter hR_meas hE_meas.complement,
          rfl, hE_le, hE_ne, hRE_ne⟩
      let pair : (k : ℕ) → {p : Set (EuclideanSpace' d) × Set (EuclideanSpace' d) //
          p.1 ⊆ S₀ ∧ p.2 ⊆ S₀ ∧ LebesgueMeasurable p.1 ∧ LebesgueMeasurable p.2 ∧
          Lebesgue_measure p.1 ≤ (((1 / 4 : ℝ) ^ (k + 1) : ℝ) : EReal) ∧
          Φ (u * EReal.indicator p.1) ≠ 0 ∧ Φ (u * EReal.indicator p.2) ≠ 0 ∧
          p.1 ∩ p.2 = ∅} :=
        Nat.rec
          (let ex := stepDisj 0 S₀ Set.Subset.rfl hS₀_meas (by
            have h_eq : u * EReal.indicator S₀ = u := by
              ext x; simp only [Pi.mul_apply]
              by_cases hx : x ∈ S₀
              · rw [EReal.indicator_of_mem hx, mul_one]
              · have hx0 : u x = 0 := by by_contra hne; exact hx hne
                rw [EReal.indicator_of_notMem hx, mul_zero, hx0]
            rw [h_eq]; exact h_ne)
           let ex2 := ex.choose_spec.2
           ⟨⟨ex.choose, ex2.choose⟩,
            ex.choose_spec.1, ex2.choose_spec.1, ex2.choose_spec.2.1,
            ex2.choose_spec.2.2.1, ex2.choose_spec.2.2.2.2.1,
            ex2.choose_spec.2.2.2.2.2.1, ex2.choose_spec.2.2.2.2.2.2,
            by rw [ex2.choose_spec.2.2.2.1]; ext x; simp⟩)
          (fun k prev =>
            let ex := stepDisj (k + 1) prev.1.2 prev.2.2.1 prev.2.2.2.2.1 prev.2.2.2.2.2.2.2.1
            let ex2 := ex.choose_spec.2
            ⟨⟨ex.choose, ex2.choose⟩,
              Set.Subset.trans ex.choose_spec.1 prev.2.2.1,
              Set.Subset.trans ex2.choose_spec.1 prev.2.2.1,
              ex2.choose_spec.2.1, ex2.choose_spec.2.2.1,
              ex2.choose_spec.2.2.2.2.1,
              ex2.choose_spec.2.2.2.2.2.1, ex2.choose_spec.2.2.2.2.2.2,
              by rw [ex2.choose_spec.2.2.2.1]; ext x; simp⟩)
      let E : ℕ → Set (EuclideanSpace' d) := fun k => (pair k).1.1
      let R : ℕ → Set (EuclideanSpace' d) := fun k => (pair k).1.2
      have hE_sub_R : ∀ k, E (k + 1) ⊆ R k := fun k =>
        (stepDisj (k + 1) (R k) (pair k).2.2.1 (pair k).2.2.2.2.1 (pair k).2.2.2.2.2.2.2.1).choose_spec.1
      have hR_dec : ∀ k, R (k + 1) ⊆ R k := fun k =>
        (stepDisj (k + 1) (R k) (pair k).2.2.1 (pair k).2.2.2.2.1 (pair k).2.2.2.2.2.2.2.1).choose_spec.2.choose_spec.1
      have hR_antitone : ∀ {a b}, a ≤ b → R b ⊆ R a := by
        intro a b hab
        induction hab with
        | refl => exact Set.Subset.rfl
        | step _ ih => exact Set.Subset.trans (hR_dec _) ih
      have hE_disj : Set.univ.PairwiseDisjoint E := by
        intro i _ j _ hij
        rw [Function.onFun, Set.disjoint_left]
        intro x hxi hxj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hxRj : x ∈ R (j - 1) := by
            have heq : j = (j - 1) + 1 := by omega
            rw [heq] at hxj
            exact hE_sub_R (j - 1) hxj
          have hxRi : x ∈ R i := hR_antitone (by omega : i ≤ j - 1) hxRj
          have hmem : x ∈ E i ∩ R i := ⟨hxi, hxRi⟩
          rw [(pair i).2.2.2.2.2.2.2.2] at hmem
          exact hmem
        · have hxRi : x ∈ R (i - 1) := by
            have heq : i = (i - 1) + 1 := by omega
            rw [heq] at hxi
            exact hE_sub_R (i - 1) hxi
          have hxRj : x ∈ R j := hR_antitone (by omega : j ≤ i - 1) hxRi
          have hmem : x ∈ E j ∩ R j := ⟨hxj, hxRj⟩
          rw [(pair j).2.2.2.2.2.2.2.2] at hmem
          exact hmem
      have hE_meas : ∀ k, LebesgueMeasurable (E k) := fun k => (pair k).2.2.2.1
      have hE_bound : ∀ k, Lebesgue_measure (E k) ≤ (((1 / 4 : ℝ) ^ (k + 1) : ℝ) : EReal) :=
        fun k => (pair k).2.2.2.2.2.1
      let K : ℕ → ℕ := fun k => Nat.ceil (1 / |Φ (u * EReal.indicator (E k))|) + 1
      have hK_pos : ∀ k, 0 < K k := fun k => Nat.succ_pos _
      have hK_abs : ∀ k, 1 ≤ (K k : ℝ) * |Φ (u * EReal.indicator (E k))| := by
        intro k
        have hpos : 0 < |Φ (u * EReal.indicator (E k))| := abs_pos.mpr (pair k).2.2.2.2.2.2.1
        have h1 : 1 / |Φ (u * EReal.indicator (E k))| ≤ (K k : ℝ) := by
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
        exact (div_le_iff₀ hpos).mp h1
      let sliceFn : (k : ℕ) → {g : EuclideanSpace' d → EReal //
          UnsignedMeasurable g ∧ (∀ x, g x ≤ 1) ∧ (∀ x, x ∉ E k → g x = 0) ∧
          ∃ (s : EuclideanSpace' d → EReal), UnsignedSimpleFunction s ∧
            ((K k : ℝ) : EReal) • s + g = ((K k : ℝ) : EReal) • (u * EReal.indicator (E k))} := by
        intro k
        let uk := u * EReal.indicator (E k)
        have huk_meas : UnsignedMeasurable uk := UnsignedMeasurable.mul_indicator hu (hE_meas k)
        have huk_le1 : ∀ x, uk x ≤ 1 := fun x => by
          simp only [uk, Pi.mul_apply]
          by_cases hx : x ∈ E k
          · rw [EReal.indicator_of_mem hx, mul_one]; exact hu_le1 x
          · rw [EReal.indicator_of_notMem hx, mul_zero]; exact zero_le_one
        have huk_fin : ∀ x, uk x ≠ ⊥ ∧ uk x ≠ ⊤ := fun x =>
          ⟨ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (huk_meas.1 x)),
           (lt_of_le_of_lt (huk_le1 x) (EReal.coe_one ▸ EReal.coe_lt_top 1)).ne⟩
        let Kk := K k
        have hKk_pos : (0 : ℝ) < Kk := Nat.cast_pos.mpr (hK_pos k)
        let A : Fin (Kk + 1) → Set (EuclideanSpace' d) := fun j =>
          E k ∩ {x | (((j.val : ℝ) / (Kk : ℝ) : ℝ) : EReal) ≤ uk x ∧
            uk x < ((((j.val : ℝ) + 1) / (Kk : ℝ) : ℝ) : EReal)}
        have hA_meas : ∀ j, LebesgueMeasurable (A j) := by
          intro j
          have huk_ge : ∀ t : EReal, LebesgueMeasurable {x | uk x ≥ t} :=
            ((UnsignedMeasurable.TFAE huk_meas.1).out 1 6).mp huk_meas
          have h1 := huk_ge (((j.val : ℝ) / (Kk : ℝ) : ℝ) : EReal)
          have h2 : LebesgueMeasurable {x | uk x < ((((j.val : ℝ) + 1) / (Kk : ℝ) : ℝ) : EReal)} := by
            have heq : {x | uk x < ((((j.val : ℝ) + 1) / (Kk : ℝ) : ℝ) : EReal)} =
                {x | uk x ≥ ((((j.val : ℝ) + 1) / (Kk : ℝ) : ℝ) : EReal)}ᶜ := by
              ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
            rw [heq]; exact (huk_ge _).complement
          exact LebesgueMeasurable.inter (hE_meas k) (LebesgueMeasurable.inter h1 h2)
        have hA_disj : Set.univ.PairwiseDisjoint A := by
          intro i _ j _ hij
          rw [Function.onFun, Set.disjoint_left]
          intro x hxi hxj
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · have h1 := hxi.2.2
            have h2 := hxj.2.1
            have h12 : ((((i.val : ℝ) + 1) / (Kk : ℝ) : ℝ) : EReal) ≤ (((j.val : ℝ) / (Kk : ℝ) : ℝ) : EReal) := by
              apply EReal.coe_le_coe_iff.mpr
              gcongr
              exact_mod_cast Nat.succ_le_of_lt hlt
            exact absurd (lt_of_le_of_lt h2 h1) (not_lt_of_ge h12)
          · have h1 := hxj.2.2
            have h2 := hxi.2.1
            have h12 : ((((j.val : ℝ) + 1) / (Kk : ℝ) : ℝ) : EReal) ≤ (((i.val : ℝ) / (Kk : ℝ) : ℝ) : EReal) := by
              apply EReal.coe_le_coe_iff.mpr
              gcongr
              exact_mod_cast Nat.succ_le_of_lt hgt
            exact absurd (lt_of_le_of_lt h2 h1) (not_lt_of_ge h12)
        have hA_cover : ∀ x ∈ E k, ∃ j : Fin (Kk + 1), x ∈ A j := by
          intro x hxE
          have h0_le : 0 ≤ (uk x).toReal := EReal.toReal_nonneg (huk_meas.1 x)
          have h_le1 : (uk x).toReal ≤ 1 := by
            have := huk_le1 x
            rw [← EReal.coe_toReal (huk_fin x).2 (huk_fin x).1, ← EReal.coe_one, EReal.coe_le_coe_iff] at this
            exact this
          let j₀ := Nat.floor ((Kk : ℝ) * (uk x).toReal)
          have hj₀_le : j₀ ≤ Kk := by
            apply Nat.floor_le_of_le
            calc (Kk : ℝ) * (uk x).toReal ≤ (Kk : ℝ) * 1 := mul_le_mul_of_nonneg_left h_le1 hKk_pos.le
              _ = (Kk : ℝ) := mul_one _
          refine ⟨⟨j₀, Nat.lt_succ_of_le hj₀_le⟩, hxE, ?_, ?_⟩
          · rw [← EReal.coe_toReal (huk_fin x).2 (huk_fin x).1, EReal.coe_le_coe_iff]
            exact (div_le_iff₀ hKk_pos).mpr (by rw [mul_comm]; exact Nat.floor_le (by positivity))
          · rw [← EReal.coe_toReal (huk_fin x).2 (huk_fin x).1, EReal.coe_lt_coe_iff]
            exact (lt_div_iff₀ hKk_pos).mpr (by rw [mul_comm]; exact Nat.lt_floor_add_one _)
        let s : EuclideanSpace' d → EReal :=
          ∑ j : Fin (Kk + 1), (((j.val : ℝ) / (Kk : ℝ) : ℝ) : EReal) • EReal.indicator (A j)
        have hs_simple : UnsignedSimpleFunction s :=
          ⟨Kk + 1, fun j => (((j.val : ℝ) / (Kk : ℝ) : ℝ) : EReal), A,
            fun j => ⟨hA_meas j, EReal.coe_nonneg.mpr (by positivity)⟩, rfl⟩
        have hs_on_Aj : ∀ (j : Fin (Kk + 1)) (x : EuclideanSpace' d), x ∈ A j →
            s x = (((j.val : ℝ) / (Kk : ℝ) : ℝ) : EReal) := by
          intro j x hxj
          simp only [s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single j]
          · rw [EReal.indicator_of_mem hxj, mul_one]
          · intro i _ hij
            have hnot : x ∉ A i := Set.disjoint_left.mp
              (hA_disj (Set.mem_univ j) (Set.mem_univ i) hij.symm) hxj
            rw [EReal.indicator_of_notMem hnot, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ j) hmem
        let g : EuclideanSpace' d → EReal := fun x =>
          if x ∈ E k then (((Kk : ℝ) * ((uk x).toReal - (s x).toReal) : ℝ) : EReal) else 0
        have hs_fin : ∀ x, s x ≠ ⊥ ∧ s x ≠ ⊤ := by
          intro x
          by_cases hx : x ∈ E k
          · obtain ⟨j, hxj⟩ := hA_cover x hx
            rw [hs_on_Aj j x hxj]
            exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
          · have hs0 : s x = 0 := by
              simp only [s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              exact Finset.sum_eq_zero fun j _ => by
                rw [EReal.indicator_of_notMem (fun (h : x ∈ A j) => hx h.1), mul_zero]
            rw [hs0]; exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩
        have hg_nn : Unsigned g := by
          intro x
          dsimp [g]
          split_ifs with hx
          · obtain ⟨j, hxj⟩ := hA_cover x hx
            have hle := hxj.2.1
            rw [← hs_on_Aj j x hxj, ← EReal.coe_toReal (hs_fin x).2 (hs_fin x).1,
                ← EReal.coe_toReal (huk_fin x).2 (huk_fin x).1, EReal.coe_le_coe_iff] at hle
            exact EReal.coe_nonneg.mpr (mul_nonneg hKk_pos.le (sub_nonneg.mpr hle))
          · exact le_rfl
        have hg_le1 : ∀ x, g x ≤ 1 := by
          intro x
          dsimp [g]
          split_ifs with hx
          · obtain ⟨j, hxj⟩ := hA_cover x hx
            have h1 := hxj.2.1
            have h2 := hxj.2.2
            rw [← EReal.coe_toReal (huk_fin x).2 (huk_fin x).1, EReal.coe_lt_coe_iff] at h2
            rw [hs_on_Aj j x hxj, EReal.toReal_coe]
            apply EReal.coe_le_coe_iff.mpr
            have hdiff : (uk x).toReal - (j.val : ℝ) / (Kk : ℝ) ≤ 1 / (Kk : ℝ) := by
              have : ((j.val : ℝ) + 1) / (Kk : ℝ) = (j.val : ℝ) / (Kk : ℝ) + 1 / (Kk : ℝ) := by ring
              linarith
            calc (Kk : ℝ) * ((uk x).toReal - (j.val : ℝ) / (Kk : ℝ))
                ≤ (Kk : ℝ) * (1 / (Kk : ℝ)) := mul_le_mul_of_nonneg_left hdiff hKk_pos.le
              _ = 1 := by field_simp [hKk_pos.ne']
          · exact zero_le_one
        have hg_meas : UnsignedMeasurable g := by
          apply ((UnsignedMeasurable.TFAE hg_nn).out 1 5).mpr
          intro t
          by_cases ht0 : t < 0
          · have heq : {x | g x > t} = Set.univ := by
              ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact lt_of_lt_of_le ht0 (hg_nn x)
            rw [heq]; exact IsOpen.measurable isOpen_univ
          · push_neg at ht0
            by_cases htop : t = ⊤
            · have heq : {x | g x > t} = ∅ := by
                ext x; simp [htop, Set.mem_ofPred_eq]
              rw [heq]; exact LebesgueMeasurable.empty
            · have ht_nb : t ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ht0)
              have huk_gt : ∀ r : EReal, LebesgueMeasurable {x | uk x > r} :=
                ((UnsignedMeasurable.TFAE huk_meas.1).out 1 5).mp huk_meas
              have heq : {x | g x > t} =
                  ⋃ j : Fin (Kk + 1), A j ∩ {x | uk x > (((t.toReal + (j.val : ℝ)) / (Kk : ℝ) : ℝ) : EReal)} := by
                ext x
                simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
                constructor
                · intro hgt
                  have hxE : x ∈ E k := by
                    by_contra hnot
                    have : g x = 0 := if_neg hnot
                    rw [this] at hgt
                    exact absurd hgt (not_lt.mpr ht0)
                  obtain ⟨j, hxj⟩ := hA_cover x hxE
                  refine ⟨j, hxj, ?_⟩
                  dsimp [g] at hgt
                  simp only [gt_iff_lt] at hgt ⊢
                  have hKk_coe : (Kk : EReal) = ((Kk : ℝ) : EReal) := by norm_cast
                  rw [if_pos hxE, hs_on_Aj j x hxj, EReal.toReal_coe, ← EReal.coe_toReal htop ht_nb,
                      ← EReal.coe_sub] at hgt
                  try rw [hKk_coe] at hgt
                  rw [← EReal.coe_mul, EReal.coe_lt_coe_iff] at hgt
                  have h_mul : (Kk : ℝ) * ((uk x).toReal - (j.val : ℝ) / (Kk : ℝ)) =
                      (Kk : ℝ) * (uk x).toReal - (j.val : ℝ) := by field_simp [hKk_pos.ne']
                  rw [h_mul] at hgt
                  rw [← EReal.coe_toReal (huk_fin x).2 (huk_fin x).1, EReal.coe_lt_coe_iff]
                  exact (div_lt_iff₀ hKk_pos).mpr (by linarith)
                · rintro ⟨j, hxj, hgt⟩
                  have hxE : x ∈ E k := hxj.1
                  dsimp [g]
                  simp only [gt_iff_lt] at hgt ⊢
                  have hKk_coe : (Kk : EReal) = ((Kk : ℝ) : EReal) := by norm_cast
                  rw [if_pos hxE, hs_on_Aj j x hxj, EReal.toReal_coe, ← EReal.coe_toReal htop ht_nb,
                      ← EReal.coe_sub]
                  try rw [hKk_coe]
                  rw [← EReal.coe_mul, EReal.coe_lt_coe_iff]
                  have h_mul : (Kk : ℝ) * ((uk x).toReal - (j.val : ℝ) / (Kk : ℝ)) =
                      (Kk : ℝ) * (uk x).toReal - (j.val : ℝ) := by field_simp [hKk_pos.ne']
                  rw [h_mul]
                  rw [← EReal.coe_toReal (huk_fin x).2 (huk_fin x).1, EReal.coe_lt_coe_iff] at hgt
                  have := (div_lt_iff₀ hKk_pos).mp hgt
                  linarith
              rw [heq]
              exact LebesgueMeasurable.finite_union fun j =>
                LebesgueMeasurable.inter (hA_meas j) (huk_gt _)
        have hg_supp : ∀ x, x ∉ E k → g x = 0 := fun x hx => if_neg hx
        have hg_sum : ((K k : ℝ) : EReal) • s + g = ((K k : ℝ) : EReal) • uk := by
          ext x
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hx : x ∈ E k
          · simp only [g, if_pos hx]
            rw [← EReal.coe_toReal (hs_fin x).2 (hs_fin x).1,
                ← EReal.coe_toReal (huk_fin x).2 (huk_fin x).1,
                ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
            congr 1; dsimp [Kk]; ring
          · have hs0 : s x = 0 := by
              simp only [s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              exact Finset.sum_eq_zero fun j _ => by
                rw [EReal.indicator_of_notMem (fun (h : x ∈ A j) => hx h.1), mul_zero]
            have huk0 : uk x = 0 := by simp [uk, EReal.indicator_of_notMem hx]
            simp [g, if_neg hx, hs0, huk0, mul_zero]
        exact ⟨g, hg_meas, hg_le1, hg_supp, s, hs_simple, hg_sum⟩
      let g : ℕ → (EuclideanSpace' d → EReal) := fun k => (sliceFn k).1
      have hg_meas : ∀ k, UnsignedMeasurable (g k) := fun k => (sliceFn k).2.1
      have hg_le1 : ∀ k x, g k x ≤ 1 := fun k => (sliceFn k).2.2.1
      have hg_supp : ∀ k x, x ∉ E k → g k x = 0 := fun k => (sliceFn k).2.2.2.1
      have h_series_vanish := unique_series_vanish integ hsimple hadd hvert
        hE_meas hE_disj hE_bound hg_meas hg_le1 hg_supp
      have h_contra_ge : ∀ k : ℕ, 3 / 4 ≤ |(integ (g k)).toReal| := by
        intro k
        obtain ⟨s, hs_simple, hg_sum⟩ := (sliceFn k).2.2.2.2
        have hKs_simple : UnsignedSimpleFunction (((K k : ℝ) : EReal) • s) :=
          hs_simple.smul (EReal.coe_nonneg.mpr (Nat.cast_nonneg _))
        have hKs_meas : UnsignedMeasurable (((K k : ℝ) : EReal) • s) := hKs_simple.unsignedMeasurable
        have hKs_bound : EReal.BoundedFunction (((K k : ℝ) : EReal) • s) := by
          refine ⟨(K k : NNReal), fun x => ereal_abs_le_of_nonneg_le (hKs_meas.1 x) ?_⟩
          have hs_le_uk : ((K k : ℝ) : EReal) • s x ≤ ((K k : ℝ) : EReal) • (u * EReal.indicator (E k)) x := by
            have := congrArg (fun f : EuclideanSpace' d → EReal => f x) hg_sum
            dsimp only [Pi.add_apply, Pi.smul_apply] at this ⊢
            rw [← this]
            exact le_add_of_nonneg_right ((hg_meas k).1 x)
          have huk_le1 : (u * EReal.indicator (E k)) x ≤ 1 := by
            simp only [Pi.mul_apply]
            by_cases hx : x ∈ E k
            · rw [EReal.indicator_of_mem hx, mul_one]; exact hu_le1 x
            · rw [EReal.indicator_of_notMem hx, mul_zero]; exact zero_le_one
          calc ((K k : ℝ) : EReal) • s x
              ≤ ((K k : ℝ) : EReal) • (u * EReal.indicator (E k)) x := hs_le_uk
            _ ≤ ((K k : ℝ) : EReal) * 1 := by
                simp only [smul_eq_mul]
                exact mul_le_mul_of_nonneg_left huk_le1 (EReal.coe_nonneg.mpr (Nat.cast_nonneg _))
            _ = (((K k : NNReal) : ℝ) : EReal) := by rw [mul_one]; push_cast; rfl
        have hKs_supp : FiniteMeasureSupport (((K k : ℝ) : EReal) • s) := by
          have hsub : Support (((K k : ℝ) : EReal) • s) ⊆ E k := by
            intro x hx
            by_contra hnot
            apply hx
            have h0 := congrArg (fun f : EuclideanSpace' d → EReal => f x) hg_sum
            have hu0 : (u * EReal.indicator (E k)) x = 0 := by simp [EReal.indicator_of_notMem hnot]
            have hg0 : g k x = 0 := hg_supp k x hnot
            change ((K k : ℝ) : EReal) • s x + g k x = ((K k : ℝ) : EReal) • (u * EReal.indicator (E k)) x at h0
            rw [hu0, hg0] at h0
            simp only [smul_eq_mul, mul_zero, add_zero] at h0
            simp only [Pi.smul_apply, smul_eq_mul]
            exact h0
          exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub)
            (lt_of_le_of_lt (hE_bound k) (EReal.coe_lt_top _))
        have hg_bound_k : EReal.BoundedFunction (g k) :=
          ⟨1, fun x => ereal_abs_le_of_nonneg_le ((hg_meas k).1 x) (by simpa using hg_le1 k x)⟩
        have hg_supp_k : FiniteMeasureSupport (g k) := by
          have hsub : Support (g k) ⊆ E k := fun x hx => by
            by_contra hnot; exact hx (hg_supp k x hnot)
          exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub)
            (lt_of_le_of_lt (hE_bound k) (EReal.coe_lt_top _))
        have h_ind_eq_k : EReal.indicator (E k) = Real.toEReal ∘ (E k).indicator' := by
          ext x; by_cases hx : x ∈ E k <;> simp [EReal.indicator_of_mem, EReal.indicator_of_notMem, hx]
        have huk_meas_k : UnsignedMeasurable (u * EReal.indicator (E k)) :=
          h_ind_eq_k ▸ UnsignedMeasurable.mul_indicator hu (hE_meas k)
        have huk_bound_k : EReal.BoundedFunction (u * EReal.indicator (E k)) :=
          ⟨1, fun x => ereal_abs_le_of_nonneg_le (huk_meas_k.1 x) (by
            by_cases hx : x ∈ E k
            · simp [EReal.indicator_of_mem hx]; simpa using hu_le1 x
            · simp [EReal.indicator_of_notMem hx])⟩
        have huk_supp_k : FiniteMeasureSupport (u * EReal.indicator (E k)) :=
          lt_of_le_of_lt (Lebesgue_outer_measure.mono fun x hx => by
            by_contra hnot
            simp only [Support, Set.mem_ofPred_eq, Pi.mul_apply,
              EReal.indicator_of_notMem hnot, mul_zero, ne_eq, not_true_eq_false] at hx)
            (lt_of_le_of_lt (hE_bound k) (EReal.coe_lt_top _))
        have h_add_Phi := hΦ_add hKs_meas hKs_bound hKs_supp (hg_meas k) hg_bound_k hg_supp_k
        rw [hΦ_simple hKs_simple, zero_add] at h_add_Phi
        have hg_sum' : ((K k : ℝ) : EReal) • s + g k = ((K k : ℕ) : EReal) • (u * EReal.indicator (E k)) := by
          convert hg_sum using 2
          push_cast; rfl
        rw [hg_sum', hΦ_nsmul (K k) huk_meas_k huk_bound_k huk_supp_k] at h_add_Phi
        have hΦ_ge1 : 1 ≤ |Φ (g k)| := by
          rw [← h_add_Phi, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact hK_abs k
        have hl_fin_g := h_lower_fin (hg_meas k) hg_bound_k hg_supp_k
        have h_low_le_14 : (LowerUnsignedLebesgueIntegral (g k)).toReal ≤ 1 / 4 := by
          have h_le_ind : ∀ x, g k x ≤ (Real.toEReal ∘ (E k).indicator') x := fun x => by
            rw [← h_ind_eq_k]
            by_cases hx : x ∈ E k
            · rw [EReal.indicator_of_mem hx]; exact hg_le1 k x
            · rw [EReal.indicator_of_notMem hx, hg_supp k x hx]
          have hmono := LowerUnsignedLebesgueIntegral.mono (hg_meas k)
            (UnsignedSimpleFunction.indicator (hE_meas k)).unsignedMeasurable (AlmostAlways.ofAlways h_le_ind)
          rw [LowerUnsignedLebesgueIntegral.eq_simpleIntegral (UnsignedSimpleFunction.indicator (hE_meas k)),
              UnsignedSimpleFunction.integral_indicator (hE_meas k)] at hmono
          have hm14 := le_trans hmono (hE_bound k)
          have h_nb_g := hl_fin_g.1
          rw [← EReal.coe_toReal hl_fin_g.2 h_nb_g, EReal.coe_le_coe_iff] at hm14
          have hpow : (1 / 4 : ℝ) ^ (k + 1) ≤ 1 / 4 := by
            calc (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
              _ ≤ (1 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
              _ = 1 / 4 := mul_one _
          linarith
        have h_low_nn : 0 ≤ (LowerUnsignedLebesgueIntegral (g k)).toReal :=
          EReal.toReal_nonneg (LowerUnsignedLebesgueIntegral.nonneg (hg_meas k).1)
        have h_abs_sub : |(integ (g k)).toReal - (LowerUnsignedLebesgueIntegral (g k)).toReal| ≤
            |(integ (g k)).toReal| + |(LowerUnsignedLebesgueIntegral (g k)).toReal| := abs_sub _ _
        rw [abs_of_nonneg h_low_nn] at h_abs_sub
        dsimp only [Φ] at hΦ_ge1
        linarith
      have h_ev := Metric.tendsto_atTop.mp h_series_vanish (1 / 2) (by norm_num)
      obtain ⟨N, hN⟩ := h_ev
      have h1 := hN N le_rfl
      have h2 := h_contra_ge N
      rw [Real.dist_eq, sub_zero] at h1
      linarith
    intro u hu hbound hsupp
    obtain ⟨M, hM⟩ := hbound
    let M1 : ℕ := Nat.ceil (M : ℝ) + 1
    have hM1_pos : (0 : ℝ) < M1 := by positivity
    let w : EuclideanSpace' d → EReal := fun x => ((1 / (M1 : ℝ) : ℝ) : EReal) * u x
    have hw_meas : UnsignedMeasurable w := UnsignedMeasurable.const_mul (by positivity) hu
    have hw_le1 : ∀ x, w x ≤ 1 := by
      intro x
      have hle : u x ≤ ((M : ℝ) : EReal) :=
        le_trans (le_coe_of_ereal_abs_le (hu.1 x) (hM x)) (by norm_cast)
      have hu_top : u x ≠ ⊤ := (lt_of_le_of_lt hle (EReal.coe_lt_top _)).ne
      have hu_nb : u x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hu.1 x))
      rw [← EReal.coe_toReal hu_top hu_nb, EReal.coe_le_coe_iff] at hle
      dsimp [w]
      rw [← EReal.coe_toReal hu_top hu_nb, ← EReal.coe_mul, ← EReal.coe_one, EReal.coe_le_coe_iff]
      have hM_le : (M : ℝ) ≤ M1 := le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
      calc (1 / (M1 : ℝ)) * (u x).toReal ≤ (1 / (M1 : ℝ)) * M1 :=
            mul_le_mul_of_nonneg_left (le_trans hle hM_le) (by positivity)
        _ = 1 := by field_simp [hM1_pos.ne']
    have hw_supp : FiniteMeasureSupport w := by
      have hsub : Support w ⊆ Support u := by
        intro x hx; by_contra hnot
        apply hx
        simp only [Support, Set.mem_ofPred_eq, not_not] at hnot
        simp [w, hnot]
      exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub) hsupp
    have hMw_eq : (M1 : EReal) • w = u := by
      ext x
      simp only [Pi.smul_apply, smul_eq_mul, w]
      have hle := le_coe_of_ereal_abs_le (hu.1 x) (hM x)
      have hu_top : u x ≠ ⊤ := (lt_of_le_of_lt hle (EReal.coe_lt_top _)).ne
      have hu_nb : u x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hu.1 x))
      rw [← EReal.coe_toReal hu_top hu_nb]
      have hM1_coe : (M1 : EReal) = ((M1 : ℝ) : EReal) := by push_cast; rfl
      rw [hM1_coe, ← EReal.coe_mul, ← EReal.coe_mul]
      congr 1; field_simp [hM1_pos.ne']
    have hΦ_u0 : Φ u = 0 := by
      rw [← hMw_eq, hΦ_nsmul M1 hw_meas ⟨1, fun x => ereal_abs_le_of_nonneg_le (hw_meas.1 x) (by simpa using hw_le1 x)⟩ hw_supp,
          hΦ_zero_of_le1 hw_meas hw_le1 hw_supp, mul_zero]
    have hi := unique_finite_on_bounded_supp integ hsimple hadd hu ⟨M, hM⟩ hsupp
    have hl := h_lower_fin hu ⟨M, hM⟩ hsupp
    dsimp only [Φ] at hΦ_u0
    rw [← EReal.coe_toReal hi.2 hi.1, ← EReal.coe_toReal hl.2 hl.1, EReal.coe_eq_coe_iff]
    linarith
  intro f hf
  have h_horiz : ∀ n : ℕ, integ (f * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' d) n).indicator') =
      LowerUnsignedLebesgueIntegral (f * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' d) n).indicator') := by
    intro n
    have h_vert_n : ∀ m : ℕ,
        integ (fun x => min ((f * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' d) n).indicator') x) m) =
        LowerUnsignedLebesgueIntegral (fun x => min ((f * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' d) n).indicator') x) m) := by
      intro m
      let fn := f * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' d) n).indicator'
      have hfn_meas : UnsignedMeasurable fn := UnsignedMeasurable.mul_indicator_ball hf n
      have hfnm_meas : UnsignedMeasurable (fun x => min (fn x) m) := UnsignedMeasurable.min_nat hfn_meas m
      have hfnm_bound : EReal.BoundedFunction (fun x => min (fn x) m) :=
        ⟨m, fun x => ereal_abs_le_of_nonneg_le (hfnm_meas.1 x) (min_le_right _ _)⟩
      have hfnm_supp : FiniteMeasureSupport (fun x => min (fn x) m) := by
        have hsub : Support (fun x => min (fn x) m) ⊆ Support fn := by
          intro x hx; by_contra hnot
          apply hx; simp only [Support, Set.mem_ofPred_eq, not_not] at hnot
          simp [hnot]
        exact lt_of_le_of_lt (Lebesgue_outer_measure.mono hsub) (FiniteMeasureSupport.mul_indicator_ball n)
      exact h_bounded_supp _ hfnm_meas hfnm_bound hfnm_supp
    let fn := f * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' d) n).indicator'
    have hfn_meas : UnsignedMeasurable fn := UnsignedMeasurable.mul_indicator_ball hf n
    have h1 := hvert fn hfn_meas
    have h2 := LowerUnsignedLebesgueIntegral.eq_lim_vert_trunc hfn_meas
    dsimp only [fn] at h1
    simp_rw [h_vert_n] at h1
    exact tendsto_nhds_unique h1 h2
  have h3 : Filter.atTop.Tendsto
      (fun n : ℕ => integ (f * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' d) n).indicator'))
      (nhds (integ f)) := hhoriz f hf
  have h4 := LowerUnsignedLebesgueIntegral.eq_lim_horiz_trunc hf
  have h3' : Filter.atTop.Tendsto
      (fun n : ℕ => LowerUnsignedLebesgueIntegral (f * Real.toEReal ∘ (Metric.ball (0 : EuclideanSpace' d) n).indicator'))
      (nhds (integ f)) := by
    simpa [h_horiz] using h3
  exact tendsto_nhds_unique h3' h4

/-- Exercise 1.3.15 (Translation invariance). -/
theorem UnsignedLebesgueIntegral.trans {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) (a: EuclideanSpace' d) :
    UnsignedLebesgueIntegral (fun x ↦ f (x + a)) = hf.integ := by
  -- [Exercise solution]
  have h_helper : ∀ (h : EuclideanSpace' d → EReal) (b : EuclideanSpace' d),
      LowerUnsignedLebesgueIntegral h ≤ LowerUnsignedLebesgueIntegral (fun x => h (x + b)) := by
    intro h b
    unfold LowerUnsignedLebesgueIntegral
    apply sSup_le
    rintro R ⟨g, hg, hcond⟩
    have : Nonempty (EuclideanSpace' d) := inferInstance
    have hReq : R = hg.integ := (hcond (Classical.arbitrary _)).2
    have ⟨k, c, E, hcE, hg_eq⟩ := hg
    let E' : Fin k → Set (EuclideanSpace' d) := fun i => {x | x + b ∈ E i}
    have hE'_meas : ∀ i, LebesgueMeasurable (E' i) := by
      intro i
      open Pointwise in
      have h_eq : E' i = E i + ({-b} : Set (EuclideanSpace' d)) := by
        ext x
        simp only [E', Set.mem_ofPred_eq, Set.mem_add, Set.mem_singleton_iff]
        constructor
        · intro hx
          exact ⟨x + b, hx, -b, rfl, by abel⟩
        · rintro ⟨y, hy, z, rfl, hsum⟩
          rw [← hsum]
          simpa [add_assoc] using hy
      rw [h_eq]
      exact (LebesgueMeasurable.translate (E i) (-b)).mp (hcE i).1
    have hE'_pre : ∀ i x, x ∈ E' i ↔ x + b ∈ E i := fun _ _ => Iff.rfl
    let g' : EuclideanSpace' d → EReal := fun x => g (x + b)
    have hg'_eq : g' = ∑ i : Fin k, c i • EReal.indicator (E' i) := by
      ext x
      have hval := congrArg (fun φ : EuclideanSpace' d → EReal => φ (x + b)) hg_eq
      dsimp only [g']
      rw [hval]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : x ∈ E' i
      · have hx' : x + b ∈ E i := (hE'_pre i x).mp hx
        rw [EReal.indicator_of_mem hx, EReal.indicator_of_mem hx']
      · have hx' : x + b ∉ E i := fun hmem => hx ((hE'_pre i x).mpr hmem)
        rw [EReal.indicator_of_notMem hx, EReal.indicator_of_notMem hx']
    have hg'_simple : UnsignedSimpleFunction g' := ⟨k, c, E', fun i => ⟨hE'_meas i, (hcE i).2⟩, hg'_eq⟩
    have hg'_integ : hg'_simple.integ = hg.integ := by
      rw [hg'_simple.integral_eq hE'_meas (fun i => (hcE i).2) hg'_eq,
          hg.integral_eq (fun i => (hcE i).1) (fun i => (hcE i).2) hg_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      open Pointwise in
      have h_eq : E' i = E i + ({-b} : Set (EuclideanSpace' d)) := by
        ext x
        simp only [E', Set.mem_ofPred_eq, Set.mem_add, Set.mem_singleton_iff]
        constructor
        · intro hx; exact ⟨x + b, hx, -b, rfl, by abel⟩
        · rintro ⟨y, hy, z, rfl, hsum⟩; rw [← hsum]; simpa [add_assoc] using hy
      rw [h_eq, Lebesgue_measure.translate (-b) (hcE i).1]
    apply le_sSup
    refine ⟨g', hg'_simple, fun x => ⟨(hcond (x + b)).1, ?_⟩⟩
    rw [hg'_integ, ← hReq]
  change LowerUnsignedLebesgueIntegral (fun x => f (x + a)) = LowerUnsignedLebesgueIntegral f
  apply le_antisymm
  · have h2 := h_helper (fun x => f (x + a)) (-a)
    simpa [add_assoc] using h2
  · exact h_helper f a

/-- Exercise 1.3.16 (Linear change of variables). -/
theorem UnsignedLebesgueIntegral.comp_linear {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) (A: EuclideanSpace' d →ₗ[ℝ] EuclideanSpace' d) (hA: A.det ≠ 0) :
    UnsignedLebesgueIntegral (fun x ↦ f (A x)) = |A.det|⁻¹ * hf.integ := by
  -- [Exercise solution]
  let _ := hf
  let M : Matrix (Fin d) (Fin d) ℝ := fun i j => (A (WithLp.toLp 2 (Pi.single j 1))) i
  have h_sum_apply : ∀ (v : Fin d → EuclideanSpace' d) (k : Fin d),
      (∑ j, v j) k = ∑ j, v j k := by
    intro v k
    have : ∀ s : Finset (Fin d), (∑ j ∈ s, v j) k = ∑ j ∈ s, v j k := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s has ih => simp [Finset.sum_insert has, ih]
    exact this Finset.univ
  have hA_eq : ∀ x : EuclideanSpace' d, A x = WithLp.toLp 2 (M.mulVec x.ofLp) := by
    intro x
    apply PiLp.ext
    intro i
    have hx_sum : x = ∑ j : Fin d, x j • WithLp.toLp 2 (Pi.single j (1 : ℝ)) := by
      apply PiLp.ext
      intro k
      rw [h_sum_apply]
      simp
    conv_lhs => rw [hx_sum, map_sum]
    rw [h_sum_apply]
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
    change ∑ j : Fin d, x j * M i j = (M.mulVec x.ofLp) i
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hA_conj : A = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
      ((Matrix.toLin' M).comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap) := by
    ext x i
    have := congrArg (fun v : EuclideanSpace' d => v i) (hA_eq x)
    simpa [Matrix.toLin'_apply] using this
  have hM_det_eq : M.det = A.det := by
    rw [hA_conj]
    have h_conj : ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
        ((Matrix.toLin' M).comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap)).det =
        (Matrix.toLin' M).det := by
      simpa using LinearMap.det_conj (Matrix.toLin' M) (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
    rw [h_conj, LinearMap.det_toLin']
  have hM_det : M.det ≠ 0 := hM_det_eq ▸ hA
  letI : Invertible M := Matrix.invertibleOfIsUnitDet (A := M) (isUnit_iff_ne_zero.mpr hM_det)
  have hA_eq_equiv : ∀ x : EuclideanSpace' d, A x = M.linear_equiv x := by
    intro x
    exact hA_eq x
  have h_helper : ∀ (h : EuclideanSpace' d → EReal) (T : Matrix (Fin d) (Fin d) ℝ) [Invertible T],
      |T.det|⁻¹ * LowerUnsignedLebesgueIntegral h ≤
        LowerUnsignedLebesgueIntegral (fun x => h (T.linear_equiv x)) := by
    intro h T _
    have hT_det : T.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse (Matrix.inv_mul_of_invertible T)
    have hT_pos : 0 < |T.det| := abs_pos.mpr hT_det
    let Tinv : Matrix (Fin d) (Fin d) ℝ := T⁻¹
    haveI : Invertible Tinv := ⟨T, Matrix.mul_inv_of_invertible T, Matrix.inv_mul_of_invertible T⟩
    have hT_left : ∀ x : EuclideanSpace' d, Tinv.linear_equiv (T.linear_equiv x) = x := by
      intro x
      apply PiLp.ext
      intro i
      have hx : (Tinv * T).mulVec x.ofLp = x.ofLp := by
        simp [Tinv, Matrix.inv_mul_of_invertible T]
      simp only [Matrix.linear_equiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.toLin'_apply]
      rw [Matrix.mulVec_mulVec]
      exact congrFun hx i
    have hT_right : ∀ y : EuclideanSpace' d, T.linear_equiv (Tinv.linear_equiv y) = y := by
      intro y
      apply PiLp.ext
      intro i
      have hy : (T * Tinv).mulVec y.ofLp = y.ofLp := by
        simp [Tinv, Matrix.mul_inv_of_invertible T]
      simp only [Matrix.linear_equiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.toLin'_apply]
      rw [Matrix.mulVec_mulVec]
      exact congrFun hy i
    let hT_equiv : EuclideanSpace' d ≃ₗ[ℝ] EuclideanSpace' d :=
      LinearEquiv.ofLinearMap T.linear_equiv.toLinearMap Tinv.linear_equiv.toLinearMap
        (LinearMap.ext hT_right) (LinearMap.ext hT_left)
    have h_pre_eq : ∀ E : Set (EuclideanSpace' d),
        T.linear_equiv ⁻¹' E = Tinv.linear_equiv '' E := by
      intro E
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hx
        exact ⟨T.linear_equiv x, hx, hT_left x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [hT_right y] using hy
    have hTinv_det_mul : T.det * Tinv.det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_inv_of_invertible T, Matrix.det_one]
    have hTinv_det : |Tinv.det| = |T.det|⁻¹ := by
      rw [eq_inv_of_mul_eq_one_right hTinv_det_mul, abs_inv]
    have h_sSup_ineq : ∀ R ∈ { R | ∃ g : EuclideanSpace' d → EReal, ∃ hg : UnsignedSimpleFunction g,
        ∀ x, g x ≤ h x ∧ R = hg.integ },
        ((|T.det|⁻¹ : ℝ) : EReal) * R ≤ LowerUnsignedLebesgueIntegral (fun x => h (T.linear_equiv x)) := by
      rintro R ⟨g, hg, hcond⟩
      have : Nonempty (EuclideanSpace' d) := inferInstance
      have hReq : R = hg.integ := (hcond (Classical.arbitrary _)).2
      have ⟨k, c, E, hcE, hg_eq⟩ := hg
      let E' : Fin k → Set (EuclideanSpace' d) := fun i => Tinv.linear_equiv '' (E i)
      have hE'_meas : ∀ i, LebesgueMeasurable (E' i) := by
        intro i
        have h_img : E' i = hT_equiv.symm '' (E i) := by
          ext x
          simp only [E', Set.mem_image, hT_equiv]
          rfl
        rw [h_img]
        exact LebesgueMeasurable.linear hT_equiv.symm (hcE i).1
      let g' : EuclideanSpace' d → EReal := fun x => g (T.linear_equiv x)
      have hg'_eq : g' = ∑ i : Fin k, c i • EReal.indicator (E' i) := by
        ext x
        have hval := congrArg (fun φ : EuclideanSpace' d → EReal => φ (T.linear_equiv x)) hg_eq
        dsimp only [g']
        rw [hval]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hx : x ∈ E' i
        · have hx' : T.linear_equiv x ∈ E i := by
            change x ∈ Tinv.linear_equiv '' E i at hx
            rw [← h_pre_eq] at hx
            exact hx
          rw [EReal.indicator_of_mem hx, EReal.indicator_of_mem hx']
        · have hx' : T.linear_equiv x ∉ E i := by
            intro hmem
            apply hx
            change x ∈ Tinv.linear_equiv '' E i
            rw [← h_pre_eq]
            exact hmem
          rw [EReal.indicator_of_notMem hx, EReal.indicator_of_notMem hx']
      have hg'_simple : UnsignedSimpleFunction g' := ⟨k, c, E', fun i => ⟨hE'_meas i, (hcE i).2⟩, hg'_eq⟩
      have hg'_integ : hg'_simple.integ = ((|T.det|⁻¹ : ℝ) : EReal) * hg.integ := by
        rw [hg'_simple.integral_eq hE'_meas (fun i => (hcE i).2) hg'_eq,
            hg.integral_eq (fun i => (hcE i).1) (fun i => (hcE i).2) hg_eq]
        rw [EReal.mul_finset_sum_of_nonneg k ((|T.det|⁻¹ : ℝ) : EReal)
          (fun i => c i * Lebesgue_measure (E i))
          (fun i => mul_nonneg (hcE i).2 (Lebesgue_outer_measure.nonneg _))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Lebesgue_measure.linear Tinv (hcE i).1, hTinv_det]
        rw [mul_left_comm]
      rw [hReq, ← hg'_integ]
      unfold LowerUnsignedLebesgueIntegral
      exact le_sSup ⟨g', hg'_simple, fun x => ⟨(hcond (T.linear_equiv x)).1, rfl⟩⟩
    unfold LowerUnsignedLebesgueIntegral
    have h_sSup_le : sSup { R | ∃ g : EuclideanSpace' d → EReal, ∃ hg : UnsignedSimpleFunction g,
        ∀ x, g x ≤ h x ∧ R = hg.integ } ≤
        ((|T.det| : ℝ) : EReal) * LowerUnsignedLebesgueIntegral (fun x => h (T.linear_equiv x)) := by
      apply sSup_le
      intro R hR
      have h_ineq := h_sSup_ineq R hR
      have h_mul := mul_le_mul_of_nonneg_left h_ineq (EReal.coe_nonneg.mpr hT_pos.le)
      rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hT_pos.ne', EReal.coe_one, one_mul] at h_mul
      exact h_mul
    have h_mul_back := mul_le_mul_of_nonneg_left h_sSup_le
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hT_pos.le))
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hT_pos.ne', EReal.coe_one, one_mul] at h_mul_back
    exact h_mul_back
  change LowerUnsignedLebesgueIntegral (fun x => f (A x)) = |A.det|⁻¹ * LowerUnsignedLebesgueIntegral f
  have h_eq_M : (fun x => f (A x)) = (fun x => f (M.linear_equiv x)) := by
    ext x; rw [hA_eq_equiv x]
  rw [h_eq_M, ← hM_det_eq]
  apply le_antisymm
  · let Minv : Matrix (Fin d) (Fin d) ℝ := M⁻¹
    haveI : Invertible Minv := ⟨M, Matrix.mul_inv_of_invertible M, Matrix.inv_mul_of_invertible M⟩
    have h2 := h_helper (fun x => f (M.linear_equiv x)) Minv
    have h_cancel : (fun x => f (M.linear_equiv (Minv.linear_equiv x))) = f := by
      ext x
      congr 1
      apply PiLp.ext
      intro i
      have hx : (M * Minv).mulVec x.ofLp = x.ofLp := by
        simp [Minv, Matrix.mul_inv_of_invertible M]
      simp only [Matrix.linear_equiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.toLin'_apply]
      rw [Matrix.mulVec_mulVec]
      exact congrFun hx i
    rw [h_cancel] at h2
    have hMinv_det_mul : M.det * Minv.det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_inv_of_invertible M, Matrix.det_one]
    have hMinv_det : |Minv.det|⁻¹ = |M.det| := by
      rw [eq_inv_of_mul_eq_one_right hMinv_det_mul, abs_inv, inv_inv]
    rw [hMinv_det] at h2
    have hM_pos : 0 < |M.det| := abs_pos.mpr hM_det
    have h_mul := mul_le_mul_of_nonneg_left h2 (EReal.coe_nonneg.mpr (inv_nonneg.mpr hM_pos.le))
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hM_pos.ne', EReal.coe_one, one_mul] at h_mul
    exact h_mul
  · exact h_helper f M

/-- Exercise 1.3.17 (Compatibility with the Riemann integral). -/
theorem RiemannIntegral.eq_UnsignedLebesgueIntegral {I: BoundedInterval} {f: ℝ → ℝ}
    (hf: RiemannIntegrableOn f I) (hnonneg: ∀ x ∈ I.toSet, 0 ≤ f x) :
    (riemannIntegral f I : EReal) = UnsignedLebesgueIntegral (Real.toEReal ∘ (fun x ↦ (f x) * (I.toSet.indicator' x)) ∘ EuclideanSpace'.equiv_Real) := by
  -- [Exercise solution]
  classical
  let target : EuclideanSpace' 1 → EReal :=
    Real.toEReal ∘ (fun x => f x * I.toSet.indicator' x) ∘ EuclideanSpace'.equiv_Real
  change (riemannIntegral f I : EReal) = LowerUnsignedLebesgueIntegral target
  obtain ⟨M, hM⟩ := RiemannIntegrable.bounded hf
  have hM' : ∀ x ∈ I.toSet, |f x| ≤ M := fun x hx => hM x hx
  have hd : DarbouxIntegrableOn f I := (RiemannIntegrableOn.iff_darbouxIntegrable ⟨M, hM⟩).mp hf
  have h_ri_eq : riemannIntegral f I = LowerDarbouxIntegral f I := riemann_integral_eq_darboux_integral hf
  have h_ri_upp : riemannIntegral f I = UpperDarbouxIntegral f I := h_ri_eq.trans hd.2.2.2
  have h_pc_to_simple : ∀ (p : PiecewiseConstantFunction I),
      ∃ (φ : EuclideanSpace' 1 → EReal) (hφ : UnsignedSimpleFunction φ),
        (∀ x : ℝ, φ (Real.equiv_EuclideanSpace' x) =
          if x ∈ I.toSet then ((max (p.f x) 0 : ℝ) : EReal) else 0) ∧
        hφ.integ = ((∑ J : p.T, max (p.c J) 0 * |J.val|ₗ : ℝ) : EReal) := by
    intro p
    let e := (Finset.equivFin p.T).symm
    let c_u : Fin p.T.card → EReal := fun i => ((max (p.c (e i)) 0 : ℝ) : EReal)
    let E_u : Fin p.T.card → Set (EuclideanSpace' 1) :=
      fun i => Real.equiv_EuclideanSpace' '' (e i).val.toSet
    have hE_meas : ∀ i, LebesgueMeasurable (E_u i) := by
      intro i
      have heq : E_u i = (e i).val.toBox.toSet := (BoundedInterval.coe_of_box _).symm
      rw [heq]
      exact (IsElementary.box _).measurable
    have hc_nn : ∀ i, 0 ≤ c_u i := fun i => EReal.coe_nonneg.mpr (le_max_right _ _)
    let φ : EuclideanSpace' 1 → EReal := ∑ i : Fin p.T.card, c_u i • EReal.indicator (E_u i)
    have hφ : UnsignedSimpleFunction φ := ⟨p.T.card, c_u, E_u, fun i => ⟨hE_meas i, hc_nn i⟩, rfl⟩
    have hE_m : ∀ i, Lebesgue_measure (E_u i) = (|(e i).val|ₗ : EReal) := by
      intro i
      have heq : E_u i = (e i).val.toBox.toSet := (BoundedInterval.coe_of_box _).symm
      rw [heq]
      unfold Lebesgue_measure
      rw [Lebesgue_outer_measure.elementary _ (IsElementary.box _), IsElementary.measure_of_box,
        Box.volume_of_interval]
    refine ⟨φ, hφ, ?_, ?_⟩
    · intro x
      by_cases hxI : x ∈ I.toSet
      · rw [if_pos hxI]
        have hx_cov : x ∈ ⋃ J ∈ p.T, J.toSet := by rw [← p.cover]; exact hxI
        simp only [Set.mem_iUnion, exists_prop] at hx_cov
        obtain ⟨J, hJT, hxJ⟩ := hx_cov
        let j : Fin p.T.card := (Finset.equivFin p.T) ⟨J, hJT⟩
        have hj_eq : e j = ⟨J, hJT⟩ := (Finset.equivFin p.T).symm_apply_apply _
        have hx_in : Real.equiv_EuclideanSpace' x ∈ E_u j := ⟨x, by simpa [hj_eq] using hxJ, rfl⟩
        have h_other : ∀ i ≠ j, Real.equiv_EuclideanSpace' x ∉ E_u i := by
          intro i hij ⟨y, hy, hy_eq⟩
          have hyx : y = x := Real.equiv_EuclideanSpace'.injective hy_eq
          subst hyx
          have hne_val : (e i).val ≠ J := by
            intro heq
            apply hij
            have : e i = e j := Subtype.ext (by rw [heq, hj_eq])
            exact e.injective this
          have hdisj := p.disjoint (e i).2 hJT hne_val
          exact Set.disjoint_left.mp hdisj hy hxJ
        simp only [φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · rw [EReal.indicator_of_mem hx_in, mul_one]
          have hpx : p.f x = p.c ⟨J, hJT⟩ := p.const ⟨J, hJT⟩ x hxJ
          simp [c_u, hj_eq, hpx]
        · intro i _ hij
          rw [EReal.indicator_of_notMem (h_other i hij), mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      · rw [if_neg hxI]
        have h_none : ∀ i, Real.equiv_EuclideanSpace' x ∉ E_u i := by
          intro i ⟨y, hy, hy_eq⟩
          have hyx : y = x := Real.equiv_EuclideanSpace'.injective hy_eq
          subst hyx
          apply hxI
          rw [p.cover]
          exact Set.mem_biUnion (e i).2 hy
        simp only [φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_zero]
        intro i _
        rw [EReal.indicator_of_notMem (h_none i), mul_zero]
    · rw [hφ.integral_eq hE_meas hc_nn rfl]
      simp_rw [hE_m, c_u, ← EReal.coe_mul]
      rw [← EReal.coe_finset_sum (fun i _ => mul_nonneg (le_max_right _ _) (BoundedInterval.length_nonneg _))]
      congr 1
      exact Fintype.sum_equiv e _ (fun J => max (p.c J) 0 * |J.val|ₗ) (fun _ => rfl)
  apply le_antisymm
  · apply EReal.le_of_forall_pos_le_add'
    intro ε hε
    have h_ne_low : ({ R | ∃ g : PiecewiseConstantFunction I, g.integral = R ∧ ∀ x ∈ I.toSet, g.f x ≤ f x } : Set ℝ).Nonempty := by
      let g0 := PiecewiseConstantFunction.mkConst I (-M)
      refine ⟨g0.integral, g0, rfl, fun x hx => ?_⟩
      have h_abs := abs_le.mp (hM x hx)
      simpa [g0, PiecewiseConstantFunction.mkConst] using h_abs.1
    have h_lt : riemannIntegral f I - ε <
        sSup { R | ∃ g : PiecewiseConstantFunction I, g.integral = R ∧ ∀ x ∈ I.toSet, g.f x ≤ f x } := by
      rw [← LowerDarbouxIntegral, ← h_ri_eq]
      linarith
    obtain ⟨R, ⟨g, rfl, hg_le⟩, hg_lt⟩ := exists_lt_of_lt_csSup h_ne_low h_lt
    obtain ⟨φ, hφ, hφ_val, hφ_int⟩ := h_pc_to_simple g
    have hφ_le_t : ∀ y : EuclideanSpace' 1, φ y ≤ target y := by
      intro y
      let x := EuclideanSpace'.equiv_Real y
      have hy_eq : y = Real.equiv_EuclideanSpace' x := (Real.equiv_EuclideanSpace'.apply_symm_apply y).symm
      rw [hy_eq, hφ_val]
      dsimp only [target, Function.comp_apply]
      simp only [EuclideanSpace'.equiv_Real.apply_symm_apply]
      by_cases hxI : x ∈ I.toSet
      · rw [if_pos hxI, Set.indicator'_of_mem hxI, mul_one]
        exact EReal.coe_le_coe_iff.mpr (max_le (hg_le x hxI) (hnonneg x hxI))
      · rw [if_neg hxI, Set.indicator'_of_notMem hxI, mul_zero, EReal.coe_zero]
    have hg_le_int : g.integral ≤ ∑ J : g.T, max (g.c J) 0 * |J.val|ₗ := by
      apply Finset.sum_le_sum
      intro J _
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (BoundedInterval.length_nonneg _)
    have h_φ_le_L : hφ.integ ≤ LowerUnsignedLebesgueIntegral target := by
      unfold LowerUnsignedLebesgueIntegral
      exact le_sSup ⟨φ, hφ, fun y => ⟨hφ_le_t y, rfl⟩⟩
    calc (riemannIntegral f I : EReal)
        = (((riemannIntegral f I - ε) + ε : ℝ) : EReal) := by congr 1; ring
      _ ≤ (g.integral + ε : ℝ) := EReal.coe_le_coe_iff.mpr (by linarith)
      _ ≤ (∑ J : g.T, max (g.c J) 0 * |J.val|ₗ + ε : ℝ) :=
          EReal.coe_le_coe_iff.mpr (by linarith)
      _ = hφ.integ + (ε : EReal) := by rw [EReal.coe_add, hφ_int]
      _ ≤ LowerUnsignedLebesgueIntegral target + (ε : EReal) := add_le_add h_φ_le_L le_rfl
  · apply EReal.le_of_forall_pos_le_add'
    intro ε hε
    have h_ne_upp : ({ R | ∃ h : PiecewiseConstantFunction I, h.integral = R ∧ ∀ x ∈ I.toSet, f x ≤ h.f x } : Set ℝ).Nonempty := by
      let h0 := PiecewiseConstantFunction.mkConst I M
      refine ⟨h0.integral, h0, rfl, fun x hx => ?_⟩
      have h_abs := abs_le.mp (hM x hx)
      simpa [h0, PiecewiseConstantFunction.mkConst] using h_abs.2
    have h_lt : sInf { R | ∃ h : PiecewiseConstantFunction I, h.integral = R ∧ ∀ x ∈ I.toSet, f x ≤ h.f x } <
        riemannIntegral f I + ε := by
      rw [← UpperDarbouxIntegral, ← h_ri_upp]
      linarith
    obtain ⟨R, ⟨h, rfl, hh_ge⟩, hh_lt⟩ := exists_lt_of_csInf_lt h_ne_upp h_lt
    obtain ⟨ψ, hψ, hψ_val, hψ_int⟩ := h_pc_to_simple h
    have ht_le_ψ : ∀ y : EuclideanSpace' 1, target y ≤ ψ y := by
      intro y
      let x := EuclideanSpace'.equiv_Real y
      have hy_eq : y = Real.equiv_EuclideanSpace' x := (Real.equiv_EuclideanSpace'.apply_symm_apply y).symm
      rw [hy_eq, hψ_val]
      dsimp only [target, Function.comp_apply]
      simp only [EuclideanSpace'.equiv_Real.apply_symm_apply]
      by_cases hxI : x ∈ I.toSet
      · rw [if_pos hxI, Set.indicator'_of_mem hxI, mul_one]
        exact EReal.coe_le_coe_iff.mpr (le_trans (hh_ge x hxI) (le_max_left _ _))
      · rw [if_neg hxI, Set.indicator'_of_notMem hxI, mul_zero, EReal.coe_zero]
    have hh_eq_int : ∑ J : h.T, max (h.c J) 0 * |J.val|ₗ = h.integral := by
      apply Finset.sum_congr rfl
      intro J _
      by_cases hne_J : J.val.toSet.Nonempty
      · obtain ⟨x, hxJ⟩ := hne_J
        have hxI : x ∈ I.toSet := by rw [h.cover]; exact Set.mem_biUnion J.2 hxJ
        have hc_nn : 0 ≤ h.c J := by
          have := le_trans (hnonneg x hxI) (hh_ge x hxI)
          rwa [h.const J x hxJ] at this
        rw [max_eq_left hc_nn]
      · rw [Set.not_nonempty_iff_eq_empty] at hne_J
        have hlen0 : |J.val|ₗ = 0 := by
          have hbox0 : J.val.toBox.toSet = ∅ := by
            rw [BoundedInterval.coe_of_box, hne_J, Set.image_empty]
          have hv := Box.volume_eq_zero_of_empty J.val.toBox hbox0
          rwa [Box.volume_of_interval] at hv
        rw [hlen0, mul_zero, mul_zero]
    have h_L_le_ψ : LowerUnsignedLebesgueIntegral target ≤ hψ.integ :=
      le_trans (LowerUnsignedLebesgueIntegral.le_upperIntegral target) (by
        unfold UpperUnsignedLebesgueIntegral
        exact sInf_le ⟨ψ, hψ, fun y => ⟨ht_le_ψ y, rfl⟩⟩)
    calc LowerUnsignedLebesgueIntegral target
        ≤ hψ.integ := h_L_le_ψ
      _ = (h.integral : EReal) := by rw [hψ_int, hh_eq_int]
      _ ≤ (riemannIntegral f I + ε : ℝ) := EReal.coe_le_coe_iff.mpr hh_lt.le
      _ = (riemannIntegral f I : EReal) + (ε : EReal) := EReal.coe_add _ _

/-- Lemma 1.3.15 (Markov's inequality) -/
theorem UnsignedLebesgueIntegral.markov_inequality {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) {t:ℝ} (ht: 0 < t) :
    Lebesgue_measure { x | f x ≥ t } ≤ hf.integ / (t:EReal) := by
  -- [Exercise solution]
  let S : Set (EuclideanSpace' d) := {x | f x ≥ (t : EReal)}
  have hS_meas_all : ∀ s : EReal, LebesgueMeasurable {x | f x ≥ s} :=
    ((UnsignedMeasurable.TFAE hf.1).out 1 6).mp hf
  have hS_meas : LebesgueMeasurable S := hS_meas_all (t : EReal)
  let g : EuclideanSpace' d → EReal := (t : EReal) • EReal.indicator S
  have hg_simple : UnsignedSimpleFunction g :=
    (UnsignedSimpleFunction.indicator hS_meas).smul (EReal.coe_nonneg.mpr ht.le)
  have hg_le_f : ∀ x, g x ≤ f x := by
    intro x
    simp only [g, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ S
    · rw [EReal.indicator_of_mem hx, mul_one]
      exact hx
    · rw [EReal.indicator_of_notMem hx, mul_zero]
      exact hf.1 x
  have hg_integ : hg_simple.integ = (t : EReal) * Lebesgue_measure S := by
    have h_eq : g = ∑ _ : Fin 1, (t : EReal) • EReal.indicator S := by ext x; simp [g]
    have h := hg_simple.integral_eq (fun _ : Fin 1 => hS_meas)
      (fun _ : Fin 1 => EReal.coe_nonneg.mpr ht.le) h_eq
    simpa using h
  have h_mul_le : (t : EReal) * Lebesgue_measure S ≤ hf.integ := by
    rw [← hg_integ]
    change hg_simple.integ ≤ LowerUnsignedLebesgueIntegral f
    unfold LowerUnsignedLebesgueIntegral
    exact le_sSup ⟨g, hg_simple, fun x => ⟨hg_le_f x, rfl⟩⟩
  by_cases htop : hf.integ = ⊤
  · rw [htop, div_eq_mul_inv, ← EReal.coe_inv, EReal.top_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr ht))]
    exact le_top
  have hf_nn : 0 ≤ hf.integ := LowerUnsignedLebesgueIntegral.nonneg hf.1
  have hf_nb : hf.integ ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hf_nn)
  have hS_top : Lebesgue_measure S ≠ ⊤ := by
    intro hSt
    rw [hSt, EReal.mul_top_of_pos (EReal.coe_pos.mpr ht)] at h_mul_le
    exact htop (top_le_iff.mp h_mul_le)
  have hS_nn : 0 ≤ Lebesgue_measure S := Lebesgue_outer_measure.nonneg _
  have hS_nb : Lebesgue_measure S ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hS_nn)
  rw [← EReal.coe_toReal htop hf_nb, ← EReal.coe_toReal hS_top hS_nb] at h_mul_le ⊢
  rw [← EReal.coe_mul] at h_mul_le
  have h_real := EReal.coe_le_coe_iff.mp h_mul_le
  rw [← EReal.coe_div]
  exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ ht).mpr (by linarith))

/-- Exercise 1.3.18 (ii) -/
theorem UnsignedLebesgueIntegral.ae_finite {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) (hfin: UnsignedLebesgueIntegral f < ⊤) :
    AlmostAlways (fun x ↦ f x < ⊤) := by
  -- [Exercise solution]
  unfold AlmostAlways IsNull
  have h_sub : {x | ¬(f x < ⊤)} ⊆ ⋂ n : ℕ, {x | f x ≥ ((n + 1 : ℕ) : EReal)} := by
    intro x hx
    simp only [Set.mem_setOf_eq, not_lt, top_le_iff] at hx
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    intro n
    rw [hx]
    exact le_top
  have hf_nn : 0 ≤ hf.integ := LowerUnsignedLebesgueIntegral.nonneg hf.1
  have hf_top : hf.integ ≠ ⊤ := hfin.ne
  have hf_nb : hf.integ ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hf_nn)
  have h_le_zero : Lebesgue_outer_measure {x | ¬(f x < ⊤)} ≤ 0 := by
    apply EReal.le_of_forall_pos_le_add'
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (hf.integ.toReal / ε)
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have h_markov := UnsignedLebesgueIntegral.markov_inequality hf hn_pos
    have h_sub_n : {x | ¬(f x < ⊤)} ⊆ {x | f x ≥ (((n + 1 : ℕ) : ℝ) : EReal)} := by
      intro x hx
      have := Set.mem_iInter.mp (h_sub hx) n
      simpa using this
    have h_div_le : hf.integ / (((n + 1 : ℕ) : ℝ) : EReal) ≤ (ε : EReal) := by
      rw [← EReal.coe_toReal hf_top hf_nb, ← EReal.coe_div]
      apply EReal.coe_le_coe_iff.mpr
      have h1 : hf.integ.toReal / ε < (n + 1 : ℕ) := lt_trans hn (by norm_cast; omega)
      have h2 := (div_lt_iff₀ hε).mp h1
      exact (div_le_iff₀ hn_pos).mpr (by linarith)
    calc Lebesgue_outer_measure {x | ¬(f x < ⊤)}
        ≤ Lebesgue_measure {x | f x ≥ (((n + 1 : ℕ) : ℝ) : EReal)} :=
          Lebesgue_outer_measure.mono h_sub_n
      _ ≤ hf.integ / (((n + 1 : ℕ) : ℝ) : EReal) := h_markov
      _ ≤ (ε : EReal) := h_div_le
      _ = 0 + (ε : EReal) := (zero_add _).symm
  exact le_antisymm h_le_zero (Lebesgue_outer_measure.nonneg _)

theorem UnsignedLebesgueIntegral.ae_finite_no_converse : ∃ (d:ℕ) (f: EuclideanSpace' d → EReal) (hf: UnsignedMeasurable f) (hfin: AlmostAlways (fun x ↦ f x < ⊤)), UnsignedLebesgueIntegral f = ⊤ := by
  -- [Exercise solution]
  let f : EuclideanSpace' 1 → EReal := fun _ => (1 : EReal)
  have hf_simple : UnsignedSimpleFunction f := by
    have heq : f = ∑ _ : Fin 1, (1 : EReal) • EReal.indicator (Set.univ : Set (EuclideanSpace' 1)) := by
      ext x; simp [f, EReal.indicator_of_mem]
    exact ⟨1, fun _ => 1, fun _ => Set.univ, fun _ => ⟨IsOpen.measurable isOpen_univ, zero_le_one⟩, heq⟩
  have hf_meas : UnsignedMeasurable f := hf_simple.unsignedMeasurable
  have hfin : AlmostAlways (fun x => f x < ⊤) :=
    AlmostAlways.ofAlways fun x => by dsimp [f]; rw [← EReal.coe_one]; exact EReal.coe_lt_top 1
  refine ⟨1, f, hf_meas, hfin, ?_⟩
  change LowerUnsignedLebesgueIntegral f = ⊤
  rw [LowerUnsignedLebesgueIntegral.eq_simpleIntegral hf_simple]
  have heq : f = ∑ _ : Fin 1, (1 : EReal) • EReal.indicator (Set.univ : Set (EuclideanSpace' 1)) := by
    ext x; simp [f, EReal.indicator_of_mem]
  rw [hf_simple.integral_eq (fun _ : Fin 1 => IsOpen.measurable isOpen_univ)
    (fun _ : Fin 1 => zero_le_one) heq]
  simp only [Fin.sum_univ_one, one_mul]
  rw [← top_le_iff, ← Ici0_measure_eq_top]
  exact Lebesgue_outer_measure.mono (Set.subset_univ _)

/-- Exercise 1.3.18 (iii) -/
theorem UnsignedLebesgueIntegral.eq_zero_aeZero {d:ℕ} {f: EuclideanSpace' d → EReal} (hf: UnsignedMeasurable f) :
     hf.integ = 0 ↔ AlmostAlways (fun x ↦ f x = 0) := by
  -- [Exercise solution]
  constructor
  · intro hzero
    unfold AlmostAlways IsNull
    let A : ℕ → Set (EuclideanSpace' d) := fun n => {x | f x ≥ ((1 / ((n : ℝ) + 1) : ℝ) : EReal)}
    have h_sub : {x | ¬(f x = 0)} ⊆ ⋃ n : ℕ, A n := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      have hpos : 0 < f x := lt_of_le_of_ne (hf.1 x) (Ne.symm hx)
      by_cases htop : f x = ⊤
      · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
        simp [A, htop]
      · have hnb : f x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hf.1 x))
        have hfx_pos : 0 < (f x).toReal := by
          rw [← EReal.coe_toReal htop hnb] at hpos
          exact EReal.coe_pos.mp hpos
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hfx_pos
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        change ((1 / ((n : ℝ) + 1) : ℝ) : EReal) ≤ f x
        rw [← EReal.coe_toReal htop hnb]
        exact EReal.coe_le_coe_iff.mpr hn.le
    have h_A_zero : ∀ n, Lebesgue_measure (A n) = 0 := by
      intro n
      have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hm := UnsignedLebesgueIntegral.markov_inequality hf hn_pos
      rw [hzero] at hm
      have h_div0 : (0 : EReal) / ((1 / ((n : ℝ) + 1) : ℝ) : EReal) = 0 := by
        rw [← EReal.coe_zero, ← EReal.coe_div, zero_div]
      rw [h_div0] at hm
      exact le_antisymm hm (Lebesgue_outer_measure.nonneg _)
    have h_union_le : Lebesgue_outer_measure (⋃ n, A n) ≤ ∑' n, Lebesgue_outer_measure (A n) :=
      Lebesgue_outer_measure.union_le A
    have h_tsum_zero : ∑' n, Lebesgue_outer_measure (A n) = 0 := by
      have : (fun n => Lebesgue_outer_measure (A n)) = fun _ => 0 := funext h_A_zero
      rw [this, tsum_zero]
    have h_le : Lebesgue_outer_measure {x | ¬(f x = 0)} ≤ 0 :=
      le_trans (Lebesgue_outer_measure.mono h_sub) (h_union_le.trans h_tsum_zero.le)
    exact le_antisymm h_le (Lebesgue_outer_measure.nonneg _)
  · intro hae
    have h0_meas : UnsignedMeasurable (0 : EuclideanSpace' d → EReal) :=
      UnsignedSimpleFunction.zero_fn.unsignedMeasurable
    have hae' : AlmostAlways (fun x => f x = (0 : EuclideanSpace' d → EReal) x) := hae
    change LowerUnsignedLebesgueIntegral f = 0
    rw [LowerUnsignedLebesgueIntegral.integral_eq_integral_of_aeEqual hf h0_meas hae']
    rw [LowerUnsignedLebesgueIntegral.eq_simpleIntegral UnsignedSimpleFunction.zero_fn]
    exact UnsignedSimpleFunction.zero_integ
