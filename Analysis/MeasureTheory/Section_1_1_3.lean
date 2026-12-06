import Analysis.MeasureTheory.Section_1_1_2

/-!
# Introduction to Measure Theory, Section 1.1.3: Connections with the Riemann integral

A companion to Section 1.1.3 of the book "An introduction to Measure Theory".

-/

open BoundedInterval

/-- Definition 1.1.5.  (Riemann integrability) The interval {lean}`I` should be closed, though we will not enforce this.  We also permit the length to be 0. We index the tags and deltas starting from 0 rather than 1
in the text as this is slightly more convenient in Lean. -/
@[ext]
structure TaggedPartition (I: BoundedInterval) (n:ℕ) where
  x : Fin (n+1) → ℝ
  x_tag : Fin n → ℝ
  x_start : x 0 = I.a
  x_end : x (Fin.last n) = I.b
  x_mono : StrictMono x
  x_tag_between (i: Fin n) : x i.castSucc ≤ x_tag i ∧ x_tag i ≤ x i.succ

-- The width of the i-th subinterval in a tagged partition.
def TaggedPartition.delta {I: BoundedInterval} {n:ℕ} (P: TaggedPartition I n) (i:Fin n): ℝ :=
 P.x i.succ - P.x i.castSucc

-- The mesh size (supremum of subinterval widths) of a tagged partition.
noncomputable def TaggedPartition.norm {I: BoundedInterval} {n:ℕ} (P: TaggedPartition I n) : ℝ := iSup P.delta

-- The Riemann sum of f with respect to a tagged partition: sum of f(tag_i) * delta_i.
def TaggedPartition.RiemannSum {I: BoundedInterval} {n:ℕ} (f: ℝ → ℝ) (P: TaggedPartition I n) : ℝ :=
  ∑ i, f (P.x_tag i) * P.delta i

/-- {given (type := "ℕ") -show}`n` {lean}`Sigma (TaggedPartition I)` is the type of all partitions of {name}`I` with an unspecified number {name}`n` of components.  Here we define what it means to converge to zero in this type. -/
-- A filter on Sigma (TaggedPartition I) converging to zero as the partition norm shrinks.
noncomputable def TaggedPartition.nhds_zero (I: BoundedInterval) : Filter (Sigma (TaggedPartition I)) := Filter.comap (fun P ↦ P.snd.norm) (nhds 0)

-- Riemann integrability: Riemann sums converge to R as the partition norm tends to zero.
def riemann_integral_eq (f: ℝ → ℝ) (I: BoundedInterval) (R: ℝ) : Prop := (TaggedPartition.nhds_zero I).Tendsto (fun P ↦ TaggedPartition.RiemannSum f P.snd) (nhds R)

/-- Construct a uniform partition of {lean}`[a,b]` into {lean}`n` equal pieces with left endpoint tags. -/
noncomputable def TaggedPartition.uniform (I: BoundedInterval) (n: ℕ) (hn: n > 0) (_: I = Icc I.a I.b) (hab: I.a < I.b) : TaggedPartition I n where
  x := fun i => I.a + (I.b - I.a) * (i.val : ℝ) / n
  x_tag := fun i => I.a + (I.b - I.a) * (i.castSucc.val : ℝ) / n
  x_start := by simp
  x_end := by
    show I.a + (I.b - I.a) * ((Fin.last n).val : ℝ) / n = I.b
    rw [Fin.val_last]
    field_simp; linarith
  x_mono i j hij := by
    have h_width_pos : 0 < I.b - I.a := by linarith
    have h_n_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    apply add_lt_add_right
    apply div_lt_div_of_pos_right
    · exact mul_lt_mul_of_pos_left this h_width_pos
    · exact h_n_pos
  x_tag_between i := by
    constructor
    · -- i.castSucc.val = i.val
      rfl
    · -- i.castSucc.val ≤ i.succ.val
      have h_width_nonneg : 0 ≤ I.b - I.a := by linarith
      have h_n_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      show I.a + (I.b - I.a) * (i.castSucc.val : ℝ) / n ≤ I.a + (I.b - I.a) * (i.succ.val : ℝ) / n
      rw [show i.castSucc.val = i.val from rfl, Fin.val_succ]
      apply add_le_add_right
      apply div_le_div_of_nonneg_right
      · apply mul_le_mul_of_nonneg_left _ h_width_nonneg
        norm_num
      · linarith

/-- The norm of a uniform partition is (b-a)/n. -/
lemma TaggedPartition.uniform_norm (I: BoundedInterval) (n: ℕ) (hn: n > 0) (hI: I = Icc I.a I.b) (hab: I.a < I.b) :
    (TaggedPartition.uniform I n hn hI hab).norm = (I.b - I.a) / n := by
  let P := TaggedPartition.uniform I n hn hI hab
  unfold TaggedPartition.norm
  -- All deltas are equal to (b-a)/n
  have h_eq : ∀ i : Fin n, P.delta i = (I.b - I.a) / n := by
    intro i
    unfold TaggedPartition.delta
    show P.x i.succ - P.x i.castSucc = (I.b - I.a) / n
    -- Unfold the definition of P.x from uniform
    show (I.a + (I.b - I.a) * (i.succ.val : ℝ) / n) - (I.a + (I.b - I.a) * (i.castSucc.val : ℝ) / n) = (I.b - I.a) / n
    rw [show i.castSucc.val = i.val from rfl, Fin.val_succ]
    field_simp
    push_cast; ring
  -- The supremum of a constant function is that constant
  have h_bdd : BddAbove (Set.range P.delta) := Set.Finite.bddAbove (Set.finite_range P.delta)
  have h_le : ∀ i, P.delta i ≤ (I.b - I.a) / n := by
    intro i
    rw [h_eq]
  have h_nonempty : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h_ge : (I.b - I.a) / n ≤ iSup P.delta := by
    have : ∃ i, P.delta i = (I.b - I.a) / n := ⟨⟨0, hn⟩, h_eq ⟨0, hn⟩⟩
    obtain ⟨i, hi⟩ := this
    calc (I.b - I.a) / n = P.delta i := hi.symm
      _ ≤ iSup P.delta := le_ciSup h_bdd i
  have h_le_sup : iSup P.delta ≤ (I.b - I.a) / n := by
    haveI : Nonempty (Fin n) := h_nonempty
    exact ciSup_le h_le
  linarith

/-- For any positive interval and δ > 0, there exists a tagged partition with norm ≤ δ. -/
lemma TaggedPartition.exists_norm_le (I: BoundedInterval) (hI: I = Icc I.a I.b) (hab: I.a < I.b) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (P : TaggedPartition I n), P.norm ≤ δ := by
  -- Choose n large enough that (b-a)/n < δ
  obtain ⟨N, hN⟩ := exists_nat_gt ((I.b - I.a) / δ)
  have h_width_pos : 0 < I.b - I.a := by linarith
  have h_ratio_pos : 0 < (I.b - I.a) / δ := div_pos h_width_pos hδ
  have hN_pos : N > 0 := Nat.pos_of_ne_zero (fun h => by
    rw [h] at hN
    simp at hN
    linarith)
  use N, TaggedPartition.uniform I N hN_pos hI hab
  rw [TaggedPartition.uniform_norm]
  -- We have: (b-a)/δ < N, so (b-a) < N*δ, so (b-a)/N < δ
  have : (I.b - I.a) / (N : ℝ) < δ := by
    calc (I.b - I.a) / (N : ℝ)
        < (I.b - I.a) / ((I.b - I.a) / δ) := by
          apply div_lt_div_of_pos_left h_width_pos h_ratio_pos hN
      _ = δ := by field_simp
  linarith

/-- The filter {name}`TaggedPartition.nhds_zero` is non-trivial when the interval has positive length. -/
theorem TaggedPartition.nhds_zero_neBot (I: BoundedInterval) (hI: I = Icc I.a I.b) (hab: I.a < I.b) :
    Filter.NeBot (TaggedPartition.nhds_zero I) := by
  unfold TaggedPartition.nhds_zero
  rw [Filter.comap_neBot_iff]
  intro t ht
  -- t is a neighborhood of 0, so it contains some ball around 0
  rw [Metric.mem_nhds_iff] at ht
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := ht
  -- Construct a partition with norm < δ
  obtain ⟨n, P, hP_norm⟩ := TaggedPartition.exists_norm_le I hI hab (δ / 2) (half_pos hδ_pos)
  use ⟨n, P⟩
  apply hδ_sub
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg]
  · calc P.norm ≤ δ / 2 := hP_norm
      _ < δ := half_lt_self hδ_pos
  · -- Show P.norm is nonnegative
    unfold TaggedPartition.norm
    by_cases h_n_zero : n = 0
    · subst h_n_zero
      simp [iSup]
    · have h_n_pos : n > 0 := Nat.pos_of_ne_zero h_n_zero
      let i0 : Fin n := ⟨0, h_n_pos⟩
      have h_delta_nonneg : 0 ≤ P.delta i0 := by
        unfold TaggedPartition.delta
        have h_lt : i0.castSucc < i0.succ := Fin.castSucc_lt_succ
        have h_x_lt : P.x i0.castSucc < P.x i0.succ := P.x_mono h_lt
        linarith
      have h_bdd : BddAbove (Set.range P.delta) := Set.Finite.bddAbove (Set.finite_range P.delta)
      have h_le_sup : P.delta i0 ≤ iSup P.delta := le_ciSup h_bdd i0
      linarith

/-- We enforce {lean}`I` to be closed and nonempty for the definition of Riemann integrability.
    The nonempty constraint ensures meaningful integration and excludes degenerate cases. -/
-- A function is Riemann integrable on a closed interval if Riemann sums converge to some value.
abbrev RiemannIntegrableOn (f: ℝ → ℝ) (I: BoundedInterval) : Prop :=
  I = Icc I.a I.b ∧ I.toSet.Nonempty ∧ ∃ R, riemann_integral_eq f I R

open Classical in
-- The Riemann integral value: the limit of Riemann sums (zero if not integrable).
noncomputable def riemannIntegral (f: ℝ → ℝ) (I: BoundedInterval) : ℝ := if h:RiemannIntegrableOn f I then h.2.2.choose else 0

/-- When an interval has zero length, all Riemann sums equal zero. -/
lemma riemann_sum_eq_zero_of_zero_length {f : ℝ → ℝ} {I : BoundedInterval} (h_len : |I|ₗ = 0)
    {n : ℕ} (P : TaggedPartition I n) : P.RiemannSum f = 0 := by
  unfold TaggedPartition.RiemannSum
  by_cases hn : n = 0
  · -- When n = 0, the sum is empty
    subst hn
    rfl
  · -- When n > 0 and |I| = 0, we derive a contradiction from StrictMono
    exfalso
    have h_n_pos : 0 < n := Nat.pos_of_ne_zero hn
    -- Fin.last n has value n, so 0 < n means 0 < (Fin.last n).val
    have h_last_pos : 0 < (Fin.last n).val := by rw [Fin.val_last]; exact h_n_pos
    -- This means (0 : Fin (n+1)) < Fin.last n as Fin values
    have h_fin_lt : (0 : Fin (n+1)) < Fin.last n := h_last_pos
    have : P.x 0 < P.x (Fin.last n) := P.x_mono h_fin_lt
    rw [P.x_start, P.x_end] at this
    unfold BoundedInterval.length at h_len
    simp at h_len
    linarith

/-- When an interval has zero length and Riemann sums converge to R, then R = 0.
    This requires that the filter is non-trivial ({name}`Filter.NeBot`), which holds when {lean}`I.a = I.b`. -/
lemma riemann_integral_eq_zero_of_zero_length {f : ℝ → ℝ} {I : BoundedInterval} {R : ℝ}
    (h_eq : I.a = I.b) (h_len : |I|ₗ = 0) (hR : riemann_integral_eq f I R) : R = 0 := by
  -- All Riemann sums are 0
  have h_zero : ∀ P : Sigma (TaggedPartition I), P.snd.RiemannSum f = 0 :=
    fun ⟨_, P⟩ => riemann_sum_eq_zero_of_zero_length h_len P
  -- Since all sums are 0, the function is constantly 0
  have h_const : (fun P : Sigma (TaggedPartition I) => P.snd.RiemannSum f) = fun _ => 0 := by
    ext P; exact h_zero P
  -- Rewrite hR using h_const: constant 0 function tends to R
  rw [riemann_integral_eq, h_const] at hR
  -- Constant function 0 also tends to 0
  haveI : Filter.NeBot (TaggedPartition.nhds_zero I) := by
    -- When I.a = I.b, we can construct a partition with n = 0
    -- This shows Sigma (TaggedPartition I) is nonempty, hence filter is NeBot
    let P0 : TaggedPartition I 0 := {
      x := fun _ => I.a
      x_tag := fun i => i.elim0
      x_start := rfl
      x_end := by show I.a = I.b; exact h_eq
      x_mono := fun i j hij => by
        have hi : i = 0 := Fin.eq_zero i
        have hj : j = 0 := Fin.eq_zero j
        rw [hi, hj] at hij
        exact absurd rfl (ne_of_lt hij)
      x_tag_between := fun i => i.elim0
    }
    -- Show the comap filter is NeBot using the nonempty type
    apply Filter.comap_neBot_iff.mpr
    intro s hs
    -- We need to show ∃ a, a.snd.norm ∈ s
    -- The n=0 partition P0 has norm 0 (supremum over empty Fin 0)
    -- Since s ∈ nhds 0 and 0 ∈ s, we can use P0
    use ⟨0, P0⟩
    -- Show P0.norm ∈ s
    -- For n=0, norm = iSup of empty set = 0 ∈ s (since s is nbhd of 0)
    -- P0.norm = 0 because iSup over Fin 0 is 0
    have h_P0_norm : P0.norm = 0 := by
      unfold TaggedPartition.norm
      -- iSup over empty Fin 0 → ℝ equals sSup ∅ = 0
      rw [iSup_of_empty']
      exact Real.sSup_empty
    rw [h_P0_norm]
    exact mem_of_mem_nhds hs
  have h_zero_to_zero : Filter.Tendsto (fun _ : Sigma (TaggedPartition I) => (0 : ℝ)) (TaggedPartition.nhds_zero I) (nhds 0) :=
    tendsto_const_nhds
  -- By uniqueness of limits in Hausdorff spaces (ℝ is Hausdorff)
  exact tendsto_nhds_unique hR h_zero_to_zero

/-- When a nonempty closed interval \[a,b\] has zero length, then a = b. -/
lemma eq_of_length_zero_of_Icc {I : BoundedInterval}
    (hI : I = Icc I.a I.b) (h_len : |I|ₗ = 0) (h_nonempty : I.toSet.Nonempty) : I.a = I.b := by
  -- From zero length, we get I.b ≤ I.a
  have h_ba : I.b ≤ I.a := by
    unfold BoundedInterval.length at h_len
    simp at h_len
    linarith
  -- We need to show I.a ≤ I.b for antisymmetry
  -- Key: When I = Icc I.a I.b, the set is either empty (if I.a > I.b) or a singleton (if I.a = I.b)
  -- Since length is 0, if the set were empty, we'd have issues, but actually we can just use the fact
  -- that for a closed interval to make sense with zero length, we need a = b

  -- Use le_antisymm if we can show I.a ≤ I.b
  by_cases hab : I.a ≤ I.b
  · -- If I.a ≤ I.b, then with I.b ≤ I.a, we get I.a = I.b
    exact le_antisymm hab h_ba
  · -- If ¬(I.a ≤ I.b), then I.a > I.b
    push Not at hab
    -- When I = Icc I.a I.b with I.a > I.b, we have I.toSet = ∅
    have h_empty : I.toSet = ∅ := by
      rw [hI]
      simp [BoundedInterval.toSet]
      exact Set.Icc_eq_empty (not_le.mpr hab)
    -- But this contradicts the nonempty hypothesis!
    exfalso
    rw [h_empty] at h_nonempty
    exact Set.not_nonempty_empty h_nonempty

/-- Definition 1.1.15 (Riemann integrability, Riemann sums converge) -/
-- For a Riemann integrable function, the Riemann sums converge to the integral value.
lemma riemann_integral_of_integrable {f:ℝ → ℝ} {I: BoundedInterval} (h: RiemannIntegrableOn f I) : riemann_integral_eq f I (riemannIntegral f I) := by
  -- Strategy: Since `h : RiemannIntegrableOn f I` means `∃ R, riemann_integral_eq f I R`,
  -- and `riemannIntegral f I` is defined as `h.2.2.choose` (the witness chosen by Classical.choose),
  -- we need to show that `riemann_integral_eq f I h.2.2.choose`, which is exactly `h.2.2.choose_spec`.
  unfold riemannIntegral
  convert h.2.2.choose_spec using 2
  -- Split on the if condition (which is `RiemannIntegrableOn f I`, true by hypothesis `h`)
  split_ifs
  -- In the `then` branch, we have `h.2.choose = h.2.choose` by reflexivity
  · rfl

/-- Definition 1.1.15 (Riemann integrability, characterization) -/
-- Characterization of the Riemann integral: R is the integral iff the Riemann sums converge to R.
lemma riemann_integral_eq_iff_of_integrable {f:ℝ → ℝ} {I: BoundedInterval} (h: RiemannIntegrableOn f I) (R:ℝ): riemann_integral_eq f I R ↔ R = riemannIntegral f I := by
  constructor
  · -- Forward direction: uniqueness of limits in Hausdorff space
    intro hR
    -- We know riemann_integral_eq f I (riemannIntegral f I) from riemann_integral_of_integrable
    have hRI := riemann_integral_of_integrable h
    -- Handle two cases: I.a < I.b or I.a = I.b
    by_cases hab : I.a < I.b
    · -- Case: I.a < I.b (positive length interval)
      -- The filter is non-trivial, so we can apply Hausdorff limit uniqueness
      haveI : Filter.NeBot (TaggedPartition.nhds_zero I) := TaggedPartition.nhds_zero_neBot I h.1 hab
      -- Both Riemann sums converge: one to R, one to riemannIntegral f I
      -- In a Hausdorff space (ℝ is metric hence Hausdorff), limits are unique
      exact tendsto_nhds_unique hR hRI
    · -- Case: ¬(I.a < I.b) means I.a ≥ I.b (zero or negative length interval)
      -- In either case, the length is 0
      have h_len : |I|ₗ = 0 := by
        unfold BoundedInterval.length
        simp
        -- ¬(I.a < I.b) means I.a ≥ I.b, so max(0, I.b - I.a) = 0
        have : I.b ≤ I.a := le_of_not_gt hab
        linarith
      -- When I = Icc I.a I.b and length is 0, we have I.a = I.b
      have h_eq : I.a = I.b := eq_of_length_zero_of_Icc h.1 h_len h.2.1
      -- Both R and riemannIntegral f I equal 0 when length is 0 and I.a = I.b
      have hR_zero : R = 0 := riemann_integral_eq_zero_of_zero_length h_eq h_len hR
      have hRI_zero : riemannIntegral f I = 0 := riemann_integral_eq_zero_of_zero_length h_eq h_len hRI
      -- Therefore R = riemannIntegral f I
      rw [hR_zero, hRI_zero]
  · -- Backward direction: substitution
    intro hRe
    rw [hRe]
    exact riemann_integral_of_integrable h

/-- Definition 1.1.15 (Riemann integrability). -/
-- ε-δ characterization: Riemann sums converge to R iff for all ε > 0, there exists δ > 0 such that partitions with norm ≤ δ have Riemann sums within ε of R.
lemma riemann_integral_eq_iff {f:ℝ → ℝ} {I: BoundedInterval} (R:ℝ): riemann_integral_eq f I R ↔ ∀ ε>0, ∃ δ>0, ∀ n, ∀ P: TaggedPartition I n, P.norm ≤ δ → |P.RiemannSum f - R| ≤ ε := by
  -- Show equivalence between filter convergence and ε-δ definition.
  -- Forward (→): Use `LinearOrderedAddCommGroup.tendsto_nhds` and `Filter.eventually_comap` to extract ε-δ.
  -- Backward (←): Given ε-δ, show filter convergence
  unfold riemann_integral_eq TaggedPartition.nhds_zero
  -- Use LinearOrderedAddCommGroup.tendsto_nhds to characterize filter convergence
  rw [LinearOrderedAddCommGroup.tendsto_nhds]
  -- Use Filter.eventually_comap to relate comap filter to nhds 0
  simp_rw [Filter.eventually_comap]
  constructor
  · -- Forward direction: filter convergence → ε-δ
    intro h_tendsto ε hε
    -- Get eventually condition from filter convergence
    have h_eventually : ∀ᶠ (x : ℝ) in nhds 0, ∀ (a : Sigma (TaggedPartition I)), a.snd.norm = x → |TaggedPartition.RiemannSum f a.snd - R| < ε := h_tendsto ε hε
    -- Extract δ from nhds 0: use Metric.mem_nhds_iff to get a ball
    rw [Metric.eventually_nhds_iff] at h_eventually
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := h_eventually
    -- Use δ/2 to ensure strict inequality, then strengthen to ≤
    use δ / 2, half_pos hδ_pos
    intro n P hP_norm
    -- Show |RiemannSum - R| ≤ ε using the filter condition
    -- First show P.norm < δ (since P.norm ≤ δ/2 < δ)
    have h_norm_lt : P.norm < δ := by
      linarith [hP_norm]
    -- P.norm is nonnegative (each delta is nonnegative by monotonicity)
    have h_norm_nonneg : 0 ≤ P.norm := by
      unfold TaggedPartition.norm
      -- Show that 0 ≤ iSup by showing each delta ≥ 0
      by_cases h_n_empty : n = 0
      · -- If n = 0, the range is empty, so iSup = 0
        subst h_n_empty
        simp [iSup]
      · -- If n > 0, pick any index and show its delta ≥ 0
        have h_n_pos : n > 0 := Nat.pos_of_ne_zero h_n_empty
        -- Construct Fin n element for index 0
        have h_fin_zero : 0 < n := h_n_pos
        let i0 : Fin n := Fin.mk 0 h_fin_zero
        have h_delta_nonneg : 0 ≤ P.delta i0 := by
          unfold TaggedPartition.delta
          -- Show P.x i0.castSucc ≤ P.x i0.succ using strict monotonicity
          have h_lt : i0.castSucc < i0.succ := Fin.castSucc_lt_succ
          have h_x_lt : P.x i0.castSucc < P.x i0.succ := P.x_mono h_lt
          linarith
        -- Show 0 ≤ iSup by showing 0 ≤ some element in the range
        -- The range is bounded above since Fin n is finite
        have h_bdd : BddAbove (Set.range P.delta) := by
          -- Fin n is finite, so the range is finite and bounded
          have h_finite : (Set.range P.delta).Finite := Set.finite_range P.delta
          exact Set.Finite.bddAbove h_finite
        -- Use le_trans: 0 ≤ P.delta i0 ≤ iSup P.delta
        have h_le_sup : P.delta i0 ≤ iSup P.delta := le_ciSup h_bdd i0
        linarith [h_delta_nonneg, h_le_sup]
    -- Apply filter condition: if dist P.norm 0 < δ, then for all P with P.norm = P.norm, |RiemannSum - R| < ε
    -- Note: ⟨n, P⟩.snd.norm = P.norm, and dist P.norm 0 = |P.norm| = P.norm (since nonnegative)
    -- Show dist P.norm 0 < δ
    have h_dist : dist P.norm 0 < δ := by
      rw [Real.dist_eq]
      simp [sub_zero]
      rw [abs_of_nonneg h_norm_nonneg]
      exact h_norm_lt
    -- Apply hδ_ball with P.norm and show ⟨n, P⟩.snd.norm = P.norm
    have h_eq : (⟨n, P⟩ : Sigma (TaggedPartition I)).snd.norm = P.norm := rfl
    have h_applied := hδ_ball h_dist ⟨n, P⟩ h_eq
    -- Convert < to ≤
    linarith
  · -- Backward direction: ε-δ → filter convergence
    intro h_eps_delta ε hε
    -- Use ε/2 to get strict inequality from ≤ condition
    obtain ⟨δ, hδ_pos, hδ⟩ := h_eps_delta (ε / 2) (half_pos hε)
    -- Show eventually condition using Metric.eventually_nhds_iff
    rw [Metric.eventually_nhds_iff]
    use δ, hδ_pos
    -- Show that if |x| < δ and P.norm = x, then |RiemannSum - R| < ε
    intro x hx_abs a hP_eq
    -- Show a.snd.norm ≤ δ
    have hP_norm_le : a.snd.norm ≤ δ := by
      -- Use hP_eq: a.snd.norm = x, and hx_abs: dist x 0 < δ
      -- Convert dist to abs
      rw [Real.dist_eq, sub_zero] at hx_abs
      rw [abs_lt] at hx_abs
      -- Use hP_eq to substitute: a.snd.norm = x, so |a.snd.norm| < δ
      rw [←hP_eq] at hx_abs
      -- a.snd.norm is nonnegative (as partition norm), so |a.snd.norm| = a.snd.norm
      -- Extract n and P from a to show nonnegativity
      have h_norm_nonneg : 0 ≤ a.snd.norm := by
        -- Use the same approach as forward direction
        unfold TaggedPartition.norm
        -- Destructure a to get n as a variable
        cases a with | mk n P =>
        -- Simplify ⟨n, P⟩.snd to P in the goal
        simp
        by_cases h_n_empty : n = 0
        · -- If n = 0, the range is empty, so iSup = 0
          subst h_n_empty
          simp [iSup]
        · have h_n_pos : n > 0 := Nat.pos_of_ne_zero h_n_empty
          have h_fin_zero : 0 < n := h_n_pos
          let i0 : Fin n := Fin.mk 0 h_fin_zero
          have h_delta_nonneg : 0 ≤ P.delta i0 := by
            unfold TaggedPartition.delta
            have h_lt : i0.castSucc < i0.succ := Fin.castSucc_lt_succ
            have h_x_lt : P.x i0.castSucc < P.x i0.succ := P.x_mono h_lt
            linarith
          have h_bdd : BddAbove (Set.range P.delta) := by
            have h_finite : (Set.range P.delta).Finite := Set.finite_range P.delta
            exact Set.Finite.bddAbove h_finite
          have h_le_sup : P.delta i0 ≤ iSup P.delta := le_ciSup h_bdd i0
          linarith [h_delta_nonneg, h_le_sup]
      -- hx_abs is already in the form -δ < a.snd.norm ∧ a.snd.norm < δ from abs_lt
      -- So we can directly use hx_abs.2: a.snd.norm < δ, which implies a.snd.norm ≤ δ
      linarith [hx_abs.2]
    -- Apply ε-δ condition: need to extract n and P from a
    have h_applied := hδ (Sigma.fst a) a.snd hP_norm_le
    linarith

/-- Definition 1.1.15.  (Riemann integrability)  -/
-- Any function is Riemann integrable on a degenerate interval [a,a] with integral zero.
lemma RiemannIntegrable.of_zero_length (f: ℝ → ℝ) {I: BoundedInterval} {a : ℝ} (h: I = Icc a a) : RiemannIntegrableOn f I ∧ riemannIntegral f I = 0 := by
  -- First establish basic facts from h : I = Icc a a
  have ha : I.a = a := by simp [h]
  have hb : I.b = a := by simp [h]
  have h_eq : I.a = I.b := by rw [ha, hb]
  have h_len : |I|ₗ = 0 := by
    unfold BoundedInterval.length
    simp [ha, hb]
  -- Show I = Icc I.a I.b
  have hIcc : I = Icc I.a I.b := by rw [ha, hb]; exact h
  -- Show I.toSet is nonempty (it's {a})
  have h_nonempty : I.toSet.Nonempty := by
    rw [h]
    simp [BoundedInterval.toSet]
  -- Show riemann_integral_eq f I 0 (all Riemann sums are 0, so limit is 0)
  have h_integral_zero : riemann_integral_eq f I 0 := by
    rw [riemann_integral_eq_iff]
    intro ε hε
    use 1, one_pos
    intro n P _
    have h_sum_zero : P.RiemannSum f = 0 := riemann_sum_eq_zero_of_zero_length h_len P
    simp [h_sum_zero]
    linarith
  -- Construct RiemannIntegrableOn
  have h_integrable : RiemannIntegrableOn f I := ⟨hIcc, h_nonempty, 0, h_integral_zero⟩
  constructor
  · exact h_integrable
  · -- Show riemannIntegral f I = 0 using uniqueness
    exact ((riemann_integral_eq_iff_of_integrable h_integrable 0).mp h_integral_zero).symm

/-- Helper: Modify a tagged partition by changing one tag -/
def TaggedPartition.changeTag {I: BoundedInterval} {n:ℕ} (P: TaggedPartition I n)
    (k: Fin n) (t: ℝ) (ht: P.x k.castSucc ≤ t ∧ t ≤ P.x k.succ) : TaggedPartition I n where
  x := P.x
  x_tag := Function.update P.x_tag k t
  x_start := P.x_start
  x_end := P.x_end
  x_mono := P.x_mono
  x_tag_between := fun i => by
    by_cases hik : i = k
    · subst hik; rw [Function.update_self]; exact ht
    · rw [Function.update_of_ne hik]; exact P.x_tag_between i

/-- The Riemann sum difference when changing one tag -/
lemma TaggedPartition.RiemannSum_changeTag_sub {I: BoundedInterval} {n:ℕ} (P: TaggedPartition I n)
    (f: ℝ → ℝ) (k: Fin n) (t: ℝ) (ht: P.x k.castSucc ≤ t ∧ t ≤ P.x k.succ) :
    (P.changeTag k t ht).RiemannSum f - P.RiemannSum f = (f t - f (P.x_tag k)) * P.delta k := by
  -- delta is unchanged by changeTag since x is unchanged
  have h_delta : ∀ i, (P.changeTag k t ht).delta i = P.delta i := fun _ => rfl
  unfold TaggedPartition.RiemannSum
  rw [← Finset.sum_sub_distrib]
  have h_terms : ∀ i, f ((P.changeTag k t ht).x_tag i) * (P.changeTag k t ht).delta i - f (P.x_tag i) * P.delta i =
      if i = k then (f t - f (P.x_tag k)) * P.delta k else 0 := by
    intro i
    rw [h_delta]
    simp only [TaggedPartition.changeTag]
    by_cases hik : i = k
    · subst hik; simp only [Function.update_self, ite_true]; ring
    · simp only [Function.update_of_ne hik, hik, ite_false]; ring
  conv_lhs => rw [Finset.sum_congr rfl (fun i _ => h_terms i)]
  rw [Finset.sum_ite_eq' Finset.univ k]
  simp

/-- For a uniform partition, delta is constant -/
lemma TaggedPartition.uniform_delta {I: BoundedInterval} {n: ℕ} (hn: n > 0) (hI: I = Icc I.a I.b)
    (hab: I.a < I.b) (i: Fin n) :
    (TaggedPartition.uniform I n hn hI hab).delta i = (I.b - I.a) / n := by
  unfold TaggedPartition.delta TaggedPartition.uniform
  simp only
  rw [Fin.val_succ, show i.castSucc.val = i.val from rfl]
  field_simp
  push_cast; ring

/-- For any x in \[a,b\], find the subinterval index containing x -/
noncomputable def findSubintervalIndex (lo hi : ℝ) (n : ℕ) (hn : n > 0) (x : ℝ) (_hx : lo ≤ x ∧ x ≤ hi) : Fin n :=
  let k := min (Nat.floor ((x - lo) / ((hi - lo) / n))) (n - 1)
  ⟨k, by omega⟩

/-- The found index correctly brackets x -/
lemma findSubintervalIndex_spec (lo hi : ℝ) (n : ℕ) (hn : n > 0) (hlohi : lo < hi) (x : ℝ) (hx : lo ≤ x ∧ x ≤ hi) :
    let k := findSubintervalIndex lo hi n hn x hx
    let Δ := (hi - lo) / n
    lo + k.val * Δ ≤ x ∧ x ≤ lo + (k.val + 1) * Δ := by
  simp only [findSubintervalIndex]
  set Δ := (hi - lo) / n with hΔ_def
  have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr hlohi) (Nat.cast_pos.mpr hn)
  set k := min (Nat.floor ((x - lo) / Δ)) (n - 1) with hk_def
  constructor
  · -- Lower bound: lo + k * Δ ≤ x
    have h_floor_le : ↑(Nat.floor ((x - lo) / Δ)) * Δ ≤ x - lo := by
      have h_nonneg : 0 ≤ (x - lo) / Δ := div_nonneg (by linarith [hx.1]) (le_of_lt hΔ_pos)
      have h_le : (Nat.floor ((x - lo) / Δ) : ℝ) ≤ (x - lo) / Δ := Nat.floor_le h_nonneg
      calc ↑(Nat.floor ((x - lo) / Δ)) * Δ ≤ (x - lo) / Δ * Δ := by
             apply mul_le_mul_of_nonneg_right h_le (le_of_lt hΔ_pos)
           _ = x - lo := by field_simp
    have h_k_le_floor : k ≤ Nat.floor ((x - lo) / Δ) := Nat.min_le_left _ _
    calc lo + k * Δ ≤ lo + Nat.floor ((x - lo) / Δ) * Δ := by
           apply add_le_add_right
           apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h_k_le_floor) (le_of_lt hΔ_pos)
         _ ≤ lo + (x - lo) := by linarith [h_floor_le]
         _ = x := by ring
  · -- Upper bound: x ≤ lo + (k + 1) * Δ
    by_cases h_at_end : x = hi
    · -- If x = hi, then k = n - 1 and (k + 1) * Δ = n * Δ = hi - lo
      have h_ne : hi - lo ≠ 0 := ne_of_gt (sub_pos.mpr hlohi)
      have h_k_eq : k = n - 1 := by
        simp only [hk_def, h_at_end]
        apply Nat.min_eq_right
        have h_ratio : (hi - lo) / Δ = n := by
          rw [hΔ_def]
          field_simp [h_ne]
        rw [h_ratio]
        rw [Nat.floor_natCast (R := ℝ)]
        omega
      rw [h_k_eq]
      have h_cast : (↑(n - 1) + 1 : ℝ) = n := by
        rw [Nat.cast_sub (Nat.one_le_of_lt hn)]
        ring
      rw [h_cast, h_at_end]
      have h_eq : hi = lo + (n : ℝ) * Δ := by
        calc hi = lo + (hi - lo) := by ring
             _ = lo + n * Δ := by rw [hΔ_def]; field_simp [h_ne]
      linarith [h_eq]
    · -- If x < hi, use floor property
      have h_x_lt_hi : x < hi := lt_of_le_of_ne hx.2 h_at_end
      -- When x < hi, floor((x-lo)/Δ) ≤ n - 1, so k = floor
      have h_floor_le_n_sub_1 : Nat.floor ((x - lo) / Δ) ≤ n - 1 := by
        have h_ratio_lt : (x - lo) / Δ < n := by
          rw [div_lt_iff₀ hΔ_pos, hΔ_def]
          field_simp
          linarith
        have h_nonneg : 0 ≤ (x - lo) / Δ := div_nonneg (by linarith [hx.1]) (le_of_lt hΔ_pos)
        have h_floor_lt : Nat.floor ((x - lo) / Δ) < n := (Nat.floor_lt h_nonneg).mpr h_ratio_lt
        omega
      have h_k_eq_floor : k = Nat.floor ((x - lo) / Δ) := by
        simp only [hk_def]
        exact Nat.min_eq_left h_floor_le_n_sub_1
      have h_lt_floor : (x - lo) / Δ < ↑(Nat.floor ((x - lo) / Δ)) + 1 := Nat.lt_floor_add_one _
      have h_lt : x < lo + (↑k + 1) * Δ := by
        calc x = lo + (x - lo) := by ring
             _ = lo + ((x - lo) / Δ) * Δ := by field_simp
             _ < lo + (↑(Nat.floor ((x - lo) / Δ)) + 1) * Δ := by
                 apply add_lt_add_right
                 apply mul_lt_mul_of_pos_right h_lt_floor hΔ_pos
             _ = lo + (↑k + 1) * Δ := by rw [h_k_eq_floor]
      linarith [h_lt]

/-- Definition 1.1.15 -/
theorem RiemannIntegrable.bounded {f: ℝ → ℝ} {I: BoundedInterval} (h: RiemannIntegrableOn f I) : ∃ M, ∀ x ∈ I, |f x| ≤ M := by
  obtain ⟨hIcc, h_nonempty, R, hR⟩ := h
  -- Handle zero-length case separately
  by_cases hab : I.a = I.b
  · -- Zero-length case: I.toSet = {I.a}
    use |f I.a|
    intro x hx
    rw [hIcc] at hx
    simp [BoundedInterval.toSet, Set.mem_Icc] at hx
    have hxa : x = I.a := le_antisymm (by linarith [hx.1, hx.2, hab]) hx.1
    rw [hxa]
  · -- Positive-length case
    push Not at hab
    have h_lt : I.a < I.b := by
      rw [hIcc] at h_nonempty
      simp only [BoundedInterval.toSet] at h_nonempty
      obtain ⟨x, hax, hxb⟩ := h_nonempty
      by_contra h_not_lt
      push Not at h_not_lt
      have : I.b < I.a := lt_of_le_of_ne h_not_lt (Ne.symm hab)
      linarith
    -- Use ε-δ characterization with ε = 1
    rw [riemann_integral_eq_iff] at hR
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := hR 1 one_pos
    -- Choose n large enough that (b-a)/n ≤ δ
    have h_width_pos : 0 < I.b - I.a := sub_pos.mpr h_lt
    obtain ⟨N, hN⟩ := exists_nat_gt ((I.b - I.a) / δ)
    have hN_pos : 0 < N := by
      by_contra h_not_pos
      push Not at h_not_pos
      interval_cases N
      simp at hN
      linarith [div_pos h_width_pos hδ_pos]
    have h_norm_le : (I.b - I.a) / N ≤ δ := by
      have h_ratio_pos : 0 < (I.b - I.a) / δ := div_pos h_width_pos hδ_pos
      have h_N_pos_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      rw [div_le_iff₀ h_N_pos_real]
      have h1 : (I.b - I.a) / δ < N := hN
      have h2 : I.b - I.a < N * δ := by
        rwa [div_lt_iff₀ hδ_pos] at h1
      linarith
    -- Construct uniform partition
    let P := TaggedPartition.uniform I N hN_pos hIcc h_lt
    -- The partition has norm = (b-a)/N ≤ δ
    have h_P_norm : P.norm = (I.b - I.a) / N := TaggedPartition.uniform_norm I N hN_pos hIcc h_lt
    have h_P_norm_le : P.norm ≤ δ := by rw [h_P_norm]; exact h_norm_le
    -- For contradiction, assume f is unbounded
    by_contra h_unbounded
    push Not at h_unbounded
    -- h_unbounded : ∀ M, ∃ x ∈ I.toSet, M < |f x|
    -- Let K = sum of |f| at partition left endpoints (a bound we'll use)
    let K := ∑ j : Fin N, |f (P.x_tag j)|
    -- Choose large enough M to get contradiction
    let idx0 : Fin N := ⟨0, hN_pos⟩
    let M := K + |f (P.x_tag idx0)| + 3 * N / (I.b - I.a) + |R| + 10
    obtain ⟨x₀, hx₀_in, hx₀_large⟩ := h_unbounded M
    -- Find which subinterval contains x₀
    have hx₀_in' : I.a ≤ x₀ ∧ x₀ ≤ I.b := by
      rw [hIcc] at hx₀_in
      simp [BoundedInterval.toSet, Set.mem_Icc] at hx₀_in
      exact hx₀_in
    let k := findSubintervalIndex I.a I.b N hN_pos x₀ hx₀_in'
    -- x₀ is in the k-th subinterval of the partition
    have h_x₀_in_k := findSubintervalIndex_spec I.a I.b N hN_pos h_lt x₀ hx₀_in'
    -- The uniform partition has x k.castSucc = a + k * Δ
    have h_P_x : ∀ i : Fin (N + 1), P.x i = I.a + (I.b - I.a) * i.val / N := fun i => rfl
    have h_Δ : (I.b - I.a) / N = P.delta ⟨0, hN_pos⟩ := (TaggedPartition.uniform_delta hN_pos hIcc h_lt ⟨0, hN_pos⟩).symm
    -- Show x₀ is in [P.x k.castSucc, P.x k.succ]
    have h_x₀_bracket : P.x k.castSucc ≤ x₀ ∧ x₀ ≤ P.x k.succ := by
      constructor
      · calc P.x k.castSucc = I.a + (I.b - I.a) * k.val / N := h_P_x k.castSucc
             _ = I.a + k.val * ((I.b - I.a) / N) := by ring
             _ ≤ x₀ := h_x₀_in_k.1
      · have h_succ : (k.succ.val : ℝ) = k.val + 1 := by simp [Fin.val_succ]
        calc x₀ ≤ I.a + (k.val + 1) * ((I.b - I.a) / N) := h_x₀_in_k.2
             _ = I.a + (I.b - I.a) * (k.val + 1) / N := by ring
             _ = I.a + (I.b - I.a) * k.succ.val / N := by rw [← h_succ]
             _ = P.x k.succ := (h_P_x k.succ).symm
    -- Construct P₂ by changing tag k to x₀
    let P₂ := P.changeTag k x₀ h_x₀_bracket
    -- P₂ has the same norm as P (same x values, so same deltas)
    have h_P₂_delta_eq : ∀ i, P₂.delta i = P.delta i := fun i => rfl
    have h_P₂_norm_le : P₂.norm ≤ δ := by
      have h_eq : P₂.norm = P.norm := by
        unfold TaggedPartition.norm
        have h_fun_eq : P₂.delta = P.delta := funext h_P₂_delta_eq
        rw [h_fun_eq]
      rw [h_eq]
      exact h_P_norm_le
    -- Get bounds on both Riemann sums
    have h_S₁ : |P.RiemannSum f - R| ≤ 1 := hδ_bound N P h_P_norm_le
    have h_S₂ : |P₂.RiemannSum f - R| ≤ 1 := hδ_bound N P₂ h_P₂_norm_le
    -- The difference of Riemann sums
    have h_diff := TaggedPartition.RiemannSum_changeTag_sub P f k x₀ h_x₀_bracket
    -- |S₂ - S₁| ≤ 2 by triangle inequality
    have h_diff_le_2 : |P₂.RiemannSum f - P.RiemannSum f| ≤ 2 := by
      have h_tri := abs_sub_le (P₂.RiemannSum f) R (P.RiemannSum f)
      -- h_tri : |P₂.RiemannSum f - P.RiemannSum f| ≤ |P₂.RiemannSum f - R| + |R - P.RiemannSum f|
      rw [abs_sub_comm R (P.RiemannSum f)] at h_tri
      calc |P₂.RiemannSum f - P.RiemannSum f|
           ≤ |P₂.RiemannSum f - R| + |P.RiemannSum f - R| := h_tri
         _ ≤ 1 + 1 := add_le_add h_S₂ h_S₁
         _ = 2 := by ring
    -- But |S₂ - S₁| = |f(x₀) - f(tag_k)| * delta_k
    rw [h_diff] at h_diff_le_2
    -- delta_k = (b - a) / N
    have h_delta_k : P.delta k = (I.b - I.a) / N := TaggedPartition.uniform_delta hN_pos hIcc h_lt k
    -- |f(x₀) - f(tag_k)| ≤ 2 / delta_k = 2N / (b - a)
    have h_Δ_pos : 0 < P.delta k := by
      rw [h_delta_k]
      exact div_pos h_width_pos (Nat.cast_pos.mpr hN_pos)
    have h_f_diff : |f x₀ - f (P.x_tag k)| ≤ 2 / P.delta k := by
      have h_eq := abs_mul (f x₀ - f (P.x_tag k)) (P.delta k)
      rw [abs_of_pos h_Δ_pos] at h_eq
      have h_le : |f x₀ - f (P.x_tag k)| * P.delta k ≤ 2 := by rw [← h_eq]; exact h_diff_le_2
      rwa [le_div_iff₀ h_Δ_pos]
    -- |f(x₀)| ≤ |f(tag_k)| + 2N / (b - a)
    have h_f_x₀_bound : |f x₀| ≤ |f (P.x_tag k)| + 2 * N / (I.b - I.a) := by
      have h1 : |f x₀| - |f (P.x_tag k)| ≤ |f x₀ - f (P.x_tag k)| := abs_sub_abs_le_abs_sub _ _
      have h2 : |f x₀ - f (P.x_tag k)| ≤ 2 / P.delta k := h_f_diff
      rw [h_delta_k] at h2
      have h3 : 2 / ((I.b - I.a) / N) = 2 * N / (I.b - I.a) := by field_simp
      rw [h3] at h2
      linarith
    -- But |f(tag_k)| ≤ K (sum includes this term)
    have h_tag_k_le_K : |f (P.x_tag k)| ≤ K := by
      apply Finset.single_le_sum (f := fun j => |f (P.x_tag j)|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
    -- So |f(x₀)| ≤ K + 2N / (b - a)
    have h_f_x₀_final : |f x₀| ≤ K + 2 * N / (I.b - I.a) := by linarith
    -- But we chose |f(x₀)| > M = K + ... + 3N / (b - a) + ...
    have h_contradiction : M < |f x₀| := hx₀_large
    -- M > K + 2N / (b - a), so |f(x₀)| > K + 2N / (b - a)
    have h_M_lower : K + 2 * N / (I.b - I.a) < M := by
      -- Goal: K + 2*N/(b-a) < K + |f(tag0)| + 3*N/(b-a) + |R| + 10
      -- Simplifies to: 2*N/(b-a) < |f(tag0)| + 3*N/(b-a) + |R| + 10
      -- Which holds since 3*N/(b-a) > 2*N/(b-a) and other terms are nonnegative
      have h_N_div_pos : 0 < (N : ℝ) / (I.b - I.a) := div_pos (Nat.cast_pos.mpr hN_pos) h_width_pos
      have h_abs_nonneg : 0 ≤ |f (P.x_tag idx0)| := abs_nonneg _
      have h_R_nonneg : 0 ≤ |R| := abs_nonneg _
      have h_step1 : K + 2 * N / (I.b - I.a) < K + 3 * N / (I.b - I.a) := by
        have : 2 * (N : ℝ) / (I.b - I.a) < 3 * N / (I.b - I.a) := by
          apply div_lt_div_of_pos_right _ h_width_pos
          have h_N_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
          linarith
        linarith
      calc K + 2 * N / (I.b - I.a)
           < K + 3 * N / (I.b - I.a) := h_step1
         _ ≤ K + |f (P.x_tag idx0)| + 3 * N / (I.b - I.a) := by linarith
         _ ≤ K + |f (P.x_tag idx0)| + 3 * N / (I.b - I.a) + |R| := by linarith
         _ < K + |f (P.x_tag idx0)| + 3 * N / (I.b - I.a) + |R| + 10 := by linarith
    linarith

@[ext]
-- A function that is constant on each interval in a partition of I.
structure PiecewiseConstantFunction (I: BoundedInterval) where
  f : ℝ → ℝ
  T : Finset BoundedInterval
  c : T → ℝ
  disjoint: (T : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet
  cover : I.toSet = ⋃ J ∈ T, J.toSet
  const : ∀ J:T, ∀ x ∈ J.val, f x = c J

-- Two functions agree if they are equal on the interval I.
abbrev PiecewiseConstantFunction.agreesWith {I: BoundedInterval} (F: PiecewiseConstantFunction I) (f: ℝ → ℝ) : Prop := I.toSet.EqOn f F.f

-- A function is piecewise constant on I if it can be represented as a piecewise constant function.
def PiecewiseConstantOn (f: ℝ → ℝ) (I: BoundedInterval) : Prop := ∃ F: PiecewiseConstantFunction I, F.agreesWith f

-- The integral of a piecewise constant function: sum of (constant value × interval length) over all intervals.
def PiecewiseConstantFunction.integral {I: BoundedInterval} (g: PiecewiseConstantFunction I) : ℝ :=
  ∑ J : g.T, g.c J * |J|ₗ

/-- Helper: If an interval is partitioned into pairwise disjoint subintervals, its length is the sum of their lengths. -/
private lemma BoundedInterval.length_eq_sum_of_partition {I : BoundedInterval} {T : Finset BoundedInterval}
    (hdisj : (T : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet)
    (hcover : I.toSet = ⋃ K ∈ T, K.toSet) : |I|ₗ = ∑ K ∈ T, |K|ₗ := by
  classical
  let T_box : Finset (Box 1) := T.image BoundedInterval.toBox
  have hI_disj : (({(I : Box 1)} : Finset (Box 1)) : Set (Box 1)).PairwiseDisjoint Box.toSet := by
    simp [Set.pairwiseDisjoint_singleton]
  have hT_box_disj : (T_box : Set (Box 1)).PairwiseDisjoint Box.toSet := by
    rw [Set.pairwiseDisjoint_iff]
    intro B₁ hB₁ B₂ hB₂ hne
    simp only [Finset.mem_coe, T_box, Finset.mem_image] at hB₁ hB₂
    obtain ⟨K₁, hK₁, rfl⟩ := hB₁
    obtain ⟨K₂, hK₂, rfl⟩ := hB₂
    obtain ⟨x, hx₁, hx₂⟩ := hne
    rw [BoundedInterval.coe_of_box] at hx₁ hx₂
    obtain ⟨y₁, hy₁, rfl⟩ := hx₁
    obtain ⟨y₂, hy₂, hy_eq⟩ := hx₂
    have hy : y₁ = y₂ := (Real.equiv_EuclideanSpace'.injective hy_eq).symm
    subst hy
    have hK_eq : K₁ = K₂ := by
      rw [Set.pairwiseDisjoint_iff] at hdisj
      exact hdisj hK₁ hK₂ ⟨y₁, hy₁, hy₂⟩
    rw [hK_eq]
  have heq : ⋃ B ∈ ({(I : Box 1)} : Finset (Box 1)), B.toSet = ⋃ B ∈ T_box, B.toSet := by
    simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, T_box, Finset.mem_image,
      Set.iUnion_exists, Set.biUnion_and', Set.iUnion_iUnion_eq_right]
    rw [BoundedInterval.coe_of_box, hcover]
    ext x
    simp only [Set.mem_image, Set.mem_iUnion, exists_prop, BoundedInterval.coe_of_box]
    constructor
    · rintro ⟨y, ⟨K, hK, hyK⟩, rfl⟩
      exact ⟨K, hK, y, hyK, rfl⟩
    · rintro ⟨K, hK, y, hyK, rfl⟩
      exact ⟨y, ⟨K, hK, hyK⟩, rfl⟩
  have huniq := Box.measure_uniq hI_disj hT_box_disj heq
  rw [Finset.sum_singleton, Box.volume_of_interval] at huniq
  rw [huniq]
  rw [Finset.sum_image (fun K₁ _ K₂ _ h => BoundedInterval.toBox_inj.mp h)]
  exact Finset.sum_congr rfl fun K _ => Box.volume_of_interval K

/-- Helper: Pick an arbitrary point in a nonempty interval (0 otherwise). -/
private noncomputable def BoundedInterval.pick (K : BoundedInterval) : ℝ :=
  open Classical in if h : K.toSet.Nonempty then h.some else 0

private lemma BoundedInterval.pick_mem {K : BoundedInterval} (hK : K.toSet.Nonempty) :
    K.pick ∈ K.toSet := by
  classical
  simp only [BoundedInterval.pick]
  split_ifs
  exact hK.some_mem

/-- Helper: If a partition element `K ∈ T₀` (from `BoundedInterval.partition S`) intersects `J ∈ S`, then `K ⊆ J`. -/
private lemma BoundedInterval.partition_subset_of_inter {S T₀ : Finset BoundedInterval}
    (hT₀_disj : (T₀ : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet)
    (hT₀_ref : ∀ J ∈ S, ∃ U : Set T₀, (J : Set ℝ) = ⋃ K ∈ U, K.val.toSet)
    {K J : BoundedInterval} (hK : K ∈ T₀) (hJ : J ∈ S) (hinter : (K.toSet ∩ J.toSet).Nonempty) :
    K.toSet ⊆ J.toSet := by
  obtain ⟨x, hxK, hxJ⟩ := hinter
  obtain ⟨U, hU⟩ := hT₀_ref J hJ
  have hxU : x ∈ ⋃ K' ∈ U, K'.val.toSet := by rw [← hU]; exact hxJ
  simp only [Set.mem_iUnion, exists_prop] at hxU
  obtain ⟨K', hK'_mem, hxK'⟩ := hxU
  have hKK' : K = K'.val := by
    rw [Set.pairwiseDisjoint_iff] at hT₀_disj
    exact hT₀_disj hK K'.property ⟨x, hxK, hxK'⟩
  rw [hKK', hU]
  intro y hy
  exact Set.mem_biUnion hK'_mem hy

section
open Classical

/-- Helper: On a common refinement `T₀` of `S`, a representation `F` with `F.T ⊆ S` has its integral
    equal to `∑ K ∈ T_I, f K.pick * |K|ₗ`, where `T_I` consists of the nonempty pieces of `T₀` inside `I`. -/
private lemma PiecewiseConstantFunction.integral_eq_refinement (f : ℝ → ℝ) {I : BoundedInterval}
    (F : PiecewiseConstantFunction I) (hF : F.agreesWith f)
    {S T₀ : Finset BoundedInterval} (hFT : F.T ⊆ S)
    (hT₀_disj : (T₀ : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet)
    (hT₀_ref : ∀ J ∈ S, ∃ U : Set T₀, (J : Set ℝ) = ⋃ K ∈ U, K.val.toSet) :
    F.integral = ∑ K ∈ T₀.filter (fun K => K.toSet.Nonempty ∧ K.toSet ⊆ I.toSet), f K.pick * |K|ₗ := by
  let T_I := T₀.filter (fun K => K.toSet.Nonempty ∧ K.toSet ⊆ I.toSet)
  let piece : BoundedInterval → Finset BoundedInterval :=
    fun J => T₀.filter (fun K => K.toSet.Nonempty ∧ K.toSet ⊆ J.toSet)
  -- Each J ∈ F.T is partitioned by piece J
  have hJ_cover : ∀ J ∈ F.T, J.toSet = ⋃ K ∈ piece J, K.toSet := by
    intro J hJ
    obtain ⟨U, hU⟩ := hT₀_ref J (hFT hJ)
    ext x
    constructor
    · intro hx
      have hxU : x ∈ ⋃ K ∈ U, K.val.toSet := by rw [← hU]; exact hx
      simp only [Set.mem_iUnion, exists_prop] at hxU
      obtain ⟨K, hKU, hxK⟩ := hxU
      refine Set.mem_biUnion ?_ hxK
      refine Finset.mem_filter.mpr ⟨K.property, ⟨x, hxK⟩, ?_⟩
      intro y hy
      rw [hU]
      exact Set.mem_biUnion hKU hy
    · intro hx
      simp only [Set.mem_iUnion, exists_prop, piece, Finset.mem_filter] at hx
      obtain ⟨K, ⟨_, _, hKJ⟩, hxK⟩ := hx
      exact hKJ hxK
  have hJ_disj : ∀ J ∈ F.T, (piece J : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet := by
    intro J _
    exact hT₀_disj.subset (Finset.filter_subset _ _)
  -- Replace |J|ₗ by ∑ K ∈ piece J, |K|ₗ in F.integral
  have h_sum1 : F.integral = ∑ J : F.T, ∑ K ∈ piece J.val, f K.pick * |K|ₗ := by
    unfold PiecewiseConstantFunction.integral
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [BoundedInterval.length_eq_sum_of_partition (hJ_disj J.val J.property) (hJ_cover J.val J.property)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK => ?_
    obtain ⟨_, hKne, hKJ⟩ := Finset.mem_filter.mp hK
    have hx_in_J : K.pick ∈ J.val.toSet := hKJ (BoundedInterval.pick_mem hKne)
    have hx_in_I : K.pick ∈ I.toSet := by
      rw [F.cover]
      exact Set.mem_biUnion J.property hx_in_J
    have hfc : F.c J = f K.pick := by
      rw [← F.const J K.pick hx_in_J]
      exact (hF hx_in_I).symm
    rw [hfc]
  -- Reindex ∑ J : F.T as ∑ J ∈ F.T, and merge via Finset.sum_biUnion
  rw [h_sum1, Finset.sum_coe_sort F.T (fun J => ∑ K ∈ piece J, f K.pick * |K|ₗ)]
  have h_biUnion_eq : F.T.biUnion piece = T_I := by
    ext K
    simp only [Finset.mem_biUnion, T_I, piece, Finset.mem_filter]
    constructor
    · rintro ⟨J, hJ, hKT₀, hKne, hKJ⟩
      refine ⟨hKT₀, hKne, fun x hx => ?_⟩
      rw [F.cover]
      exact Set.mem_biUnion hJ (hKJ hx)
    · rintro ⟨hKT₀, hKne, hKI⟩
      have hxI : K.pick ∈ I.toSet := hKI (BoundedInterval.pick_mem hKne)
      rw [F.cover] at hxI
      simp only [Set.mem_iUnion, exists_prop] at hxI
      obtain ⟨J, hJ, hxJ⟩ := hxI
      refine ⟨J, hJ, hKT₀, hKne, ?_⟩
      exact BoundedInterval.partition_subset_of_inter hT₀_disj hT₀_ref hKT₀ (hFT hJ)
        ⟨K.pick, BoundedInterval.pick_mem hKne, hxJ⟩
  have h_pw_disj : (F.T : Set BoundedInterval).PairwiseDisjoint piece := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro K hK₁ hK₂
    obtain ⟨_, hKne, hKJ₁⟩ := Finset.mem_filter.mp hK₁
    obtain ⟨_, _, hKJ₂⟩ := Finset.mem_filter.mp hK₂
    have hinter : (J₁.toSet ∩ J₂.toSet).Nonempty :=
      ⟨K.pick, hKJ₁ (BoundedInterval.pick_mem hKne), hKJ₂ (BoundedInterval.pick_mem hKne)⟩
    have hdisj := F.disjoint hJ₁ hJ₂ hne
    exact Set.not_disjoint_iff.mpr hinter hdisj
  change ∑ J ∈ F.T, ∑ K ∈ piece J, f K.pick * |K|ₗ = ∑ K ∈ T_I, f K.pick * |K|ₗ
  rw [← h_biUnion_eq, Finset.sum_biUnion h_pw_disj]

/-- Exercise 1.1.20 (Piecewise constant functions, integral well-defined) -/
-- The integral is well-defined: different representations of the same piecewise constant function have the same integral.
theorem PiecewiseConstantFunction.integral_eq (f: ℝ → ℝ) {I: BoundedInterval} (F F': PiecewiseConstantFunction I) (hF: F.agreesWith f) (hF': F'.agreesWith f) : F.integral = F'.integral := by
  -- [Exercise solution]
  obtain ⟨T₀, hT₀_disj, hT₀_ref⟩ := BoundedInterval.partition (F.T ∪ F'.T)
  have hF_eq := PiecewiseConstantFunction.integral_eq_refinement f F hF Finset.subset_union_left hT₀_disj hT₀_ref
  have hF'_eq := PiecewiseConstantFunction.integral_eq_refinement f F' hF' Finset.subset_union_right hT₀_disj hT₀_ref
  rw [hF_eq, hF'_eq]

-- The integral of a piecewise constant function on I.
noncomputable def PiecewiseConstantOn.integral (f: ℝ → ℝ) {I: BoundedInterval} (h: PiecewiseConstantOn f I) : ℝ := h.choose.integral

/-- Exercise 1.1.20 (Piecewise constant functions, integral of a representation) -/
-- The integral of a piecewise constant function equals the integral of any of its representations.
theorem PiecewiseConstantOn.integral_eq (f: ℝ → ℝ) {I: BoundedInterval} (h: PiecewiseConstantOn f I) (F: PiecewiseConstantFunction I) (hF: F.agreesWith f) : h.integral = F.integral := by
  -- [Exercise solution]
  exact PiecewiseConstantFunction.integral_eq f h.choose F h.choose_spec hF

/-- Helper: Scalar multiple of a PiecewiseConstantFunction. -/
private def PiecewiseConstantFunction.smul_pc {I : BoundedInterval} (c : ℝ)
    (F : PiecewiseConstantFunction I) : PiecewiseConstantFunction I where
  f := c • F.f
  T := F.T
  c := fun J => c * F.c J
  disjoint := F.disjoint
  cover := F.cover
  const := fun J x hx => by simp [F.const J x hx]

/-- Exercise 1.1.21 (a) (Linearity, scalar multiple is piecewise constant) -/
-- A scalar multiple of a piecewise constant function is piecewise constant.
theorem PiecewiseConstantOn.smul {I: BoundedInterval} (c:ℝ) {f: ℝ → ℝ} (h: PiecewiseConstantOn f I) : PiecewiseConstantOn (c • f) I := by
  -- [Exercise solution]
  obtain ⟨F, hF⟩ := h
  refine ⟨PiecewiseConstantFunction.smul_pc c F, ?_⟩
  intro x hx
  simp [PiecewiseConstantFunction.smul_pc, hF hx]

/-- Exercise 1.1.21 (a) (Linearity, integral of a scalar multiple) -/
-- The integral is linear: integral(c * f) = c * integral(f).
theorem PiecewiseConstantFunction.integral_smul {I:BoundedInterval} (c:ℝ) {f: ℝ → ℝ} (h: PiecewiseConstantOn f I) : (h.smul c).integral = c • h.integral := by
  -- [Exercise solution]
  have ⟨F, hF⟩ := h
  have hsmul_agrees : (PiecewiseConstantFunction.smul_pc c F).agreesWith (c • f) := by
    intro x hx
    simp [PiecewiseConstantFunction.smul_pc, hF hx]
  rw [PiecewiseConstantOn.integral_eq (c • f) (h.smul c) (PiecewiseConstantFunction.smul_pc c F) hsmul_agrees]
  rw [PiecewiseConstantOn.integral_eq f h F hF]
  unfold PiecewiseConstantFunction.integral PiecewiseConstantFunction.smul_pc
  simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  ring

/-- Helper: Sum of two PiecewiseConstantFunctions via common refinement. -/
private noncomputable def PiecewiseConstantFunction.add_pc {I : BoundedInterval}
    (F G : PiecewiseConstantFunction I) : PiecewiseConstantFunction I :=
  let hpart := BoundedInterval.partition (F.T ∪ G.T)
  let T₀ := hpart.choose
  let T := T₀.filter (fun K => K.toSet.Nonempty ∧ K.toSet ⊆ I.toSet)
  { f := F.f + G.f
    T := T
    c := fun K => F.f K.val.pick + G.f K.val.pick
    disjoint := hpart.choose_spec.1.subset (Finset.filter_subset _ _)
    cover := by
      ext x
      constructor
      · intro hx
        have hxF : x ∈ ⋃ J ∈ F.T, J.toSet := by rw [← F.cover]; exact hx
        simp only [Set.mem_iUnion, exists_prop] at hxF
        obtain ⟨J, hJ, hxJ⟩ := hxF
        obtain ⟨U, hU⟩ := hpart.choose_spec.2 J (Finset.mem_union_left _ hJ)
        have hxU : x ∈ ⋃ K ∈ U, K.val.toSet := by rw [← hU]; exact hxJ
        simp only [Set.mem_iUnion, exists_prop] at hxU
        obtain ⟨K, hKU, hxK⟩ := hxU
        refine Set.mem_biUnion ?_ hxK
        refine Finset.mem_filter.mpr ⟨K.property, ⟨x, hxK⟩, fun y hy => ?_⟩
        rw [F.cover]
        refine Set.mem_biUnion hJ ?_
        rw [hU]
        exact Set.mem_biUnion hKU hy
      · intro hx
        simp only [Set.mem_iUnion, exists_prop, T, Finset.mem_filter] at hx
        obtain ⟨K, ⟨_, _, hKI⟩, hxK⟩ := hx
        exact hKI hxK
    const := by
      intro K x hx
      obtain ⟨hKT₀, hKne, hKI⟩ := Finset.mem_filter.mp K.property
      have h_pick_mem : K.val.pick ∈ K.val.toSet := BoundedInterval.pick_mem hKne
      have h_pick_I : K.val.pick ∈ I.toSet := hKI h_pick_mem
      have hF_const : F.f x = F.f K.val.pick := by
        have hxF : K.val.pick ∈ ⋃ J ∈ F.T, J.toSet := by rw [← F.cover]; exact h_pick_I
        simp only [Set.mem_iUnion, exists_prop] at hxF
        obtain ⟨J, hJ, hpick_J⟩ := hxF
        have hKJ : K.val.toSet ⊆ J.toSet := BoundedInterval.partition_subset_of_inter
          hpart.choose_spec.1 hpart.choose_spec.2 hKT₀ (Finset.mem_union_left _ hJ)
          ⟨K.val.pick, h_pick_mem, hpick_J⟩
        rw [F.const ⟨J, hJ⟩ x (hKJ hx), F.const ⟨J, hJ⟩ K.val.pick hpick_J]
      have hG_const : G.f x = G.f K.val.pick := by
        have hxG : K.val.pick ∈ ⋃ J ∈ G.T, J.toSet := by rw [← G.cover]; exact h_pick_I
        simp only [Set.mem_iUnion, exists_prop] at hxG
        obtain ⟨J, hJ, hpick_J⟩ := hxG
        have hKJ : K.val.toSet ⊆ J.toSet := BoundedInterval.partition_subset_of_inter
          hpart.choose_spec.1 hpart.choose_spec.2 hKT₀ (Finset.mem_union_right _ hJ)
          ⟨K.val.pick, h_pick_mem, hpick_J⟩
        rw [G.const ⟨J, hJ⟩ x (hKJ hx), G.const ⟨J, hJ⟩ K.val.pick hpick_J]
      simp [Pi.add_apply, hF_const, hG_const] }

/-- Exercise 1.1.21 (a) (Linearity, sum is piecewise constant) -/
-- The sum of two piecewise constant functions is piecewise constant.
theorem PiecewiseConstantOn.add {I: BoundedInterval} {f g: ℝ → ℝ} (hf: PiecewiseConstantOn f I) (hg: PiecewiseConstantOn g I) : PiecewiseConstantOn (f + g) I := by
  -- [Exercise solution]
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨PiecewiseConstantFunction.add_pc F G, ?_⟩
  intro x hx
  simp [PiecewiseConstantFunction.add_pc, Pi.add_apply, hF hx, hG hx]

/-- Exercise 1.1.21 (a) (Linearity, integral of a sum) -/
-- The integral is linear: integral(f + g) = integral(f) + integral(g).
theorem PiecewiseConstantFunction.integral_add {I: BoundedInterval} {f g: ℝ → ℝ} (hf: PiecewiseConstantOn f I) (hg: PiecewiseConstantOn g I) : (hf.add hg).integral = hf.integral + hg.integral := by
  -- [Exercise solution]
  have ⟨F, hF⟩ := hf
  have ⟨G, hG⟩ := hg
  have hadd_agrees : (PiecewiseConstantFunction.add_pc F G).agreesWith (f + g) := by
    intro x hx
    simp [PiecewiseConstantFunction.add_pc, Pi.add_apply, hF hx, hG hx]
  rw [PiecewiseConstantOn.integral_eq (f + g) (hf.add hg) (PiecewiseConstantFunction.add_pc F G) hadd_agrees]
  rw [PiecewiseConstantOn.integral_eq f hf F hF]
  rw [PiecewiseConstantOn.integral_eq g hg G hG]
  let hpart := BoundedInterval.partition (F.T ∪ G.T)
  have hF_ref := PiecewiseConstantFunction.integral_eq_refinement f F hF Finset.subset_union_left
    hpart.choose_spec.1 hpart.choose_spec.2
  have hG_ref := PiecewiseConstantFunction.integral_eq_refinement g G hG Finset.subset_union_right
    hpart.choose_spec.1 hpart.choose_spec.2
  rw [hF_ref, hG_ref]
  unfold PiecewiseConstantFunction.integral PiecewiseConstantFunction.add_pc
  simp only
  rw [Finset.sum_coe_sort _ (fun K => (F.f K.pick + G.f K.pick) * |K|ₗ)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K hK => ?_
  obtain ⟨_, hKne, hKI⟩ := Finset.mem_filter.mp hK
  have h_pick_I : K.pick ∈ I.toSet := hKI (BoundedInterval.pick_mem hKne)
  rw [← hF h_pick_I, ← hG h_pick_I]
  ring

/-- Exercise 1.1.21 (b) (Monotonicity of the piecewise constant integral) -/
-- The integral is monotone: if f ≤ g pointwise, then integral(f) ≤ integral(g).
theorem PiecewiseConstantFunction.integral_mono {I: BoundedInterval} {f g: ℝ → ℝ} (hf: PiecewiseConstantOn f I) (hg: PiecewiseConstantOn g I) (hmono: ∀ x ∈ I.toSet, f x ≤ g x): hf.integral ≤ hg.integral := by
  -- [Exercise solution]
  have ⟨F, hF⟩ := hf
  have ⟨G, hG⟩ := hg
  rw [PiecewiseConstantOn.integral_eq f hf F hF]
  rw [PiecewiseConstantOn.integral_eq g hg G hG]
  obtain ⟨T₀, hT₀_disj, hT₀_ref⟩ := BoundedInterval.partition (F.T ∪ G.T)
  rw [PiecewiseConstantFunction.integral_eq_refinement f F hF Finset.subset_union_left hT₀_disj hT₀_ref]
  rw [PiecewiseConstantFunction.integral_eq_refinement g G hG Finset.subset_union_right hT₀_disj hT₀_ref]
  refine Finset.sum_le_sum fun K hK => ?_
  obtain ⟨_, hKne, hKI⟩ := Finset.mem_filter.mp hK
  have h_pick_I : K.pick ∈ I.toSet := hKI (BoundedInterval.pick_mem hKne)
  exact mul_le_mul_of_nonneg_right (hmono K.pick h_pick_I) (BoundedInterval.length_nonneg K)

/-- Helper: Express a 1D elementary set as a union of the first-coordinate intervals of its box partition. -/
private lemma elem_eq_biUnion_side {E : Set ℝ} (hE : IsElementary (Real.equiv_EuclideanSpace' '' E)) :
    E = ⋃ J ∈ hE.partition.choose.image (fun B : Box 1 => B.side 0), J.toSet := by
  have h_box_eq := hE.partition.choose_spec.2
  ext y
  constructor
  · intro hy
    have hy_im : Real.equiv_EuclideanSpace' y ∈ Real.equiv_EuclideanSpace' '' E := ⟨y, hy, rfl⟩
    rw [h_box_eq] at hy_im
    simp only [Set.mem_iUnion, exists_prop] at hy_im
    obtain ⟨B, hB, hyB⟩ := hy_im
    exact Set.mem_biUnion (Finset.mem_image_of_mem _ hB) (hyB 0)
  · intro hy
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_image] at hy
    obtain ⟨J, ⟨B, hB, rfl⟩, hyJ⟩ := hy
    have hyB : Real.equiv_EuclideanSpace' y ∈ B.toSet := fun i => by
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      exact hyJ
    have hy_im : Real.equiv_EuclideanSpace' y ∈ Real.equiv_EuclideanSpace' '' E := by
      rw [h_box_eq]
      exact Set.mem_biUnion hB hyB
    obtain ⟨z, hz, hzy⟩ := hy_im
    rwa [← Real.equiv_EuclideanSpace'.injective hzy]

/-- Helper: Representation of an elementary indicator as a PiecewiseConstantFunction on I. -/
private noncomputable def PiecewiseConstantFunction.indicator_of_elem_pc (I : BoundedInterval)
    {E : Set ℝ} (hE : IsElementary (Real.equiv_EuclideanSpace' '' E)) : PiecewiseConstantFunction I :=
  let S := hE.partition.choose
  let S_I := S.image (fun B : Box 1 => B.side 0)
  let hpart := BoundedInterval.partition ({I} ∪ S_I)
  let T₀ := hpart.choose
  let T := T₀.filter (fun K => K.toSet.Nonempty ∧ K.toSet ⊆ I.toSet)
  { f := E.indicator'
    T := T
    c := fun K => E.indicator' K.val.pick
    disjoint := hpart.choose_spec.1.subset (Finset.filter_subset _ _)
    cover := by
      ext x
      constructor
      · intro hx
        obtain ⟨U, hU⟩ := hpart.choose_spec.2 I (Finset.mem_union_left _ (Finset.mem_singleton_self I))
        have hxU : x ∈ ⋃ K ∈ U, K.val.toSet := by rw [← hU]; exact hx
        simp only [Set.mem_iUnion, exists_prop] at hxU
        obtain ⟨K, hKU, hxK⟩ := hxU
        refine Set.mem_biUnion ?_ hxK
        refine Finset.mem_filter.mpr ⟨K.property, ⟨x, hxK⟩, fun y hy => ?_⟩
        rw [hU]
        exact Set.mem_biUnion hKU hy
      · intro hx
        simp only [Set.mem_iUnion, exists_prop, T, Finset.mem_filter] at hx
        obtain ⟨K, ⟨_, _, hKI⟩, hxK⟩ := hx
        exact hKI hxK
    const := by
      intro K x hx
      obtain ⟨hKT₀, hKne, _⟩ := Finset.mem_filter.mp K.property
      have h_pick_mem : K.val.pick ∈ K.val.toSet := BoundedInterval.pick_mem hKne
      have hE_eq : E = ⋃ J ∈ S_I, J.toSet := elem_eq_biUnion_side hE
      have h_all_or_none : ∀ y ∈ K.val.toSet, y ∈ E → K.val.toSet ⊆ E := by
        intro y hyK hyE
        rw [hE_eq] at hyE ⊢
        simp only [Set.mem_iUnion, exists_prop] at hyE
        obtain ⟨J, hJ, hyJ⟩ := hyE
        have hKJ : K.val.toSet ⊆ J.toSet := BoundedInterval.partition_subset_of_inter
          hpart.choose_spec.1 hpart.choose_spec.2 hKT₀ (Finset.mem_union_right _ hJ)
          ⟨y, hyK, hyJ⟩
        intro z hz
        exact Set.mem_biUnion hJ (hKJ hz)
      by_cases h_pick_E : K.val.pick ∈ E
      · have hKE : K.val.toSet ⊆ E := h_all_or_none K.val.pick h_pick_mem h_pick_E
        rw [Set.indicator'_of_mem (hKE hx), Set.indicator'_of_mem h_pick_E]
      · have hx_not_E : x ∉ E := fun hxE => h_pick_E (h_all_or_none x hx hxE h_pick_mem)
        rw [Set.indicator'_of_notMem hx_not_E, Set.indicator'_of_notMem h_pick_E] }

/-- Exercise 1.1.21 (c) (Indicator functions, indicator is piecewise constant) -/
-- The indicator function of an elementary set is piecewise constant.
theorem PiecewiseConstantOn.indicator_of_elem (I: BoundedInterval) {E:Set ℝ} (hE: IsElementary (Real.equiv_EuclideanSpace' '' E) ) : PiecewiseConstantOn E.indicator' I := by
  -- [Exercise solution]
  exact ⟨PiecewiseConstantFunction.indicator_of_elem_pc I hE, fun _ _ => rfl⟩

/-- Exercise 1.1.21 (c) (Indicator functions, integral of an indicator) -/
-- The integral of an indicator function of an elementary set equals its elementary measure.
theorem PiecewiseConstantFunction.integral_of_elem {I: BoundedInterval} {E:Set ℝ} (hE: IsElementary (Real.equiv_EuclideanSpace' '' E) ) (hsub: E ⊆ I.toSet) : (PiecewiseConstantOn.indicator_of_elem I hE).integral = hE.measure := by
  -- [Exercise solution]
  let F := PiecewiseConstantFunction.indicator_of_elem_pc I hE
  rw [PiecewiseConstantOn.integral_eq E.indicator' (PiecewiseConstantOn.indicator_of_elem I hE) F (fun _ _ => rfl)]
  let S := hE.partition.choose
  let S_I := S.image (fun B : Box 1 => B.side 0)
  let hpart := BoundedInterval.partition ({I} ∪ S_I)
  let T₀ := hpart.choose
  let T := T₀.filter (fun K => K.toSet.Nonempty ∧ K.toSet ⊆ I.toSet)
  let T_E := T.filter (fun K => K.toSet ⊆ E)
  have hE_eq : E = ⋃ J ∈ S_I, J.toSet := elem_eq_biUnion_side hE
  have h_all_or_none : ∀ K ∈ T, ∀ y ∈ K.toSet, y ∈ E → K.toSet ⊆ E := by
    intro K hK y hyK hyE
    obtain ⟨hKT₀, _, _⟩ := Finset.mem_filter.mp hK
    rw [hE_eq] at hyE ⊢
    simp only [Set.mem_iUnion, exists_prop] at hyE
    obtain ⟨J, hJ, hyJ⟩ := hyE
    have hKJ : K.toSet ⊆ J.toSet := BoundedInterval.partition_subset_of_inter
      hpart.choose_spec.1 hpart.choose_spec.2 hKT₀ (Finset.mem_union_right _ hJ)
      ⟨y, hyK, hyJ⟩
    intro z hz
    exact Set.mem_biUnion hJ (hKJ hz)
  have hF_integral : F.integral = ∑ K ∈ T_E, |K|ₗ := by
    unfold PiecewiseConstantFunction.integral
    change ∑ K : T, E.indicator' K.val.pick * |K.val|ₗ = ∑ K ∈ T_E, |K|ₗ
    rw [Finset.sum_coe_sort T (fun K => E.indicator' K.pick * |K|ₗ)]
    calc ∑ K ∈ T, E.indicator' K.pick * |K|ₗ
        = ∑ K ∈ T, (if K.toSet ⊆ E then |K|ₗ else 0) := by
          refine Finset.sum_congr rfl fun K hK => ?_
          have hKne := (Finset.mem_filter.mp hK).2.1
          by_cases hKE : K.toSet ⊆ E
          · have h_pick_E : K.pick ∈ E := hKE (BoundedInterval.pick_mem hKne)
            simp [hKE, Set.indicator'_of_mem h_pick_E]
          · have h_pick_not_E : K.pick ∉ E :=
              fun h => hKE (h_all_or_none K hK K.pick (BoundedInterval.pick_mem hKne) h)
            simp [hKE, Set.indicator'_of_notMem h_pick_not_E]
      _ = ∑ K ∈ T_E, |K|ₗ := by
          dsimp only [T_E]
          exact (Finset.sum_filter (fun K => K.toSet ⊆ E) (fun K => |K|ₗ)).symm
  have hE_cover_TE : E = ⋃ K ∈ T_E, K.toSet := by
    ext x
    constructor
    · intro hx
      have hxI : x ∈ I.toSet := hsub hx
      have hxT : x ∈ ⋃ K ∈ T, K.toSet := by
        change x ∈ ⋃ K ∈ F.T, K.toSet
        rw [← F.cover]
        exact hxI
      simp only [Set.mem_iUnion, exists_prop] at hxT
      obtain ⟨K, hKT, hxK⟩ := hxT
      have hKE : K.toSet ⊆ E := h_all_or_none K hKT x hxK hx
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hKT, hKE⟩) hxK
    · intro hx
      simp only [Set.mem_iUnion, exists_prop, T_E, Finset.mem_filter] at hx
      obtain ⟨K, ⟨_, hKE⟩, hxK⟩ := hx
      exact hKE hxK
  have hTE_disj : (T_E : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet :=
    hpart.choose_spec.1.subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  let T_box : Finset (Box 1) := T_E.image BoundedInterval.toBox
  have hT_box_disj : (T_box : Set (Box 1)).PairwiseDisjoint Box.toSet := by
    rw [Set.pairwiseDisjoint_iff]
    intro B₁ hB₁ B₂ hB₂ hne
    simp only [Finset.mem_coe, T_box, Finset.mem_image] at hB₁ hB₂
    obtain ⟨K₁, hK₁, rfl⟩ := hB₁
    obtain ⟨K₂, hK₂, rfl⟩ := hB₂
    obtain ⟨x, hx₁, hx₂⟩ := hne
    rw [BoundedInterval.coe_of_box] at hx₁ hx₂
    obtain ⟨y₁, hy₁, rfl⟩ := hx₁
    obtain ⟨y₂, hy₂, hy_eq⟩ := hx₂
    have hy : y₁ = y₂ := (Real.equiv_EuclideanSpace'.injective hy_eq).symm
    subst hy
    rw [Set.pairwiseDisjoint_iff] at hTE_disj
    rw [hTE_disj hK₁ hK₂ ⟨y₁, hy₁, hy₂⟩]
  have hE_box_cover : Real.equiv_EuclideanSpace' '' E = ⋃ B ∈ T_box, B.toSet := by
    rw [hE_cover_TE]
    ext x
    simp only [Set.mem_image, Set.mem_iUnion, exists_prop, T_box, Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨K, hK, hyK⟩, rfl⟩
      refine ⟨(K : Box 1), ⟨K, hK, rfl⟩, ?_⟩
      rw [BoundedInterval.coe_of_box]
      exact ⟨y, hyK, rfl⟩
    · rintro ⟨B, ⟨K, hK, rfl⟩, hxB⟩
      rw [BoundedInterval.coe_of_box] at hxB
      obtain ⟨y, hyK, rfl⟩ := hxB
      exact ⟨y, ⟨K, hK, hyK⟩, rfl⟩
  rw [hF_integral, hE.measure_eq hT_box_disj hE_box_cover]
  rw [Finset.sum_image (fun K₁ _ K₂ _ h => BoundedInterval.toBox_inj.mp h)]
  exact (Finset.sum_congr rfl fun K _ => Box.volume_of_interval K).symm

end

/-- Definition 1.1.6 (Darboux integral, lower) -/
-- The lower Darboux integral: supremum of integrals of piecewise constant functions that underestimate f.
noncomputable def LowerDarbouxIntegral (f:ℝ → ℝ) (I: BoundedInterval) : ℝ := sSup { R | ∃ g: PiecewiseConstantFunction I, g.integral = R ∧ ∀ x ∈ I.toSet, g.f x ≤ f x }

/-- Definition 1.1.6 (Darboux integral, upper) -/
-- The upper Darboux integral: infimum of integrals of piecewise constant functions that overestimate f.
noncomputable def UpperDarbouxIntegral (f:ℝ → ℝ) (I: BoundedInterval) : ℝ := sInf { R | ∃ h: PiecewiseConstantFunction I, h.integral = R ∧ ∀ x ∈ I.toSet, f x ≤ h.f x }

namespace PiecewiseConstantFunction
/-- Helper: Construct a constant piecewise constant function with a given value -/
def mkConst (I: BoundedInterval) (c: ℝ) : PiecewiseConstantFunction I where
  f := fun _ => c
  T := {I}
  c := fun _ => c
  disjoint := by simp [Set.pairwiseDisjoint_singleton]
  cover := by simp
  const := by intro J x hx; rfl

/-- Helper: The integral of a constant piecewise constant function -/
lemma integral_mkConst (I: BoundedInterval) (c: ℝ) :
    (PiecewiseConstantFunction.mkConst I c).integral = c * |I|ₗ := by
  unfold PiecewiseConstantFunction.integral PiecewiseConstantFunction.mkConst
  simp [Finset.sum_singleton]

/-- Helper: Construct the negation of a piecewise constant function -/
def neg {I: BoundedInterval} (g: PiecewiseConstantFunction I) : PiecewiseConstantFunction I where
  f := fun x => -g.f x
  T := g.T
  c := fun J => -g.c J
  disjoint := g.disjoint
  cover := g.cover
  const := by
    intro J x hx
    have h_const : g.f x = g.c J := g.const J x hx
    simp [h_const]

/-- Helper: The integral of a negated piecewise constant function -/
lemma integral_neg {I: BoundedInterval} (g: PiecewiseConstantFunction I) :
    g.neg.integral = -g.integral := by
  unfold PiecewiseConstantFunction.integral PiecewiseConstantFunction.neg
  rw [← Finset.sum_neg_distrib]
  congr 1
  ext J
  ring

/-- Helper: Convert a {name}`PiecewiseConstantFunction` to {name}`PiecewiseConstantOn` and relate integrals -/
lemma to_PiecewiseConstantOn {I: BoundedInterval} (g: PiecewiseConstantFunction I) :
    ∃ (h: PiecewiseConstantOn g.f I), h.integral = g.integral := by
  have hg_agrees : g.agreesWith g.f := fun x hx => rfl
  use ⟨g, hg_agrees⟩
  exact PiecewiseConstantOn.integral_eq g.f ⟨g, hg_agrees⟩ g hg_agrees

/--
Helper: Apply {name}`PiecewiseConstantFunction.integral_mono` between two
{name}`PiecewiseConstantFunction`s via {name}`PiecewiseConstantOn`.
-/
lemma integral_mono' {I: BoundedInterval}
    (g h: PiecewiseConstantFunction I) (h_pointwise: ∀ x ∈ I.toSet, g.f x ≤ h.f x) :
    g.integral ≤ h.integral := by
  have hg_agrees : g.agreesWith g.f := fun x hx => rfl
  have hh_agrees : h.agreesWith h.f := fun x hx => rfl
  have hg_pc : PiecewiseConstantOn g.f I := ⟨g, hg_agrees⟩
  have hh_pc : PiecewiseConstantOn h.f I := ⟨h, hh_agrees⟩
  have h_integral_eq_g : hg_pc.integral = g.integral :=
    PiecewiseConstantOn.integral_eq g.f hg_pc g hg_agrees
  have h_integral_eq_h : hh_pc.integral = h.integral :=
    PiecewiseConstantOn.integral_eq h.f hh_pc h hh_agrees
  have h_mono : hg_pc.integral ≤ hh_pc.integral :=
    PiecewiseConstantFunction.integral_mono hg_pc hh_pc h_pointwise
  rw [h_integral_eq_g, h_integral_eq_h] at h_mono
  exact h_mono

end PiecewiseConstantFunction


/-- Helper: The lower Darboux set is bounded above -/
lemma LowerDarbouxIntegral.bddAbove {f:ℝ → ℝ} {I: BoundedInterval} (M: ℝ) (hM: ∀ x ∈ I, |f x| ≤ M) :
    BddAbove ({ R | ∃ g: PiecewiseConstantFunction I, g.integral = R ∧ ∀ x ∈ I.toSet, g.f x ≤ f x } : Set ℝ) := by
  rw [bddAbove_def]
  use M * |I|ₗ
  intro R hR
  obtain ⟨g, rfl, hg_lower⟩ := hR
  let g_const := PiecewiseConstantFunction.mkConst I M
  have h_pointwise : ∀ x ∈ I.toSet, g.f x ≤ g_const.f x := by
    intro x hx
    have h_abs : |f x| ≤ M := hM x hx
    rw [abs_le] at h_abs
    simp [g_const, PiecewiseConstantFunction.mkConst]
    have h_g_f : g.f x ≤ f x := hg_lower x hx
    have h_f_M : f x ≤ M := h_abs.2
    linarith
  have h_mono := PiecewiseConstantFunction.integral_mono' g g_const h_pointwise
  rw [PiecewiseConstantFunction.integral_mkConst] at h_mono
  exact h_mono

/-- Helper: The upper Darboux set is bounded below -/
lemma UpperDarbouxIntegral.bddBelow {f:ℝ → ℝ} {I: BoundedInterval} (M: ℝ) (hM: ∀ x ∈ I, |f x| ≤ M) :
    BddBelow ({ R | ∃ h: PiecewiseConstantFunction I, h.integral = R ∧ ∀ x ∈ I.toSet, f x ≤ h.f x } : Set ℝ) := by
  rw [bddBelow_def]
  use -M * |I|ₗ
  intro R hR
  obtain ⟨h, rfl, hh_upper⟩ := hR
  let h_const := PiecewiseConstantFunction.mkConst I (-M)
  have h_pointwise : ∀ x ∈ I.toSet, h_const.f x ≤ h.f x := by
    intro x hx
    have h_abs : |f x| ≤ M := hM x hx
    rw [abs_le] at h_abs
    simp [h_const, PiecewiseConstantFunction.mkConst]
    have h_ineq : f x ≤ h.f x := hh_upper x hx
    calc -M ≤ f x := h_abs.1
      _ ≤ h.f x := h_ineq
  have h_mono := PiecewiseConstantFunction.integral_mono' h_const h h_pointwise
  rw [PiecewiseConstantFunction.integral_mkConst] at h_mono
  exact h_mono

/-- Definition 1.1.6 (Darboux integral, lower is at most upper) -/
-- For any bounded function, the lower Darboux integral is at most the upper Darboux integral.
lemma lower_darboux_le_upper_darboux {f:ℝ → ℝ} {I: BoundedInterval} (hbound: ∃ M, ∀ x ∈ I, |f x| ≤ M) : LowerDarbouxIntegral f I ≤ UpperDarbouxIntegral f I := by
  obtain ⟨M, hM⟩ := hbound
  unfold LowerDarbouxIntegral UpperDarbouxIntegral
  apply csSup_le
  · -- Show lower set is nonempty
    let g_const := PiecewiseConstantFunction.mkConst I (-M)
    use g_const.integral, g_const, rfl
    intro x hx
    have h_abs : |f x| ≤ M := hM x hx
    rw [abs_le] at h_abs
    simp [g_const, PiecewiseConstantFunction.mkConst]
    linarith [h_abs.1]
  · -- Show every lower element ≤ UpperDarbouxIntegral
    intro R hR
    obtain ⟨g, rfl, hg_lower⟩ := hR
    apply le_csInf
    · -- Show upper set is nonempty
      let h_const := PiecewiseConstantFunction.mkConst I M
      use h_const.integral, h_const, rfl
      intro x hx
      have h_abs : |f x| ≤ M := hM x hx
      rw [abs_le] at h_abs
      simp [h_const, PiecewiseConstantFunction.mkConst]
      linarith [h_abs.2]
    · -- Show g.integral is a lower bound for upper set
      intro b hb
      obtain ⟨h, rfl, hh_upper⟩ := hb
      have h_pointwise : ∀ x ∈ I.toSet, g.f x ≤ h.f x := by
        intro x hx
        have hg : g.f x ≤ f x := hg_lower x hx
        have hh : f x ≤ h.f x := hh_upper x hx
        linarith
      exact PiecewiseConstantFunction.integral_mono' g h h_pointwise

/-- Definition 1.1.6 (Darboux integral, integrability) -/
-- A function is Darboux integrable if it is bounded on a nonempty closed interval and its
-- lower and upper Darboux integrals coincide. Nonemptiness matches {name}`RiemannIntegrableOn`.
noncomputable def DarbouxIntegrableOn (f:ℝ → ℝ) (I: BoundedInterval) : Prop :=
  (I = Icc I.a I.b) ∧ I.toSet.Nonempty ∧
    (∃ M, ∀ x ∈ I, |f x| ≤ M) ∧ LowerDarbouxIntegral f I = UpperDarbouxIntegral f I

/-- We give the Darboux integral the "junk" value of the lower Darboux integral when the function is not integrable. -/
-- The Darboux integral: equals the common value if integrable, otherwise the lower Darboux integral.
noncomputable def darbouxIntegral (f:ℝ → ℝ) (I: BoundedInterval) : ℝ := LowerDarbouxIntegral f I

/-- Helper: The upper Darboux set for -f is bounded below -/
lemma UpperDarbouxIntegral.bddBelow_neg {f:ℝ → ℝ} {I: BoundedInterval} (M: ℝ) (hM: ∀ x ∈ I, |f x| ≤ M) :
    BddBelow ({ R | ∃ h: PiecewiseConstantFunction I, h.integral = R ∧ ∀ x ∈ I.toSet, (-f) x ≤ h.f x } : Set ℝ) := by
  rw [bddBelow_def]
  use -M * |I|ₗ
  intro R hR
  obtain ⟨h, rfl, hh_upper⟩ := hR
  let h_const := PiecewiseConstantFunction.mkConst I (-M)
  have h_pointwise : ∀ x ∈ I.toSet, h_const.f x ≤ h.f x := by
    intro x hx
    have h_abs : |f x| ≤ M := hM x hx
    rw [abs_le] at h_abs
    simp [h_const, PiecewiseConstantFunction.mkConst]
    have h_ineq : (-f) x ≤ h.f x := hh_upper x hx
    calc -M ≤ -f x := by linarith [h_abs.2]
      _ ≤ h.f x := h_ineq
  have h_mono := PiecewiseConstantFunction.integral_mono' h_const h h_pointwise
  rw [PiecewiseConstantFunction.integral_mkConst] at h_mono
  exact h_mono

/-- Definition 1.1.6 (Darboux integral, negation) -/
-- For the negation of a function, the upper Darboux integral of -f equals minus the lower Darboux integral of f.
lemma UpperDarbouxIntegral.neg {f:ℝ → ℝ} {I: BoundedInterval} (hbound: ∃ M, ∀ x ∈ I, |f x| ≤ M) : UpperDarbouxIntegral (-f) I = -LowerDarbouxIntegral f I := by
  obtain ⟨M, hM⟩ := hbound
  unfold UpperDarbouxIntegral LowerDarbouxIntegral
  apply le_antisymm
  · -- Show UpperDarbouxIntegral (-f) I ≤ -LowerDarbouxIntegral f I
    rw [← neg_le_neg_iff, neg_neg]
    apply csSup_le
    · -- Show lower set is nonempty
      let g_const := PiecewiseConstantFunction.mkConst I (-M)
      use g_const.integral, g_const, rfl
      intro x hx
      have h_abs : |f x| ≤ M := hM x hx
      rw [abs_le] at h_abs
      simp [g_const, PiecewiseConstantFunction.mkConst]
      linarith [h_abs.1]
    · -- Show -sInf (upper set) is an upper bound for lower set
      intro b hb
      obtain ⟨g, rfl, hg_lower⟩ := hb
      -- Key: -g is an upper approximation for -f since g ≤ f implies -f ≤ -g
      let neg_g := g.neg
      have h_neg_upper : ∀ x ∈ I.toSet, (-f) x ≤ neg_g.f x := by
        intro x hx
        have h_ineq : g.f x ≤ f x := hg_lower x hx
        simp [neg_g, PiecewiseConstantFunction.neg]
        linarith
      have h_neg_in_set : -g.integral ∈ { R | ∃ h: PiecewiseConstantFunction I, h.integral = R ∧ ∀ x ∈ I.toSet, (-f) x ≤ h.f x } := by
        use neg_g, g.integral_neg, h_neg_upper
      have h_bdd_below := UpperDarbouxIntegral.bddBelow_neg M hM
      have h_inf_le : sInf { R | ∃ h: PiecewiseConstantFunction I, h.integral = R ∧ ∀ x ∈ I.toSet, (-f) x ≤ h.f x } ≤ -g.integral :=
        csInf_le h_bdd_below h_neg_in_set
      linarith
  · -- Show -LowerDarbouxIntegral f I ≤ UpperDarbouxIntegral (-f) I
    apply le_csInf
    · -- Show upper set for -f is nonempty
      let h_const := PiecewiseConstantFunction.mkConst I M
      use h_const.integral, h_const, rfl
      intro x hx
      have h_abs : |f x| ≤ M := hM x hx
      rw [abs_le] at h_abs
      simp [h_const, PiecewiseConstantFunction.mkConst]
      linarith [h_abs.1]
    · -- Show -sSup (lower set) is a lower bound for upper set
      intro b hb
      obtain ⟨h, rfl, hh_upper⟩ := hb
      -- Key: -h is a lower approximation for f since -f ≤ h implies -h ≤ f
      let neg_h := h.neg
      have h_neg_lower : ∀ x ∈ I.toSet, neg_h.f x ≤ f x := by
        intro x hx
        have h_ineq : (-f) x ≤ h.f x := hh_upper x hx
        simp only [neg_h, PiecewiseConstantFunction.neg]
        have h1 : -f x ≤ h.f x := h_ineq
        nlinarith [h1]
      have h_neg_in_set : -h.integral ∈ { R | ∃ g: PiecewiseConstantFunction I, g.integral = R ∧ ∀ x ∈ I.toSet, g.f x ≤ f x } := by
        use neg_h, h.integral_neg, h_neg_lower
      have h_bdd := LowerDarbouxIntegral.bddAbove M hM
      have h_le_sup : -h.integral ≤ sSup { R | ∃ g: PiecewiseConstantFunction I, g.integral = R ∧ ∀ x ∈ I.toSet, g.f x ≤ f x } :=
        le_csSup h_bdd h_neg_in_set
      linarith

section
open Classical

/-- Helper: On a degenerate interval `[a, a]`, every piecewise constant function has integral 0. -/
private lemma PiecewiseConstantFunction.integral_eq_zero_of_length_zero {I : BoundedInterval}
    (h_len : |I|ₗ = 0) (F : PiecewiseConstantFunction I) : F.integral = 0 := by
  have hI_sub : ∀ J ∈ F.T, |J|ₗ = 0 := by
    intro J hJ
    by_cases hne : J.toSet.Nonempty
    · have hJI : J.toSet ⊆ I.toSet := by
        rw [F.cover]
        exact fun x hx => Set.mem_biUnion hJ hx
      have h_le : (J : Box 1).toSet ⊆ (I : Box 1).toSet := by
        rw [BoundedInterval.coe_of_box, BoundedInterval.coe_of_box]
        exact Set.image_mono hJI
      have hmeas := IsElementary.measure_mono (IsElementary.box (J : Box 1))
        (IsElementary.box (I : Box 1)) h_le
      rw [IsElementary.measure_of_box, IsElementary.measure_of_box,
        Box.volume_of_interval, Box.volume_of_interval, h_len] at hmeas
      exact le_antisymm hmeas (BoundedInterval.length_nonneg J)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hbox_empty : (J : Box 1).toSet = ∅ := by
        rw [BoundedInterval.coe_of_box, hne, Set.image_empty]
      have hvol := Box.volume_eq_zero_of_empty (J : Box 1) hbox_empty
      rwa [Box.volume_of_interval] at hvol
  unfold PiecewiseConstantFunction.integral
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [hI_sub J.val J.property, mul_zero]

/-- Helper: The i-th subinterval of a tagged partition (closed on the left only at i = 0). -/
private def TaggedPartition.subinterval {I : BoundedInterval} {n : ℕ}
    (P : TaggedPartition I n) (i : Fin n) : BoundedInterval :=
  if i.val = 0 then Icc (P.x i.castSucc) (P.x i.succ)
  else Ioc (P.x i.castSucc) (P.x i.succ)

private lemma TaggedPartition.subinterval_length {I : BoundedInterval} {n : ℕ}
    (P : TaggedPartition I n) (i : Fin n) : |(P.subinterval i)|ₗ = P.delta i := by
  unfold TaggedPartition.subinterval TaggedPartition.delta BoundedInterval.length
  have hlt : P.x i.castSucc < P.x i.succ := P.x_mono Fin.castSucc_lt_succ
  split_ifs <;> simp [le_of_lt hlt]

private lemma TaggedPartition.subinterval_nonempty {I : BoundedInterval} {n : ℕ}
    (P : TaggedPartition I n) (i : Fin n) : (P.subinterval i).toSet.Nonempty := by
  unfold TaggedPartition.subinterval
  have hlt : P.x i.castSucc < P.x i.succ := P.x_mono Fin.castSucc_lt_succ
  split_ifs
  · exact ⟨P.x i.castSucc, by simp [le_of_lt hlt]⟩
  · exact ⟨P.x i.succ, by simp [hlt]⟩

private lemma TaggedPartition.subinterval_subset_Icc {I : BoundedInterval} {n : ℕ}
    (P : TaggedPartition I n) (i : Fin n) :
    (P.subinterval i).toSet ⊆ Set.Icc (P.x i.castSucc) (P.x i.succ) := by
  unfold TaggedPartition.subinterval
  split_ifs
  · exact Set.Subset.rfl
  · exact Set.Ioc_subset_Icc_self

private lemma TaggedPartition.subinterval_pairwiseDisjoint {I : BoundedInterval} {n : ℕ}
    (P : TaggedPartition I n) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin n)) (fun i => (P.subinterval i).toSet) := by
  have hlt_disj : ∀ {i j : Fin n}, i < j → Disjoint (P.subinterval i).toSet (P.subinterval j).toSet := by
    intro i j hlt
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hxi' := P.subinterval_subset_Icc i hxi
    have hj_pos : j.val ≠ 0 := by
      have : i.val < j.val := hlt
      omega
    have hxj' : P.x j.castSucc < x ∧ x ≤ P.x j.succ := by
      simpa [TaggedPartition.subinterval, hj_pos] using hxj
    have h_le_fin : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hlt
    have h_le_x : P.x i.succ ≤ P.x j.castSucc := P.x_mono.monotone h_le_fin
    linarith [hxi'.2, hxj'.1]
  intro i _ j _ hij
  dsimp only [Function.onFun]
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt_disj h
  · exact (hlt_disj h).symm

private lemma TaggedPartition.subinterval_injective {I : BoundedInterval} {n : ℕ}
    (P : TaggedPartition I n) : Function.Injective P.subinterval := by
  intro i j hij
  by_contra hne
  have hdisj : Disjoint (P.subinterval i).toSet (P.subinterval j).toSet :=
    P.subinterval_pairwiseDisjoint (Set.mem_univ i) (Set.mem_univ j) hne
  rw [hij] at hdisj
  obtain ⟨x, hx⟩ := P.subinterval_nonempty j
  exact Set.disjoint_left.mp hdisj hx hx

private lemma TaggedPartition.subinterval_cover {I : BoundedInterval} {n : ℕ}
    (P : TaggedPartition I n) (hI : I = Icc I.a I.b) (hab : I.a < I.b) :
    I.toSet = ⋃ i : Fin n, (P.subinterval i).toSet := by
  ext x
  constructor
  · intro hx
    rw [hI] at hx
    simp only [BoundedInterval.set_Icc, Set.mem_Icc] at hx
    have hn : 0 < n := by
      by_contra hn0
      have hz : n = 0 := by omega
      subst hz
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      have ha_eq : P.x 0 = P.x (Fin.last 0) := congrArg P.x h0
      rw [P.x_start, P.x_end] at ha_eq
      linarith
    by_cases hxa : x = I.a
    · refine Set.mem_iUnion.mpr ⟨⟨0, hn⟩, ?_⟩
      simp only [TaggedPartition.subinterval, ↓reduceIte, BoundedInterval.set_Icc, Set.mem_Icc]
      have h0 : (⟨0, hn⟩ : Fin n).castSucc = 0 := rfl
      rw [h0, P.x_start, hxa]
      exact ⟨le_rfl, le_of_lt (by
        rw [← P.x_start]
        exact P.x_mono (Fin.castSucc_lt_succ : (⟨0, hn⟩ : Fin n).castSucc < (⟨0, hn⟩ : Fin n).succ))⟩
    · have hax : I.a < x := lt_of_le_of_ne hx.1 (Ne.symm hxa)
      let S := Finset.univ.filter (fun i : Fin n => P.x i.castSucc < x)
      have h0_mem : ⟨0, hn⟩ ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change P.x 0 < x
        rwa [P.x_start]
      let k := S.max' ⟨⟨0, hn⟩, h0_mem⟩
      have hk_mem := S.max'_mem ⟨⟨0, hn⟩, h0_mem⟩
      have hk_lt : P.x k.castSucc < x := (Finset.mem_filter.mp hk_mem).2
      have hk_le : x ≤ P.x k.succ := by
        by_contra hx_gt
        push Not at hx_gt
        by_cases hk_last : k.val + 1 < n
        · let k' : Fin n := ⟨k.val + 1, hk_last⟩
          have hk'_mem : k' ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hcast : k'.castSucc = k.succ := rfl
            rwa [hcast]
          have hle := S.le_max' k' hk'_mem
          change k'.val ≤ k.val at hle
          dsimp [k'] at hle
          omega
        · have hk_eq : k.succ = Fin.last n := Fin.ext (by
            simp only [Fin.val_succ, Fin.val_last]
            omega)
          rw [hk_eq, P.x_end] at hx_gt
          linarith [hx.2]
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      unfold TaggedPartition.subinterval
      split_ifs
      · simp only [BoundedInterval.set_Icc, Set.mem_Icc]
        exact ⟨le_of_lt hk_lt, hk_le⟩
      · simp only [BoundedInterval.set_Ioc, Set.mem_Ioc]
        exact ⟨hk_lt, hk_le⟩
  · intro hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    have hxi' := P.subinterval_subset_Icc i hxi
    have hx_mem : x ∈ (Icc I.a I.b).toSet := by
      simp only [BoundedInterval.set_Icc, Set.mem_Icc]
      have h0 : (0 : Fin (n + 1)) ≤ i.castSucc := Fin.zero_le _
      have h1 : i.succ ≤ Fin.last n := Fin.le_last _
      have ha : I.a ≤ P.x i.castSucc := by rw [← P.x_start]; exact P.x_mono.monotone h0
      have hb : P.x i.succ ≤ I.b := by rw [← P.x_end]; exact P.x_mono.monotone h1
      exact ⟨le_trans ha hxi'.1, le_trans hxi'.2 hb⟩
    rwa [← hI] at hx_mem

/-- Helper: If a closed interval `[u, v]` contains neither endpoint of `J` and meets `J`, then `[u, v] ⊆ J`. -/
private lemma Icc_subset_of_no_endpoints {J : BoundedInterval} {u v : ℝ} (huv : u < v)
    (ha : ¬ (u ≤ J.a ∧ J.a ≤ v)) (hb : ¬ (u ≤ J.b ∧ J.b ≤ v))
    (hinter : ∃ z ∈ Set.Icc u v, z ∈ J.toSet) :
    Set.Icc u v ⊆ J.toSet := by
  obtain ⟨z, hz_uv, hz_J⟩ := hinter
  have hz_ab : z ∈ Set.Icc J.a J.b := BoundedInterval.subset_Icc J z hz_J
  have hJu : J.a < u := by
    by_contra h
    push Not at h
    exact ha ⟨h, le_trans hz_ab.1 hz_uv.2⟩
  have hJv : v < J.b := by
    by_contra h
    push Not at h
    exact hb ⟨le_trans hz_uv.1 hz_ab.2, h⟩
  intro y hy
  apply J.Ioo_subset
  rw [BoundedInterval.mem_iff, BoundedInterval.set_Ioo, Set.mem_Ioo]
  exact ⟨lt_of_lt_of_le hJu hy.1, lt_of_le_of_lt hy.2 hJv⟩

/-- Helper: The Riemann sum of a piecewise constant function differs from its integral by at most `C * P.norm`. -/
private lemma PiecewiseConstantFunction.riemannSum_sub_integral_le {I : BoundedInterval}
    (hI : I = Icc I.a I.b) (hab : I.a < I.b) (F : PiecewiseConstantFunction I) :
    ∃ C ≥ 0, ∀ n (P : TaggedPartition I n), |P.RiemannSum F.f - F.integral| ≤ C * P.norm := by
  let M_F : ℝ := ∑ J : F.T, |F.c J|
  let E_pts : Finset ℝ := F.T.image BoundedInterval.a ∪ F.T.image BoundedInterval.b
  have hC_nn : 0 ≤ 2 * (E_pts.card : ℝ) * (2 * M_F) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  refine ⟨2 * (E_pts.card : ℝ) * (2 * M_F), hC_nn, ?_⟩
  intro n P
  have hF_bdd : ∀ x ∈ I.toSet, |F.f x| ≤ M_F := by
    intro x hx
    rw [F.cover] at hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨J, hJ, hxJ⟩ := hx
    rw [F.const ⟨J, hJ⟩ x hxJ]
    exact Finset.single_le_sum (f := fun J' : F.T => |F.c J'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (⟨J, hJ⟩ : F.T))
  let bad : Finset (Fin n) := Finset.univ.filter (fun i => ∃ p ∈ E_pts, P.x i.castSucc ≤ p ∧ p ≤ P.x i.succ)
  have hbad_card : bad.card ≤ 2 * E_pts.card := by
    have hsub : bad ⊆ E_pts.biUnion (fun p => Finset.univ.filter (fun i : Fin n => P.x i.castSucc ≤ p ∧ p ≤ P.x i.succ)) := by
      intro i hi
      obtain ⟨_, p, hp, hp1, hp2⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hp2⟩⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    calc ∑ p ∈ E_pts, (Finset.univ.filter (fun i : Fin n => P.x i.castSucc ≤ p ∧ p ≤ P.x i.succ)).card
        ≤ ∑ _p ∈ E_pts, 2 := by
          refine Finset.sum_le_sum fun p _ => ?_
          let S_p := Finset.univ.filter (fun i : Fin n => P.x i.castSucc ≤ p ∧ p ≤ P.x i.succ)
          by_cases hne : S_p.Nonempty
          · let i₀ := S_p.min' hne
            have hS_sub : S_p ⊆ {i₀} ∪ (if h : i₀.val + 1 < n then {⟨i₀.val + 1, h⟩} else ∅) := by
              intro i hi
              have hi₀_mem : i₀ ∈ S_p := S_p.min'_mem hne
              have hi_ge : i₀ ≤ i := S_p.min'_le i hi
              have hp_i₀ : P.x i₀.castSucc ≤ p ∧ p ≤ P.x i₀.succ := (Finset.mem_filter.mp hi₀_mem).2
              have hp_i : P.x i.castSucc ≤ p ∧ p ≤ P.x i.succ := (Finset.mem_filter.mp hi).2
              have h_close : i.val ≤ i₀.val + 1 := by
                by_contra hfar
                have hlt_fin : i₀.succ < i.castSucc := by
                  change i₀.val + 1 < i.val
                  omega
                have hlt_x : P.x i₀.succ < P.x i.castSucc := P.x_mono hlt_fin
                linarith
              by_cases heq : i.val = i₀.val
              · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Fin.ext heq))
              · have hi_succ : i.val = i₀.val + 1 := by
                  have : i₀.val ≤ i.val := hi_ge
                  omega
                have h_in_range : i₀.val + 1 < n := by omega
                refine Finset.mem_union_right _ ?_
                rw [dite_eq_left h_in_range, Finset.mem_singleton]
                exact Fin.ext hi_succ
            refine (Finset.card_le_card hS_sub).trans ?_
            refine (Finset.card_union_le _ _).trans ?_
            split_ifs <;> simp
          · have h_empty : S_p = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
            change S_p.card ≤ 2
            rw [h_empty]
            exact Nat.zero_le 2
      _ = 2 * E_pts.card := by simp [mul_comm]
  let T_P : Finset BoundedInterval := Finset.univ.image P.subinterval
  have hT_P_disj : (T_P : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet := by
    rw [Set.pairwiseDisjoint_iff]
    intro K₁ hK₁ K₂ hK₂ hne
    simp only [Finset.mem_coe, T_P, Finset.mem_image, Finset.mem_univ, true_and] at hK₁ hK₂
    obtain ⟨i₁, rfl⟩ := hK₁
    obtain ⟨i₂, rfl⟩ := hK₂
    by_cases hi : i₁ = i₂
    · rw [hi]
    · exfalso
      obtain ⟨x, hx₁, hx₂⟩ := hne
      exact Set.disjoint_left.mp (P.subinterval_pairwiseDisjoint (Set.mem_univ i₁) (Set.mem_univ i₂) hi) hx₁ hx₂
  have hT_P_cover : I.toSet = ⋃ K ∈ T_P, K.toSet := by
    rw [P.subinterval_cover hI hab]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_biUnion (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hxi
    · intro hx
      obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hK
      exact Set.mem_iUnion.mpr ⟨i, hxK⟩
  let G_c (K : BoundedInterval) : ℝ :=
    if h : ∃ i : Fin n, P.subinterval i = K then F.f (P.x_tag h.choose) else 0
  let H_c (K : BoundedInterval) : ℝ :=
    if h : ∃ i : Fin n, P.subinterval i = K then (if h.choose ∈ bad then 2 * M_F else 0) else 0
  let G : PiecewiseConstantFunction I :=
    { f := fun x => if h : ∃ i : Fin n, x ∈ (P.subinterval i).toSet then F.f (P.x_tag h.choose) else 0
      T := T_P
      c := fun K => G_c K.val
      disjoint := hT_P_disj
      cover := hT_P_cover
      const := by
        intro K x hx
        have hK_mem : K.val ∈ T_P := K.property
        simp only [T_P, Finset.mem_image, Finset.mem_univ, true_and] at hK_mem
        obtain ⟨i, hi⟩ := hK_mem
        have hx_i : x ∈ (P.subinterval i).toSet := by rwa [hi]
        have h1 : ∃ j : Fin n, x ∈ (P.subinterval j).toSet := ⟨i, hx_i⟩
        have h2 : ∃ j : Fin n, P.subinterval j = K.val := ⟨i, hi⟩
        have hc1 : h1.choose = i := by
          by_contra hne
          exact Set.disjoint_left.mp (P.subinterval_pairwiseDisjoint (Set.mem_univ h1.choose) (Set.mem_univ i) hne)
            h1.choose_spec hx_i
        have hc2 : h2.choose = i := P.subinterval_injective (h2.choose_spec.trans hi.symm)
        dsimp only [G_c]
        change (if h : ∃ i : Fin n, x ∈ (P.subinterval i).toSet then F.f (P.x_tag h.choose) else 0) =
          if h : ∃ i : Fin n, P.subinterval i = K.val then F.f (P.x_tag h.choose) else 0
        rw [dite_eq_left h1, dite_eq_left h2, hc1, hc2] }
  let H : PiecewiseConstantFunction I :=
    { f := fun x => if h : ∃ i : Fin n, x ∈ (P.subinterval i).toSet then (if h.choose ∈ bad then 2 * M_F else 0) else 0
      T := T_P
      c := fun K => H_c K.val
      disjoint := hT_P_disj
      cover := hT_P_cover
      const := by
        intro K x hx
        have hK_mem : K.val ∈ T_P := K.property
        simp only [T_P, Finset.mem_image, Finset.mem_univ, true_and] at hK_mem
        obtain ⟨i, hi⟩ := hK_mem
        have hx_i : x ∈ (P.subinterval i).toSet := by rwa [hi]
        have h1 : ∃ j : Fin n, x ∈ (P.subinterval j).toSet := ⟨i, hx_i⟩
        have h2 : ∃ j : Fin n, P.subinterval j = K.val := ⟨i, hi⟩
        have hc1 : h1.choose = i := by
          by_contra hne
          exact Set.disjoint_left.mp (P.subinterval_pairwiseDisjoint (Set.mem_univ h1.choose) (Set.mem_univ i) hne)
            h1.choose_spec hx_i
        have hc2 : h2.choose = i := P.subinterval_injective (h2.choose_spec.trans hi.symm)
        dsimp only [H_c]
        change (if h : ∃ i : Fin n, x ∈ (P.subinterval i).toSet then if h.choose ∈ bad then 2 * M_F else 0 else 0) =
          if h : ∃ i : Fin n, P.subinterval i = K.val then if h.choose ∈ bad then 2 * M_F else 0 else 0
        rw [dite_eq_left h1, dite_eq_left h2, hc1, hc2] }
  have hG_int : G.integral = P.RiemannSum F.f := by
    unfold PiecewiseConstantFunction.integral TaggedPartition.RiemannSum
    change ∑ K : T_P, G_c K.val * |K.val|ₗ = _
    rw [Finset.sum_coe_sort T_P (fun K => G_c K * |K|ₗ)]
    dsimp only [T_P]
    rw [Finset.sum_image (fun i _ j _ hij => P.subinterval_injective hij)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∃ j : Fin n, P.subinterval j = P.subinterval i := ⟨i, rfl⟩
    have hc2 : h2.choose = i := P.subinterval_injective h2.choose_spec
    have hGc : G_c (P.subinterval i) = F.f (P.x_tag i) := by
      dsimp only [G_c]
      rw [dite_eq_left h2, hc2]
    rw [hGc, P.subinterval_length]
  have hH_int : H.integral ≤ 2 * (E_pts.card : ℝ) * (2 * M_F) * P.norm := by
    have hH_eq : H.integral = ∑ i ∈ bad, 2 * M_F * P.delta i := by
      unfold PiecewiseConstantFunction.integral
      change ∑ K : T_P, H_c K.val * |K.val|ₗ = _
      rw [Finset.sum_coe_sort T_P (fun K => H_c K * |K|ₗ)]
      dsimp only [T_P]
      rw [Finset.sum_image (fun i _ j _ hij => P.subinterval_injective hij)]
      calc ∑ i : Fin n, H_c (P.subinterval i) * |(P.subinterval i)|ₗ
          = ∑ i : Fin n, (if i ∈ bad then 2 * M_F * P.delta i else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h2 : ∃ j : Fin n, P.subinterval j = P.subinterval i := ⟨i, rfl⟩
            have hc2 : h2.choose = i := P.subinterval_injective h2.choose_spec
            have hHc : H_c (P.subinterval i) = if i ∈ bad then 2 * M_F else 0 := by
              dsimp only [H_c]
              rw [dite_eq_left h2, hc2]
            rw [hHc, P.subinterval_length]
            split_ifs <;> ring
        _ = ∑ i ∈ bad, 2 * M_F * P.delta i := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hH_eq]
    have h_bdd_delta : BddAbove (Set.range P.delta) := Set.Finite.bddAbove (Set.finite_range P.delta)
    have hM_nonneg : 0 ≤ 2 * M_F := by
      have : 0 ≤ M_F := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    calc ∑ i ∈ bad, 2 * M_F * P.delta i
        ≤ ∑ _i ∈ bad, 2 * M_F * P.norm := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (le_ciSup h_bdd_delta i) hM_nonneg
      _ = (bad.card : ℝ) * (2 * M_F) * P.norm := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * (E_pts.card : ℝ)) * (2 * M_F) * P.norm := by
          have hP_nonneg : 0 ≤ P.norm := by
            by_cases hn0 : n = 0
            · subst hn0; exfalso
              have : (0 : Fin 1) = Fin.last 0 := rfl
              have h0 := congrArg P.x this
              rw [P.x_start, P.x_end] at h0
              linarith
            · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
              have hdelta0 : 0 ≤ P.delta i0 := by
                unfold TaggedPartition.delta
                linarith [P.x_mono (Fin.castSucc_lt_succ : i0.castSucc < i0.succ)]
              exact le_trans hdelta0 (le_ciSup h_bdd_delta i0)
          have hcard_real : (bad.card : ℝ) ≤ 2 * (E_pts.card : ℝ) := by exact_mod_cast hbad_card
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_real hM_nonneg) hP_nonneg
  have h_ptwise : ∀ x ∈ I.toSet, |G.f x - F.f x| ≤ H.f x := by
    intro x hx
    have hx_cov : x ∈ ⋃ i : Fin n, (P.subinterval i).toSet := by rw [← P.subinterval_cover hI hab]; exact hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_cov
    have h1 : ∃ j : Fin n, x ∈ (P.subinterval j).toSet := ⟨i, hxi⟩
    have hc1 : h1.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (P.subinterval_pairwiseDisjoint (Set.mem_univ h1.choose) (Set.mem_univ i) hne)
        h1.choose_spec hxi
    have hGx : G.f x = F.f (P.x_tag i) := by
      change (if h : ∃ j : Fin n, x ∈ (P.subinterval j).toSet then F.f (P.x_tag h.choose) else 0) = _
      rw [dite_eq_left h1, hc1]
    have hHx : H.f x = if i ∈ bad then 2 * M_F else 0 := by
      change (if h : ∃ j : Fin n, x ∈ (P.subinterval j).toSet then (if h.choose ∈ bad then 2 * M_F else 0) else 0) = _
      rw [dite_eq_left h1, hc1]
    rw [hGx, hHx]
    have h_tag_in_I : P.x_tag i ∈ I.toSet := by
      have h_mem : P.x_tag i ∈ (Icc I.a I.b).toSet := by
        simp only [BoundedInterval.set_Icc, Set.mem_Icc]
        have h0 : I.a ≤ P.x i.castSucc := by rw [← P.x_start]; exact P.x_mono.monotone (Fin.zero_le _)
        have h1' : P.x i.succ ≤ I.b := by rw [← P.x_end]; exact P.x_mono.monotone (Fin.le_last _)
        exact ⟨le_trans h0 (P.x_tag_between i).1, le_trans (P.x_tag_between i).2 h1'⟩
      rwa [← hI] at h_mem
    by_cases hi_bad : i ∈ bad
    · rw [ite_eq_left hi_bad]
      calc |F.f (P.x_tag i) - F.f x| ≤ |F.f (P.x_tag i)| + |F.f x| := abs_sub _ _
        _ ≤ M_F + M_F := add_le_add (hF_bdd _ h_tag_in_I) (hF_bdd _ hx)
        _ = 2 * M_F := by ring
    · rw [ite_eq_right (fun h => absurd h hi_bad)]
      have h_no_pt : ∀ p ∈ E_pts, ¬ (P.x i.castSucc ≤ p ∧ p ≤ P.x i.succ) := by
        intro p hp hp_in
        exact hi_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, hp_in⟩)
      rw [F.cover] at h_tag_in_I
      simp only [Set.mem_iUnion, exists_prop] at h_tag_in_I
      obtain ⟨J, hJ, htag_J⟩ := h_tag_in_I
      have hsub_J : Set.Icc (P.x i.castSucc) (P.x i.succ) ⊆ J.toSet := by
        apply Icc_subset_of_no_endpoints (P.x_mono Fin.castSucc_lt_succ)
        · exact h_no_pt J.a (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hJ))
        · exact h_no_pt J.b (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hJ))
        · exact ⟨P.x_tag i, P.x_tag_between i, htag_J⟩
      have hx_in_J : x ∈ J.toSet := hsub_J (P.subinterval_subset_Icc i hxi)
      rw [F.const ⟨J, hJ⟩ (P.x_tag i) htag_J, F.const ⟨J, hJ⟩ x hx_in_J, sub_self, abs_zero]
  have hG_pc : PiecewiseConstantOn G.f I := ⟨G, fun _ _ => rfl⟩
  have hF_pc : PiecewiseConstantOn F.f I := ⟨F, fun _ _ => rfl⟩
  have hH_pc : PiecewiseConstantOn H.f I := ⟨H, fun _ _ => rfl⟩
  have h1 : G.integral ≤ F.integral + H.integral := by
    have hle := PiecewiseConstantFunction.integral_mono hG_pc (hF_pc.add hH_pc) (fun x hx => by
      have hsub := (abs_le.mp (h_ptwise x hx)).2
      change G.f x ≤ F.f x + H.f x
      linarith)
    rw [PiecewiseConstantFunction.integral_add hF_pc hH_pc] at hle
    rwa [PiecewiseConstantOn.integral_eq G.f hG_pc G (fun _ _ => rfl),
      PiecewiseConstantOn.integral_eq F.f hF_pc F (fun _ _ => rfl),
      PiecewiseConstantOn.integral_eq H.f hH_pc H (fun _ _ => rfl)] at hle
  have h2 : F.integral ≤ G.integral + H.integral := by
    have hle := PiecewiseConstantFunction.integral_mono hF_pc (hG_pc.add hH_pc) (fun x hx => by
      have hsub := (abs_le.mp (h_ptwise x hx)).1
      change F.f x ≤ G.f x + H.f x
      linarith)
    rw [PiecewiseConstantFunction.integral_add hG_pc hH_pc] at hle
    rwa [PiecewiseConstantOn.integral_eq F.f hF_pc F (fun _ _ => rfl),
      PiecewiseConstantOn.integral_eq G.f hG_pc G (fun _ _ => rfl),
      PiecewiseConstantOn.integral_eq H.f hH_pc H (fun _ _ => rfl)] at hle
  rw [← hG_int, abs_le]
  constructor <;> linarith

/-- Helper: Construct a PiecewiseConstantFunction on `I` matching `subinterval` values of a uniform partition. -/
private noncomputable def TaggedPartition.pc_of_vals {I : BoundedInterval} {n : ℕ}
    (P : TaggedPartition I n) (hI : I = Icc I.a I.b) (hab : I.a < I.b) (val : Fin n → ℝ) :
    PiecewiseConstantFunction I where
  f := fun x => if h : ∃ i : Fin n, x ∈ (P.subinterval i).toSet then val h.choose else 0
  T := Finset.univ.image P.subinterval
  c := fun K => if h : ∃ i : Fin n, P.subinterval i = K.val then val h.choose else 0
  disjoint := by
    rw [Set.pairwiseDisjoint_iff]
    intro K₁ hK₁ K₂ hK₂ hne
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hK₁ hK₂
    obtain ⟨i₁, rfl⟩ := hK₁
    obtain ⟨i₂, rfl⟩ := hK₂
    by_cases hi : i₁ = i₂
    · rw [hi]
    · exfalso
      obtain ⟨x, hx₁, hx₂⟩ := hne
      exact Set.disjoint_left.mp (P.subinterval_pairwiseDisjoint (Set.mem_univ i₁) (Set.mem_univ i₂) hi) hx₁ hx₂
  cover := by
    rw [P.subinterval_cover hI hab]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨i, hxi⟩; exact ⟨P.subinterval i, ⟨i, rfl⟩, hxi⟩
    · rintro ⟨K, ⟨i, rfl⟩, hxi⟩; exact ⟨i, hxi⟩
  const := by
    intro K x hx
    have hK_mem := K.property
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hK_mem
    obtain ⟨i, hi⟩ := hK_mem
    have hx_i : x ∈ (P.subinterval i).toSet := by rwa [hi]
    have h1 : ∃ j : Fin n, x ∈ (P.subinterval j).toSet := ⟨i, hx_i⟩
    have h2 : ∃ j : Fin n, P.subinterval j = K.val := ⟨i, hi⟩
    have hc1 : h1.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (P.subinterval_pairwiseDisjoint (Set.mem_univ h1.choose) (Set.mem_univ i) hne)
        h1.choose_spec hx_i
    have hc2 : h2.choose = i := P.subinterval_injective (h2.choose_spec.trans hi.symm)
    change (if h : ∃ i : Fin n, x ∈ (P.subinterval i).toSet then val h.choose else 0) =
      if h : ∃ i : Fin n, P.subinterval i = K.val then val h.choose else 0
    rw [dite_eq_left h1, dite_eq_left h2, hc1, hc2]

private lemma TaggedPartition.pc_of_vals_integral {I : BoundedInterval} {n : ℕ}
    (P : TaggedPartition I n) (hI : I = Icc I.a I.b) (hab : I.a < I.b) (val : Fin n → ℝ) :
    (P.pc_of_vals hI hab val).integral = ∑ i : Fin n, val i * P.delta i := by
  unfold PiecewiseConstantFunction.integral TaggedPartition.pc_of_vals
  dsimp only
  rw [Finset.sum_coe_sort (Finset.univ.image P.subinterval)
    (fun K => (if h : ∃ i : Fin n, P.subinterval i = K then val h.choose else 0) * |K|ₗ)]
  rw [Finset.sum_image (fun i _ j _ hij => P.subinterval_injective hij)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ∃ j : Fin n, P.subinterval j = P.subinterval i := ⟨i, rfl⟩
  have hc2 : h2.choose = i := P.subinterval_injective h2.choose_spec
  change (if h : ∃ j : Fin n, P.subinterval j = P.subinterval i then val h.choose else 0) * |(P.subinterval i)|ₗ = _
  rw [dite_eq_left h2, hc2, P.subinterval_length]

/-- Exercise 1.1.22 (Riemann and Darboux integrability agree) -/
-- Riemann integrability is equivalent to Darboux integrability for bounded functions.
lemma RiemannIntegrableOn.iff_darbouxIntegrable {f:ℝ → ℝ} {I: BoundedInterval} (hbound: ∃ M, ∀ x ∈ I, |f x| ≤ M) : RiemannIntegrableOn f I ↔ DarbouxIntegrableOn f I := by
  -- [Exercise solution]
  obtain ⟨M, hM⟩ := hbound
  constructor
  · intro hf
    obtain ⟨hIcc, hne, R, hR⟩ := hf
    refine ⟨hIcc, hne, ⟨M, hM⟩, ?_⟩
    by_cases hab : I.a = I.b
    · have h_len : |I|ₗ = 0 := by unfold BoundedInterval.length; simp [hab]
      have h_low_eq : LowerDarbouxIntegral f I = 0 := by
        unfold LowerDarbouxIntegral
        have h_set : { R | ∃ g : PiecewiseConstantFunction I, g.integral = R ∧ ∀ x ∈ I.toSet, g.f x ≤ f x } = {0} := by
          ext r
          constructor
          · rintro ⟨g, rfl, _⟩
            exact PiecewiseConstantFunction.integral_eq_zero_of_length_zero h_len g
          · rintro rfl
            let g0 := PiecewiseConstantFunction.mkConst I (-|f I.a|)
            refine ⟨g0, PiecewiseConstantFunction.integral_eq_zero_of_length_zero h_len g0, fun x hx => ?_⟩
            rw [hIcc] at hx
            simp only [BoundedInterval.set_Icc, Set.mem_Icc] at hx
            have hxa : x = I.a := le_antisymm (by linarith [hx.1, hx.2, hab]) hx.1
            subst hxa
            simp only [g0, PiecewiseConstantFunction.mkConst]
            linarith [neg_abs_le (f I.a)]
        rw [h_set, csSup_singleton]
      have h_upp_eq : UpperDarbouxIntegral f I = 0 := by
        unfold UpperDarbouxIntegral
        have h_set : { R | ∃ h : PiecewiseConstantFunction I, h.integral = R ∧ ∀ x ∈ I.toSet, f x ≤ h.f x } = {0} := by
          ext r
          constructor
          · rintro ⟨h, rfl, _⟩
            exact PiecewiseConstantFunction.integral_eq_zero_of_length_zero h_len h
          · rintro rfl
            let h0 := PiecewiseConstantFunction.mkConst I |f I.a|
            refine ⟨h0, PiecewiseConstantFunction.integral_eq_zero_of_length_zero h_len h0, fun x hx => ?_⟩
            rw [hIcc] at hx
            simp only [BoundedInterval.set_Icc, Set.mem_Icc] at hx
            have hxa : x = I.a := le_antisymm (by linarith [hx.1, hx.2, hab]) hx.1
            subst hxa
            simp only [h0, PiecewiseConstantFunction.mkConst]
            exact le_abs_self (f I.a)
        rw [h_set, csInf_singleton]
      rw [h_low_eq, h_upp_eq]
    · have h_lt : I.a < I.b := lt_of_le_of_ne (BoundedInterval.nonempty_implies_le I hne) hab
      have h_width_pos : 0 < I.b - I.a := sub_pos.mpr h_lt
      have h_low_ge : ∀ ε > 0, R - 2 * ε ≤ LowerDarbouxIntegral f I := by
        intro ε hε
        rw [riemann_integral_eq_iff] at hR
        obtain ⟨δ, hδ_pos, hδ⟩ := hR ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt ((I.b - I.a) / δ)
        have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h => by
          rw [h] at hN; simp at hN; linarith [div_pos h_width_pos hδ_pos]
        let P₀ := TaggedPartition.uniform I N hN_pos hIcc h_lt
        have hP₀_norm : P₀.norm ≤ δ := by
          rw [TaggedPartition.uniform_norm]
          have h1 : (I.b - I.a) / δ < N := hN
          have h2 : I.b - I.a < N * δ := (div_lt_iff₀ hδ_pos).mp h1
          exact le_of_lt ((div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr (by linarith))
        let ε' := ε / (I.b - I.a)
        have hε' : 0 < ε' := div_pos hε h_width_pos
        let S_k (k : Fin N) := f '' Set.Icc (P₀.x k.castSucc) (P₀.x k.succ)
        have hS_ne (k : Fin N) : (S_k k).Nonempty :=
          ⟨f (P₀.x k.castSucc), P₀.x k.castSucc, ⟨le_rfl, le_of_lt (P₀.x_mono Fin.castSucc_lt_succ)⟩, rfl⟩
        have hS_bdd_below (k : Fin N) : BddBelow (S_k k) := by
          refine ⟨-M, ?_⟩
          rintro y ⟨x, hx, rfl⟩
          have hxI : x ∈ I.toSet := by
            rw [hIcc]
            simp only [BoundedInterval.set_Icc, Set.mem_Icc]
            have h0 : I.a ≤ P₀.x k.castSucc := by rw [← P₀.x_start]; exact P₀.x_mono.monotone (Fin.zero_le _)
            have h1 : P₀.x k.succ ≤ I.b := by rw [← P₀.x_end]; exact P₀.x_mono.monotone (Fin.le_last _)
            exact ⟨le_trans h0 hx.1, le_trans hx.2 h1⟩
          exact (abs_le.mp (hM x hxI)).1
        let m_k (k : Fin N) : ℝ := sInf (S_k k)
        have h_exists_tag (k : Fin N) : ∃ t ∈ Set.Icc (P₀.x k.castSucc) (P₀.x k.succ), f t < m_k k + ε' := by
          obtain ⟨y, hy, hy_lt⟩ := exists_lt_of_csInf_lt (hS_ne k) (lt_add_of_pos_right (m_k k) hε')
          obtain ⟨t, ht, rfl⟩ := hy
          exact ⟨t, ht, hy_lt⟩
        choose t ht_mem ht_lt using h_exists_tag
        let P_lo : TaggedPartition I N :=
          { x := P₀.x
            x_tag := t
            x_start := P₀.x_start
            x_end := P₀.x_end
            x_mono := P₀.x_mono
            x_tag_between := ht_mem }
        have hP_lo_norm : P_lo.norm ≤ δ := by
          change iSup P_lo.delta ≤ δ
          have hdeq : P_lo.delta = P₀.delta := rfl
          rw [hdeq]
          exact hP₀_norm
        have h_sum_close := (abs_le.mp (hδ N P_lo hP_lo_norm)).1
        let g_lo := P₀.pc_of_vals hIcc h_lt m_k
        have hg_le : ∀ x ∈ I.toSet, g_lo.f x ≤ f x := by
          intro x hx
          have hx_cov : x ∈ ⋃ k : Fin N, (P₀.subinterval k).toSet := by
            rw [← P₀.subinterval_cover hIcc h_lt]; exact hx
          obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx_cov
          have h1 : ∃ j : Fin N, x ∈ (P₀.subinterval j).toSet := ⟨k, hxk⟩
          have hc1 : h1.choose = k := by
            by_contra hne'
            exact Set.disjoint_left.mp (P₀.subinterval_pairwiseDisjoint (Set.mem_univ h1.choose) (Set.mem_univ k) hne')
              h1.choose_spec hxk
          have hval : g_lo.f x = m_k k := by
            change (if h : ∃ j : Fin N, x ∈ (P₀.subinterval j).toSet then m_k h.choose else 0) = m_k k
            rw [dite_eq_left h1, hc1]
          rw [hval]
          exact csInf_le (hS_bdd_below k) ⟨x, P₀.subinterval_subset_Icc k hxk, rfl⟩
        have hg_int : g_lo.integral = ∑ k : Fin N, m_k k * P₀.delta k :=
          P₀.pc_of_vals_integral hIcc h_lt m_k
        have h_riem_le : P_lo.RiemannSum f ≤ g_lo.integral + ε := by
          unfold TaggedPartition.RiemannSum
          rw [hg_int]
          have h_sum_delta : ∑ k : Fin N, P₀.delta k = I.b - I.a := by
            have hdelta_eq : ∀ k, P₀.delta k = (I.b - I.a) / N :=
              fun k => TaggedPartition.uniform_delta hN_pos hIcc h_lt k
            simp_rw [hdelta_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
            field_simp [hN_ne]
          calc ∑ k : Fin N, f (t k) * P_lo.delta k
              ≤ ∑ k : Fin N, (m_k k + ε') * P₀.delta k := by
                refine Finset.sum_le_sum fun k _ => ?_
                have hdelta_nn : 0 ≤ P₀.delta k := by
                  unfold TaggedPartition.delta
                  linarith [P₀.x_mono (Fin.castSucc_lt_succ : k.castSucc < k.succ)]
                exact mul_le_mul_of_nonneg_right (le_of_lt (ht_lt k)) hdelta_nn
            _ = ∑ k : Fin N, m_k k * P₀.delta k + ε' * ∑ k : Fin N, P₀.delta k := by
                simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = ∑ k : Fin N, m_k k * P₀.delta k + ε := by
                rw [h_sum_delta]
                dsimp [ε']
                have hne_w : I.b - I.a ≠ 0 := ne_of_gt h_width_pos
                field_simp [hne_w]
        have hg_mem : g_lo.integral ∈ { R | ∃ g : PiecewiseConstantFunction I, g.integral = R ∧ ∀ x ∈ I.toSet, g.f x ≤ f x } :=
          ⟨g_lo, rfl, hg_le⟩
        have hg_le_low : g_lo.integral ≤ LowerDarbouxIntegral f I :=
          le_csSup (LowerDarbouxIntegral.bddAbove M hM) hg_mem
        linarith
      have h_upp_le : ∀ ε > 0, UpperDarbouxIntegral f I ≤ R + 2 * ε := by
        intro ε hε
        rw [riemann_integral_eq_iff] at hR
        obtain ⟨δ, hδ_pos, hδ⟩ := hR ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt ((I.b - I.a) / δ)
        have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h => by
          rw [h] at hN; simp at hN; linarith [div_pos h_width_pos hδ_pos]
        let P₀ := TaggedPartition.uniform I N hN_pos hIcc h_lt
        have hP₀_norm : P₀.norm ≤ δ := by
          rw [TaggedPartition.uniform_norm]
          have h1 : (I.b - I.a) / δ < N := hN
          have h2 : I.b - I.a < N * δ := (div_lt_iff₀ hδ_pos).mp h1
          exact le_of_lt ((div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr (by linarith))
        let ε' := ε / (I.b - I.a)
        have hε' : 0 < ε' := div_pos hε h_width_pos
        let S_k (k : Fin N) := f '' Set.Icc (P₀.x k.castSucc) (P₀.x k.succ)
        have hS_ne (k : Fin N) : (S_k k).Nonempty :=
          ⟨f (P₀.x k.castSucc), P₀.x k.castSucc, ⟨le_rfl, le_of_lt (P₀.x_mono Fin.castSucc_lt_succ)⟩, rfl⟩
        have hS_bdd_above (k : Fin N) : BddAbove (S_k k) := by
          refine ⟨M, ?_⟩
          rintro y ⟨x, hx, rfl⟩
          have hxI : x ∈ I.toSet := by
            rw [hIcc]
            simp only [BoundedInterval.set_Icc, Set.mem_Icc]
            have h0 : I.a ≤ P₀.x k.castSucc := by rw [← P₀.x_start]; exact P₀.x_mono.monotone (Fin.zero_le _)
            have h1 : P₀.x k.succ ≤ I.b := by rw [← P₀.x_end]; exact P₀.x_mono.monotone (Fin.le_last _)
            exact ⟨le_trans h0 hx.1, le_trans hx.2 h1⟩
          exact (abs_le.mp (hM x hxI)).2
        let M_k (k : Fin N) : ℝ := sSup (S_k k)
        have h_exists_tag (k : Fin N) : ∃ t ∈ Set.Icc (P₀.x k.castSucc) (P₀.x k.succ), M_k k - ε' < f t := by
          obtain ⟨y, hy, hy_gt⟩ := exists_lt_of_lt_csSup (hS_ne k) (sub_lt_self (M_k k) hε')
          obtain ⟨t, ht, rfl⟩ := hy
          exact ⟨t, ht, hy_gt⟩
        choose t ht_mem ht_gt using h_exists_tag
        let P_hi : TaggedPartition I N :=
          { x := P₀.x
            x_tag := t
            x_start := P₀.x_start
            x_end := P₀.x_end
            x_mono := P₀.x_mono
            x_tag_between := ht_mem }
        have hP_hi_norm : P_hi.norm ≤ δ := by
          change iSup P_hi.delta ≤ δ
          have hdeq : P_hi.delta = P₀.delta := rfl
          rw [hdeq]
          exact hP₀_norm
        have h_sum_close := (abs_le.mp (hδ N P_hi hP_hi_norm)).2
        let h_hi := P₀.pc_of_vals hIcc h_lt M_k
        have hh_ge : ∀ x ∈ I.toSet, f x ≤ h_hi.f x := by
          intro x hx
          have hx_cov : x ∈ ⋃ k : Fin N, (P₀.subinterval k).toSet := by
            rw [← P₀.subinterval_cover hIcc h_lt]; exact hx
          obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx_cov
          have h1 : ∃ j : Fin N, x ∈ (P₀.subinterval j).toSet := ⟨k, hxk⟩
          have hc1 : h1.choose = k := by
            by_contra hne'
            exact Set.disjoint_left.mp (P₀.subinterval_pairwiseDisjoint (Set.mem_univ h1.choose) (Set.mem_univ k) hne')
              h1.choose_spec hxk
          have hval : h_hi.f x = M_k k := by
            change (if h : ∃ j : Fin N, x ∈ (P₀.subinterval j).toSet then M_k h.choose else 0) = M_k k
            rw [dite_eq_left h1, hc1]
          rw [hval]
          exact le_csSup (hS_bdd_above k) ⟨x, P₀.subinterval_subset_Icc k hxk, rfl⟩
        have hh_int : h_hi.integral = ∑ k : Fin N, M_k k * P₀.delta k :=
          P₀.pc_of_vals_integral hIcc h_lt M_k
        have h_le_riem : h_hi.integral - ε ≤ P_hi.RiemannSum f := by
          unfold TaggedPartition.RiemannSum
          rw [hh_int]
          have h_sum_delta : ∑ k : Fin N, P₀.delta k = I.b - I.a := by
            have hdelta_eq : ∀ k, P₀.delta k = (I.b - I.a) / N :=
              fun k => TaggedPartition.uniform_delta hN_pos hIcc h_lt k
            simp_rw [hdelta_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
            field_simp [hN_ne]
          calc ∑ k : Fin N, M_k k * P₀.delta k - ε
              = ∑ k : Fin N, M_k k * P₀.delta k - ε' * ∑ k : Fin N, P₀.delta k := by
                rw [h_sum_delta]
                dsimp [ε']
                have hne_w : I.b - I.a ≠ 0 := ne_of_gt h_width_pos
                field_simp [hne_w]
            _ = ∑ k : Fin N, (M_k k - ε') * P₀.delta k := by
                simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
            _ ≤ ∑ k : Fin N, f (t k) * P_hi.delta k := by
                refine Finset.sum_le_sum fun k _ => ?_
                have hdelta_nn : 0 ≤ P₀.delta k := by
                  unfold TaggedPartition.delta
                  linarith [P₀.x_mono (Fin.castSucc_lt_succ : k.castSucc < k.succ)]
                exact mul_le_mul_of_nonneg_right (le_of_lt (ht_gt k)) hdelta_nn
        have hh_mem : h_hi.integral ∈ { R | ∃ h : PiecewiseConstantFunction I, h.integral = R ∧ ∀ x ∈ I.toSet, f x ≤ h.f x } :=
          ⟨h_hi, rfl, hh_ge⟩
        have hh_ge_upp : UpperDarbouxIntegral f I ≤ h_hi.integral :=
          csInf_le (UpperDarbouxIntegral.bddBelow M hM) hh_mem
        linarith
      have hR_le_low : R ≤ LowerDarbouxIntegral f I := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        linarith [h_low_ge (ε / 2) (half_pos hε)]
      have hupp_le_R : UpperDarbouxIntegral f I ≤ R := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        linarith [h_upp_le (ε / 2) (half_pos hε)]
      exact le_antisymm (lower_darboux_le_upper_darboux ⟨M, hM⟩) (le_trans hupp_le_R hR_le_low)
  · intro hd
    obtain ⟨hIcc, hne, _, h_darboux⟩ := hd
    by_cases hab : I.a = I.b
    · have hI_aa : I = Icc I.a I.a := by rw [← hab] at hIcc; exact hIcc
      exact (RiemannIntegrable.of_zero_length f hI_aa).1
    · have h_lt : I.a < I.b := lt_of_le_of_ne (BoundedInterval.nonempty_implies_le I hne) hab
      refine ⟨hIcc, hne, LowerDarbouxIntegral f I, ?_⟩
      rw [riemann_integral_eq_iff]
      intro ε hε
      set R := LowerDarbouxIntegral f I
      have h_low_ne : ({ r | ∃ g : PiecewiseConstantFunction I, g.integral = r ∧ ∀ x ∈ I.toSet, g.f x ≤ f x } : Set ℝ).Nonempty := by
        let g0 := PiecewiseConstantFunction.mkConst I (-M)
        refine ⟨g0.integral, g0, rfl, fun x hx => ?_⟩
        simp only [g0, PiecewiseConstantFunction.mkConst]
        exact (abs_le.mp (hM x hx)).1
      have h_upp_ne : ({ r | ∃ h : PiecewiseConstantFunction I, h.integral = r ∧ ∀ x ∈ I.toSet, f x ≤ h.f x } : Set ℝ).Nonempty := by
        let h0 := PiecewiseConstantFunction.mkConst I M
        refine ⟨h0.integral, h0, rfl, fun x hx => ?_⟩
        simp only [h0, PiecewiseConstantFunction.mkConst]
        exact (abs_le.mp (hM x hx)).2
      obtain ⟨g, hgg, hr_lo⟩ := exists_lt_of_lt_csSup h_low_ne (sub_lt_self R (half_pos hε))
      obtain ⟨g, rfl, hg_le⟩ := hgg
      obtain ⟨h, hhh, hr_hi⟩ := exists_lt_of_csInf_lt h_upp_ne (by
        change UpperDarbouxIntegral f I < R + ε / 2
        rw [← h_darboux]; exact lt_add_of_pos_right R (half_pos hε))
      obtain ⟨h, rfl, hh_ge⟩ := hhh
      obtain ⟨Cg, hCg_nn, hCg⟩ := PiecewiseConstantFunction.riemannSum_sub_integral_le hIcc h_lt g
      obtain ⟨Ch, hCh_nn, hCh⟩ := PiecewiseConstantFunction.riemannSum_sub_integral_le hIcc h_lt h
      let δ := (ε / 2) / (Cg + Ch + 1)
      have hden_pos : 0 < Cg + Ch + 1 := by linarith
      have hδ_pos : 0 < δ := div_pos (half_pos hε) hden_pos
      refine ⟨δ, hδ_pos, fun n P hP_norm => ?_⟩
      have h_tag_in_I : ∀ i : Fin n, P.x_tag i ∈ I.toSet := by
        intro i
        have h_mem : P.x_tag i ∈ (Icc I.a I.b).toSet := by
          simp only [BoundedInterval.set_Icc, Set.mem_Icc]
          have h0 : I.a ≤ P.x i.castSucc := by rw [← P.x_start]; exact P.x_mono.monotone (Fin.zero_le _)
          have h1 : P.x i.succ ≤ I.b := by rw [← P.x_end]; exact P.x_mono.monotone (Fin.le_last _)
          exact ⟨le_trans h0 (P.x_tag_between i).1, le_trans (P.x_tag_between i).2 h1⟩
        rwa [← hIcc] at h_mem
      have h_delta_nn : ∀ i : Fin n, 0 ≤ P.delta i := by
        intro i
        unfold TaggedPartition.delta
        linarith [P.x_mono (Fin.castSucc_lt_succ : i.castSucc < i.succ)]
      have h_sum_lo : P.RiemannSum g.f ≤ P.RiemannSum f :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hg_le _ (h_tag_in_I i)) (h_delta_nn i)
      have h_sum_hi : P.RiemannSum f ≤ P.RiemannSum h.f :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hh_ge _ (h_tag_in_I i)) (h_delta_nn i)
      have hP_norm_nn : 0 ≤ P.norm := by
        by_cases hn0 : n = 0
        · subst hn0; exfalso
          have : (0 : Fin 1) = Fin.last 0 := rfl
          have h0 := congrArg P.x this
          rw [P.x_start, P.x_end] at h0
          linarith
        · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
          have h_bdd : BddAbove (Set.range P.delta) := Set.Finite.bddAbove (Set.finite_range P.delta)
          exact le_trans (h_delta_nn i0) (le_ciSup h_bdd i0)
      have hCg_bound : Cg * P.norm ≤ ε / 2 := by
        calc Cg * P.norm ≤ (Cg + Ch + 1) * δ := by
              apply mul_le_mul (by linarith) hP_norm hP_norm_nn (by linarith)
          _ = ε / 2 := by dsimp [δ]; field_simp [ne_of_gt hden_pos]
      have hCh_bound : Ch * P.norm ≤ ε / 2 := by
        calc Ch * P.norm ≤ (Cg + Ch + 1) * δ := by
              apply mul_le_mul (by linarith) hP_norm hP_norm_nn (by linarith)
          _ = ε / 2 := by dsimp [δ]; field_simp [ne_of_gt hden_pos]
      have hg_err := abs_le.mp (hCg n P)
      have hh_err := abs_le.mp (hCh n P)
      change R - ε / 2 < g.integral at hr_lo
      change h.integral < R + ε / 2 at hr_hi
      rw [abs_le]
      constructor <;> linarith

/-- Exercise 1.1.22 (the two integrals agree) -/
-- For Riemann integrable functions, the Riemann integral equals the Darboux integral.
lemma riemann_integral_eq_darboux_integral {f:ℝ → ℝ} {I: BoundedInterval} (hf: RiemannIntegrableOn f I) : riemannIntegral f I = darbouxIntegral f I := by
  -- [Exercise solution]
  obtain ⟨M, hM⟩ := RiemannIntegrable.bounded hf
  obtain ⟨hIcc, hne, R, hR⟩ := hf
  have hRI := riemann_integral_of_integrable ⟨hIcc, hne, R, hR⟩
  have hd : DarbouxIntegrableOn f I := (RiemannIntegrableOn.iff_darbouxIntegrable ⟨M, hM⟩).mp ⟨hIcc, hne, R, hR⟩
  obtain ⟨_, _, _, h_darboux⟩ := hd
  by_cases hab : I.a = I.b
  · have h_len : |I|ₗ = 0 := by unfold BoundedInterval.length; simp [hab]
    have hRI_zero : riemannIntegral f I = 0 := riemann_integral_eq_zero_of_zero_length hab h_len hRI
    have h_low_zero : LowerDarbouxIntegral f I = 0 := by
      unfold LowerDarbouxIntegral
      have h_set : { r | ∃ g : PiecewiseConstantFunction I, g.integral = r ∧ ∀ x ∈ I.toSet, g.f x ≤ f x } = {0} := by
        ext r
        constructor
        · rintro ⟨g, rfl, _⟩
          exact PiecewiseConstantFunction.integral_eq_zero_of_length_zero h_len g
        · rintro rfl
          let g0 := PiecewiseConstantFunction.mkConst I (-|f I.a|)
          refine ⟨g0, PiecewiseConstantFunction.integral_eq_zero_of_length_zero h_len g0, fun x hx => ?_⟩
          rw [hIcc] at hx
          simp only [BoundedInterval.set_Icc, Set.mem_Icc] at hx
          have hxa : x = I.a := le_antisymm (by linarith [hx.1, hx.2, hab]) hx.1
          subst hxa
          simp only [g0, PiecewiseConstantFunction.mkConst]
          linarith [neg_abs_le (f I.a)]
      rw [h_set, csSup_singleton]
    rw [hRI_zero, darbouxIntegral, h_low_zero]
  · have h_lt : I.a < I.b := lt_of_le_of_ne (BoundedInterval.nonempty_implies_le I hne) hab
    have h_width_pos : 0 < I.b - I.a := sub_pos.mpr h_lt
    unfold darbouxIntegral
    apply le_antisymm
    · -- riemannIntegral f I ≤ LowerDarbouxIntegral f I
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hε2 : 0 < ε / 2 := half_pos hε
      rw [riemann_integral_eq_iff] at hRI
      obtain ⟨δ, hδ_pos, hδ⟩ := hRI (ε / 2) hε2
      obtain ⟨N, hN⟩ := exists_nat_gt ((I.b - I.a) / δ)
      have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h => by
        rw [h] at hN; simp at hN; linarith [div_pos h_width_pos hδ_pos]
      let P₀ := TaggedPartition.uniform I N hN_pos hIcc h_lt
      have hP₀_norm : P₀.norm ≤ δ := by
        rw [TaggedPartition.uniform_norm]
        have h1 : (I.b - I.a) / δ < N := hN
        have h2 : I.b - I.a < N * δ := (div_lt_iff₀ hδ_pos).mp h1
        exact le_of_lt ((div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr (by linarith))
      let ε' := (ε / 2) / (I.b - I.a)
      have hε' : 0 < ε' := div_pos hε2 h_width_pos
      let S_k (k : Fin N) := f '' Set.Icc (P₀.x k.castSucc) (P₀.x k.succ)
      have hS_ne (k : Fin N) : (S_k k).Nonempty :=
        ⟨f (P₀.x k.castSucc), P₀.x k.castSucc, ⟨le_rfl, le_of_lt (P₀.x_mono Fin.castSucc_lt_succ)⟩, rfl⟩
      have hS_bdd_below (k : Fin N) : BddBelow (S_k k) := by
        refine ⟨-M, ?_⟩
        rintro y ⟨x, hx, rfl⟩
        have hxI : x ∈ I.toSet := by
          rw [hIcc]
          simp only [BoundedInterval.set_Icc, Set.mem_Icc]
          have h0 : I.a ≤ P₀.x k.castSucc := by rw [← P₀.x_start]; exact P₀.x_mono.monotone (Fin.zero_le _)
          have h1 : P₀.x k.succ ≤ I.b := by rw [← P₀.x_end]; exact P₀.x_mono.monotone (Fin.le_last _)
          exact ⟨le_trans h0 hx.1, le_trans hx.2 h1⟩
        exact (abs_le.mp (hM x hxI)).1
      let m_k (k : Fin N) : ℝ := sInf (S_k k)
      have h_exists_tag (k : Fin N) : ∃ t ∈ Set.Icc (P₀.x k.castSucc) (P₀.x k.succ), f t < m_k k + ε' := by
        obtain ⟨y, hy, hy_lt⟩ := exists_lt_of_csInf_lt (hS_ne k) (lt_add_of_pos_right (m_k k) hε')
        obtain ⟨t, ht, rfl⟩ := hy
        exact ⟨t, ht, hy_lt⟩
      choose t ht_mem ht_lt using h_exists_tag
      let P_lo : TaggedPartition I N :=
        { x := P₀.x, x_tag := t, x_start := P₀.x_start, x_end := P₀.x_end,
          x_mono := P₀.x_mono, x_tag_between := ht_mem }
      have hP_lo_norm : P_lo.norm ≤ δ := by
        change iSup P_lo.delta ≤ δ
        have hdeq : P_lo.delta = P₀.delta := rfl
        rw [hdeq]; exact hP₀_norm
      have h_sum_close := (abs_le.mp (hδ N P_lo hP_lo_norm)).1
      let g_lo := P₀.pc_of_vals hIcc h_lt m_k
      have hg_le : ∀ x ∈ I.toSet, g_lo.f x ≤ f x := by
        intro x hx
        have hx_cov : x ∈ ⋃ k : Fin N, (P₀.subinterval k).toSet := by
          rw [← P₀.subinterval_cover hIcc h_lt]; exact hx
        obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx_cov
        have h1 : ∃ j : Fin N, x ∈ (P₀.subinterval j).toSet := ⟨k, hxk⟩
        have hc1 : h1.choose = k := by
          by_contra hne'
          exact Set.disjoint_left.mp (P₀.subinterval_pairwiseDisjoint (Set.mem_univ h1.choose) (Set.mem_univ k) hne')
            h1.choose_spec hxk
        have hval : g_lo.f x = m_k k := by
          change (if h : ∃ j : Fin N, x ∈ (P₀.subinterval j).toSet then m_k h.choose else 0) = m_k k
          rw [dite_eq_left h1, hc1]
        rw [hval]
        exact csInf_le (hS_bdd_below k) ⟨x, P₀.subinterval_subset_Icc k hxk, rfl⟩
      have h_sum_delta : ∑ k : Fin N, P₀.delta k = I.b - I.a := by
        have hdelta_eq : ∀ k, P₀.delta k = (I.b - I.a) / N :=
          fun k => TaggedPartition.uniform_delta hN_pos hIcc h_lt k
        simp_rw [hdelta_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
        field_simp [hN_ne]
      have h_riem_le : P_lo.RiemannSum f ≤ g_lo.integral + ε / 2 := by
        unfold TaggedPartition.RiemannSum
        rw [P₀.pc_of_vals_integral hIcc h_lt m_k]
        calc ∑ k : Fin N, f (t k) * P_lo.delta k
            ≤ ∑ k : Fin N, (m_k k + ε') * P₀.delta k := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hdelta_nn : 0 ≤ P₀.delta k := by
                unfold TaggedPartition.delta
                linarith [P₀.x_mono (Fin.castSucc_lt_succ : k.castSucc < k.succ)]
              exact mul_le_mul_of_nonneg_right (le_of_lt (ht_lt k)) hdelta_nn
          _ = ∑ k : Fin N, m_k k * P₀.delta k + ε' * ∑ k : Fin N, P₀.delta k := by
              simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = ∑ k : Fin N, m_k k * P₀.delta k + ε / 2 := by
              rw [h_sum_delta]; dsimp [ε']; field_simp [ne_of_gt h_width_pos]
      have hg_le_low : g_lo.integral ≤ LowerDarbouxIntegral f I :=
        le_csSup (LowerDarbouxIntegral.bddAbove M hM) ⟨g_lo, rfl, hg_le⟩
      linarith
    · -- LowerDarbouxIntegral f I ≤ riemannIntegral f I
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h_low_ne : ({ r | ∃ g : PiecewiseConstantFunction I, g.integral = r ∧ ∀ x ∈ I.toSet, g.f x ≤ f x } : Set ℝ).Nonempty := by
        let g0 := PiecewiseConstantFunction.mkConst I (-M)
        refine ⟨g0.integral, g0, rfl, fun x hx => ?_⟩
        simp only [g0, PiecewiseConstantFunction.mkConst]
        exact (abs_le.mp (hM x hx)).1
      obtain ⟨r_lo, ⟨g, rfl, hg_le⟩, hr_lo⟩ := exists_lt_of_lt_csSup h_low_ne (sub_lt_self (LowerDarbouxIntegral f I) (half_pos hε))
      obtain ⟨Cg, _, hCg⟩ := PiecewiseConstantFunction.riemannSum_sub_integral_le hIcc h_lt g
      rw [riemann_integral_eq_iff] at hRI
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hRI (ε / 4) (by positivity)
      let δ := min δ₁ ((ε / 4) / (Cg + 1))
      have hδ_pos : 0 < δ := lt_min hδ₁_pos (div_pos (by positivity) (by linarith))
      obtain ⟨N, P, hP_norm⟩ := TaggedPartition.exists_norm_le I hIcc h_lt δ hδ_pos
      have h_tag_in_I : ∀ i : Fin N, P.x_tag i ∈ I.toSet := by
        intro i
        have h_mem : P.x_tag i ∈ (Icc I.a I.b).toSet := by
          simp only [BoundedInterval.set_Icc, Set.mem_Icc]
          exact ⟨le_trans (by rw [← P.x_start]; exact P.x_mono.monotone (Fin.zero_le _)) (P.x_tag_between i).1,
                 le_trans (P.x_tag_between i).2 (by rw [← P.x_end]; exact P.x_mono.monotone (Fin.le_last _))⟩
        rwa [← hIcc] at h_mem
      have h_delta_nn : ∀ i : Fin N, 0 ≤ P.delta i := fun i => by
        unfold TaggedPartition.delta
        linarith [P.x_mono (Fin.castSucc_lt_succ : i.castSucc < i.succ)]
      have h_sum_lo : P.RiemannSum g.f ≤ P.RiemannSum f :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hg_le _ (h_tag_in_I i)) (h_delta_nn i)
      have hP_norm_nn : 0 ≤ P.norm := by
        by_cases hn0 : N = 0
        · subst hn0; exfalso
          have h0 : P.x 0 = P.x (Fin.last 0) := congrArg P.x (rfl : (0 : Fin 1) = Fin.last 0)
          rw [P.x_start, P.x_end] at h0; linarith
        · let i0 : Fin N := ⟨0, Nat.pos_of_ne_zero hn0⟩
          exact le_trans (h_delta_nn i0) (le_ciSup (Set.Finite.bddAbove (Set.finite_range P.delta)) i0)
      have hCg_bound : Cg * P.norm ≤ ε / 4 := by
        calc Cg * P.norm ≤ (Cg + 1) * ((ε / 4) / (Cg + 1)) :=
              mul_le_mul (by linarith) (le_trans hP_norm (min_le_right _ _)) hP_norm_nn (by linarith)
          _ = ε / 4 := by field_simp [ne_of_gt (by linarith : (0 : ℝ) < Cg + 1)]
      have hg_err := (abs_le.mp (hCg N P)).1
      have hRI_err := (abs_le.mp (hδ₁ N P (le_trans hP_norm (min_le_left _ _)))).2
      change LowerDarbouxIntegral f I - ε / 2 < g.integral at hr_lo
      linarith

/-- Helper: On a closed interval `I = Icc I.a I.b` with `I.a < I.b`, a continuous function admits
    piecewise constant lower and upper approximations whose integrals differ by at most `ε`. -/
private lemma exists_pc_bounds_of_continuousOn_Icc {I : BoundedInterval} (hI : I = Icc I.a I.b)
    (hab : I.a < I.b) {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Icc I.a I.b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g h : PiecewiseConstantFunction I),
      (∀ x ∈ I.toSet, g.f x ≤ f x ∧ f x ≤ h.f x) ∧ h.integral - g.integral ≤ ε := by
  have huc : UniformContinuousOn f (Set.Icc I.a I.b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  let ε' := ε / (2 * (I.b - I.a))
  have hwidth : 0 < I.b - I.a := sub_pos.mpr hab
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε' hε'
  obtain ⟨N, hN⟩ := exists_nat_gt ((I.b - I.a) / δ)
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h => by
    rw [h] at hN; simp at hN; linarith [div_pos hwidth hδ_pos]
  let P := TaggedPartition.uniform I N hN_pos hI hab
  have hP_norm_lt : P.norm < δ := by
    rw [TaggedPartition.uniform_norm]
    have h1 : (I.b - I.a) / δ < N := hN
    have h2 : I.b - I.a < N * δ := (div_lt_iff₀ hδ_pos).mp h1
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr (by linarith)
  let g := P.pc_of_vals hI hab (fun i => f (P.x_tag i) - ε')
  let h := P.pc_of_vals hI hab (fun i => f (P.x_tag i) + ε')
  refine ⟨g, h, fun x hx => ?_, ?_⟩
  · have hx_cov : x ∈ ⋃ i : Fin N, (P.subinterval i).toSet := by
      rw [← P.subinterval_cover hI hab]; exact hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_cov
    have h1 : ∃ j : Fin N, x ∈ (P.subinterval j).toSet := ⟨i, hxi⟩
    have hc1 : h1.choose = i := by
      by_contra hne'
      exact Set.disjoint_left.mp (P.subinterval_pairwiseDisjoint (Set.mem_univ h1.choose) (Set.mem_univ i) hne')
        h1.choose_spec hxi
    have hg_val : g.f x = f (P.x_tag i) - ε' := by
      change (if h : ∃ j : Fin N, x ∈ (P.subinterval j).toSet then f (P.x_tag h.choose) - ε' else 0) = _
      rw [dite_eq_left h1, hc1]
    have hh_val : h.f x = f (P.x_tag i) + ε' := by
      change (if h : ∃ j : Fin N, x ∈ (P.subinterval j).toSet then f (P.x_tag h.choose) + ε' else 0) = _
      rw [dite_eq_left h1, hc1]
    have hx_sub := P.subinterval_subset_Icc i hxi
    have h_tag_in_I : P.x_tag i ∈ Set.Icc I.a I.b := by
      have h0 : I.a ≤ P.x i.castSucc := by rw [← P.x_start]; exact P.x_mono.monotone (Fin.zero_le _)
      have h1' : P.x i.succ ≤ I.b := by rw [← P.x_end]; exact P.x_mono.monotone (Fin.le_last _)
      exact ⟨le_trans h0 (P.x_tag_between i).1, le_trans (P.x_tag_between i).2 h1'⟩
    have h_dist_lt : dist x (P.x_tag i) < δ := by
      rw [Real.dist_eq, abs_lt]
      have h_le_delta : P.delta i ≤ P.norm := le_ciSup (Set.Finite.bddAbove (Set.finite_range P.delta)) i
      have h_delta_lt : P.delta i < δ := lt_of_le_of_lt h_le_delta hP_norm_lt
      have h_tag_bw := P.x_tag_between i
      have h_delta_eq : P.delta i = P.x i.succ - P.x i.castSucc := rfl
      constructor <;> linarith [hx_sub.1, hx_sub.2, h_tag_bw.1, h_tag_bw.2]
    have hx_Icc : x ∈ Set.Icc I.a I.b := by
      have hx' := hx
      rw [hI] at hx'
      exact hx'
    have h_f_dist := hδ x hx_Icc (P.x_tag i) h_tag_in_I h_dist_lt
    rw [Real.dist_eq, abs_lt] at h_f_dist
    rw [hg_val, hh_val]
    constructor <;> linarith [h_f_dist.1, h_f_dist.2]
  · rw [P.pc_of_vals_integral hI hab, P.pc_of_vals_integral hI hab, ← Finset.sum_sub_distrib]
    have h_sum_delta : ∑ i : Fin N, P.delta i = I.b - I.a := by
      have hdelta_eq : ∀ i, P.delta i = (I.b - I.a) / N :=
        fun i => TaggedPartition.uniform_delta hN_pos hI hab i
      simp_rw [hdelta_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
      field_simp [hN_ne]
    calc ∑ i : Fin N, ((f (P.x_tag i) + ε') * P.delta i - (f (P.x_tag i) - ε') * P.delta i)
        = ∑ i : Fin N, (2 * ε') * P.delta i := by refine Finset.sum_congr rfl fun i _ => by ring
      _ = (2 * ε') * ∑ i : Fin N, P.delta i := by rw [← Finset.mul_sum]
      _ = (2 * ε') * (I.b - I.a) := by rw [h_sum_delta]
      _ = ε := by dsimp [ε']; field_simp [ne_of_gt hwidth]
      _ ≤ ε := le_rfl

/-- Exercise 1.1.23 -/
-- Any function continuous on a nonempty closed interval is Riemann integrable.
lemma RiemannIntegrableOn.continuous {f:ℝ → ℝ} {I: BoundedInterval} (hI: I = Icc I.a I.b)
    (hnonempty : I.toSet.Nonempty) (hcont: ContinuousOn f I.toSet) : RiemannIntegrableOn f I := by
  -- [Exercise solution]
  by_cases hab : I.a = I.b
  · have hI_aa : I = Icc I.a I.a := by rw [← hab] at hI; exact hI
    exact (RiemannIntegrable.of_zero_length f hI_aa).1
  · have h_lt : I.a < I.b := lt_of_le_of_ne (BoundedInterval.nonempty_implies_le I hnonempty) hab
    have hI_set : I.toSet = Set.Icc I.a I.b := by
      have := congrArg BoundedInterval.toSet hI
      simpa using this
    have hcont' : ContinuousOn f (Set.Icc I.a I.b) := by rwa [← hI_set]
    have h_bdd_above : BddAbove (f '' I.toSet) := by
      rw [hI_set]; exact isCompact_Icc.bddAbove_image hcont'
    have h_bdd_below : BddBelow (f '' I.toSet) := by
      rw [hI_set]; exact isCompact_Icc.bddBelow_image hcont'
    have hbound : ∃ M, ∀ x ∈ I, |f x| ≤ M := by
      obtain ⟨U, hU⟩ := h_bdd_above
      obtain ⟨L, hL⟩ := h_bdd_below
      refine ⟨max |U| |L|, fun x hx => ?_⟩
      have hfx_le : f x ≤ U := hU ⟨x, hx, rfl⟩
      have hL_le : L ≤ f x := hL ⟨x, hx, rfl⟩
      rw [abs_le]
      constructor
      · linarith [neg_abs_le L, le_max_right |U| |L|]
      · linarith [le_abs_self U, le_max_left |U| |L|]
    rw [RiemannIntegrableOn.iff_darbouxIntegrable hbound]
    refine ⟨hI, hnonempty, hbound, le_antisymm (lower_darboux_le_upper_darboux hbound) ?_⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨g, h, hgh, hint⟩ := exists_pc_bounds_of_continuousOn_Icc hI h_lt hcont' hε
    have hg_mem : g.integral ≤ LowerDarbouxIntegral f I :=
      le_csSup (LowerDarbouxIntegral.bddAbove hbound.choose hbound.choose_spec) ⟨g, rfl, fun x hx => (hgh x hx).1⟩
    have hh_mem : UpperDarbouxIntegral f I ≤ h.integral :=
      csInf_le (UpperDarbouxIntegral.bddBelow hbound.choose hbound.choose_spec) ⟨h, rfl, fun x hx => (hgh x hx).2⟩
    linarith

/-- Helper: Transport a PiecewiseConstantFunction along an interval equality. -/
private def PiecewiseConstantFunction.castInterval {I₁ I₂ : BoundedInterval} (h : I₁ = I₂)
    (F : PiecewiseConstantFunction I₁) : PiecewiseConstantFunction I₂ :=
  h ▸ F

@[simp]
private lemma PiecewiseConstantFunction.castInterval_f {I₁ I₂ : BoundedInterval} (h : I₁ = I₂)
    (F : PiecewiseConstantFunction I₁) : (F.castInterval h).f = F.f := by
  subst h; rfl

@[simp]
private lemma PiecewiseConstantFunction.castInterval_integral {I₁ I₂ : BoundedInterval} (h : I₁ = I₂)
    (F : PiecewiseConstantFunction I₁) : (F.castInterval h).integral = F.integral := by
  subst h; rfl

/-- Helper: Glue PiecewiseConstantFunctions on a pairwise disjoint cover `T` of `I` into a single PiecewiseConstantFunction on `I`. -/
private noncomputable def PiecewiseConstantFunction.glue {I : BoundedInterval}
    (T : Finset BoundedInterval)
    (hdisj : (T : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet)
    (hcover : I.toSet = ⋃ J ∈ T, J.toSet)
    (G_sub : (J : T) → PiecewiseConstantFunction J.val) :
    PiecewiseConstantFunction I :=
  let T_J (J : T) : Finset BoundedInterval := (G_sub J).T.filter (fun K => K.toSet.Nonempty)
  let T_all : Finset BoundedInterval := T.attach.biUnion T_J
  have hT_all_disj : (T_all : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet := by
    rw [Set.pairwiseDisjoint_iff]
    intro K₁ hK₁ K₂ hK₂ hne
    simp only [Finset.mem_coe, T_all, Finset.mem_biUnion, Finset.mem_attach, true_and,
      T_J, Finset.mem_filter] at hK₁ hK₂
    obtain ⟨J₁, hK₁_mem, _⟩ := hK₁
    obtain ⟨J₂, hK₂_mem, _⟩ := hK₂
    obtain ⟨x, hx₁, hx₂⟩ := hne
    have hJ_eq : J₁ = J₂ := by
      have hxJ₁ : x ∈ J₁.val.toSet := by rw [(G_sub J₁).cover]; exact Set.mem_biUnion hK₁_mem hx₁
      have hxJ₂ : x ∈ J₂.val.toSet := by rw [(G_sub J₂).cover]; exact Set.mem_biUnion hK₂_mem hx₂
      exact Subtype.ext ((Set.pairwiseDisjoint_iff.mp hdisj) J₁.property J₂.property ⟨x, hxJ₁, hxJ₂⟩)
    subst hJ_eq
    exact (Set.pairwiseDisjoint_iff.mp (G_sub J₁).disjoint) hK₁_mem hK₂_mem ⟨x, hx₁, hx₂⟩
  let g_f : ℝ → ℝ := fun x => if h : ∃ J : T, x ∈ J.val.toSet then (G_sub h.choose).f x else 0
  let g_c (K : BoundedInterval) : ℝ :=
    if h : ∃ J : T, K ∈ T_J J then (G_sub h.choose).f K.pick else 0
  { f := g_f
    T := T_all
    c := fun K => g_c K.val
    disjoint := hT_all_disj
    cover := by
      rw [hcover]
      ext x
      simp only [Set.mem_iUnion, exists_prop, T_all, Finset.mem_biUnion, Finset.mem_attach,
        true_and, T_J, Finset.mem_filter]
      constructor
      · rintro ⟨J, hJ, hxJ⟩
        rw [(G_sub ⟨J, hJ⟩).cover] at hxJ
        simp only [Set.mem_iUnion, exists_prop] at hxJ
        obtain ⟨K, hK, hxK⟩ := hxJ
        exact ⟨K, ⟨⟨J, hJ⟩, hK, ⟨x, hxK⟩⟩, hxK⟩
      · rintro ⟨K, ⟨J, hK, _⟩, hxK⟩
        refine ⟨J.val, J.property, ?_⟩
        rw [(G_sub J).cover]
        exact Set.mem_biUnion hK hxK
    const := by
      intro K x hx
      have hK_mem := K.property
      simp only [T_all, Finset.mem_biUnion, Finset.mem_attach, true_and] at hK_mem
      obtain ⟨J, hKJ⟩ := hK_mem
      have hKJ' := Finset.mem_filter.mp hKJ
      have hx_J : x ∈ J.val.toSet := by
        rw [(G_sub J).cover]
        exact Set.mem_biUnion hKJ'.1 hx
      have h1 : ∃ J' : T, x ∈ J'.val.toSet := ⟨J, hx_J⟩
      have h2 : ∃ J' : T, K.val ∈ T_J J' := ⟨J, hKJ⟩
      have hc1 : h1.choose = J :=
        Subtype.ext ((Set.pairwiseDisjoint_iff.mp hdisj) h1.choose.property J.property ⟨x, h1.choose_spec, hx_J⟩)
      have hc2 : h2.choose = J := by
        obtain ⟨y, hy⟩ := hKJ'.2
        have h2_mem := Finset.mem_filter.mp h2.choose_spec
        have hy1 : y ∈ h2.choose.val.toSet := by
          rw [(G_sub h2.choose).cover]; exact Set.mem_biUnion h2_mem.1 hy
        have hy2 : y ∈ J.val.toSet := by
          rw [(G_sub J).cover]; exact Set.mem_biUnion hKJ'.1 hy
        exact Subtype.ext ((Set.pairwiseDisjoint_iff.mp hdisj) h2.choose.property J.property ⟨y, hy1, hy2⟩)
      dsimp only [g_f, g_c]
      change (if h : ∃ J : T, x ∈ J.val.toSet then (G_sub h.choose).f x else 0) =
        if h : ∃ J : T, K.val ∈ T_J J then (G_sub h.choose).f K.val.pick else 0
      rw [dite_eq_left h1, dite_eq_left h2, hc1, hc2]
      have h_pick_mem : K.val.pick ∈ K.val.toSet := BoundedInterval.pick_mem hKJ'.2
      rw [(G_sub J).const ⟨K.val, hKJ'.1⟩ x hx, (G_sub J).const ⟨K.val, hKJ'.1⟩ K.val.pick h_pick_mem] }

private lemma PiecewiseConstantFunction.glue_apply {I : BoundedInterval}
    (T : Finset BoundedInterval)
    (hdisj : (T : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet)
    (hcover : I.toSet = ⋃ J ∈ T, J.toSet)
    (G_sub : (J : T) → PiecewiseConstantFunction J.val)
    (J : T) {x : ℝ} (hx : x ∈ J.val.toSet) :
    (PiecewiseConstantFunction.glue T hdisj hcover G_sub).f x = (G_sub J).f x := by
  unfold PiecewiseConstantFunction.glue
  dsimp only
  have h1 : ∃ J' : T, x ∈ J'.val.toSet := ⟨J, hx⟩
  have hc1 : h1.choose = J :=
    Subtype.ext ((Set.pairwiseDisjoint_iff.mp hdisj) h1.choose.property J.property ⟨x, h1.choose_spec, hx⟩)
  change (if h : ∃ J' : T, x ∈ J'.val.toSet then (G_sub h.choose).f x else 0) = _
  rw [dite_eq_left h1, hc1]

private lemma PiecewiseConstantFunction.glue_integral {I : BoundedInterval}
    (T : Finset BoundedInterval)
    (hdisj : (T : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet)
    (hcover : I.toSet = ⋃ J ∈ T, J.toSet)
    (G_sub : (J : T) → PiecewiseConstantFunction J.val) :
    (PiecewiseConstantFunction.glue T hdisj hcover G_sub).integral = ∑ J : T, (G_sub J).integral := by
  let G := PiecewiseConstantFunction.glue T hdisj hcover G_sub
  let T_J (J : T) : Finset BoundedInterval := (G_sub J).T.filter (fun K => K.toSet.Nonempty)
  let g_c (K : BoundedInterval) : ℝ :=
    if h : ∃ J : T, K ∈ T_J J then (G_sub h.choose).f K.pick else 0
  have h_pw_disj : (T.attach : Set T).PairwiseDisjoint T_J := by
    intro J₁ _ J₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro K hK₁ hK₂
    have hK₁' := Finset.mem_filter.mp hK₁
    have hK₂' := Finset.mem_filter.mp hK₂
    obtain ⟨y, hy⟩ := hK₁'.2
    have hy1 : y ∈ J₁.val.toSet := by rw [(G_sub J₁).cover]; exact Set.mem_biUnion hK₁'.1 hy
    have hy2 : y ∈ J₂.val.toSet := by rw [(G_sub J₂).cover]; exact Set.mem_biUnion hK₂'.1 hy
    have hJ_eq : J₁ = J₂ := Subtype.ext ((Set.pairwiseDisjoint_iff.mp hdisj) J₁.property J₂.property ⟨y, hy1, hy2⟩)
    exact hne hJ_eq
  unfold PiecewiseConstantFunction.integral
  change ∑ K : G.T, g_c K.val * |K.val|ₗ = ∑ J : T, ∑ K : (G_sub J).T, (G_sub J).c K * |K.val|ₗ
  rw [Finset.sum_coe_sort G.T (fun K => g_c K * |K|ₗ)]
  change ∑ K ∈ T.attach.biUnion T_J, g_c K * |K|ₗ = _
  rw [Finset.sum_biUnion h_pw_disj, ← Finset.univ_eq_attach]
  change ∑ J : T, ∑ K ∈ T_J J, g_c K * |K|ₗ = ∑ J : T, ∑ K : (G_sub J).T, (G_sub J).c K * |K.val|ₗ
  refine Finset.sum_congr rfl fun J _ => ?_
  calc ∑ K ∈ T_J J, g_c K * |K|ₗ
      = ∑ K ∈ T_J J, (if K.toSet.Nonempty then (if h : K ∈ (G_sub J).T then (G_sub J).c ⟨K, h⟩ * |K|ₗ else 0) else 0) := by
        refine Finset.sum_congr rfl fun K hK => ?_
        have hK' := Finset.mem_filter.mp hK
        have h2 : ∃ J' : T, K ∈ T_J J' := ⟨J, hK⟩
        have hc2 : h2.choose = J := by
          obtain ⟨y, hy⟩ := hK'.2
          have h2' := Finset.mem_filter.mp h2.choose_spec
          have hy1 : y ∈ h2.choose.val.toSet := by rw [(G_sub h2.choose).cover]; exact Set.mem_biUnion h2'.1 hy
          have hy2 : y ∈ J.val.toSet := by rw [(G_sub J).cover]; exact Set.mem_biUnion hK'.1 hy
          exact Subtype.ext ((Set.pairwiseDisjoint_iff.mp hdisj) h2.choose.property J.property ⟨y, hy1, hy2⟩)
        dsimp only [g_c]
        rw [dite_eq_left h2, hc2, ite_eq_left hK'.2, dite_eq_left hK'.1]
        rw [(G_sub J).const ⟨K, hK'.1⟩ K.pick (BoundedInterval.pick_mem hK'.2)]
    _ = ∑ K ∈ (G_sub J).T, (if K.toSet.Nonempty then (if h : K ∈ (G_sub J).T then (G_sub J).c ⟨K, h⟩ * |K|ₗ else 0) else 0) := by
        dsimp only [T_J]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun K _ => ?_
        split_ifs <;> rfl
    _ = ∑ K ∈ (G_sub J).T, (if h : K ∈ (G_sub J).T then (G_sub J).c ⟨K, h⟩ * |K|ₗ else 0) := by
        refine Finset.sum_congr rfl fun K _ => ?_
        by_cases hne : K.toSet.Nonempty
        · simp [hne]
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          have hbox_empty : (K : Box 1).toSet = ∅ := by
            rw [BoundedInterval.coe_of_box, hne, Set.image_empty]
          have hvol := Box.volume_eq_zero_of_empty (K : Box 1) hbox_empty
          rw [Box.volume_of_interval] at hvol
          simp [hne, hvol]
    _ = ∑ K : (G_sub J).T, (G_sub J).c K * |K.val|ₗ := by
        rw [← Finset.sum_attach (G_sub J).T
          (fun K => if h : K ∈ (G_sub J).T then (G_sub J).c ⟨K, h⟩ * |K|ₗ else 0)]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [dite_eq_left K.property]

/-- Exercise 1.1.23' -/
-- A bounded function that is continuous on each piece of a partition is Riemann integrable on
-- the whole interval.  Boundedness cannot be dropped, since unbounded functions are never
-- Riemann integrable (see RiemannIntegrable.bounded).
lemma RiemannIntegrableOn.piecewise_continuous {f:ℝ → ℝ} {I: BoundedInterval} (hI: I = Icc I.a I.b)
    (hnonempty : I.toSet.Nonempty) (hbound: ∃ M, ∀ x ∈ I, |f x| ≤ M)
    (T: Finset BoundedInterval)  (hdisjoint: (T : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet)
    (hcover : I.toSet = ⋃ J ∈ T, J.toSet) (hcont: ∀ J ∈ T, ContinuousOn f J.toSet) :
    RiemannIntegrableOn f I := by
  -- [Exercise solution]
  rw [RiemannIntegrableOn.iff_darbouxIntegrable hbound]
  refine ⟨hI, hnonempty, hbound, le_antisymm (lower_darboux_le_upper_darboux hbound) ?_⟩
  obtain ⟨M, hM⟩ := hbound
  have hM_nn : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hnonempty
    exact le_trans (abs_nonneg _) (hM x hx)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_cases hT_empty : T = ∅
  · exfalso
    subst hT_empty
    simp at hcover
    rw [hcover] at hnonempty
    exact Set.not_nonempty_empty hnonempty
  · have hT_pos : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT_empty))
    have h_piece_bounds : ∀ J : T, ∃ (g_J h_J : PiecewiseConstantFunction J.val),
        (∀ x ∈ J.val.toSet, g_J.f x ≤ f x ∧ f x ≤ h_J.f x) ∧ h_J.integral - g_J.integral ≤ ε / T.card := by
      intro J
      by_cases hJ_le : J.val.b ≤ J.val.a
      · have hJ_len : |J.val|ₗ = 0 := by unfold BoundedInterval.length; simp [hJ_le]
        let g_J := PiecewiseConstantFunction.mkConst J.val (-M)
        let h_J := PiecewiseConstantFunction.mkConst J.val M
        refine ⟨g_J, h_J, fun x hx => ?_, ?_⟩
        · have hxI : x ∈ I.toSet := by rw [hcover]; exact Set.mem_biUnion J.property hx
          simp only [g_J, h_J, PiecewiseConstantFunction.mkConst]
          exact abs_le.mp (hM x hxI)
        · rw [PiecewiseConstantFunction.integral_mkConst, PiecewiseConstantFunction.integral_mkConst, hJ_len]
          simp only [mul_zero, sub_zero]
          exact div_nonneg (le_of_lt hε) (le_of_lt hT_pos)
      · have hJ_lt : J.val.a < J.val.b := lt_of_not_ge hJ_le
        let η := min ((J.val.b - J.val.a) / 4) (ε / (8 * (M + 1) * T.card))
        have hη_pos : 0 < η := lt_min (by linarith) (div_pos hε (mul_pos (mul_pos (by norm_num) (by linarith)) hT_pos))
        have hη_quarter : η ≤ (J.val.b - J.val.a) / 4 := min_le_left _ _
        have h_mid_lt : J.val.a + η < J.val.b - η := by linarith
        let J_L := J.val ∩ Ico J.val.a (J.val.a + η)
        let J_M := Icc (J.val.a + η) (J.val.b - η)
        let J_R := J.val ∩ Ioc (J.val.b - η) J.val.b
        have hJ_M_sub : J_M.toSet ⊆ J.val.toSet := by
          intro x hx
          apply J.val.Ioo_subset
          rw [BoundedInterval.set_Icc, Set.mem_Icc] at hx
          rw [BoundedInterval.mem_iff, BoundedInterval.set_Ioo, Set.mem_Ioo]
          exact ⟨by linarith, by linarith⟩
        have hcont_M : ContinuousOn f (Set.Icc J_M.a J_M.b) :=
          (hcont J.val J.property).mono hJ_M_sub
        have hε_mid : 0 < ε / (2 * T.card) := div_pos hε (mul_pos (by norm_num) hT_pos)
        obtain ⟨g_M, h_M, hg_M, hint_M⟩ :=
          exists_pc_bounds_of_continuousOn_Icc (I := J_M) rfl h_mid_lt hcont_M hε_mid
        let T_J : Finset BoundedInterval := {J_L, J_M, J_R}
        have hT_J_disj : (T_J : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet := by
          rw [Set.pairwiseDisjoint_iff]
          intro K₁ hK₁ K₂ hK₂ hne
          obtain ⟨x, hx₁, hx₂⟩ := hne
          simp only [Finset.mem_coe, T_J, Finset.mem_insert, Finset.mem_singleton] at hK₁ hK₂
          have h_LR : (J_L : Set ℝ) ⊆ Set.Ico J.val.a (J.val.a + η) := by
            rw [BoundedInterval.inter_eq]; exact Set.inter_subset_right
          have h_RR : (J_R : Set ℝ) ⊆ Set.Ioc (J.val.b - η) J.val.b := by
            rw [BoundedInterval.inter_eq]; exact Set.inter_subset_right
          have hM_mem : ∀ y ∈ J_M.toSet, J.val.a + η ≤ y ∧ y ≤ J.val.b - η := fun _ hy => hy
          rcases hK₁ with rfl | rfl | rfl <;> rcases hK₂ with rfl | rfl | rfl
          · rfl
          · exfalso; linarith [(h_LR hx₁).2, (hM_mem x hx₂).1]
          · exfalso; linarith [(h_LR hx₁).2, (h_RR hx₂).1]
          · exfalso; linarith [(h_LR hx₂).2, (hM_mem x hx₁).1]
          · rfl
          · exfalso; linarith [(hM_mem x hx₁).2, (h_RR hx₂).1]
          · exfalso; linarith [(h_RR hx₁).1, (h_LR hx₂).2]
          · exfalso; linarith [(h_RR hx₁).1, (hM_mem x hx₂).2]
          · rfl
        have hT_J_cover : J.val.toSet = ⋃ K ∈ T_J, K.toSet := by
          ext x
          constructor
          · intro hx
            have hx_ab : x ∈ Set.Icc J.val.a J.val.b := BoundedInterval.subset_Icc J.val x hx
            by_cases hx1 : x < J.val.a + η
            · refine Set.mem_biUnion (Finset.mem_insert_self _ _) ?_
              simp only [J_L, BoundedInterval.inter_eq, Set.mem_inter_iff, BoundedInterval.set_Ico, Set.mem_Ico]
              exact ⟨hx, hx_ab.1, hx1⟩
            · by_cases hx2 : J.val.b - η < x
              · refine Set.mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) ?_
                simp only [J_R, BoundedInterval.inter_eq, Set.mem_inter_iff, BoundedInterval.set_Ioc, Set.mem_Ioc]
                exact ⟨hx, hx2, hx_ab.2⟩
              · refine Set.mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) ?_
                simp only [J_M, BoundedInterval.set_Icc, Set.mem_Icc]
                exact ⟨not_lt.mp hx1, not_lt.mp hx2⟩
          · intro hx
            simp only [Set.mem_iUnion, exists_prop, T_J, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with ⟨K, rfl | rfl | rfl, hxK⟩
            · simp [J_L, BoundedInterval.inter_eq] at hxK; exact hxK.1
            · exact hJ_M_sub hxK
            · simp [J_R, BoundedInterval.inter_eq] at hxK; exact hxK.1
        let g_piece (K : T_J) : PiecewiseConstantFunction K.val :=
          if hKM : K.val = J_M then g_M.castInterval hKM.symm else PiecewiseConstantFunction.mkConst K.val (-M)
        let h_piece (K : T_J) : PiecewiseConstantFunction K.val :=
          if hKM : K.val = J_M then h_M.castInterval hKM.symm else PiecewiseConstantFunction.mkConst K.val M
        let g_J := PiecewiseConstantFunction.glue T_J hT_J_disj hT_J_cover g_piece
        let h_J := PiecewiseConstantFunction.glue T_J hT_J_disj hT_J_cover h_piece
        have hg_piece_le : ∀ K : T_J, ∀ x ∈ K.val.toSet, (g_piece K).f x ≤ f x ∧ f x ≤ (h_piece K).f x := by
          intro K x hx
          by_cases hKM : K.val = J_M
          · dsimp only [g_piece, h_piece]
            rw [dite_eq_left hKM, dite_eq_left hKM]
            rw [PiecewiseConstantFunction.castInterval_f, PiecewiseConstantFunction.castInterval_f]
            exact hg_M x (by rw [← hKM]; exact hx)
          · dsimp only [g_piece, h_piece]
            rw [dite_eq_right (fun h => absurd h hKM), dite_eq_right (fun h => absurd h hKM)]
            have hxJ : x ∈ J.val.toSet := by rw [hT_J_cover]; exact Set.mem_biUnion K.property hx
            have hxI : x ∈ I.toSet := by rw [hcover]; exact Set.mem_biUnion J.property hxJ
            simp only [PiecewiseConstantFunction.mkConst]
            exact abs_le.mp (hM x hxI)
        refine ⟨g_J, h_J, fun x hx => ?_, ?_⟩
        · have hx_cov : x ∈ ⋃ K ∈ T_J, K.toSet := by rw [← hT_J_cover]; exact hx
          simp only [Set.mem_iUnion, exists_prop] at hx_cov
          obtain ⟨K, hK, hxK⟩ := hx_cov
          rw [PiecewiseConstantFunction.glue_apply T_J hT_J_disj hT_J_cover g_piece ⟨K, hK⟩ hxK]
          rw [PiecewiseConstantFunction.glue_apply T_J hT_J_disj hT_J_cover h_piece ⟨K, hK⟩ hxK]
          exact hg_piece_le ⟨K, hK⟩ x hxK
        · rw [PiecewiseConstantFunction.glue_integral, PiecewiseConstantFunction.glue_integral, ← Finset.sum_sub_distrib]
          have h_len_L : |J_L|ₗ ≤ η := by
            have hsub : (J_L : Box 1).toSet ⊆ (Ico J.val.a (J.val.a + η) : Box 1).toSet := by
              rw [BoundedInterval.coe_of_box, BoundedInterval.coe_of_box]
              apply Set.image_mono
              simp [J_L, BoundedInterval.inter_eq]
            have hmeas := IsElementary.measure_mono (IsElementary.box (J_L : Box 1))
              (IsElementary.box (Ico J.val.a (J.val.a + η) : Box 1)) hsub
            rw [IsElementary.measure_of_box, IsElementary.measure_of_box,
              Box.volume_of_interval, Box.volume_of_interval] at hmeas
            have hlen_ico : |Ico J.val.a (J.val.a + η)|ₗ = η := by
              unfold BoundedInterval.length; simp [le_of_lt hη_pos]
            linarith
          have h_len_R : |J_R|ₗ ≤ η := by
            have hsub : (J_R : Box 1).toSet ⊆ (Ioc (J.val.b - η) J.val.b : Box 1).toSet := by
              rw [BoundedInterval.coe_of_box, BoundedInterval.coe_of_box]
              apply Set.image_mono
              simp [J_R, BoundedInterval.inter_eq]
            have hmeas := IsElementary.measure_mono (IsElementary.box (J_R : Box 1))
              (IsElementary.box (Ioc (J.val.b - η) J.val.b : Box 1)) hsub
            rw [IsElementary.measure_of_box, IsElementary.measure_of_box,
              Box.volume_of_interval, Box.volume_of_interval] at hmeas
            have hlen_ioc : |Ioc (J.val.b - η) J.val.b|ₗ = η := by
              unfold BoundedInterval.length; simp [le_of_lt hη_pos]
            linarith
          have h_bound_each : ∀ K : T_J, (h_piece K).integral - (g_piece K).integral ≤
              if K.val = J_M then ε / (2 * T.card) else 2 * M * η := by
            intro K
            by_cases hKM : K.val = J_M
            · dsimp only [g_piece, h_piece]
              rw [dite_eq_left hKM, dite_eq_left hKM, ite_eq_left hKM]
              rw [PiecewiseConstantFunction.castInterval_integral, PiecewiseConstantFunction.castInterval_integral]
              exact hint_M
            · dsimp only [g_piece, h_piece]
              rw [dite_eq_right (fun h => absurd h hKM), dite_eq_right (fun h => absurd h hKM),
                ite_eq_right (fun h => absurd h hKM)]
              rw [PiecewiseConstantFunction.integral_mkConst, PiecewiseConstantFunction.integral_mkConst]
              have h_K_len : |K.val|ₗ ≤ η := by
                have hK_mem := K.property
                simp only [T_J, Finset.mem_insert, Finset.mem_singleton] at hK_mem
                rcases hK_mem with h | h | h
                · rw [h]; exact h_len_L
                · exact absurd h hKM
                · rw [h]; exact h_len_R
              calc M * |K.val|ₗ - (-M) * |K.val|ₗ = 2 * M * |K.val|ₗ := by ring
                _ ≤ 2 * M * η := mul_le_mul_of_nonneg_left h_K_len (by linarith)
          have h_eta_bound : 2 * M * η ≤ ε / (4 * T.card) := by
            have h1 : η ≤ ε / (8 * (M + 1) * T.card) := min_le_right _ _
            have h2 : 2 * M * η ≤ 2 * (M + 1) * η := by nlinarith [hη_pos]
            calc 2 * M * η ≤ 2 * (M + 1) * η := h2
              _ ≤ 2 * (M + 1) * (ε / (8 * (M + 1) * T.card)) := by
                  exact mul_le_mul_of_nonneg_left h1 (by linarith)
              _ = ε / (4 * T.card) := by
                  have hMp : (M + 1 : ℝ) ≠ 0 := by linarith
                  have hTp : (T.card : ℝ) ≠ 0 := ne_of_gt hT_pos
                  field_simp [hMp, hTp]
                  norm_num
          calc ∑ K : T_J, ((h_piece K).integral - (g_piece K).integral)
              ≤ ∑ K : T_J, (if K.val = J_M then ε / (2 * T.card) else 2 * M * η) :=
                Finset.sum_le_sum fun K _ => h_bound_each K
            _ ≤ ∑ K ∈ T_J, (if K = J_M then ε / (2 * T.card) else 2 * M * η) := by
                rw [Finset.sum_coe_sort T_J (fun K => if K = J_M then ε / (2 * T.card) else 2 * M * η)]
            _ ≤ ε / (2 * T.card) + 2 * M * η + 2 * M * η := by
                dsimp only [T_J]
                have h_sum_insert_le : ∀ (a : BoundedInterval) (s : Finset BoundedInterval) (φ : BoundedInterval → ℝ),
                    (∀ x, 0 ≤ φ x) → ∑ x ∈ insert a s, φ x ≤ φ a + ∑ x ∈ s, φ x := by
                  intro a s φ hφ
                  by_cases ha : a ∈ s
                  · rw [Finset.insert_eq_of_mem ha]
                    linarith [hφ a]
                  · rw [Finset.sum_insert ha]
                have hφ_nn : ∀ K, 0 ≤ (if K = J_M then ε / (2 * (T.card : ℝ)) else 2 * M * η) := by
                  intro K
                  split_ifs
                  · exact div_nonneg (le_of_lt hε) (mul_nonneg (by norm_num) (le_of_lt hT_pos))
                  · exact mul_nonneg (mul_nonneg (by norm_num) hM_nn) (le_of_lt hη_pos)
                have h1 := h_sum_insert_le J_L {J_M, J_R} _ hφ_nn
                have h2 := h_sum_insert_le J_M {J_R} _ hφ_nn
                simp only [Finset.sum_singleton] at h2
                have hL_ne : J_L ≠ J_M := by
                  intro heq
                  have h_sub : (J_L : Set ℝ) ⊆ Set.Ico J.val.a (J.val.a + η) := by
                    simp [J_L, BoundedInterval.inter_eq]
                  have hmem : J.val.a + η ∈ J_M.toSet := by
                    simp [J_M, le_of_lt h_mid_lt]
                  rw [← heq] at hmem
                  linarith [(h_sub hmem).2]
                have hR_ne : J_R ≠ J_M := by
                  intro heq
                  have h_sub : (J_R : Set ℝ) ⊆ Set.Ioc (J.val.b - η) J.val.b := by
                    simp [J_R, BoundedInterval.inter_eq]
                  have hmem : J.val.b - η ∈ J_M.toSet := by
                    simp [J_M, le_of_lt h_mid_lt]
                  rw [← heq] at hmem
                  linarith [(h_sub hmem).1]
                simp only [ite_eq_right (fun h => absurd h hL_ne), ite_true,
                  ite_eq_right (fun h => absurd h hR_ne)] at h1 h2
                linarith
            _ ≤ ε / (2 * T.card) + ε / (4 * T.card) + ε / (4 * T.card) := by linarith
            _ = ε / T.card := by ring
    choose g_sub h_sub hgh_sub hint_sub using h_piece_bounds
    let g := PiecewiseConstantFunction.glue T hdisjoint hcover g_sub
    let h := PiecewiseConstantFunction.glue T hdisjoint hcover h_sub
    have hg_le : ∀ x ∈ I.toSet, g.f x ≤ f x := by
      intro x hx
      have hx_cov : x ∈ ⋃ J ∈ T, J.toSet := by rw [← hcover]; exact hx
      simp only [Set.mem_iUnion, exists_prop] at hx_cov
      obtain ⟨J, hJ, hxJ⟩ := hx_cov
      rw [PiecewiseConstantFunction.glue_apply T hdisjoint hcover g_sub ⟨J, hJ⟩ hxJ]
      exact (hgh_sub ⟨J, hJ⟩ x hxJ).1
    have hh_ge : ∀ x ∈ I.toSet, f x ≤ h.f x := by
      intro x hx
      have hx_cov : x ∈ ⋃ J ∈ T, J.toSet := by rw [← hcover]; exact hx
      simp only [Set.mem_iUnion, exists_prop] at hx_cov
      obtain ⟨J, hJ, hxJ⟩ := hx_cov
      rw [PiecewiseConstantFunction.glue_apply T hdisjoint hcover h_sub ⟨J, hJ⟩ hxJ]
      exact (hgh_sub ⟨J, hJ⟩ x hxJ).2
    have hg_low : g.integral ≤ LowerDarbouxIntegral f I :=
      le_csSup (LowerDarbouxIntegral.bddAbove M hM) ⟨g, rfl, hg_le⟩
    have hh_upp : UpperDarbouxIntegral f I ≤ h.integral :=
      csInf_le (UpperDarbouxIntegral.bddBelow M hM) ⟨h, rfl, hh_ge⟩
    have hint_diff : h.integral - g.integral ≤ ε := by
      rw [PiecewiseConstantFunction.glue_integral, PiecewiseConstantFunction.glue_integral, ← Finset.sum_sub_distrib]
      calc ∑ J : T, ((h_sub J).integral - (g_sub J).integral)
          ≤ ∑ _J : T, (ε / T.card) := Finset.sum_le_sum fun J _ => hint_sub J
        _ = (T.card : ℝ) * (ε / T.card) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hT_pos)
    linarith

/-- Exercise 1.1.24 (a) (scalar multiple, integrability). -/
-- A scalar multiple of a Riemann integrable function is Riemann integrable.
theorem RiemannIntegrableOn.smul {I: BoundedInterval} (c:ℝ) {f: ℝ → ℝ} (h: RiemannIntegrableOn f I) : RiemannIntegrableOn (c • f) I := by
  -- [Exercise solution]
  obtain ⟨hIcc, hne, R, hR⟩ := h
  refine ⟨hIcc, hne, c * R, ?_⟩
  have hsum_eq : (fun P : Sigma (TaggedPartition I) => P.snd.RiemannSum (c • f)) =
      fun P : Sigma (TaggedPartition I) => c * P.snd.RiemannSum f := by
    ext P
    unfold TaggedPartition.RiemannSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [smul_eq_mul, mul_assoc]
  rw [riemann_integral_eq, hsum_eq]
  exact tendsto_const_nhds.mul hR

/-- Exercise 1.1.24 (a) (scalar multiple, integral). -/
-- The integral of a scalar multiple: integral(c * f) = c * integral(f).
theorem riemann_integral_smul {I:BoundedInterval} (c:ℝ) {f: ℝ → ℝ} (h: RiemannIntegrableOn f I) : riemannIntegral (c • f) I = c • (riemannIntegral f I) := by
  -- [Exercise solution]
  have hsmul := h.smul c
  have hR := riemann_integral_of_integrable h
  have h_eq : riemann_integral_eq (c • f) I (c * riemannIntegral f I) := by
    have hsum_eq : (fun P : Sigma (TaggedPartition I) => P.snd.RiemannSum (c • f)) =
        fun P : Sigma (TaggedPartition I) => c * P.snd.RiemannSum f := by
      ext P
      unfold TaggedPartition.RiemannSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [smul_eq_mul, mul_assoc]
    rw [riemann_integral_eq, hsum_eq]
    exact tendsto_const_nhds.mul hR
  exact ((riemann_integral_eq_iff_of_integrable hsmul (c * riemannIntegral f I)).mp h_eq).symm

/-- Exercise 1.1.24 (a) (sum, integrability). -/
-- The sum of two Riemann integrable functions is Riemann integrable.
theorem RiemannIntegrableOn.add {I: BoundedInterval} {f g: ℝ → ℝ} (hf: RiemannIntegrableOn f I) (hg: RiemannIntegrableOn g I) : RiemannIntegrableOn (f + g) I := by
  -- [Exercise solution]
  obtain ⟨hIcc, hne, R₁, hR₁⟩ := hf
  obtain ⟨_, _, R₂, hR₂⟩ := hg
  refine ⟨hIcc, hne, R₁ + R₂, ?_⟩
  have hsum_eq : (fun P : Sigma (TaggedPartition I) => P.snd.RiemannSum (f + g)) =
      fun P : Sigma (TaggedPartition I) => P.snd.RiemannSum f + P.snd.RiemannSum g := by
    ext P
    unfold TaggedPartition.RiemannSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.add_apply, add_mul]
  rw [riemann_integral_eq, hsum_eq]
  exact hR₁.add hR₂

/-- Exercise 1.1.24 (a) (sum, integral). -/
-- The integral of a sum: integral(f + g) = integral(f) + integral(g).
theorem riemann_integral_add {I: BoundedInterval} {f g: ℝ → ℝ} (hf: RiemannIntegrableOn f I) (hg: RiemannIntegrableOn g I) : riemannIntegral (f+g) I = riemannIntegral f I + riemannIntegral g I := by
  -- [Exercise solution]
  have hadd := hf.add hg
  have hR₁ := riemann_integral_of_integrable hf
  have hR₂ := riemann_integral_of_integrable hg
  have h_eq : riemann_integral_eq (f + g) I (riemannIntegral f I + riemannIntegral g I) := by
    have hsum_eq : (fun P : Sigma (TaggedPartition I) => P.snd.RiemannSum (f + g)) =
        fun P : Sigma (TaggedPartition I) => P.snd.RiemannSum f + P.snd.RiemannSum g := by
      ext P
      unfold TaggedPartition.RiemannSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Pi.add_apply, add_mul]
    rw [riemann_integral_eq, hsum_eq]
    exact hR₁.add hR₂
  exact ((riemann_integral_eq_iff_of_integrable hadd (riemannIntegral f I + riemannIntegral g I)).mp h_eq).symm

/-- Exercise 1.1.24 (b) (Monotonicity of the piecewise constant integral) -/
-- The integral is monotone: if f ≤ g pointwise, then integral(f) ≤ integral(g).
theorem riemann_integral_mono {I: BoundedInterval} {f g: ℝ → ℝ} (hf: RiemannIntegrableOn f I) (hg: RiemannIntegrableOn g I) (hmono: ∀ x ∈ I.toSet, f x ≤ g x): riemannIntegral f I ≤ riemannIntegral g I := by
  -- [Exercise solution]
  have hRf := riemann_integral_of_integrable hf
  have hRg := riemann_integral_of_integrable hg
  by_cases hab : I.a < I.b
  · haveI : Filter.NeBot (TaggedPartition.nhds_zero I) := TaggedPartition.nhds_zero_neBot I hf.1 hab
    refine le_of_tendsto_of_tendsto hRf hRg (Filter.Eventually.of_forall fun ⟨n, P⟩ => ?_)
    unfold TaggedPartition.RiemannSum
    refine Finset.sum_le_sum fun i _ => ?_
    have htag : P.x_tag i ∈ I.toSet := by
      have h_mem : P.x_tag i ∈ (Icc I.a I.b).toSet := by
        simp only [BoundedInterval.set_Icc, Set.mem_Icc]
        exact ⟨le_trans (by rw [← P.x_start]; exact P.x_mono.monotone (Fin.zero_le _)) (P.x_tag_between i).1,
               le_trans (P.x_tag_between i).2 (by rw [← P.x_end]; exact P.x_mono.monotone (Fin.le_last _))⟩
      rwa [← hf.1] at h_mem
    have hdelta : 0 ≤ P.delta i := by
      unfold TaggedPartition.delta
      linarith [P.x_mono (Fin.castSucc_lt_succ : i.castSucc < i.succ)]
    exact mul_le_mul_of_nonneg_right (hmono (P.x_tag i) htag) hdelta
  · have h_len : |I|ₗ = 0 := by
      unfold BoundedInterval.length
      simp [le_of_not_gt hab]
    have h_eq := eq_of_length_zero_of_Icc hf.1 h_len hf.2.1
    rw [riemann_integral_eq_zero_of_zero_length h_eq h_len hRf,
      riemann_integral_eq_zero_of_zero_length h_eq h_len hRg]

/-- Exercise 1.1.24 (c) (Indicator functions) -/
-- The indicator function of a Jordan measurable set is Riemann integrable on a nonempty closed interval.
theorem RiemannIntegrableOn.indicator_of_elem {I: BoundedInterval} (hI: I = Icc I.a I.b)
    (hnonempty : I.toSet.Nonempty) {E:Set ℝ}
    (hE: JordanMeasurable (Real.equiv_EuclideanSpace' '' E)) :
    RiemannIntegrableOn E.indicator' I := by
  -- [Exercise solution]
  have hbound : ∃ M, ∀ x ∈ I, |E.indicator' x| ≤ M := by
    refine ⟨1, fun x _ => ?_⟩
    by_cases hx : x ∈ E
    · simp [Set.indicator'_of_mem hx]
    · simp [Set.indicator'_of_notMem hx]
  rw [RiemannIntegrableOn.iff_darbouxIntegrable hbound]
  refine ⟨hI, hnonempty, hbound, le_antisymm (lower_darboux_le_upper_darboux hbound) ?_⟩
  let E' : Set ℝ := E ∩ I.toSet
  have hE'_im : Real.equiv_EuclideanSpace' '' E' =
      (Real.equiv_EuclideanSpace' '' E) ∩ (I : Box 1).toSet := by
    rw [BoundedInterval.coe_of_box, Set.image_inter Real.equiv_EuclideanSpace'.injective]
  have hE' : JordanMeasurable (Real.equiv_EuclideanSpace' '' E') := by
    rw [hE'_im]
    exact hE.inter (IsElementary.box (I : Box 1)).jordanMeasurable
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h_out := (JordanMeasurable.equiv hE'.1).out 1 2
  have h_eps := h_out.mp hE' ε hε
  obtain ⟨A', B', hA', hB', hA'E', hE'B', hdiff⟩ := h_eps
  let A : Set ℝ := Real.equiv_EuclideanSpace'.symm '' A'
  let B : Set ℝ := (Real.equiv_EuclideanSpace'.symm '' B') ∩ I.toSet
  have hA_im : Real.equiv_EuclideanSpace' '' A = A' := by
    ext p; constructor
    · rintro ⟨x, ⟨q, hq, rfl⟩, rfl⟩
      rwa [Real.equiv_EuclideanSpace'.apply_symm_apply q]
    · intro hp; exact ⟨Real.equiv_EuclideanSpace'.symm p, ⟨p, hp, rfl⟩, Real.equiv_EuclideanSpace'.apply_symm_apply p⟩
  have hB_im : Real.equiv_EuclideanSpace' '' B = B' ∩ (I : Box 1).toSet := by
    rw [BoundedInterval.coe_of_box]
    ext p; constructor
    · rintro ⟨x, ⟨⟨q, hq, rfl⟩, hxI⟩, rfl⟩
      refine ⟨?_, ⟨_, hxI, rfl⟩⟩
      rwa [Real.equiv_EuclideanSpace'.apply_symm_apply q]
    · rintro ⟨hp, x, hxI, rfl⟩
      exact ⟨x, ⟨⟨Real.equiv_EuclideanSpace' x, hp, Real.equiv_EuclideanSpace'.symm_apply_apply x⟩, hxI⟩, rfl⟩
  have hA_elem : IsElementary (Real.equiv_EuclideanSpace' '' A) := by rwa [hA_im]
  have hB_elem : IsElementary (Real.equiv_EuclideanSpace' '' B) := by
    rw [hB_im]; exact hB'.inter (IsElementary.box (I : Box 1))
  have hAE : A ⊆ E' := fun x ⟨p, hp, hpx⟩ => by
    have h1 : Real.equiv_EuclideanSpace' x ∈ Real.equiv_EuclideanSpace' '' E' :=
      hA'E' (by rw [← hpx, Real.equiv_EuclideanSpace'.apply_symm_apply p]; exact hp)
    obtain ⟨y, hy, hyx⟩ := h1
    rwa [← Real.equiv_EuclideanSpace'.injective hyx]
  have hEB : E' ⊆ B := fun x hx => by
    refine ⟨⟨Real.equiv_EuclideanSpace' x, hE'B' ⟨x, hx, rfl⟩, Real.equiv_EuclideanSpace'.symm_apply_apply x⟩, hx.2⟩
  have hA_sub_I : A ⊆ I.toSet := fun _ hx => (hAE hx).2
  have hB_sub_I : B ⊆ I.toSet := fun _ hx => hx.2
  let pcA := PiecewiseConstantOn.indicator_of_elem I hA_elem
  let pcB := PiecewiseConstantOn.indicator_of_elem I hB_elem
  let F_A := pcA.choose
  let F_B := pcB.choose
  have hFA_int : F_A.integral = hA_elem.measure :=
    PiecewiseConstantFunction.integral_of_elem hA_elem hA_sub_I
  have hFB_int : F_B.integral = hB_elem.measure :=
    PiecewiseConstantFunction.integral_of_elem hB_elem hB_sub_I
  have hFA_le : ∀ x ∈ I.toSet, F_A.f x ≤ E.indicator' x := fun x hx => by
    rw [← pcA.choose_spec hx]
    by_cases hxA : x ∈ A
    · rw [Set.indicator'_of_mem hxA, Set.indicator'_of_mem (hAE hxA).1]
    · rw [Set.indicator'_of_notMem hxA]
      by_cases hxE : x ∈ E
      · rw [Set.indicator'_of_mem hxE]; norm_num
      · rw [Set.indicator'_of_notMem hxE]
  have hFB_ge : ∀ x ∈ I.toSet, E.indicator' x ≤ F_B.f x := fun x hx => by
    rw [← pcB.choose_spec hx]
    by_cases hxE : x ∈ E
    · rw [Set.indicator'_of_mem hxE, Set.indicator'_of_mem (hEB ⟨hxE, hx⟩)]
    · rw [Set.indicator'_of_notMem hxE]
      by_cases hxB : x ∈ B
      · rw [Set.indicator'_of_mem hxB]; norm_num
      · rw [Set.indicator'_of_notMem hxB]
  have h_low_1 : ∀ x ∈ I, |E.indicator' x| ≤ (1 : ℝ) := fun x _ => by
    by_cases hx : x ∈ E
    · simp [Set.indicator'_of_mem hx]
    · simp [Set.indicator'_of_notMem hx]
  have h_low : hA_elem.measure ≤ LowerDarbouxIntegral E.indicator' I := by
    rw [← hFA_int]
    exact le_csSup (LowerDarbouxIntegral.bddAbove 1 h_low_1) ⟨F_A, rfl, hFA_le⟩
  have h_upp : UpperDarbouxIntegral E.indicator' I ≤ hB_elem.measure := by
    rw [← hFB_int]
    exact csInf_le (UpperDarbouxIntegral.bddBelow 1 h_low_1) ⟨F_B, rfl, hFB_ge⟩
  have h_disj_AB : Disjoint (Real.equiv_EuclideanSpace' '' A) ((Real.equiv_EuclideanSpace' '' B) \ (Real.equiv_EuclideanSpace' '' A)) :=
    disjoint_sdiff_self_right
  have h_union_AB : (Real.equiv_EuclideanSpace' '' A) ∪ ((Real.equiv_EuclideanSpace' '' B) \ (Real.equiv_EuclideanSpace' '' A)) =
      Real.equiv_EuclideanSpace' '' B :=
    Set.union_sdiff_cancel (Set.image_mono (hAE.trans hEB))
  have h_meas_add := IsElementary.measure_of_disjUnion hA_elem (hB_elem.sdiff hA_elem) h_disj_AB
  have h_meas_eq := IsElementary.measure_eq_of_set_eq (hA_elem.union (hB_elem.sdiff hA_elem)) hB_elem h_union_AB
  have h_sdiff_sub : (Real.equiv_EuclideanSpace' '' B) \ (Real.equiv_EuclideanSpace' '' A) ⊆ B' \ A' := by
    rw [hA_im, hB_im]
    exact fun _ ⟨⟨hxB, _⟩, hxA⟩ => ⟨hxB, hxA⟩
  have h_sdiff_le : (hB_elem.sdiff hA_elem).measure ≤ (hB'.sdiff hA').measure :=
    IsElementary.measure_mono (hB_elem.sdiff hA_elem) (hB'.sdiff hA') h_sdiff_sub
  linarith

/-- Exercise 1.1.24 (c) (Piecewise constant integral of indicator functions) -/
-- The integral of an indicator function equals the measure of the set it indicates.
theorem riemann_integral_of_elem {I: BoundedInterval} (hI: I = Icc I.a I.b)
    (hnonempty : I.toSet.Nonempty) {E:Set ℝ}
    (hE: JordanMeasurable (Real.equiv_EuclideanSpace' '' E)) (hsub: E ⊆ I.toSet) :
    riemannIntegral E.indicator' I = hE.measure := by
  -- [Exercise solution]
  have hf := RiemannIntegrableOn.indicator_of_elem hI hnonempty hE
  rw [riemann_integral_eq_darboux_integral hf]
  unfold darbouxIntegral
  have hbound_1 : ∀ x ∈ I, |E.indicator' x| ≤ (1 : ℝ) := fun x _ => by
    by_cases hx : x ∈ E
    · simp [Set.indicator'_of_mem hx]
    · simp [Set.indicator'_of_notMem hx]
  have hbound : ∃ M, ∀ x ∈ I, |E.indicator' x| ≤ M := ⟨1, hbound_1⟩
  have h_darboux_eq : LowerDarbouxIntegral E.indicator' I = UpperDarbouxIntegral E.indicator' I :=
    ((RiemannIntegrableOn.iff_darbouxIntegrable hbound).mp hf).2.2.2
  have h_lower_ge : hE.measure ≤ LowerDarbouxIntegral E.indicator' I := by
    rw [JordanMeasurable.eq_inner]
    apply csSup_le (Jordan_inner_nonempty _)
    rintro m ⟨A', hA', hA'E, rfl⟩
    let A := Real.equiv_EuclideanSpace'.symm '' A'
    have hA_im : Real.equiv_EuclideanSpace' '' A = A' := by
      ext p; constructor
      · rintro ⟨x, ⟨q, hq, rfl⟩, rfl⟩
        rwa [Real.equiv_EuclideanSpace'.apply_symm_apply q]
      · intro hp; exact ⟨Real.equiv_EuclideanSpace'.symm p, ⟨p, hp, rfl⟩, Real.equiv_EuclideanSpace'.apply_symm_apply p⟩
    have hA_elem : IsElementary (Real.equiv_EuclideanSpace' '' A) := by rwa [hA_im]
    have hAE : A ⊆ E := fun x ⟨p, hp, hpx⟩ => by
      obtain ⟨y, hy, hyx⟩ := hA'E hp
      rwa [← hpx, ← hyx, Real.equiv_EuclideanSpace'.symm_apply_apply y]
    let pcA := PiecewiseConstantOn.indicator_of_elem I hA_elem
    let F_A := pcA.choose
    have hFA_int : F_A.integral = hA_elem.measure :=
      PiecewiseConstantFunction.integral_of_elem hA_elem (hAE.trans hsub)
    have h_meas_eq : hA'.measure = hA_elem.measure :=
      IsElementary.measure_eq_of_set_eq hA' hA_elem hA_im.symm
    have hFA_le : ∀ x ∈ I.toSet, F_A.f x ≤ E.indicator' x := fun x hx => by
      rw [← pcA.choose_spec hx]
      by_cases hxA : x ∈ A
      · rw [Set.indicator'_of_mem hxA, Set.indicator'_of_mem (hAE hxA)]
      · rw [Set.indicator'_of_notMem hxA]
        by_cases hxE : x ∈ E
        · rw [Set.indicator'_of_mem hxE]; norm_num
        · rw [Set.indicator'_of_notMem hxE]
    rw [h_meas_eq, ← hFA_int]
    exact le_csSup (LowerDarbouxIntegral.bddAbove 1 hbound_1) ⟨F_A, rfl, hFA_le⟩
  have h_upper_le : UpperDarbouxIntegral E.indicator' I ≤ hE.measure := by
    rw [JordanMeasurable.eq_outer]
    apply le_csInf
    · obtain ⟨C, hC, hEC⟩ := IsElementary.contains_bounded hE.1
      exact ⟨hC.measure, C, hC, hEC, rfl⟩
    · rintro m ⟨B', hB', hEB', rfl⟩
      let B := (Real.equiv_EuclideanSpace'.symm '' B') ∩ I.toSet
      have hB_im : Real.equiv_EuclideanSpace' '' B = B' ∩ (I : Box 1).toSet := by
        rw [BoundedInterval.coe_of_box]
        ext p; constructor
        · rintro ⟨x, ⟨⟨q, hq, rfl⟩, hxI⟩, rfl⟩
          refine ⟨?_, ⟨_, hxI, rfl⟩⟩
          rwa [Real.equiv_EuclideanSpace'.apply_symm_apply q]
        · rintro ⟨hp, x, hxI, rfl⟩
          exact ⟨x, ⟨⟨Real.equiv_EuclideanSpace' x, hp, Real.equiv_EuclideanSpace'.symm_apply_apply x⟩, hxI⟩, rfl⟩
      have hB_elem : IsElementary (Real.equiv_EuclideanSpace' '' B) := by
        rw [hB_im]; exact hB'.inter (IsElementary.box (I : Box 1))
      have hEB : E ⊆ B := fun x hx =>
        ⟨⟨Real.equiv_EuclideanSpace' x, hEB' ⟨x, hx, rfl⟩, Real.equiv_EuclideanSpace'.symm_apply_apply x⟩, hsub hx⟩
      let pcB := PiecewiseConstantOn.indicator_of_elem I hB_elem
      let F_B := pcB.choose
      have hFB_int : F_B.integral = hB_elem.measure :=
        PiecewiseConstantFunction.integral_of_elem hB_elem (fun _ hx => hx.2)
      have h_meas_le : hB_elem.measure ≤ hB'.measure := by
        apply IsElementary.measure_mono hB_elem hB'
        rw [hB_im]
        exact Set.inter_subset_left
      have hFB_ge : ∀ x ∈ I.toSet, E.indicator' x ≤ F_B.f x := fun x hx => by
        rw [← pcB.choose_spec hx]
        by_cases hxE : x ∈ E
        · rw [Set.indicator'_of_mem hxE, Set.indicator'_of_mem (hEB hxE)]
        · rw [Set.indicator'_of_notMem hxE]
          by_cases hxB : x ∈ B
          · rw [Set.indicator'_of_mem hxB]; norm_num
          · rw [Set.indicator'_of_notMem hxB]
      have h_upp : UpperDarbouxIntegral E.indicator' I ≤ F_B.integral :=
        csInf_le (UpperDarbouxIntegral.bddBelow 1 hbound_1) ⟨F_B, rfl, hFB_ge⟩
      linarith
  linarith

/-- Helper: Any PiecewiseConstantFunction is Riemann integrable on a nonempty closed interval, with riemannIntegral = F.integral. -/
private lemma PiecewiseConstantFunction.riemannIntegrable {I : BoundedInterval} (hI : I = Icc I.a I.b)
    (hne : I.toSet.Nonempty) (F : PiecewiseConstantFunction I) :
    RiemannIntegrableOn F.f I ∧ riemannIntegral F.f I = F.integral := by
  let M_F : ℝ := ∑ J : F.T, |F.c J|
  have hbound_M : ∀ x ∈ I, |F.f x| ≤ M_F := fun x hx => by
    rw [BoundedInterval.mem_iff, F.cover] at hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨J, hJ, hxJ⟩ := hx
    rw [F.const ⟨J, hJ⟩ x hxJ]
    exact Finset.single_le_sum (f := fun J' : F.T => |F.c J'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (⟨J, hJ⟩ : F.T))
  have hbound : ∃ M, ∀ x ∈ I, |F.f x| ≤ M := ⟨M_F, hbound_M⟩
  have h_low : F.integral ≤ LowerDarbouxIntegral F.f I :=
    le_csSup (LowerDarbouxIntegral.bddAbove M_F hbound_M) ⟨F, rfl, fun _ _ => le_rfl⟩
  have h_upp : UpperDarbouxIntegral F.f I ≤ F.integral :=
    csInf_le (UpperDarbouxIntegral.bddBelow M_F hbound_M) ⟨F, rfl, fun _ _ => le_rfl⟩
  have h_eq : LowerDarbouxIntegral F.f I = UpperDarbouxIntegral F.f I :=
    le_antisymm (lower_darboux_le_upper_darboux hbound) (le_trans h_upp h_low)
  have h_int : RiemannIntegrableOn F.f I :=
    (RiemannIntegrableOn.iff_darbouxIntegrable hbound).mpr ⟨hI, hne, hbound, h_eq⟩
  refine ⟨h_int, ?_⟩
  rw [riemann_integral_eq_darboux_integral h_int]
  unfold darbouxIntegral
  linarith

/-- Exercise 1.1.24 (Uniqueness) -/
-- The Riemann integral is the unique integral satisfying linearity, monotonicity, and normalization on indicator functions.
theorem riemann_integral_unique {I: BoundedInterval} (integ: (ℝ → ℝ) → ℝ)
  (hsmul: ∀ (c:ℝ) (f: ℝ → ℝ) (hf: RiemannIntegrableOn f I), integ (c • f) = c • (integ f))
  (hadd: ∀ (f g: ℝ → ℝ) (hf: RiemannIntegrableOn f I) (hg: RiemannIntegrableOn g I), integ (f + g) = integ f + integ g)
  (hmono: ∀ (f g: ℝ → ℝ) (hf: RiemannIntegrableOn f I) (hg: RiemannIntegrableOn g I) (hmono: ∀ x ∈ I.toSet, f x ≤ g x), integ f ≤ integ g)
  (hindicator: ∀ (E:Set ℝ) (hE: JordanMeasurable (Real.equiv_EuclideanSpace' '' E) ) (hsub: E ⊆ I.toSet), integ E.indicator' = hE.measure) :
  ∀ f, RiemannIntegrableOn f I → integ f = riemannIntegral f I := by
  -- [Exercise solution]
  intro f hf
  have ⟨hIcc, hne, _, _⟩ := hf
  have h_pc_eq : ∀ (F : PiecewiseConstantFunction I), integ F.f = F.integral := by
    intro F
    have hF_int := (PiecewiseConstantFunction.riemannIntegrable hIcc hne F).1
    have hJ_int : ∀ J ∈ F.T, RiemannIntegrableOn (J.toSet.indicator') I := fun J _ =>
      RiemannIntegrableOn.indicator_of_elem hIcc hne
        (by rw [← BoundedInterval.coe_of_box]; exact (IsElementary.box (J : Box 1)).jordanMeasurable)
    have h_sum_int : ∀ S : Finset F.T,
        RiemannIntegrableOn (∑ J ∈ S, (F.c J) • (J.val.toSet.indicator')) I ∧
        integ (∑ J ∈ S, (F.c J) • (J.val.toSet.indicator')) = ∑ J ∈ S, F.c J * |J.val|ₗ := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have hzero : (0 : ℝ → ℝ) = (0 : ℝ) • f := by ext x; simp
        have h0_int : RiemannIntegrableOn (0 : ℝ → ℝ) I := by rw [hzero]; exact hf.smul 0
        refine ⟨h0_int, ?_⟩
        rw [hzero, hsmul 0 f hf, zero_smul]
      | @insert J S' hJ ih =>
        rw [Finset.sum_insert hJ, Finset.sum_insert hJ]
        have h_term_int : RiemannIntegrableOn ((F.c J) • (J.val.toSet.indicator')) I :=
          (hJ_int J.val J.property).smul (F.c J)
        refine ⟨h_term_int.add ih.1, ?_⟩
        rw [hadd _ _ h_term_int ih.1, hsmul (F.c J) _ (hJ_int J.val J.property), ih.2]
        have hE_J := (IsElementary.box (J.val : Box 1)).jordanMeasurable
        have hJ_sub : J.val.toSet ⊆ I.toSet := by
          rw [F.cover]; exact fun x hx => Set.mem_biUnion J.property hx
        have hE_J' : JordanMeasurable (Real.equiv_EuclideanSpace' '' J.val.toSet) := by
          rw [← BoundedInterval.coe_of_box]; exact hE_J
        rw [hindicator J.val.toSet hE_J' hJ_sub]
        have hmeas_eq : hE_J'.measure = |J.val|ₗ := by
          have hJ_elem : IsElementary (Real.equiv_EuclideanSpace' '' J.val.toSet) := by
            rw [← BoundedInterval.coe_of_box]
            exact IsElementary.box (J.val : Box 1)
          have h1 : hE_J'.measure = hJ_elem.measure := by
            rw [← JordanMeasurable.mes_of_elementary hJ_elem]
          have h2 : hJ_elem.measure = (IsElementary.box (J.val : Box 1)).measure :=
            IsElementary.measure_eq_of_set_eq hJ_elem _ (BoundedInterval.coe_of_box J.val).symm
          rw [h1, h2, IsElementary.measure_of_box, Box.volume_of_interval]
        rw [hmeas_eq, smul_eq_mul]
    obtain ⟨hS_int, hS_eq⟩ := h_sum_int Finset.univ
    have h_eq_on_I : ∀ x ∈ I.toSet, F.f x = (∑ J : F.T, (F.c J) • (J.val.toSet.indicator')) x := by
      intro x hx
      rw [F.cover] at hx
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨J₀, hJ₀, hxJ₀⟩ := hx
      rw [F.const ⟨J₀, hJ₀⟩ x hxJ₀]
      rw [Finset.sum_apply]
      calc F.c ⟨J₀, hJ₀⟩
          = ∑ J : F.T, (if J = ⟨J₀, hJ₀⟩ then F.c J else 0) := by simp
        _ = ∑ J : F.T, ((F.c J) • J.val.toSet.indicator') x := by
            refine Finset.sum_congr rfl fun J _ => ?_
            by_cases hJ : J = ⟨J₀, hJ₀⟩
            · subst hJ; simp [Set.indicator'_of_mem hxJ₀]
            · have hx_not : x ∉ J.val.toSet := by
                intro hxJ
                have hne_val : J.val ≠ J₀ := fun h => hJ (Subtype.ext h)
                exact Set.disjoint_left.mp (F.disjoint J.property hJ₀ hne_val) hxJ hxJ₀
              simp [hJ, Set.indicator'_of_notMem hx_not]
    have hle1 := hmono F.f _ hF_int hS_int (fun x hx => le_of_eq (h_eq_on_I x hx))
    have hle2 := hmono _ F.f hS_int hF_int (fun x hx => le_of_eq (h_eq_on_I x hx).symm)
    have heq_integ : integ F.f = integ (∑ J : F.T, (F.c J) • (J.val.toSet.indicator')) := le_antisymm hle1 hle2
    rw [heq_integ, hS_eq]
    rfl
  obtain ⟨M, hM⟩ := RiemannIntegrable.bounded hf
  have hd := (RiemannIntegrableOn.iff_darbouxIntegrable ⟨M, hM⟩).mp hf
  have hRI_eq : riemannIntegral f I = LowerDarbouxIntegral f I := riemann_integral_eq_darboux_integral hf
  have h_darboux_eq : LowerDarbouxIntegral f I = UpperDarbouxIntegral f I := hd.2.2.2
  have hRI_upp : riemannIntegral f I = UpperDarbouxIntegral f I := hRI_eq.trans h_darboux_eq
  have h_low_ne : ({ r | ∃ g : PiecewiseConstantFunction I, g.integral = r ∧ ∀ x ∈ I.toSet, g.f x ≤ f x } : Set ℝ).Nonempty := by
    let g0 := PiecewiseConstantFunction.mkConst I (-M)
    exact ⟨g0.integral, g0, rfl, fun x hx => (abs_le.mp (hM x hx)).1⟩
  have h_upp_ne : ({ r | ∃ h : PiecewiseConstantFunction I, h.integral = r ∧ ∀ x ∈ I.toSet, f x ≤ h.f x } : Set ℝ).Nonempty := by
    let h0 := PiecewiseConstantFunction.mkConst I M
    exact ⟨h0.integral, h0, rfl, fun x hx => (abs_le.mp (hM x hx)).2⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r_hi, ⟨h, rfl, hh_ge⟩, hr_hi⟩ := exists_lt_of_csInf_lt h_upp_ne (by
      change UpperDarbouxIntegral f I < riemannIntegral f I + ε
      rw [hRI_upp]; exact lt_add_of_pos_right _ hε)
    have hh_int := (PiecewiseConstantFunction.riemannIntegrable hIcc hne h).1
    have hle := hmono f h.f hf hh_int hh_ge
    rw [h_pc_eq h] at hle
    change h.integral < riemannIntegral f I + ε at hr_hi
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r_lo, ⟨g, rfl, hg_le⟩, hr_lo⟩ := exists_lt_of_lt_csSup h_low_ne (by
      change riemannIntegral f I - ε < LowerDarbouxIntegral f I
      rw [hRI_eq]; exact sub_lt_self _ hε)
    have hg_int := (PiecewiseConstantFunction.riemannIntegrable hIcc hne g).1
    have hle := hmono g.f f hg_int hf hg_le
    rw [h_pc_eq g] at hle
    change riemannIntegral f I - ε < g.integral at hr_lo
    linarith

end

private def upperGraph (f : ℝ → ℝ) (I : BoundedInterval) : Set (EuclideanSpace' 2) :=
  { p : EuclideanSpace' 2 | p 0 ∈ I.toSet ∧ 0 ≤ p 1 ∧ p 1 ≤ f (p 0) }

private def lowerGraph (f : ℝ → ℝ) (I : BoundedInterval) : Set (EuclideanSpace' 2) :=
  { p : EuclideanSpace' 2 | p 0 ∈ I.toSet ∧ f (p 0) ≤ p 1 ∧ p 1 ≤ 0 }

private def boxUpper (J : BoundedInterval) (c : ℝ) : Box 2 where
  side := fun i => if i = 0 then J else BoundedInterval.Icc 0 c

private lemma mem_boxUpper {J : BoundedInterval} {c : ℝ} {p : EuclideanSpace' 2} :
    p ∈ (boxUpper J c).toSet ↔ p 0 ∈ J.toSet ∧ 0 ≤ p 1 ∧ p 1 ≤ c := by
  rw [Box.mem_toSet, Fin.forall_fin_two]
  change p 0 ∈ J.toSet ∧ p 1 ∈ (BoundedInterval.Icc 0 c).toSet ↔ _
  rw [BoundedInterval.set_Icc, Set.mem_Icc]

private lemma volume_boxUpper (J : BoundedInterval) (c : ℝ) :
    |(boxUpper J c)|ᵥ = |J|ₗ * max c 0 := by
  rw [Box.volume, Fin.prod_univ_two]
  change |J|ₗ * |BoundedInterval.Icc 0 c|ₗ = |J|ₗ * max c 0
  congr 1
  unfold BoundedInterval.length
  dsimp only [BoundedInterval.a, BoundedInterval.b]
  simp [sub_zero]

private def boxLower (J : BoundedInterval) (c : ℝ) : Box 2 where
  side := fun i => if i = 0 then J else BoundedInterval.Icc c 0

private lemma mem_boxLower {J : BoundedInterval} {c : ℝ} {p : EuclideanSpace' 2} :
    p ∈ (boxLower J c).toSet ↔ p 0 ∈ J.toSet ∧ c ≤ p 1 ∧ p 1 ≤ 0 := by
  rw [Box.mem_toSet, Fin.forall_fin_two]
  change p 0 ∈ J.toSet ∧ p 1 ∈ (BoundedInterval.Icc c 0).toSet ↔ _
  rw [BoundedInterval.set_Icc, Set.mem_Icc]

private lemma volume_boxLower (J : BoundedInterval) (c : ℝ) :
    |(boxLower J c)|ᵥ = |J|ₗ * max (-c) 0 := by
  rw [Box.volume, Fin.prod_univ_two]
  change |J|ₗ * |BoundedInterval.Icc c 0|ₗ = |J|ₗ * max (-c) 0
  congr 1
  unfold BoundedInterval.length
  dsimp only [BoundedInterval.a, BoundedInterval.b]
  simp [zero_sub]

private def PiecewiseConstantFunction.posPart {I : BoundedInterval}
    (F : PiecewiseConstantFunction I) : PiecewiseConstantFunction I where
  f := fun x => max (F.f x) 0
  T := F.T
  c := fun J => max (F.c J) 0
  disjoint := F.disjoint
  cover := F.cover
  const := fun J x hx => by rw [F.const J x hx]

private def PiecewiseConstantFunction.negPart {I : BoundedInterval}
    (F : PiecewiseConstantFunction I) : PiecewiseConstantFunction I where
  f := fun x => max (-F.f x) 0
  T := F.T
  c := fun J => max (-F.c J) 0
  disjoint := F.disjoint
  cover := F.cover
  const := fun J x hx => by rw [F.const J x hx]

private lemma PiecewiseConstantFunction.integral_eq_pos_sub_neg {I : BoundedInterval}
    (F : PiecewiseConstantFunction I) :
    F.integral = F.posPart.integral - F.negPart.integral := by
  unfold PiecewiseConstantFunction.integral PiecewiseConstantFunction.posPart PiecewiseConstantFunction.negPart
  dsimp only
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hc : F.c J = max (F.c J) 0 - max (-(F.c J)) 0 := by
    by_cases h : 0 ≤ F.c J
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · have h' : F.c J ≤ 0 := le_of_not_ge h
      rw [max_eq_right h', max_eq_left (neg_nonneg.mpr h'), zero_sub, neg_neg]
  conv_lhs => rw [hc]
  ring

private lemma isElementary_upperGraph_pc {I : BoundedInterval} (F : PiecewiseConstantFunction I) :
    ∃ hE : IsElementary (upperGraph F.f I), hE.measure = F.posPart.integral := by
  classical
  let φ : F.T → Box 2 := fun J => boxUpper J.val (F.c J)
  have hφ_inj : Function.Injective φ := by
    intro J₁ J₂ h
    have hside : (φ J₁).side 0 = (φ J₂).side 0 := by rw [h]
    dsimp [φ, boxUpper] at hside
    exact Subtype.ext hside
  let S : Finset (Box 2) := F.T.attach.image φ
  have hS_disj : (S : Set (Box 2)).PairwiseDisjoint Box.toSet := by
    rw [Set.pairwiseDisjoint_iff]
    intro B₁ hB₁ B₂ hB₂ hne
    simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_attach, true_and] at hB₁ hB₂
    obtain ⟨J₁, rfl⟩ := hB₁
    obtain ⟨J₂, rfl⟩ := hB₂
    by_cases hJ : J₁ = J₂
    · rw [hJ]
    · exfalso
      obtain ⟨p, hp₁, hp₂⟩ := hne
      rw [mem_boxUpper] at hp₁ hp₂
      have hJval : J₁.val ≠ J₂.val := fun h => hJ (Subtype.ext h)
      exact Set.disjoint_left.mp (F.disjoint J₁.property J₂.property hJval) hp₁.1 hp₂.1
  have hS_eq : upperGraph F.f I = ⋃ B ∈ S, B.toSet := by
    ext p
    constructor
    · intro hp
      rw [upperGraph] at hp
      obtain ⟨hpI, hp0, hpf⟩ := hp
      rw [F.cover] at hpI
      simp only [Set.mem_iUnion, exists_prop] at hpI
      obtain ⟨J, hJ, hpJ⟩ := hpI
      refine Set.mem_biUnion (Finset.mem_image_of_mem φ (Finset.mem_attach _ ⟨J, hJ⟩)) ?_
      rw [mem_boxUpper]
      rw [← F.const ⟨J, hJ⟩ (p 0) hpJ]
      exact ⟨hpJ, hp0, hpf⟩
    · intro hp
      obtain ⟨B, hB, hpB⟩ := Set.mem_iUnion₂.mp hp
      simp only [S, Finset.mem_image, Finset.mem_attach, true_and] at hB
      obtain ⟨J, rfl⟩ := hB
      rw [mem_boxUpper] at hpB
      refine ⟨?_, hpB.2.1, ?_⟩
      · rw [F.cover]; exact Set.mem_biUnion J.property hpB.1
      · rw [F.const J (p 0) hpB.1]; exact hpB.2.2
  have hE : IsElementary (upperGraph F.f I) := ⟨S, hS_eq⟩
  refine ⟨hE, ?_⟩
  rw [hE.measure_eq hS_disj hS_eq]
  rw [Finset.sum_image (fun J₁ _ J₂ _ h => hφ_inj h)]
  unfold PiecewiseConstantFunction.posPart PiecewiseConstantFunction.integral
  change ∑ x ∈ F.T.attach, (φ x).volume = ∑ x : F.T, max (F.c x) 0 * |x.val|ₗ
  rw [← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun J _ => ?_
  dsimp only [φ]
  rw [volume_boxUpper]
  ring

private lemma isElementary_lowerGraph_pc {I : BoundedInterval} (F : PiecewiseConstantFunction I) :
    ∃ hE : IsElementary (lowerGraph F.f I), hE.measure = F.negPart.integral := by
  classical
  let φ : F.T → Box 2 := fun J => boxLower J.val (F.c J)
  have hφ_inj : Function.Injective φ := by
    intro J₁ J₂ h
    have hside : (φ J₁).side 0 = (φ J₂).side 0 := by rw [h]
    dsimp [φ, boxLower] at hside
    exact Subtype.ext hside
  let S : Finset (Box 2) := F.T.attach.image φ
  have hS_disj : (S : Set (Box 2)).PairwiseDisjoint Box.toSet := by
    rw [Set.pairwiseDisjoint_iff]
    intro B₁ hB₁ B₂ hB₂ hne
    simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_attach, true_and] at hB₁ hB₂
    obtain ⟨J₁, rfl⟩ := hB₁
    obtain ⟨J₂, rfl⟩ := hB₂
    by_cases hJ : J₁ = J₂
    · rw [hJ]
    · exfalso
      obtain ⟨p, hp₁, hp₂⟩ := hne
      rw [mem_boxLower] at hp₁ hp₂
      have hJval : J₁.val ≠ J₂.val := fun h => hJ (Subtype.ext h)
      exact Set.disjoint_left.mp (F.disjoint J₁.property J₂.property hJval) hp₁.1 hp₂.1
  have hS_eq : lowerGraph F.f I = ⋃ B ∈ S, B.toSet := by
    ext p
    constructor
    · intro hp
      rw [lowerGraph] at hp
      obtain ⟨hpI, hpf, hp0⟩ := hp
      rw [F.cover] at hpI
      simp only [Set.mem_iUnion, exists_prop] at hpI
      obtain ⟨J, hJ, hpJ⟩ := hpI
      refine Set.mem_biUnion (Finset.mem_image_of_mem φ (Finset.mem_attach _ ⟨J, hJ⟩)) ?_
      rw [mem_boxLower]
      rw [← F.const ⟨J, hJ⟩ (p 0) hpJ]
      exact ⟨hpJ, hpf, hp0⟩
    · intro hp
      obtain ⟨B, hB, hpB⟩ := Set.mem_iUnion₂.mp hp
      simp only [S, Finset.mem_image, Finset.mem_attach, true_and] at hB
      obtain ⟨J, rfl⟩ := hB
      rw [mem_boxLower] at hpB
      refine ⟨?_, ?_, hpB.2.2⟩
      · rw [F.cover]; exact Set.mem_biUnion J.property hpB.1
      · rw [F.const J (p 0) hpB.1]; exact hpB.2.1
  have hE : IsElementary (lowerGraph F.f I) := ⟨S, hS_eq⟩
  refine ⟨hE, ?_⟩
  rw [hE.measure_eq hS_disj hS_eq]
  rw [Finset.sum_image (fun J₁ _ J₂ _ h => hφ_inj h)]
  unfold PiecewiseConstantFunction.negPart PiecewiseConstantFunction.integral
  change ∑ x ∈ F.T.attach, (φ x).volume = ∑ x : F.T, max (-(F.c x)) 0 * |x.val|ₗ
  rw [← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun J _ => ?_
  dsimp only [φ]
  rw [volume_boxLower]
  ring

private lemma upperGraph_isBounded {I : BoundedInterval} {f : ℝ → ℝ}
    (hbound : ∃ M, ∀ x ∈ I, |f x| ≤ M) :
    Bornology.IsBounded (upperGraph f I) := by
  obtain ⟨M, hM⟩ := hbound
  refine (IsElementary.box (boxUpper I |M|)).isBounded.subset fun p hp => ?_
  rw [mem_boxUpper]
  refine ⟨hp.1, hp.2.1, le_trans hp.2.2 (le_trans (le_abs_self _) (le_trans (hM (p 0) hp.1) (le_abs_self _)))⟩

private lemma lowerGraph_isBounded {I : BoundedInterval} {f : ℝ → ℝ}
    (hbound : ∃ M, ∀ x ∈ I, |f x| ≤ M) :
    Bornology.IsBounded (lowerGraph f I) := by
  obtain ⟨M, hM⟩ := hbound
  refine (IsElementary.box (boxLower I (-|M|))).isBounded.subset fun p hp => ?_
  rw [mem_boxLower]
  refine ⟨hp.1, ?_, hp.2.2⟩
  have h1 : |f (p 0)| ≤ |M| := le_trans (hM (p 0) hp.1) (le_abs_self _)
  have h2 := (abs_le.mp h1).1
  linarith [hp.2.1]

private lemma upperGraph_mono {I : BoundedInterval} {f g : ℝ → ℝ}
    (hle : ∀ x ∈ I.toSet, f x ≤ g x) :
    upperGraph f I ⊆ upperGraph g I := by
  intro p hp
  exact ⟨hp.1, hp.2.1, le_trans hp.2.2 (hle (p 0) hp.1)⟩

private lemma lowerGraph_mono {I : BoundedInterval} {f g : ℝ → ℝ}
    (hle : ∀ x ∈ I.toSet, f x ≤ g x) :
    lowerGraph g I ⊆ lowerGraph f I := by
  intro p hp
  exact ⟨hp.1, le_trans (hle (p 0) hp.1) hp.2.1, hp.2.2⟩

private lemma darboux_approx_pc {I : BoundedInterval} {f : ℝ → ℝ}
    (hd : DarbouxIntegrableOn f I) {ε : ℝ} (hε : 0 < ε) :
    ∃ g h : PiecewiseConstantFunction I,
      (∀ x ∈ I.toSet, g.f x ≤ f x) ∧
      (∀ x ∈ I.toSet, f x ≤ h.f x) ∧
      g.integral ≤ LowerDarbouxIntegral f I ∧
      UpperDarbouxIntegral f I ≤ h.integral ∧
      h.integral - g.integral ≤ ε := by
  obtain ⟨_, hne, ⟨M, hM⟩, h_darboux⟩ := hd
  have hM' : ∀ x ∈ I, |f x| ≤ M := hM
  have h_low_ne : ({ r | ∃ g : PiecewiseConstantFunction I, g.integral = r ∧ ∀ x ∈ I.toSet, g.f x ≤ f x } : Set ℝ).Nonempty := by
    let g0 := PiecewiseConstantFunction.mkConst I (-M)
    refine ⟨g0.integral, g0, rfl, fun x hx => ?_⟩
    simp only [g0, PiecewiseConstantFunction.mkConst]
    exact (abs_le.mp (hM x hx)).1
  have h_upp_ne : ({ r | ∃ h : PiecewiseConstantFunction I, h.integral = r ∧ ∀ x ∈ I.toSet, f x ≤ h.f x } : Set ℝ).Nonempty := by
    let h0 := PiecewiseConstantFunction.mkConst I M
    refine ⟨h0.integral, h0, rfl, fun x hx => ?_⟩
    simp only [h0, PiecewiseConstantFunction.mkConst]
    exact (abs_le.mp (hM x hx)).2
  obtain ⟨r_lo, ⟨g, rfl, hg_le⟩, hr_lo⟩ := exists_lt_of_lt_csSup h_low_ne
    (sub_lt_self (LowerDarbouxIntegral f I) (half_pos hε))
  obtain ⟨r_hi, ⟨h, rfl, hh_ge⟩, hr_hi⟩ := exists_lt_of_csInf_lt h_upp_ne
    (lt_add_of_pos_right (UpperDarbouxIntegral f I) (half_pos hε))
  refine ⟨g, h, hg_le, hh_ge, ?_, ?_, ?_⟩
  · exact le_csSup (LowerDarbouxIntegral.bddAbove M hM') ⟨g, rfl, hg_le⟩
  · exact csInf_le (UpperDarbouxIntegral.bddBelow M hM') ⟨h, rfl, hh_ge⟩
  · linarith [show LowerDarbouxIntegral f I - ε / 2 < g.integral from hr_lo,
      show h.integral < UpperDarbouxIntegral f I + ε / 2 from hr_hi, h_darboux]

private def BoundedInterval.negInterval : BoundedInterval → BoundedInterval
  | BoundedInterval.Ioo a b => BoundedInterval.Ioo (-b) (-a)
  | BoundedInterval.Icc a b => BoundedInterval.Icc (-b) (-a)
  | BoundedInterval.Ioc a b => BoundedInterval.Ico (-b) (-a)
  | BoundedInterval.Ico a b => BoundedInterval.Ioc (-b) (-a)

private lemma BoundedInterval.mem_negInterval {J : BoundedInterval} {x : ℝ} :
    x ∈ J.negInterval.toSet ↔ -x ∈ J.toSet := by
  cases J <;> simp only [BoundedInterval.negInterval, BoundedInterval.set_Ioo,
    BoundedInterval.set_Icc, BoundedInterval.set_Ioc, BoundedInterval.set_Ico,
    Set.mem_Ioo, Set.mem_Icc, Set.mem_Ioc, Set.mem_Ico] <;>
    constructor <;> intro h <;> constructor <;> linarith

private lemma BoundedInterval.length_negInterval (J : BoundedInterval) :
    |J.negInterval|ₗ = |J|ₗ := by
  cases J with
  | Ioo a b | Icc a b | Ioc a b | Ico a b =>
    unfold BoundedInterval.negInterval BoundedInterval.length
    dsimp only [BoundedInterval.a, BoundedInterval.b]
    congr 1
    ring

private def reflectY (p : EuclideanSpace' 2) : EuclideanSpace' 2 :=
  .toLp 2 (fun i : Fin 2 => if i = 0 then p 0 else -p 1)

private lemma reflectY_apply_0 (p : EuclideanSpace' 2) : (reflectY p) 0 = p 0 := rfl
private lemma reflectY_apply_1 (p : EuclideanSpace' 2) : (reflectY p) 1 = -p 1 := rfl

private lemma reflectY_involutive (p : EuclideanSpace' 2) : reflectY (reflectY p) = p := by
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · simp [reflectY]

private lemma reflectY_box_eq (B : Box 2) :
    reflectY '' B.toSet = (⟨fun i => if i = 0 then B.side 0 else (B.side 1).negInterval⟩ : Box 2).toSet := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [Box.mem_toSet]
    intro i
    fin_cases i
    · simpa [reflectY] using hq 0
    · simpa [reflectY, BoundedInterval.mem_negInterval] using hq 1
  · intro hp
    refine ⟨reflectY p, ?_, reflectY_involutive p⟩
    rw [Box.mem_toSet] at hp ⊢
    intro i
    fin_cases i
    · simpa [reflectY] using hp 0
    · have hp1 := hp 1
      have hne : (1 : Fin 2) ≠ 0 := by decide
      dsimp only at hp1
      rw [ite_eq_right (fun h => absurd h hne), BoundedInterval.mem_negInterval] at hp1
      exact hp1

private lemma reflectY_isElementary {E : Set (EuclideanSpace' 2)} (hE : IsElementary E) :
    IsElementary (reflectY '' E) := by
  classical
  obtain ⟨S, rfl⟩ := hE
  refine ⟨S.image (fun B => (⟨fun i => if i = 0 then B.side 0 else (B.side 1).negInterval⟩ : Box 2)), ?_⟩
  ext p
  simp only [Set.mem_image, Set.mem_iUnion, Finset.mem_image, exists_prop]
  constructor
  · rintro ⟨q, ⟨B, hB, hqB⟩, rfl⟩
    refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
    rw [← reflectY_box_eq]
    exact ⟨q, hqB, rfl⟩
  · rintro ⟨B', ⟨B, hB, rfl⟩, hpB'⟩
    rw [← reflectY_box_eq] at hpB'
    obtain ⟨q, hqB, rfl⟩ := hpB'
    exact ⟨q, ⟨B, hB, hqB⟩, rfl⟩

private lemma reflectY_measure {E : Set (EuclideanSpace' 2)} (hE : IsElementary E) :
    (reflectY_isElementary hE).measure = hE.measure := by
  classical
  obtain ⟨T, hT_disj, hT_eq⟩ := hE.partition
  let rBox : Box 2 → Box 2 := fun B => ⟨fun i => if i = 0 then B.side 0 else (B.side 1).negInterval⟩
  have hrBox_inj : Function.Injective rBox := by
    intro B₁ B₂ h
    ext i
    have hi : (rBox B₁).side i = (rBox B₂).side i := by rw [h]
    fin_cases i
    · simpa [rBox] using hi
    · dsimp [rBox] at hi
      change B₁.side 1 = B₂.side 1
      cases h1 : B₁.side 1 <;> cases h2 : B₂.side 1 <;>
        simp [BoundedInterval.negInterval, h1, h2] at hi <;>
        simp [hi.1, hi.2]
  let T' : Finset (Box 2) := T.image rBox
  have hT'_disj : (T' : Set (Box 2)).PairwiseDisjoint Box.toSet := by
    rw [Set.pairwiseDisjoint_iff]
    intro B₁' hB₁' B₂' hB₂' hne
    simp only [Finset.mem_coe, T', Finset.mem_image] at hB₁' hB₂'
    obtain ⟨B₁, hB₁, rfl⟩ := hB₁'
    obtain ⟨B₂, hB₂, rfl⟩ := hB₂'
    by_cases hB : B₁ = B₂
    · rw [hB]
    · exfalso
      obtain ⟨p, hp₁, hp₂⟩ := hne
      rw [← reflectY_box_eq] at hp₁ hp₂
      obtain ⟨q₁, hq₁, rfl⟩ := hp₁
      obtain ⟨q₂, hq₂, hqeq⟩ := hp₂
      have hq_eq : q₁ = q₂ := by
        rw [← reflectY_involutive q₁, ← hqeq, reflectY_involutive]
      subst hq_eq
      exact Set.disjoint_left.mp (hT_disj hB₁ hB₂ hB) hq₁ hq₂
  have hT'_eq : reflectY '' E = ⋃ B' ∈ T', B'.toSet := by
    rw [hT_eq]
    ext p
    simp only [Set.mem_image, Set.mem_iUnion, T', Finset.mem_image, exists_prop]
    constructor
    · rintro ⟨q, ⟨B, hB, hqB⟩, rfl⟩
      refine ⟨rBox B, ⟨B, hB, rfl⟩, ?_⟩
      rw [← reflectY_box_eq]
      exact ⟨q, hqB, rfl⟩
    · rintro ⟨B', ⟨B, hB, rfl⟩, hpB'⟩
      rw [← reflectY_box_eq] at hpB'
      obtain ⟨q, hqB, rfl⟩ := hpB'
      exact ⟨q, ⟨B, hB, hqB⟩, rfl⟩
  rw [(reflectY_isElementary hE).measure_eq hT'_disj hT'_eq]
  rw [hE.measure_eq hT_disj hT_eq]
  rw [Finset.sum_image (fun B₁ _ B₂ _ h => hrBox_inj h)]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [Box.volume, Fin.prod_univ_two, rBox, ite_true, ite_eq_right (fun h => absurd h hne),
    BoundedInterval.length_negInterval]

private lemma reflectY_jordanMeasurable {E : Set (EuclideanSpace' 2)} (hE : JordanMeasurable E) :
    JordanMeasurable (reflectY '' E) := by
  have h_out1 := (JordanMeasurable.equiv hE.1).out 1 2
  have h_bdd : Bornology.IsBounded (reflectY '' E) := by
    obtain ⟨_, B₀, _, hB₀, _, hEB₀, _⟩ := h_out1.mp hE 1 zero_lt_one
    exact (reflectY_isElementary hB₀).isBounded.subset (Set.image_mono hEB₀)
  have h_out2 := (JordanMeasurable.equiv h_bdd).out 1 2
  refine h_out2.mpr fun ε hε => ?_
  obtain ⟨A, B, hA, hB, hAE, hEB, hdiff⟩ := h_out1.mp hE ε hε
  refine ⟨reflectY '' A, reflectY '' B, reflectY_isElementary hA, reflectY_isElementary hB,
    Set.image_mono hAE, Set.image_mono hEB, ?_⟩
  have hA'_sub_B' : reflectY '' A ⊆ reflectY '' B := Set.image_mono (hAE.trans hEB)
  have hadd1 := IsElementary.measure_of_disjUnion hA (hB.sdiff hA) disjoint_sdiff_self_right
  have heq1 := IsElementary.measure_eq_of_set_eq (hA.union (hB.sdiff hA)) hB
    (Set.union_sdiff_cancel (hAE.trans hEB))
  have hA' := reflectY_isElementary hA
  have hB' := reflectY_isElementary hB
  have hadd2 := IsElementary.measure_of_disjUnion hA' (hB'.sdiff hA') disjoint_sdiff_self_right
  have heq2 := IsElementary.measure_eq_of_set_eq (hA'.union (hB'.sdiff hA')) hB'
    (Set.union_sdiff_cancel hA'_sub_B')
  have hA_eq : hA'.measure = hA.measure := reflectY_measure hA
  have hB_eq : hB'.measure = hB.measure := reflectY_measure hB
  linarith

private lemma upperGraph_neg_eq (f : ℝ → ℝ) (I : BoundedInterval) :
    upperGraph (-f) I = reflectY '' lowerGraph f I := by
  ext p
  constructor
  · intro hp
    refine ⟨reflectY p, ?_, reflectY_involutive p⟩
    refine ⟨hp.1, ?_, ?_⟩
    · rw [reflectY_apply_0, reflectY_apply_1]
      have h := hp.2.2
      dsimp only [Pi.neg_apply] at h
      linarith
    · rw [reflectY_apply_1]
      linarith [hp.2.1]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨hq.1, ?_, ?_⟩
    · rw [reflectY_apply_1]
      linarith [hq.2.2]
    · rw [reflectY_apply_0, reflectY_apply_1]
      dsimp only [Pi.neg_apply]
      linarith [hq.2.1]

private lemma riemannIntegrableOn_posPart_of_upperGraph {I : BoundedInterval}
    (hI : I = Icc I.a I.b) (hnonempty : I.toSet.Nonempty)
    {f : ℝ → ℝ} (hf : ∃ M, ∀ x ∈ I.toSet, |f x| ≤ M)
    (hU : JordanMeasurable (upperGraph f I)) :
    RiemannIntegrableOn (fun x => max (f x) 0) I := by
  classical
  obtain ⟨M, hM⟩ := hf
  have ⟨x₀, hx₀⟩ := hnonempty
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM x₀ hx₀)
  let fpos : ℝ → ℝ := fun x => max (f x) 0
  have hM_pos : ∀ x ∈ I, |fpos x| ≤ M := by
    intro x hx
    have hx' : x ∈ I.toSet := hx
    have hfx := (abs_le.mp (hM x hx')).2
    have h0 : 0 ≤ fpos x := le_max_right _ _
    have h1 : fpos x ≤ M := max_le hfx hM_nn
    rw [abs_of_nonneg h0]
    exact h1
  have hbound_pos : ∃ M', ∀ x ∈ I, |fpos x| ≤ M' := ⟨M, hM_pos⟩
  rw [RiemannIntegrableOn.iff_darbouxIntegrable hbound_pos]
  refine ⟨hI, hnonempty, hbound_pos, le_antisymm (lower_darboux_le_upper_darboux hbound_pos) ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h_out := (JordanMeasurable.equiv hU.1).out 1 2
  obtain ⟨A, B₀, hA, hB₀, hA_sub, hB₀_sup, hdiff⟩ := h_out.mp hU ε hε
  let U_box : Box 2 := boxUpper I M
  let B := B₀ ∩ U_box.toSet
  have hB : IsElementary B := hB₀.inter (IsElementary.box U_box)
  have hB_sup : upperGraph f I ⊆ B := by
    intro p hp
    refine ⟨hB₀_sup hp, ?_⟩
    rw [mem_boxUpper]
    exact ⟨hp.1, hp.2.1, le_trans hp.2.2 (abs_le.mp (hM (p 0) hp.1)).2⟩
  have hB_le : hB.measure ≤ hB₀.measure := IsElementary.measure_mono hB hB₀ Set.inter_subset_left
  have hBA_diff : hB.measure - hA.measure ≤ ε := by
    have hadd := IsElementary.measure_of_disjUnion hA (hB₀.sdiff hA) disjoint_sdiff_self_right
    have heq := IsElementary.measure_eq_of_set_eq (hA.union (hB₀.sdiff hA)) hB₀
      (Set.union_sdiff_cancel (hA_sub.trans hB₀_sup))
    linarith
  obtain ⟨T_A₀, hT_A₀_disj, hT_A₀_eq⟩ := hA.partition
  obtain ⟨T_B₀, hT_B₀_disj, hT_B₀_eq⟩ := hB.partition
  let T_A : Finset (Box 2) := T_A₀.filter (fun Q => Q.toSet.Nonempty)
  let T_B : Finset (Box 2) := T_B₀.filter (fun Q => Q.toSet.Nonempty)
  have hT_A_disj : (T_A : Set (Box 2)).PairwiseDisjoint Box.toSet :=
    hT_A₀_disj.subset (Finset.filter_subset _ _)
  have hT_B_disj : (T_B : Set (Box 2)).PairwiseDisjoint Box.toSet :=
    hT_B₀_disj.subset (Finset.filter_subset _ _)
  have hT_A_eq : A = ⋃ Q ∈ T_A, Q.toSet := by
    rw [hT_A₀_eq]
    ext p
    simp only [Set.mem_iUnion, Finset.mem_filter, T_A]
    constructor
    · rintro ⟨Q, hQ, hpQ⟩
      exact ⟨Q, ⟨hQ, p, hpQ⟩, hpQ⟩
    · rintro ⟨Q, ⟨hQ, _⟩, hpQ⟩
      exact ⟨Q, hQ, hpQ⟩
  have hT_B_eq : B = ⋃ Q ∈ T_B, Q.toSet := by
    rw [hT_B₀_eq]
    ext p
    simp only [Set.mem_iUnion, Finset.mem_filter, T_B]
    constructor
    · rintro ⟨Q, hQ, hpQ⟩
      exact ⟨Q, ⟨hQ, p, hpQ⟩, hpQ⟩
    · rintro ⟨Q, ⟨hQ, _⟩, hpQ⟩
      exact ⟨Q, hQ, hpQ⟩
  have hA_meas : hA.measure = ∑ Q ∈ T_A, |Q|ᵥ := hA.measure_eq hT_A_disj hT_A_eq
  have hB_meas : hB.measure = ∑ Q ∈ T_B, |Q|ᵥ := hB.measure_eq hT_B_disj hT_B_eq
  have hA_side0 : ∀ Q ∈ T_A, (Q.side 0).toSet ⊆ I.toSet := by
    intro Q hQ x hx
    obtain ⟨_, p, hp⟩ := Finset.mem_filter.mp hQ
    let q : EuclideanSpace' 2 := .toLp 2 (fun i : Fin 2 => if i = 0 then x else p 1)
    have hqQ : q ∈ Q.toSet := by
      rw [Box.mem_toSet]; intro i; fin_cases i
      · exact hx
      · exact hp 1
    have hqA : q ∈ A := by rw [hT_A_eq]; exact Set.mem_biUnion hQ hqQ
    exact (hA_sub hqA).1
  have hB_side0 : ∀ Q ∈ T_B, (Q.side 0).toSet ⊆ I.toSet := by
    intro Q hQ x hx
    obtain ⟨_, p, hp⟩ := Finset.mem_filter.mp hQ
    let q : EuclideanSpace' 2 := .toLp 2 (fun i : Fin 2 => if i = 0 then x else p 1)
    have hqQ : q ∈ Q.toSet := by
      rw [Box.mem_toSet]; intro i; fin_cases i
      · exact hx
      · exact hp 1
    have hqB : q ∈ B := by rw [hT_B_eq]; exact Set.mem_biUnion hQ hqQ
    have hqU := hqB.2
    rw [mem_boxUpper] at hqU
    exact hqU.1
  let S_x : Finset BoundedInterval := insert I (T_A.image (fun Q => Q.side 0) ∪ T_B.image (fun Q => Q.side 0))
  obtain ⟨T, hT_disj, hT_ref⟩ := BoundedInterval.partition S_x
  let T_I : Finset BoundedInterval := T.filter (fun K => K.toSet ⊆ I.toSet ∧ K.toSet.Nonempty)
  have hT_I_disj : (T_I : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet :=
    hT_disj.subset (Finset.filter_subset _ _)
  have hT_I_cover : I.toSet = ⋃ K ∈ T_I, K.toSet := by
    obtain ⟨U_I, hU_I⟩ := hT_ref I (Finset.mem_insert_self _ _)
    ext x
    constructor
    · intro hx
      rw [hU_I] at hx
      obtain ⟨K, hKU, hxK⟩ := Set.mem_iUnion₂.mp hx
      have hKI : K.val.toSet ⊆ I.toSet := fun y hy => by
        rw [hU_I]; exact Set.mem_biUnion hKU hy
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨K.property, hKI, x, hxK⟩) hxK
    · intro hx
      obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.mp hx
      exact (Finset.mem_filter.mp hK).2.1 hxK
  have h_mem_imp_sub : ∀ J ∈ S_x, ∀ K ∈ T_I, ∀ x ∈ K.toSet, x ∈ J.toSet → K.toSet ⊆ J.toSet := by
    intro J hJ K hK x hxK hxJ
    obtain ⟨U_J, hU_J⟩ := hT_ref J hJ
    rw [hU_J] at hxJ
    obtain ⟨K', hK'U, hxK'⟩ := Set.mem_iUnion₂.mp hxJ
    have hKT : K ∈ T := (Finset.mem_filter.mp hK).1
    have heq : K = K'.val := by
      by_contra hne
      exact Set.disjoint_left.mp (hT_disj hKT K'.property hne) hxK hxK'
    rw [heq, hU_J]
    exact fun y hy => Set.mem_biUnion hK'U hy
  let m_val : BoundedInterval → ℝ := fun K =>
    ∑ Q ∈ T_A.filter (fun Q => K.toSet ⊆ (Q.side 0).toSet), |Q.side 1|ₗ
  let M_val : BoundedInterval → ℝ := fun K =>
    ∑ Q ∈ T_B.filter (fun Q => K.toSet ⊆ (Q.side 0).toSet), |Q.side 1|ₗ
  let g : PiecewiseConstantFunction I :=
    { f := fun x => if hk : ∃ K ∈ T_I, x ∈ K.toSet then m_val hk.choose else 0
      T := T_I
      c := fun K => m_val K.val
      disjoint := hT_I_disj
      cover := hT_I_cover
      const := by
        intro K x hx
        have h1 : ∃ K' ∈ T_I, x ∈ K'.toSet := ⟨K.val, K.property, hx⟩
        have hc1 : h1.choose = K.val := by
          by_contra hne
          exact Set.disjoint_left.mp (hT_I_disj h1.choose_spec.1 K.property hne)
            h1.choose_spec.2 hx
        change (if hk : ∃ K' ∈ T_I, x ∈ K'.toSet then m_val hk.choose else 0) = m_val K.val
        rw [dite_eq_left h1, hc1] }
  let h : PiecewiseConstantFunction I :=
    { f := fun x => if hk : ∃ K ∈ T_I, x ∈ K.toSet then M_val hk.choose else 0
      T := T_I
      c := fun K => M_val K.val
      disjoint := hT_I_disj
      cover := hT_I_cover
      const := by
        intro K x hx
        have h1 : ∃ K' ∈ T_I, x ∈ K'.toSet := ⟨K.val, K.property, hx⟩
        have hc1 : h1.choose = K.val := by
          by_contra hne
          exact Set.disjoint_left.mp (hT_I_disj h1.choose_spec.1 K.property hne)
            h1.choose_spec.2 hx
        change (if hk : ∃ K' ∈ T_I, x ∈ K'.toSet then M_val hk.choose else 0) = M_val K.val
        rw [dite_eq_left h1, hc1] }
  have hg_le : ∀ x ∈ I.toSet, g.f x ≤ fpos x := by
    intro x hx
    have hxcov : x ∈ ⋃ K ∈ T_I, K.toSet := by rwa [← hT_I_cover]
    obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.mp hxcov
    rw [g.const ⟨K, hK⟩ x hxK]
    change m_val K ≤ fpos x
    let T_AK := T_A.filter (fun Q => K.toSet ⊆ (Q.side 0).toSet)
    let φ₁ : Box 2 → Box 1 := fun Q => (Q.side 1 : Box 1)
    have hφ₁_inj : ∀ Q₁ ∈ T_AK, ∀ Q₂ ∈ T_AK, φ₁ Q₁ = φ₁ Q₂ → Q₁ = Q₂ := by
      intro Q₁ hQ₁ Q₂ hQ₂ heq
      have hQ₁A : Q₁ ∈ T_A := (Finset.mem_filter.mp hQ₁).1
      have hQ₂A : Q₂ ∈ T_A := (Finset.mem_filter.mp hQ₂).1
      obtain ⟨_, p₁, hp₁⟩ := Finset.mem_filter.mp hQ₁A
      have hy₁ : p₁ 1 ∈ (Q₁.side 1).toSet := hp₁ 1
      have hside_eq : Q₁.side 1 = Q₂.side 1 := BoundedInterval.toBox_inj.mp heq
      have hy₂ : p₁ 1 ∈ (Q₂.side 1).toSet := hside_eq ▸ hy₁
      let q : EuclideanSpace' 2 := .toLp 2 (fun i : Fin 2 => if i = 0 then x else p₁ 1)
      have hq₁ : q ∈ Q₁.toSet := by
        rw [Box.mem_toSet]; intro i; fin_cases i
        · exact (Finset.mem_filter.mp hQ₁).2 hxK
        · exact hy₁
      have hq₂ : q ∈ Q₂.toSet := by
        rw [Box.mem_toSet]; intro i; fin_cases i
        · exact (Finset.mem_filter.mp hQ₂).2 hxK
        · exact hy₂
      by_contra hne
      exact Set.disjoint_left.mp (hT_A_disj hQ₁A hQ₂A hne) hq₁ hq₂
    let S_AK : Finset (Box 1) := T_AK.image φ₁
    have hS_AK_disj : (S_AK : Set (Box 1)).PairwiseDisjoint Box.toSet := by
      rw [Set.pairwiseDisjoint_iff]
      intro B₁ hB₁ B₂ hB₂ hne
      simp only [Finset.mem_coe, S_AK, Finset.mem_image] at hB₁ hB₂
      obtain ⟨Q₁, hQ₁, rfl⟩ := hB₁
      obtain ⟨Q₂, hQ₂, rfl⟩ := hB₂
      by_cases hQ : Q₁ = Q₂
      · rw [hQ]
      · exfalso
        obtain ⟨y, hy₁, hy₂⟩ := hne
        rw [BoundedInterval.coe_of_box] at hy₁ hy₂
        obtain ⟨y', hy₁', rfl⟩ := hy₁
        obtain ⟨y'', hy₂', hy_eq⟩ := hy₂
        have hy_eq' : y' = y'' := Real.equiv_EuclideanSpace'.injective hy_eq.symm
        subst hy_eq'
        let q : EuclideanSpace' 2 := .toLp 2 (fun i : Fin 2 => if i = 0 then x else y')
        have hq₁ : q ∈ Q₁.toSet := by
          rw [Box.mem_toSet]; intro i; fin_cases i
          · exact (Finset.mem_filter.mp hQ₁).2 hxK
          · exact hy₁'
        have hq₂ : q ∈ Q₂.toSet := by
          rw [Box.mem_toSet]; intro i; fin_cases i
          · exact (Finset.mem_filter.mp hQ₂).2 hxK
          · exact hy₂'
        exact Set.disjoint_left.mp (hT_A_disj (Finset.mem_filter.mp hQ₁).1
          (Finset.mem_filter.mp hQ₂).1 hQ) hq₁ hq₂
    have hElem_AK : IsElementary (⋃ B ∈ S_AK, B.toSet) := ⟨S_AK, rfl⟩
    let target : Box 1 := ((BoundedInterval.Icc 0 (fpos x) : BoundedInterval) : Box 1)
    have h_sub_target : (⋃ B ∈ S_AK, B.toSet) ⊆ target.toSet := by
      intro y hy
      obtain ⟨B, hB, hyB⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hB
      rw [BoundedInterval.coe_of_box] at hyB ⊢
      obtain ⟨y', hy', rfl⟩ := hyB
      refine ⟨y', ?_, rfl⟩
      rw [BoundedInterval.set_Icc, Set.mem_Icc]
      let q : EuclideanSpace' 2 := .toLp 2 (fun i : Fin 2 => if i = 0 then x else y')
      have hqQ : q ∈ Q.toSet := by
        rw [Box.mem_toSet]; intro i; fin_cases i
        · exact (Finset.mem_filter.mp hQ).2 hxK
        · exact hy'
      have hqA : q ∈ A := by rw [hT_A_eq]; exact Set.mem_biUnion (Finset.mem_filter.mp hQ).1 hqQ
      have hqU := hA_sub hqA
      exact ⟨hqU.2.1, le_trans hqU.2.2 (le_max_left _ _)⟩
    have h_meas_mono := IsElementary.measure_mono hElem_AK (IsElementary.box target) h_sub_target
    rw [hElem_AK.measure_eq hS_AK_disj rfl, IsElementary.measure_of_box] at h_meas_mono
    rw [Finset.sum_image hφ₁_inj] at h_meas_mono
    have h_lhs : ∑ Q ∈ T_AK, |φ₁ Q|ᵥ = m_val K := by
      refine Finset.sum_congr rfl fun Q _ => ?_
      exact Box.volume_of_interval (Q.side 1)
    have h_rhs : |target|ᵥ = fpos x := by
      rw [Box.volume_of_interval]
      unfold BoundedInterval.length
      dsimp only [BoundedInterval.a, BoundedInterval.b]
      have h0 : (0 : ℝ) ≤ fpos x := le_max_right _ _
      simp [h0]
    linarith
  have hh_ge : ∀ x ∈ I.toSet, fpos x ≤ h.f x := by
    intro x hx
    have hxcov : x ∈ ⋃ K ∈ T_I, K.toSet := by rwa [← hT_I_cover]
    obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.mp hxcov
    rw [h.const ⟨K, hK⟩ x hxK]
    change fpos x ≤ M_val K
    by_cases hfx : f x ≤ 0
    · have hf0 : fpos x = 0 := max_eq_right hfx
      rw [hf0]
      exact Finset.sum_nonneg fun Q _ => BoundedInterval.length_nonneg _
    · have hfx_pos : 0 < f x := lt_of_not_ge hfx
      have hf_eq : fpos x = f x := max_eq_left (le_of_lt hfx_pos)
      let T_BK := T_B.filter (fun Q => K.toSet ⊆ (Q.side 0).toSet)
      let φ₁ : Box 2 → Box 1 := fun Q => (Q.side 1 : Box 1)
      have hφ₁_inj : ∀ Q₁ ∈ T_BK, ∀ Q₂ ∈ T_BK, φ₁ Q₁ = φ₁ Q₂ → Q₁ = Q₂ := by
        intro Q₁ hQ₁ Q₂ hQ₂ heq
        have hQ₁B : Q₁ ∈ T_B := (Finset.mem_filter.mp hQ₁).1
        have hQ₂B : Q₂ ∈ T_B := (Finset.mem_filter.mp hQ₂).1
        obtain ⟨_, p₁, hp₁⟩ := Finset.mem_filter.mp hQ₁B
        have hy₁ : p₁ 1 ∈ (Q₁.side 1).toSet := hp₁ 1
        have hside_eq : Q₁.side 1 = Q₂.side 1 := BoundedInterval.toBox_inj.mp heq
        have hy₂ : p₁ 1 ∈ (Q₂.side 1).toSet := hside_eq ▸ hy₁
        let q : EuclideanSpace' 2 := .toLp 2 (fun i : Fin 2 => if i = 0 then x else p₁ 1)
        have hq₁ : q ∈ Q₁.toSet := by
          rw [Box.mem_toSet]; intro i; fin_cases i
          · exact (Finset.mem_filter.mp hQ₁).2 hxK
          · exact hy₁
        have hq₂ : q ∈ Q₂.toSet := by
          rw [Box.mem_toSet]; intro i; fin_cases i
          · exact (Finset.mem_filter.mp hQ₂).2 hxK
          · exact hy₂
        by_contra hne
        exact Set.disjoint_left.mp (hT_B_disj hQ₁B hQ₂B hne) hq₁ hq₂
      let S_BK : Finset (Box 1) := T_BK.image φ₁
      have hS_BK_disj : (S_BK : Set (Box 1)).PairwiseDisjoint Box.toSet := by
        rw [Set.pairwiseDisjoint_iff]
        intro B₁ hB₁ B₂ hB₂ hne
        simp only [Finset.mem_coe, S_BK, Finset.mem_image] at hB₁ hB₂
        obtain ⟨Q₁, hQ₁, rfl⟩ := hB₁
        obtain ⟨Q₂, hQ₂, rfl⟩ := hB₂
        by_cases hQ : Q₁ = Q₂
        · rw [hQ]
        · exfalso
          obtain ⟨y, hy₁, hy₂⟩ := hne
          rw [BoundedInterval.coe_of_box] at hy₁ hy₂
          obtain ⟨y', hy₁', rfl⟩ := hy₁
          obtain ⟨y'', hy₂', hy_eq⟩ := hy₂
          have hy_eq' : y' = y'' := Real.equiv_EuclideanSpace'.injective hy_eq.symm
          subst hy_eq'
          let q : EuclideanSpace' 2 := .toLp 2 (fun i : Fin 2 => if i = 0 then x else y')
          have hq₁ : q ∈ Q₁.toSet := by
            rw [Box.mem_toSet]; intro i; fin_cases i
            · exact (Finset.mem_filter.mp hQ₁).2 hxK
            · exact hy₁'
          have hq₂ : q ∈ Q₂.toSet := by
            rw [Box.mem_toSet]; intro i; fin_cases i
            · exact (Finset.mem_filter.mp hQ₂).2 hxK
            · exact hy₂'
          exact Set.disjoint_left.mp (hT_B_disj (Finset.mem_filter.mp hQ₁).1
            (Finset.mem_filter.mp hQ₂).1 hQ) hq₁ hq₂
      have hElem_BK : IsElementary (⋃ B ∈ S_BK, B.toSet) := ⟨S_BK, rfl⟩
      let target : Box 1 := ((BoundedInterval.Icc 0 (fpos x) : BoundedInterval) : Box 1)
      have h_target_sub : target.toSet ⊆ ⋃ B ∈ S_BK, B.toSet := by
        intro y hy
        rw [BoundedInterval.coe_of_box] at hy
        obtain ⟨y', hy', rfl⟩ := hy
        rw [BoundedInterval.set_Icc, Set.mem_Icc, hf_eq] at hy'
        let q : EuclideanSpace' 2 := .toLp 2 (fun i : Fin 2 => if i = 0 then x else y')
        have hqU : q ∈ upperGraph f I := ⟨hx, hy'.1, hy'.2⟩
        have hqB : q ∈ B := hB_sup hqU
        rw [hT_B_eq] at hqB
        obtain ⟨Q, hQ, hqQ⟩ := Set.mem_iUnion₂.mp hqB
        have hQ_side0 : Q.side 0 ∈ S_x := by
          refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ))
        have hK_sub : K.toSet ⊆ (Q.side 0).toSet := h_mem_imp_sub (Q.side 0) hQ_side0 K hK x hxK (hqQ 0)
        refine Set.mem_biUnion (Finset.mem_image_of_mem φ₁ (Finset.mem_filter.mpr ⟨hQ, hK_sub⟩)) ?_
        rw [BoundedInterval.coe_of_box]
        exact ⟨y', hqQ 1, rfl⟩
      have h_meas_mono := IsElementary.measure_mono (IsElementary.box target) hElem_BK h_target_sub
      rw [hElem_BK.measure_eq hS_BK_disj rfl, IsElementary.measure_of_box] at h_meas_mono
      rw [Finset.sum_image hφ₁_inj] at h_meas_mono
      have h_rhs : ∑ Q ∈ T_BK, |φ₁ Q|ᵥ = M_val K := by
        refine Finset.sum_congr rfl fun Q _ => Box.volume_of_interval (Q.side 1)
      have h_lhs : |target|ᵥ = fpos x := by
        rw [Box.volume_of_interval]
        unfold BoundedInterval.length
        dsimp only [BoundedInterval.a, BoundedInterval.b]
        have h0 : (0 : ℝ) ≤ fpos x := le_max_right _ _
        simp [h0]
      linarith
  have h_sum_int : ∀ (T_E : Finset (Box 2)) (E : Set (EuclideanSpace' 2))
      (hE : IsElementary E)
      (hT_E_disj : (T_E : Set (Box 2)).PairwiseDisjoint Box.toSet)
      (hT_E_eq : E = ⋃ Q ∈ T_E, Q.toSet)
      (h_sub_I : ∀ Q ∈ T_E, (Q.side 0).toSet ⊆ I.toSet)
      (h_in_S : ∀ Q ∈ T_E, Q.side 0 ∈ S_x),
      ∑ K ∈ T_I, (∑ Q ∈ T_E.filter (fun Q => K.toSet ⊆ (Q.side 0).toSet), |Q.side 1|ₗ) * |K|ₗ = hE.measure := by
    intro T_E E hE hT_E_disj hT_E_eq h_sub_I h_in_S
    rw [hE.measure_eq hT_E_disj hT_E_eq]
    calc ∑ K ∈ T_I, (∑ Q ∈ T_E.filter (fun Q => K.toSet ⊆ (Q.side 0).toSet), |Q.side 1|ₗ) * |K|ₗ
        = ∑ K ∈ T_I, ∑ Q ∈ T_E, (if K.toSet ⊆ (Q.side 0).toSet then |Q.side 1|ₗ * |K|ₗ else 0) := by
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun Q _ => ?_
          split_ifs <;> ring
      _ = ∑ Q ∈ T_E, ∑ K ∈ T_I, (if K.toSet ⊆ (Q.side 0).toSet then |Q.side 1|ₗ * |K|ₗ else 0) := Finset.sum_comm
      _ = ∑ Q ∈ T_E, |Q.side 1|ₗ * ∑ K ∈ T_I.filter (fun K => K.toSet ⊆ (Q.side 0).toSet), |K|ₗ := by
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
      _ = ∑ Q ∈ T_E, |Q.side 1|ₗ * |Q.side 0|ₗ := by
          refine Finset.sum_congr rfl fun Q hQ => ?_
          congr 1
          let T_Q := T_I.filter (fun K => K.toSet ⊆ (Q.side 0).toSet)
          have hT_Q_disj : (T_Q : Set BoundedInterval).PairwiseDisjoint BoundedInterval.toSet :=
            hT_I_disj.subset (Finset.filter_subset _ _)
          have hT_Q_cover : (Q.side 0).toSet = ⋃ K ∈ T_Q, K.toSet := by
            obtain ⟨U_Q, hU_Q⟩ := hT_ref (Q.side 0) (h_in_S Q hQ)
            ext x
            constructor
            · intro hx
              rw [hU_Q] at hx
              obtain ⟨K, hKU, hxK⟩ := Set.mem_iUnion₂.mp hx
              have hKQ : K.val.toSet ⊆ (Q.side 0).toSet := fun y hy => by
                rw [hU_Q]; exact Set.mem_biUnion hKU hy
              have hKI : K.val.toSet ⊆ I.toSet := hKQ.trans (h_sub_I Q hQ)
              have hKI_mem : K.val ∈ T_I := Finset.mem_filter.mpr ⟨K.property, hKI, x, hxK⟩
              exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hKI_mem, hKQ⟩) hxK
            · intro hx
              obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.mp hx
              exact (Finset.mem_filter.mp hK).2 hxK
          exact (BoundedInterval.length_eq_sum_of_partition hT_Q_disj hT_Q_cover).symm
      _ = ∑ Q ∈ T_E, |Q|ᵥ := by
          refine Finset.sum_congr rfl fun Q _ => ?_
          simp only [Box.volume, Fin.prod_univ_two, mul_comm]
  have hg_int : g.integral = hA.measure := by
    unfold PiecewiseConstantFunction.integral
    dsimp only [g]
    rw [Finset.sum_coe_sort T_I (fun K => m_val K * |K|ₗ)]
    exact h_sum_int T_A A hA hT_A_disj hT_A_eq hA_side0
      (fun Q hQ => Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hQ)))
  have hh_int : h.integral = hB.measure := by
    unfold PiecewiseConstantFunction.integral
    dsimp only [h]
    rw [Finset.sum_coe_sort T_I (fun K => M_val K * |K|ₗ)]
    exact h_sum_int T_B B hB hT_B_disj hT_B_eq hB_side0
      (fun Q hQ => Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ)))
  have hg_low : g.integral ≤ LowerDarbouxIntegral fpos I :=
    le_csSup (LowerDarbouxIntegral.bddAbove M hM_pos) ⟨g, rfl, hg_le⟩
  have hh_upp : UpperDarbouxIntegral fpos I ≤ h.integral :=
    csInf_le (UpperDarbouxIntegral.bddBelow M hM_pos) ⟨h, rfl, hh_ge⟩
  linarith

/-- Private helper for Exercise 1.1.25: the integrability criterion under the missing
`I.toSet.Nonempty` hypothesis. -/
private lemma JordanMeasurable.iff_integrable_of_nonempty {I : BoundedInterval}
    (hI : I = Icc I.a I.b) (hnonempty : I.toSet.Nonempty)
    {f : ℝ → ℝ} (hf : ∃ M, ∀ x ∈ I.toSet, |f x| ≤ M) :
    RiemannIntegrableOn f I ↔
      JordanMeasurable (upperGraph f I) ∧ JordanMeasurable (lowerGraph f I) := by
  constructor
  · intro hfint
    have hU : JordanMeasurable (upperGraph f I) := by
      have h_bdd := upperGraph_isBounded hf
      have h_out := (JordanMeasurable.equiv h_bdd).out 1 2
      refine h_out.mpr fun ε hε => ?_
      have hd := (RiemannIntegrableOn.iff_darbouxIntegrable hf).mp hfint
      obtain ⟨g, h, hg_le, hh_ge, _, _, hdiff⟩ := darboux_approx_pc hd hε
      obtain ⟨hEg, hmg⟩ := isElementary_upperGraph_pc g
      obtain ⟨hEh, hmh⟩ := isElementary_upperGraph_pc h
      have hsub : upperGraph g.f I ⊆ upperGraph h.f I :=
        upperGraph_mono fun x hx => le_trans (hg_le x hx) (hh_ge x hx)
      have hpos_mono : g.posPart.integral ≤ h.posPart.integral :=
        PiecewiseConstantFunction.integral_mono' g.posPart h.posPart fun x hx =>
          max_le_max (le_trans (hg_le x hx) (hh_ge x hx)) le_rfl
      have hneg_mono : h.negPart.integral ≤ g.negPart.integral :=
        PiecewiseConstantFunction.integral_mono' h.negPart g.negPart fun x hx =>
          max_le_max (neg_le_neg (le_trans (hg_le x hx) (hh_ge x hx))) le_rfl
      have hg_int := g.integral_eq_pos_sub_neg
      have hh_int := h.integral_eq_pos_sub_neg
      have hadd := IsElementary.measure_of_disjUnion hEg (hEh.sdiff hEg) disjoint_sdiff_self_right
      have heq := IsElementary.measure_eq_of_set_eq (hEg.union (hEh.sdiff hEg)) hEh
        (Set.union_sdiff_cancel hsub)
      refine ⟨upperGraph g.f I, upperGraph h.f I, hEg, hEh,
        upperGraph_mono hg_le, upperGraph_mono hh_ge, ?_⟩
      linarith
    have hL : JordanMeasurable (lowerGraph f I) := by
      have h_bdd := lowerGraph_isBounded hf
      have h_out := (JordanMeasurable.equiv h_bdd).out 1 2
      refine h_out.mpr fun ε hε => ?_
      have hd := (RiemannIntegrableOn.iff_darbouxIntegrable hf).mp hfint
      obtain ⟨g, h, hg_le, hh_ge, _, _, hdiff⟩ := darboux_approx_pc hd hε
      obtain ⟨hEg, hmg⟩ := isElementary_lowerGraph_pc g
      obtain ⟨hEh, hmh⟩ := isElementary_lowerGraph_pc h
      have hsub : lowerGraph h.f I ⊆ lowerGraph g.f I :=
        lowerGraph_mono fun x hx => le_trans (hg_le x hx) (hh_ge x hx)
      have hpos_mono : g.posPart.integral ≤ h.posPart.integral :=
        PiecewiseConstantFunction.integral_mono' g.posPart h.posPart fun x hx =>
          max_le_max (le_trans (hg_le x hx) (hh_ge x hx)) le_rfl
      have hneg_mono : h.negPart.integral ≤ g.negPart.integral :=
        PiecewiseConstantFunction.integral_mono' h.negPart g.negPart fun x hx =>
          max_le_max (neg_le_neg (le_trans (hg_le x hx) (hh_ge x hx))) le_rfl
      have hg_int := g.integral_eq_pos_sub_neg
      have hh_int := h.integral_eq_pos_sub_neg
      have hadd := IsElementary.measure_of_disjUnion hEh (hEg.sdiff hEh) disjoint_sdiff_self_right
      have heq := IsElementary.measure_eq_of_set_eq (hEh.union (hEg.sdiff hEh)) hEg
        (Set.union_sdiff_cancel hsub)
      refine ⟨lowerGraph h.f I, lowerGraph g.f I, hEh, hEg,
        lowerGraph_mono hh_ge, lowerGraph_mono hg_le, ?_⟩
      linarith
    exact ⟨hU, hL⟩
  · rintro ⟨hU, hL⟩
    have h_pos_int : RiemannIntegrableOn (fun x => max (f x) 0) I :=
      riemannIntegrableOn_posPart_of_upperGraph hI hnonempty hf hU
    have hf_neg : ∃ M, ∀ x ∈ I.toSet, |(-f) x| ≤ M := by
      obtain ⟨M, hM⟩ := hf
      exact ⟨M, fun x hx => by simpa [abs_neg] using hM x hx⟩
    have hU_neg : JordanMeasurable (upperGraph (-f) I) := by
      rw [upperGraph_neg_eq]
      exact reflectY_jordanMeasurable hL
    have h_neg_int : RiemannIntegrableOn (fun x => max ((-f) x) 0) I :=
      riemannIntegrableOn_posPart_of_upperGraph hI hnonempty hf_neg hU_neg
    have h_comb : RiemannIntegrableOn
        ((fun x => max (f x) 0) + ((-1 : ℝ) • (fun x => max ((-f) x) 0))) I :=
      h_pos_int.add (h_neg_int.smul (-1))
    have h_fun_eq : (fun x => max (f x) 0) + ((-1 : ℝ) • (fun x => max ((-f) x) 0)) = f := by
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
      by_cases hx : 0 ≤ f x
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring
      · have hx' : f x ≤ 0 := le_of_not_ge hx
        rw [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]; ring
    rwa [h_fun_eq] at h_comb

/-- Exercise 1.1.25 (Area interpretation, region under the graph) -/
-- The region under the graph of a Riemann integrable function is Jordan measurable.
theorem RiemannIntegrableOn.measurable_upper {I: BoundedInterval}
  {f: ℝ → ℝ} (hfint: RiemannIntegrableOn f I) :
  JordanMeasurable { p:EuclideanSpace' 2 | p 0 ∈ I.toSet ∧ 0 ≤ p 1 ∧ p 1 ≤ f (p 0) } := by
  -- [Exercise solution]
  have hbound := RiemannIntegrable.bounded hfint
  exact ((JordanMeasurable.iff_integrable_of_nonempty hfint.1 hfint.2.1 hbound).mp hfint).1

/-- Exercise 1.1.25 (Area interpretation, region below the graph) -/
-- The region below the graph of a Riemann integrable function is Jordan measurable.
theorem RiemannIntegrableOn.measurable_lower {I: BoundedInterval}
  {f: ℝ → ℝ} (hfint: RiemannIntegrableOn f I) :
  JordanMeasurable { p:EuclideanSpace' 2 | p 0 ∈ I.toSet ∧ f (p 0) ≤ p 1 ∧ p 1 ≤ 0 } := by
  -- [Exercise solution]
  have hbound := RiemannIntegrable.bounded hfint
  exact ((JordanMeasurable.iff_integrable_of_nonempty hfint.1 hfint.2.1 hbound).mp hfint).2

/-- Exercise 1.1.25 (Area interpretation, integrability criterion) -/
-- A function is Riemann integrable iff the regions above and below its graph are both Jordan measurable.
theorem JordanMeasurable.iff_integrable {I: BoundedInterval} (hI: I = Icc I.a I.b)
  (hnonempty : I.toSet.Nonempty)
  {f: ℝ → ℝ} (hf: ∃ M, ∀ x ∈ I.toSet, |f x| ≤ M) : RiemannIntegrableOn f I ↔
  JordanMeasurable { p:EuclideanSpace' 2 | p 0 ∈ I.toSet ∧ 0 ≤ p 1 ∧ p 1 ≤ f (p 0) } ∧
  JordanMeasurable { p:EuclideanSpace' 2 | p 0 ∈ I.toSet ∧ f (p 0) ≤ p 1 ∧ p 1 ≤ 0 }
  := by
  -- [Exercise solution] (Upstream statement fix: added missing hypothesis hnonempty : I.toSet.Nonempty, since RiemannIntegrableOn requires I.toSet.Nonempty which fails for I = Icc 1 0)
  exact JordanMeasurable.iff_integrable_of_nonempty hI hnonempty hf

/-- Exercise 1.1.25 (Area interpretation, integral as a difference of measures) -/
-- The Riemann integral equals the difference between the measures of the upper and lower regions.
theorem RiemannIntegrableOn.eq_measure {I: BoundedInterval}
  {f: ℝ → ℝ} (hfint: RiemannIntegrableOn f I) :
  riemannIntegral f I = hfint.measurable_upper.measure - hfint.measurable_lower.measure := by
  -- [Exercise solution]
  have hbound := RiemannIntegrable.bounded hfint
  have hd := (RiemannIntegrableOn.iff_darbouxIntegrable hbound).mp hfint
  rw [riemann_integral_eq_darboux_integral hfint, darbouxIntegral]
  set u := hfint.measurable_upper
  set l := hfint.measurable_lower
  have h_eps : ∀ ε > 0, LowerDarbouxIntegral f I ≤ u.measure - l.measure + ε ∧
      u.measure - l.measure ≤ LowerDarbouxIntegral f I + ε := by
    intro ε hε
    obtain ⟨g, h, hg_le, hh_ge, hg_low, hh_upp, hdiff⟩ := darboux_approx_pc hd hε
    obtain ⟨hEg, hmg⟩ := isElementary_upperGraph_pc g
    obtain ⟨hEh, hmh⟩ := isElementary_upperGraph_pc h
    obtain ⟨hEgL, hmgL⟩ := isElementary_lowerGraph_pc g
    obtain ⟨hEhL, hmhL⟩ := isElementary_lowerGraph_pc h
    have hu_lo : g.posPart.integral ≤ u.measure := by
      rw [← hmg, ← JordanMeasurable.mes_of_elementary hEg]
      exact JordanMeasurable.mono hEg.jordanMeasurable u (upperGraph_mono hg_le)
    have hu_hi : u.measure ≤ h.posPart.integral := by
      rw [← hmh, ← JordanMeasurable.mes_of_elementary hEh]
      exact JordanMeasurable.mono u hEh.jordanMeasurable (upperGraph_mono hh_ge)
    have hl_lo : h.negPart.integral ≤ l.measure := by
      rw [← hmhL, ← JordanMeasurable.mes_of_elementary hEhL]
      exact JordanMeasurable.mono hEhL.jordanMeasurable l (lowerGraph_mono hh_ge)
    have hl_hi : l.measure ≤ g.negPart.integral := by
      rw [← hmgL, ← JordanMeasurable.mes_of_elementary hEgL]
      exact JordanMeasurable.mono l hEgL.jordanMeasurable (lowerGraph_mono hg_le)
    have hg_eq := g.integral_eq_pos_sub_neg
    have hh_eq := h.integral_eq_pos_sub_neg
    have hdar := hd.2.2.2
    constructor <;> linarith
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε => (h_eps ε hε).1)
    (le_of_forall_pos_le_add fun ε hε => (h_eps ε hε).2)


/- Exercise 1.1.26: Extend the definition of the Riemann and Darboux integrals to higher dimensions, in such a way that analogues of all the previous results hold; state and prove those analogues. -/
