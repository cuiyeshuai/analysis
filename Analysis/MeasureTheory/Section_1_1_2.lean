import Analysis.MeasureTheory.Section_1_1_1
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

/-!
# Introduction to Measure Theory, Section 1.1.2: Jordan measure

A companion to Section 1.1.2 of the book "An introduction to Measure Theory".

-/

/-- Definition 1.1.4.  We intend these concepts to only be applied for bounded sets {lean}`E`, but
it is convenient to permit {lean}`E` to be unbounded for the purposes of making the definitions.
-/
noncomputable abbrev Jordan_inner_measure {d:ℕ} (E: Set (EuclideanSpace' d)) : ℝ :=
  sSup { m:ℝ | ∃ (A: Set (EuclideanSpace' d)), ∃ hA: IsElementary A, A ⊆ E ∧ m = hA.measure }

noncomputable abbrev Jordan_outer_measure {d:ℕ} (E: Set (EuclideanSpace' d)) : ℝ :=
  sInf { m:ℝ | ∃ (A: Set (EuclideanSpace' d)), ∃ hA: IsElementary A, E ⊆ A ∧ m = hA.measure }

/-- Definition 1.1.4, extended to unbounded sets.  Exercise 1.2.5 of the text asks for the Jordan
inner measure "extended to unbounded sets in the obvious manner".  Because
{name}`Jordan_inner_measure` is real-valued, its supremum returns the junk value zero whenever the
elementary subsets of a set have unbounded measure, as happens for the whole space; this variant
takes the supremum in {name}`EReal` instead, so that such a set receives the value infinity.  The
two agree on bounded sets, by Jordan_inner_measure'_eq_coe below. -/
noncomputable abbrev Jordan_inner_measure' {d:ℕ} (E: Set (EuclideanSpace' d)) : EReal :=
  sSup { m:EReal | ∃ (A: Set (EuclideanSpace' d)), ∃ hA: IsElementary A,
    A ⊆ E ∧ m = (hA.measure:EReal) }

/-- A bounded set is Jordan measurable if its inner and outer Jordan measures coincide. -/
noncomputable abbrev JordanMeasurable {d:ℕ} (E: Set (EuclideanSpace' d)) : Prop :=
  Bornology.IsBounded E ∧ Jordan_inner_measure E = Jordan_outer_measure E

/-- The Jordan measure of a Jordan measurable set (equals both inner and outer measure). -/
noncomputable abbrev JordanMeasurable.measure {d:ℕ} {E: Set (EuclideanSpace' d)} (_: JordanMeasurable E) : ℝ :=
  Jordan_inner_measure E

/-- Jordan measure equals the inner Jordan measure by definition. -/
theorem JordanMeasurable.eq_inner {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: JordanMeasurable E) : hE.measure = Jordan_inner_measure E := rfl

/-- For Jordan measurable sets, the measure also equals the outer Jordan measure. -/
theorem JordanMeasurable.eq_outer {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: JordanMeasurable E) : hE.measure = Jordan_outer_measure E := by grind


/-- Any bounded set is contained in some elementary set (a sufficiently large box). -/
theorem IsElementary.contains_bounded {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) : ∃ A: Set (EuclideanSpace' d), IsElementary A ∧ E ⊆ A := by
  -- Strategy:
  -- 1. Get bound M from boundedness: E ⊆ Metric.closedBall 0 M
  -- 2. Construct box B with Icc (-M') M' in each coordinate, where M' = max M 0 + 1
  -- 3. Show E ⊆ B.toSet: for x ∈ E, we have ‖x‖ ≤ M < M', so |x i| ≤ ‖x‖ < M' for each coordinate i
  -- 4. Use IsElementary.box to show B.toSet is elementary
  -- Step 1: Get bound M from boundedness
  rw [Metric.isBounded_iff_subset_closedBall 0] at hE
  obtain ⟨M, hE_ball⟩ := hE
  -- Step 2: Construct box B with Icc (-M') M' in each coordinate
  set M' := max M 0 + 1
  let B : Box d := {
    side := fun _ => BoundedInterval.Icc (-M') M'
  }
  -- Step 3: Show E ⊆ B.toSet
  have hE_subset : E ⊆ B.toSet := by
    intro x hx
    simp only [Box.mem_toSet]
    intro i
    have h_mem : x ∈ Metric.closedBall 0 M := hE_ball hx
    rw [Metric.mem_closedBall, dist_zero_right] at h_mem
    have h_M_bound : M ≤ max M 0 := le_max_left _ _
    have h_M'_bound : max M 0 < M' := by
      dsimp [M']
      exact lt_add_one (max M 0)
    have h_norm_bound : ‖x‖ < M' := lt_of_le_of_lt h_mem (lt_of_le_of_lt h_M_bound h_M'_bound)
    have h_coord_sq : (x i)^2 ≤ ∑ j, (x j)^2 := by
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have h_coord : |x i| ≤ ‖x‖ := by
      rw [EuclideanSpace'.norm_eq]
      calc |x i| = Real.sqrt ((x i)^2) := by rw [Real.sqrt_sq_eq_abs]
        _ ≤ Real.sqrt (∑ j, (x j)^2) := Real.sqrt_le_sqrt h_coord_sq
    have h_abs_bound : |x i| < M' := lt_of_le_of_lt h_coord h_norm_bound
    constructor
    · have : -M' < x i := by
        rw [abs_lt] at h_abs_bound
        exact h_abs_bound.1
      linarith
    · have : x i < M' := by
        rw [abs_lt] at h_abs_bound
        exact h_abs_bound.2
      linarith
  -- Step 4: Show B.toSet is elementary
  have hB_elem : IsElementary B.toSet := IsElementary.box B
  exact ⟨B.toSet, hB_elem, hE_subset⟩

/-- Every set has the empty set as an elementary subset, so the supremum defining the Jordan
inner measure is taken over a nonempty set of reals. -/
theorem Jordan_inner_nonempty {d:ℕ} (E: Set (EuclideanSpace' d)) :
    { m:ℝ | ∃ (A: Set (EuclideanSpace' d)), ∃ hA: IsElementary A,
      A ⊆ E ∧ m = hA.measure }.Nonempty :=
  ⟨0, ∅, IsElementary.empty d, Set.empty_subset E, (IsElementary.measure_of_empty d).symm⟩

/-- For a bounded set that supremum is also bounded above, by the measure of any elementary
superset. -/
theorem Jordan_inner_bddAbove {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) :
    BddAbove { m:ℝ | ∃ (A: Set (EuclideanSpace' d)), ∃ hA: IsElementary A,
      A ⊆ E ∧ m = hA.measure } := by
  obtain ⟨C, hC, hEC⟩ := IsElementary.contains_bounded hE
  refine ⟨hC.measure, ?_⟩
  rintro _ ⟨A, hA, hAE, rfl⟩
  exact IsElementary.measure_mono hA hC (hAE.trans hEC)

/-- For a nonempty set of reals that is bounded above, the supremum computed in {name}`EReal`
agrees with the supremum computed in the reals.  Both hypotheses are needed: without them the
real-valued supremum returns its junk value while the extended one returns an infinity. -/
theorem EReal.sSup_image_coe {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) :
    sSup ((fun x:ℝ ↦ (x:EReal)) '' S) = ((sSup S : ℝ) : EReal) := by
  obtain ⟨m₀, hm₀⟩ := hne
  obtain ⟨u, hu⟩ := id hbdd
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨m, hm, rfl⟩
    show ((m:ℝ):EReal) ≤ ((sSup S : ℝ):EReal)
    exact_mod_cast le_csSup hbdd hm
  · -- the supremum in `EReal` is squeezed between `m₀` and the upper bound `u`, hence finite
    set T := sSup ((fun x:ℝ ↦ (x:EReal)) '' S)
    have hTu : T ≤ ((u:ℝ):EReal) := by
      apply sSup_le
      rintro _ ⟨m, hm, rfl⟩
      show ((m:ℝ):EReal) ≤ ((u:ℝ):EReal)
      exact_mod_cast hu hm
    have hm₀T : ((m₀:ℝ):EReal) ≤ T := le_sSup ⟨m₀, hm₀, rfl⟩
    have hTtop : T ≠ ⊤ := by
      intro h
      rw [h] at hTu
      exact absurd hTu (not_le.mpr (EReal.coe_lt_top u))
    have hTbot : T ≠ ⊥ := by
      intro h
      rw [h] at hm₀T
      exact absurd hm₀T (not_le.mpr (EReal.bot_lt_coe m₀))
    rw [← EReal.coe_toReal hTtop hTbot]
    apply EReal.coe_le_coe
    apply csSup_le ⟨m₀, hm₀⟩
    intro m hm
    have hle : ((m:ℝ):EReal) ≤ T := le_sSup ⟨m, hm, rfl⟩
    rw [← EReal.coe_toReal hTtop hTbot] at hle
    exact_mod_cast hle

/-- The extended-real and real descriptions of the elementary subset measures of a set are
related by coercion. -/
theorem Jordan_inner_measure'_set_eq {d:ℕ} (E: Set (EuclideanSpace' d)) :
    { m:EReal | ∃ (A: Set (EuclideanSpace' d)), ∃ hA: IsElementary A,
        A ⊆ E ∧ m = (hA.measure:EReal) }
      = (fun x:ℝ ↦ (x:EReal)) ''
          { m:ℝ | ∃ (A: Set (EuclideanSpace' d)), ∃ hA: IsElementary A,
            A ⊆ E ∧ m = hA.measure } := by
  ext m
  constructor
  · rintro ⟨A, hA, hAE, rfl⟩
    exact ⟨hA.measure, ⟨A, hA, hAE, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨A, hA, hAE, rfl⟩, rfl⟩
    exact ⟨A, hA, hAE, rfl⟩

/-- On bounded sets the extended Jordan inner measure agrees with {name}`Jordan_inner_measure`,
which is what makes it an extension of Definition 1.1.4 rather than a different notion. -/
theorem Jordan_inner_measure'_eq_coe {d:ℕ} {E: Set (EuclideanSpace' d)}
    (hE: Bornology.IsBounded E) :
    Jordan_inner_measure' E = ((Jordan_inner_measure E : ℝ) : EReal) := by
  rw [show Jordan_inner_measure' E
        = sSup ((fun x:ℝ ↦ (x:EReal)) ''
            { m:ℝ | ∃ (A: Set (EuclideanSpace' d)), ∃ hA: IsElementary A,
              A ⊆ E ∧ m = hA.measure })
      from congrArg sSup (Jordan_inner_measure'_set_eq E)]
  exact EReal.sSup_image_coe (Jordan_inner_nonempty E) (Jordan_inner_bddAbove hE)

/-- The extended Jordan inner measure of the whole space is infinite in positive dimension, which
is the behaviour the text intends when it extends the definition to unbounded sets.  By contrast
{name}`Jordan_inner_measure` returns its junk value of zero here, because it takes a supremum in
the reals over a set with no upper bound.  This is why Exercise 1.2.5 and the formula for the
outer measure of an open set have to be stated with the extended version. -/
theorem Jordan_inner_measure'_univ {d:ℕ} (hd: 0 < d) :
    Jordan_inner_measure' (Set.univ : Set (EuclideanSpace' d)) = ⊤ := by
  apply sSup_eq_top.mpr
  intro b hb
  -- pick a natural number exceeding `b`, and use the cube of that side length
  obtain ⟨n, hn⟩ : ∃ n:ℕ, b < ((n:ℝ):EReal) := by
    rcases eq_or_ne b ⊥ with rfl | hbot
    · exact ⟨0, by simp⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt b.toReal
      refine ⟨n, ?_⟩
      rw [← EReal.coe_toReal (ne_of_lt hb) hbot]
      exact_mod_cast hn
  set B : Box d := { side := fun _ ↦ BoundedInterval.Ioc 0 (n:ℝ) } with hB
  refine ⟨((IsElementary.box B).measure : EReal),
    ⟨B.toSet, IsElementary.box B, Set.subset_univ _, rfl⟩, ?_⟩
  have hvol : (IsElementary.box B).measure = (n:ℝ)^d := by
    rw [IsElementary.measure_of_box]
    simp [hB, Box.volume]
  rw [hvol]
  refine lt_of_lt_of_le hn ?_
  have hle : (n:ℝ) ≤ (n:ℝ)^d := by
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp
    · calc (n:ℝ) = (n:ℝ)^1 := (pow_one _).symm
        _ ≤ (n:ℝ)^d := by
              apply pow_le_pow_right₀ (by exact_mod_cast hn') hd
  exact_mod_cast hle

/-- In dimension zero the whole space is a single point, so every set is bounded. -/
theorem EuclideanSpace'.isBounded_of_dim_zero (E: Set (EuclideanSpace' 0)) :
    Bornology.IsBounded E := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨0, fun x _ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace'.norm_eq]
  simp

/-- The inner Jordan measure is always non-negative. -/
theorem Jordan_inner_measure_nonneg {d:ℕ} (E: Set (EuclideanSpace' d)) : 0 ≤ Jordan_inner_measure E := by
  -- Strategy:
  -- 1. Unfold the definition: Jordan_inner_measure E = sSup { m | ∃ A, IsElementary A, A ⊆ E ∧ m = hA.measure }
  -- 2. Apply Real.sSup_nonneg: this requires showing ∀ m in the set, 0 ≤ m
  -- 3. For any m in the set, extract the elementary set A and use IsElementary.measure_nonneg
  -- Note: Real.sSup_nonneg handles both empty and nonempty sets, so we don't need to show nonemptiness
  unfold Jordan_inner_measure
  apply Real.sSup_nonneg
  -- For any m in the set, there exists an elementary set A ⊆ E with m = hA.measure
  intro m hm
  -- Extract the elementary set and its measure
  obtain ⟨A, hA, hA_subset, rfl⟩ := hm
  -- Apply IsElementary.measure_nonneg to show 0 ≤ hA.measure
  exact IsElementary.measure_nonneg hA

/-- The outer Jordan measure is always non-negative. -/
theorem Jordan_outer_measure_nonneg {d:ℕ} (E: Set (EuclideanSpace' d)) : 0 ≤ Jordan_outer_measure E := by
  -- Strategy:
  -- 1. Unfold the definition: Jordan_outer_measure E = sInf { m | ∃ A, IsElementary A, E ⊆ A ∧ m = hA.measure }
  -- 2. Apply Real.sInf_nonneg: this requires showing ∀ m in the set, 0 ≤ m
  -- 3. For any m in the set, extract the elementary set A and use IsElementary.measure_nonneg
  -- Note: Real.sInf_nonneg handles both empty and nonempty sets, so we don't need to show nonemptiness
  unfold Jordan_outer_measure
  apply Real.sInf_nonneg
  -- For any m in the set, there exists an elementary set A ⊇ E with m = hA.measure
  intro m hm
  -- Extract the elementary set and its measure
  obtain ⟨A, hA, hE_subset, rfl⟩ := hm
  -- Apply IsElementary.measure_nonneg to show 0 ≤ hA.measure
  exact IsElementary.measure_nonneg hA

/-- For bounded sets, inner Jordan measure is at most outer Jordan measure. -/
theorem Jordan_inner_le_outer {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) : Jordan_inner_measure E ≤ Jordan_outer_measure E := by
  -- Strategy:
  -- 1. Unfold both definitions to work with sSup and sInf directly
  -- 2. Use csSup_le to show that outer measure is an upper bound for inner measure set
  --    csSup_le requires two goals:
  --    a. Show inner measure set {A.measure | A ⊆ E, elementary} is nonempty (it contains at least 0)
  --    b. Show outer measure is an upper bound: for any m in inner measure set, m ≤ outer measure
  unfold Jordan_inner_measure Jordan_outer_measure
  apply csSup_le
  · -- Show the set is nonempty (it contains at least 0)
    use 0
    use ∅
    use IsElementary.empty d
    simp [IsElementary.measure_of_empty]
  · -- Show that sInf {B.measure | B ⊇ E, elementary} is an upper bound
    intro m hm
    obtain ⟨A, hA, hA_subset_E, rfl⟩ := hm
    -- For any elementary B ⊇ E, we have A ⊆ B, so A.measure ≤ B.measure
    -- Taking infimum over all such B gives A.measure ≤ sInf {B.measure | B ⊇ E, elementary}
    apply le_csInf
    · -- Show the outer measure set is nonempty (use IsElementary.contains_bounded)
      obtain ⟨B, hB, hE_subset_B⟩ := IsElementary.contains_bounded hE
      exact ⟨hB.measure, B, hB, hE_subset_B, rfl⟩
    · -- Show A.measure is a lower bound for the outer measure set
      intro b hb
      obtain ⟨B, hB, hE_subset_B, rfl⟩ := hb
      -- Since A ⊆ E ⊆ B, we have A ⊆ B, so A.measure ≤ B.measure
      exact IsElementary.measure_mono hA hB (Set.Subset.trans hA_subset_E hE_subset_B)

/-- Elementary measure of a subset is a lower bound for inner Jordan measure. -/
theorem le_Jordan_inner {d:ℕ} {E A: Set (EuclideanSpace' d)}
  (hA: IsElementary A) (hAE: A ⊆ E) (hE: Bornology.IsBounded E) :
  hA.measure ≤ Jordan_inner_measure E := by
  -- `hA.measure` is one of the numbers the supremum ranges over, and the whole
  -- family is bounded above by the measure of an elementary set containing `E`.
  obtain ⟨C, hC, hEC⟩ := IsElementary.contains_bounded hE
  refine le_csSup ⟨hC.measure, ?_⟩ ⟨A, hA, hAE, rfl⟩
  rintro m ⟨B, hB, hBE, rfl⟩
  exact IsElementary.measure_mono hB hC (hBE.trans hEC)

/-- The elementary measure of a set is a lower bound for its own inner Jordan measure. -/
theorem le_Jordan_inner_self {d:ℕ} {A: Set (EuclideanSpace' d)}
  (hA: IsElementary A) : hA.measure ≤ Jordan_inner_measure A := by
  -- Strategy:
  -- 1. Unfold definition: Jordan_inner_measure A = sSup { m | ∃ B, IsElementary B, B ⊆ A ∧ m = hB.measure }
  -- 2. Show hA.measure is in this set: use A itself (A ⊆ A, and hA.measure = hA.measure)
  -- 3. Show the set is bounded above by hA.measure: for any B ⊆ A elementary, B.measure ≤ A.measure by monotonicity
  -- 4. Apply le_csSup: any element of a set is ≤ its supremum
  unfold Jordan_inner_measure
  -- Step 2: Show hA.measure is in the set
  have h_mem : hA.measure ∈ { m:ℝ | ∃ (B: Set (EuclideanSpace' d)), ∃ hB: IsElementary B, B ⊆ A ∧ m = hB.measure } := by
    use A, hA, Set.Subset.refl A
  -- Step 3: Show the set is bounded above by hA.measure
  have h_bdd : BddAbove { m:ℝ | ∃ (B: Set (EuclideanSpace' d)), ∃ hB: IsElementary B, B ⊆ A ∧ m = hB.measure } := by
    use hA.measure
    intro m hm
    obtain ⟨B, hB, hB_subset_A, rfl⟩ := hm
    -- Since B ⊆ A and both are elementary, B.measure ≤ A.measure by monotonicity
    exact IsElementary.measure_mono hB hA hB_subset_A
  -- Step 4: Apply le_csSup
  exact le_csSup h_bdd h_mem

/-- Elementary measure of a superset is an upper bound for outer Jordan measure. -/
theorem Jordan_outer_le {d:ℕ} {E A: Set (EuclideanSpace' d)}
  (hA: IsElementary A) (hAE: E ⊆ A) : Jordan_outer_measure E ≤ hA.measure := by
  -- `hA.measure` is one of the numbers the infimum ranges over, and they are all
  -- non-negative.
  refine csInf_le ⟨0, ?_⟩ ⟨A, hA, hAE, rfl⟩
  rintro m ⟨B, hB, -, rfl⟩
  exact IsElementary.measure_nonneg hB

/-- The elementary measure of a set is an upper bound for its own outer Jordan measure. -/
theorem Jordan_outer_le_self {d:ℕ} {A: Set (EuclideanSpace' d)}
  (hA: IsElementary A) : Jordan_outer_measure A ≤ hA.measure := by
  -- Strategy:
  -- 1. Unfold definition: Jordan_outer_measure A = sInf { m | ∃ B, IsElementary B, A ⊆ B ∧ m = hB.measure }
  -- 2. Show hA.measure is in this set: use A itself (A ⊆ A, and hA.measure = hA.measure)
  -- 3. Show the set is bounded below by 0: for any B ⊇ A elementary, 0 ≤ B.measure by nonnegativity
  -- 4. Apply csInf_le: infimum of a set is ≤ any element in the set
  unfold Jordan_outer_measure
  -- Step 2: Show hA.measure is in the set
  have h_mem : hA.measure ∈ { m:ℝ | ∃ (B: Set (EuclideanSpace' d)), ∃ hB: IsElementary B, A ⊆ B ∧ m = hB.measure } := by
    use A, hA, Set.Subset.refl A
  -- Step 3: Show the set is bounded below by 0
  have h_bdd : BddBelow { m:ℝ | ∃ (B: Set (EuclideanSpace' d)), ∃ hB: IsElementary B, A ⊆ B ∧ m = hB.measure } := by
    use 0
    intro m hm
    obtain ⟨B, hB, _, rfl⟩ := hm
    -- Since B is elementary, 0 ≤ B.measure by nonnegativity
    exact IsElementary.measure_nonneg hB
  -- Step 4: Apply csInf_le
  exact csInf_le h_bdd h_mem

/-- If m < inner measure, there exists an elementary subset with measure > m. -/
theorem Jordan_inner_le {d:ℕ} {E: Set (EuclideanSpace' d)} {m:ℝ}
  (hm: m < Jordan_inner_measure E) : ∃ A: Set (EuclideanSpace' d), ∃ hA: IsElementary A, A ⊆ E ∧ m < hA.measure := by
  -- Strategy:
  -- 1. Unfold definition: Jordan_inner_measure E = sSup { m' | ∃ A, IsElementary A, A ⊆ E ∧ m' = hA.measure }
  -- 2. Show the set is nonempty (empty set is elementary with measure 0)
  -- 3. Apply exists_lt_of_lt_csSup to get existence of element greater than m
  -- 4. Extract the elementary set A from the witness
  unfold Jordan_inner_measure at hm
  set S := { m:ℝ | ∃ (A: Set (EuclideanSpace' d)), ∃ hA: IsElementary A, A ⊆ E ∧ m = hA.measure }
  -- Step 2: Show the set is nonempty
  have h_nonempty : S.Nonempty := by
    use 0
    use ∅
    use IsElementary.empty d
    constructor
    · exact Set.empty_subset E
    · exact Eq.symm (IsElementary.measure_of_empty d)
  -- Step 3: Apply exists_lt_of_lt_csSup to get existence of element greater than m
  obtain ⟨m', hm', hm_lt⟩ := exists_lt_of_lt_csSup h_nonempty hm
  -- Step 4: Extract the elementary set A from the witness
  obtain ⟨A, hA, hA_subset, rfl⟩ := hm'
  exact ⟨A, hA, hA_subset, hm_lt⟩

/-- If outer measure < m, there exists an elementary superset with measure < m. -/
theorem le_Jordan_outer {d:ℕ} {E: Set (EuclideanSpace' d)} {m:ℝ}
  (hm: Jordan_outer_measure E < m) (hbound: Bornology.IsBounded E) :
  ∃ A: Set (EuclideanSpace' d), ∃ hA: IsElementary A, E ⊆ A ∧ hA.measure < m := by
  -- Strategy:
  -- 1. Unfold definition: Jordan_outer_measure E = sInf { m' | ∃ A, IsElementary A, E ⊆ A ∧ m' = hA.measure }
  -- 2. Since sInf S < m, by properties of infimum, there exists x ∈ S with x < m
  -- 3. Use IsElementary.contains_bounded to show the set is nonempty (since E is bounded)
  -- 4. Apply exists_lt_of_csInf_lt to get existence of element less than m
  -- 5. Extract the elementary set A from the witness
  unfold Jordan_outer_measure at hm
  set S := { m:ℝ | ∃ (A: Set (EuclideanSpace' d)), ∃ hA: IsElementary A, E ⊆ A ∧ m = hA.measure }
  -- Step 3: Show the set is nonempty
  have h_nonempty : S.Nonempty := by
    obtain ⟨A, hA, hE_subset⟩ := IsElementary.contains_bounded hbound
    exact ⟨hA.measure, A, hA, hE_subset, rfl⟩
  -- Step 4: Apply exists_lt_of_csInf_lt to get existence of element less than m
  obtain ⟨m', hm', hm'_lt⟩ := exists_lt_of_csInf_lt h_nonempty hm
  -- Step 5: Extract the elementary set A from the witness
  obtain ⟨A, hA, hE_subset, rfl⟩ := hm'
  exact ⟨A, hA, hE_subset, hm'_lt⟩

/-- An elementary set is bounded: it is a finite union of boxes, and each box sits inside
the closed ball of radius the norm of its corner. -/
theorem IsElementary.isBounded {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: IsElementary E) :
    Bornology.IsBounded E := by
  classical
  obtain ⟨S, rfl⟩ := hE
  rw [Bornology.isBounded_biUnion_finset]
  intro B _
  -- each coordinate of a point of `B` is trapped between the endpoints of that side
  set M : ℝ := Real.sqrt (∑ i, (max |(B.side i).a| |(B.side i).b|)^2) with hM
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨M, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcoord (i : Fin d) : |x i| ≤ max |(B.side i).a| |(B.side i).b| := by
    have hxi : x i ∈ ((B.side i : BoundedInterval) : Set ℝ) := hx i
    have hsub := (B.side i).subset_Icc
    rw [BoundedInterval.subset_iff] at hsub
    have hmem := hsub hxi
    simp only [BoundedInterval.set_Icc, Set.mem_Icc] at hmem
    rcases abs_cases (x i) with ⟨h, -⟩ | ⟨h, -⟩
    · calc |x i| = x i := h
        _ ≤ (B.side i).b := hmem.2
        _ ≤ |(B.side i).b| := le_abs_self _
        _ ≤ _ := le_max_right _ _
    · calc |x i| = -x i := h
        _ ≤ -(B.side i).a := by linarith [hmem.1]
        _ ≤ |(B.side i).a| := neg_le_abs _
        _ ≤ _ := le_max_left _ _
  rw [EuclideanSpace'.norm_eq, hM]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  calc (x i)^2 = |x i|^2 := (sq_abs _).symm
    _ ≤ (max |(B.side i).a| |(B.side i).b|)^2 := by
        nlinarith [hcoord i, abs_nonneg (x i)]

/-- Exercise 1.1.5 -/
-- Equivalent characterizations of Jordan measurability: inner and outer measures coincide.
theorem JordanMeasurable.equiv {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) :
 [JordanMeasurable E,
  ∀ ε>0, ∃ A, ∃ B, ∃ hA: IsElementary A, ∃ hB: IsElementary B,
    A ⊆ E ∧ E ⊆ B ∧ (hB.sdiff hA).measure ≤ ε,
  ∀ ε>0, ∃ A, ∃ hA: IsElementary A, Jordan_outer_measure (symmDiff E A) ≤ ε].TFAE := by
  tfae_have 1 → 2 := by
    intro hJM ε hε
    obtain ⟨A, hA, hAE, hAμ⟩ :=
      Jordan_inner_le (show Jordan_inner_measure E - ε / 2 < Jordan_inner_measure E by
        linarith [half_pos hε])
    obtain ⟨B, hB, hEB, hBμ⟩ :=
      le_Jordan_outer (show Jordan_outer_measure E < Jordan_outer_measure E + ε / 2 by
        linarith [half_pos hε]) hE
    have hAB : A ⊆ B := hAE.trans hEB
    have hadd := IsElementary.measure_of_disjUnion hA (hB.sdiff hA) disjoint_sdiff_self_right
    have heq := IsElementary.measure_eq_of_set_eq (hA.union (hB.sdiff hA)) hB
      (Set.union_sdiff_cancel hAB)
    refine ⟨A, B, hA, hB, hAE, hEB, ?_⟩
    linarith [hJM.2, hAμ, hBμ, hadd, heq]
  tfae_have 2 → 3 := by
    intro h ε hε
    obtain ⟨A, B, hA, hB, hAE, hEB, hmeas⟩ := h ε hε
    refine ⟨A, hA, ?_⟩
    have hsub : symmDiff E A ⊆ B \ A := by
      intro x hx
      rcases (Set.mem_symmDiff.mp hx) with hx | hx
      · exact ⟨hEB hx.1, hx.2⟩
      · exact (hx.2 (hAE hx.1)).elim
    exact (Jordan_outer_le (hB.sdiff hA) hsub).trans hmeas
  tfae_have 3 → 1 := by
    intro h
    refine ⟨hE, le_antisymm (Jordan_inner_le_outer hE) ?_⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε4 : 0 < ε / 4 := by positivity
    obtain ⟨A, hA, hΔ⟩ := h (ε / 4) hε4
    have hΔbound : Bornology.IsBounded (symmDiff E A) :=
      (hE.union hA.isBounded).subset (by
        intro x hx
        rcases Set.mem_symmDiff.mp hx with hx | hx
        · exact Or.inl hx.1
        · exact Or.inr hx.1)
    have hΔlt : Jordan_outer_measure (symmDiff E A) < ε / 2 := by linarith
    obtain ⟨C, hC, hΔC, hCμ⟩ := le_Jordan_outer hΔlt hΔbound
    have hEAC : E ⊆ A ∪ C := by
      intro x hx
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr (hΔC (Set.mem_symmDiff.mpr (Or.inl ⟨hx, hxA⟩)))
    have hACE : A \ C ⊆ E := by
      intro x hx
      by_contra hxE
      exact hx.2 (hΔC (Set.mem_symmDiff.mpr (Or.inr ⟨hx.1, hxE⟩)))
    have hinner : (hA.sdiff hC).measure ≤ Jordan_inner_measure E :=
      le_Jordan_inner (hA.sdiff hC) hACE hE
    have houter : Jordan_outer_measure E ≤ (hA.union hC).measure :=
      Jordan_outer_le (hA.union hC) hEAC
    have hsubadd : (hA.union hC).measure ≤ hA.measure + hC.measure :=
      IsElementary.measure_of_union hA hC
    have hAinter : IsElementary (A ∩ C) := hA.inter hC
    have hdisj : Disjoint (A \ C) (A ∩ C) := by
      rw [Set.disjoint_iff]
      intro x ⟨hx1, hx2⟩
      exact hx1.2 hx2.2
    have hadd := IsElementary.measure_of_disjUnion (hA.sdiff hC) hAinter hdisj
    have hAdecomp : (A \ C) ∪ (A ∩ C) = A := Set.sdiff_union_inter A C
    have heq := IsElementary.measure_eq_of_set_eq
      ((hA.sdiff hC).union hAinter) hA hAdecomp
    have hinter_le : hAinter.measure ≤ hC.measure :=
      IsElementary.measure_mono hAinter hC Set.inter_subset_right
    linarith [hinner, houter, hsubadd, hadd, heq, hinter_le, hCμ]
  tfae_finish

/-- Every elementary set is Jordan measurable. -/
theorem IsElementary.jordanMeasurable {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: IsElementary E) : JordanMeasurable E := by
  refine ⟨hE.isBounded, le_antisymm (Jordan_inner_le_outer hE.isBounded) ?_⟩
  -- outer ≤ measure ≤ inner, taking `E` itself as the enclosing and the enclosed set
  exact (Jordan_outer_le hE (Set.Subset.refl E)).trans
    (le_Jordan_inner hE (Set.Subset.refl E) hE.isBounded)

/-- The Jordan measure of an elementary set equals its elementary measure. -/
theorem JordanMeasurable.mes_of_elementary {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: IsElementary E) : hE.jordanMeasurable.measure = hE.measure := by
  refine le_antisymm ?_ (le_Jordan_inner hE (Set.Subset.refl E) hE.isBounded)
  rw [JordanMeasurable.eq_outer hE.jordanMeasurable]
  exact Jordan_outer_le hE (Set.Subset.refl E)

/-- The empty set is Jordan measurable. -/
theorem JordanMeasurable.empty (d:ℕ) : JordanMeasurable (∅: Set (EuclideanSpace' d)) :=
  IsElementary.jordanMeasurable (IsElementary.empty d)

/-- The empty set has Jordan measure zero. -/
@[simp]
theorem JordanMeasurable.mes_of_empty (d:ℕ) : (JordanMeasurable.empty d).measure = 0 := by
  have h := JordanMeasurable.mes_of_elementary (IsElementary.empty d)
  rwa [IsElementary.measure_of_empty] at h


/-- Exercise 1.1.6 (i) (Boolean closure) -/
theorem JordanMeasurable.union {d:ℕ} {E F : Set (EuclideanSpace' d)}
  (hE: JordanMeasurable E) (hF: JordanMeasurable F) : JordanMeasurable (E ∪ F) := by
  -- Since $E$ and $F$ are both Jordan measurable, they are bounded.
  have hE_bounded : Bornology.IsBounded E := by
    exact hE.1
  have hF_bounded : Bornology.IsBounded F := by
    exact hF.1;
  constructor;
  · exact hE_bounded.union hF_bounded;
  · -- Since $E$ and $F$ are Jordan measurable, their inner and outer measures are equal.
    have h_inner_outer_eq : ∀ ε > 0, ∃ A B : Set (EuclideanSpace' d), ∃ hA : IsElementary A, ∃ hB : IsElementary B, A ⊆ E ∪ F ∧ E ∪ F ⊆ B ∧ (IsElementary.measure (hB.sdiff hA)) ≤ ε := by
      intro ε hε_pos
      obtain ⟨A₁, B₁, hA₁, hB₁, hA₁_subset_E, hE_subset_B₁, hB₁_minus_A₁⟩ : ∃ A₁ B₁ : Set (EuclideanSpace' d), ∃ hA₁ : IsElementary A₁, ∃ hB₁ : IsElementary B₁, A₁ ⊆ E ∧ E ⊆ B₁ ∧ (IsElementary.measure (hB₁.sdiff hA₁)) ≤ ε / 2 := by
        have := JordanMeasurable.equiv hE_bounded |>.out 1 2 ; simp_all only [gt_iff_lt, exists_and_left, implies_true,
          iff_true, div_pos_iff_of_pos_left, Nat.ofNat_pos]
      obtain ⟨A₂, B₂, hA₂, hB₂, hA₂_subset_F, hF_subset_B₂, hB₂_minus_A₂⟩ : ∃ A₂ B₂ : Set (EuclideanSpace' d), ∃ hA₂ : IsElementary A₂, ∃ hB₂ : IsElementary B₂, A₂ ⊆ F ∧ F ⊆ B₂ ∧ (IsElementary.measure (hB₂.sdiff hA₂)) ≤ ε / 2 := by
        have := JordanMeasurable.equiv hF_bounded |>.out 1 2;
        exact this.mp hF ( ε / 2 ) ( half_pos hε_pos ) |> fun ⟨ A₂, B₂, hA₂, hB₂, hA₂_subset_F, hF_subset_B₂, hB₂_minus_A₂ ⟩ => ⟨ A₂, B₂, hA₂, hB₂, hA₂_subset_F, hF_subset_B₂, by linarith ⟩;
      refine' ⟨ A₁ ∪ A₂, B₁ ∪ B₂, _, _, _, _, _ ⟩ <;> try { exact hA₁.union hA₂ } <;> try { exact hB₁.union hB₂ } <;> try { exact Set.union_subset_union hA₁_subset_E hA₂_subset_F } <;> try { exact Set.union_subset_union hE_subset_B₁ hF_subset_B₂ };
      refine' le_trans ( le_trans ( IsElementary.measure_mono _ _ _ ) ( IsElementary.measure_of_union _ _ ) ) _;
      rotate_left;
      exact B₁ \ A₁
      exact B₂ \ A₂
      exact hB₁.sdiff hA₁
      exact hB₂.sdiff hA₂
      exact by linarith! [ hB₁_minus_A₁, hB₂_minus_A₂ ] ;
      intro x hx; simp_all only [gt_iff_lt, Set.mem_sdiff, Set.mem_union, not_or, not_false_eq_true, and_true];
    refine' le_antisymm _ _;
    · apply_rules [ Jordan_inner_le_outer ];
      exact hE_bounded.union hF_bounded;
    · refine' le_of_forall_pos_le_add fun ε ε_pos => _;
      obtain ⟨ A, B, hA, hB, hA_sub, hB_sub, hAB ⟩ := h_inner_outer_eq ( ε / 2 ) ( half_pos ε_pos );
      -- Since $A \subseteq E \cup F \subseteq B$, we have $m(A) \leq m(E \cup F) \leq m(B)$.
      have h_bounds : hA.measure ≤ Jordan_inner_measure (E ∪ F) ∧ Jordan_outer_measure (E ∪ F) ≤ hB.measure := by
        apply And.intro;
        · exact le_csSup ( show BddAbove { m : ℝ | ∃ A : Set ( EuclideanSpace' d ), ∃ hA : IsElementary A, A ⊆ E ∪ F ∧ m = hA.measure } from ⟨ hB.measure, by rintro m ⟨ A, hA, hA_sub, rfl ⟩ ; exact le_trans ( IsElementary.measure_mono hA hB ( by tauto ) ) ( by linarith ) ⟩ ) ⟨ A, hA, hA_sub, rfl ⟩;
        · exact csInf_le ⟨ 0, by rintro x ⟨ A, hA, hA_sub, rfl ⟩ ; exact IsElementary.measure_nonneg _ ⟩ ⟨ B, hB, hB_sub, rfl ⟩;
      -- Since $A \subseteq E \cup F \subseteq B$, we have $m(B) \leq m(A) + m(B \setminus A)$.
      have h_measure_B : hB.measure ≤ hA.measure + (IsElementary.measure (hB.sdiff hA)) := by
        have h_measure_B : hB.measure ≤ (IsElementary.measure (hA.union (hB.sdiff hA))) := by
          apply_rules [ IsElementary.measure_mono ];
          grind;
        refine le_trans h_measure_B ?_;
        exact IsElementary.measure_of_union hA (IsElementary.sdiff hB hA);
      linarith

/-- The union of a finset of Jordan measurable sets is Jordan measurable. -/
lemma JordanMeasurable.union' {d:ℕ} {S: Finset (Set (EuclideanSpace' d))}
(hE: ∀ E ∈ S, JordanMeasurable E) : JordanMeasurable (⋃ E ∈ S, E) := by
  induction S using Finset.induction with
  | empty =>
    simp +zetaDelta at *
    exact empty d
  | insert E S ih hS =>
    norm_num +zetaDelta at *
    exact JordanMeasurable.union hE.1 ( hS hE.2 )

/-- Exercise 1.1.6 (i) (Boolean closure) -/
theorem JordanMeasurable.inter {d:ℕ} {E F : Set (EuclideanSpace' d)}
  (hE: JordanMeasurable E) (hF: JordanMeasurable F) : JordanMeasurable (E ∩ F) := by
  -- Since $E$ and $F$ are bounded, $E \cap F$ is also bounded.
  have h_bound : Bornology.IsBounded (E ∩ F) := by
    exact hE.1.subset ( Set.inter_subset_left );
  -- Since $E$ and $F$ are bounded, their intersection $E \cap F$ is also bounded. We'll use the fact that the intersection of two Jordan measurable sets is Jordan measurable.
  have h_jordan_measurable : ∀ ε > 0, ∃ A B : Set (EuclideanSpace' d), ∃ hA : IsElementary A, ∃ hB : IsElementary B, A ⊆ E ∩ F ∧ E ∩ F ⊆ B ∧ (hB.sdiff hA).measure ≤ ε := by
    -- Since $E$ and $F$ are bounded, we can find elementary sets $A$ and $B$ such that $A \subseteq E \cap F \subseteq B$ and $|B| - |A| \leq \epsilon$.
    have h_jordan_measurable : ∀ ε > 0, ∃ A B : Set (EuclideanSpace' d), ∃ hA : IsElementary A, ∃ hB : IsElementary B, A ⊆ E ∧ E ⊆ B ∧ (hB.sdiff hA).measure ≤ ε / 2 ∧ ∃ C D : Set (EuclideanSpace' d), ∃ hC : IsElementary C, ∃ hD : IsElementary D, C ⊆ F ∧ F ⊆ D ∧ (hD.sdiff hC).measure ≤ ε / 2 := by
      intro ε hε_pos
      obtain ⟨A, B, hA, hB, hA_sub, hB_sup, hA_B⟩ : ∃ A B : Set (EuclideanSpace' d), ∃ hA : IsElementary A, ∃ hB : IsElementary B, A ⊆ E ∧ E ⊆ B ∧ (hB.sdiff hA).measure ≤ ε / 2 := by
        have := JordanMeasurable.equiv (hE.1) |>.out 1 2; simp_all only [gt_iff_lt, exists_and_left, implies_true,
          iff_true, div_pos_iff_of_pos_left, Nat.ofNat_pos];
      obtain ⟨C, D, hC, hD, hC_sub, hD_sup, hC_D⟩ : ∃ C D : Set (EuclideanSpace' d), ∃ hC : IsElementary C, ∃ hD : IsElementary D, C ⊆ F ∧ F ⊆ D ∧ (hD.sdiff hC).measure ≤ ε / 2 := by
        have := JordanMeasurable.equiv ( show Bornology.IsBounded F from hF.1 ) |>.out 1 2;
        exact this.mp hF ( ε / 2 ) ( half_pos hε_pos ) |> fun ⟨ C, D, hC, hD, hC_sub, hD_sup, hC_D ⟩ => ⟨ C, D, hC, hD, hC_sub, hD_sup, by linarith ⟩
      use A, B, hA, hB, hA_sub, hB_sup, hA_B, C, D, hC, hD, hC_sub, hD_sup, hC_D;
    intro ε hε_pos
    obtain ⟨A, B, hA, hB, hAE, hEB, hAB, C, D, hC, hD, hCF, hFD, hCD⟩ := h_jordan_measurable ε hε_pos
    use A ∩ C, B ∩ D;
    refine' ⟨ _, _, _, _, _ ⟩;
    exact IsElementary.inter hA hC;
    exact IsElementary.inter hB hD;
    · exact Set.inter_subset_inter hAE hCF;
    · exact Set.inter_subset_inter hEB hFD;
    · -- Since $A \cap C \subseteq B \cap D$, we have $(B \cap D) \setminus (A \cap C) \subseteq (B \setminus A) \cup (D \setminus C)$.
      have h_subset : (B ∩ D) \ (A ∩ C) ⊆ (B \ A) ∪ (D \ C) := by
        simp +contextual [ Set.subset_def ];
        tauto;
      -- Since the measure of a union is less than or equal to the sum of the measures, we have:
      have h_measure_union : (IsElementary.union (hB.sdiff hA) (hD.sdiff hC)).measure ≤ (hB.sdiff hA).measure + (hD.sdiff hC).measure := by
        exact IsElementary.measure_of_union (IsElementary.sdiff hB hA) (IsElementary.sdiff hD hC);
      refine' le_trans _ ( h_measure_union.trans _ );
      · apply_rules [ IsElementary.measure_mono ];
      · linarith!;
  have h_jordan_measurable : ∀ ε > 0, Jordan_outer_measure (E ∩ F) - Jordan_inner_measure (E ∩ F) ≤ ε := by
    intro ε hε_pos
    obtain ⟨A, B, hA, hB, hA_sub, hB_sub, h_diff⟩ := h_jordan_measurable ε hε_pos
    have h_diff_le : Jordan_outer_measure (E ∩ F) ≤ hB.measure ∧ hA.measure ≤ Jordan_inner_measure (E ∩ F) := by
      exact ⟨ csInf_le ⟨ 0, by rintro x ⟨ C, hC, hC_sub, rfl ⟩ ; exact IsElementary.measure_nonneg hC ⟩ ⟨ B, hB, hB_sub, rfl ⟩, le_csSup ⟨ hB.measure, by rintro x ⟨ C, hC, hC_sub, rfl ⟩ ; exact IsElementary.measure_mono hC hB ( Set.Subset.trans hC_sub hB_sub ) ⟩ ⟨ A, hA, hA_sub, rfl ⟩ ⟩;
    have h_diff_eq : hB.measure = hA.measure + (hB.sdiff hA).measure := by
      have h_disjoint : Disjoint A (B \ A) := by
        exact disjoint_sdiff_self_right
      convert IsElementary.measure_of_disjUnion hA ( IsElementary.sdiff hB hA ) h_disjoint using 1;
      convert IsElementary.measure_irrelevant _ _;
      · exact Set.union_sdiff_cancel' (fun ⦃a⦄ a ↦ a) fun ⦃a⦄ a_1 ↦ hB_sub (hA_sub a_1);
      · exact hB;
    linarith;
  have h_jordan_measurable : Jordan_outer_measure (E ∩ F) - Jordan_inner_measure (E ∩ F) = 0 := by
    exact le_antisymm ( le_of_forall_pos_le_add fun ε hε => by linarith [ h_jordan_measurable ε hε ] ) ( sub_nonneg_of_le <| Jordan_inner_le_outer h_bound );
  exact ⟨ h_bound, by linarith ⟩

/-- Exercise 1.1.6 (i) (Boolean closure) -/
theorem JordanMeasurable.sdiff {d:ℕ} {E F : Set (EuclideanSpace' d)}
  (hE: JordanMeasurable E) (hF: JordanMeasurable F) : JordanMeasurable (E \ F) := by
  refine' ⟨ _, _ ⟩;
  · exact hE.1.subset ( Set.sdiff_subset );
  · have h_diff : ∀ ε > 0, ∃ A B : Set (EuclideanSpace' d), ∃ hA : IsElementary A, ∃ hB : IsElementary B, A ⊆ E \ F ∧ E \ F ⊆ B ∧ (hB.sdiff hA).measure ≤ ε := by
      have h_diff : ∀ ε > 0, ∃ A B : Set (EuclideanSpace' d), ∃ hA : IsElementary A, ∃ hB : IsElementary B, A ⊆ E ∧ E ⊆ B ∧ (hB.sdiff hA).measure ≤ ε / 2 ∧ ∃ C D : Set (EuclideanSpace' d), ∃ hC : IsElementary C, ∃ hD : IsElementary D, C ⊆ F ∧ F ⊆ D ∧ (hD.sdiff hC).measure ≤ ε / 2 := by
        intros ε hε_pos
        obtain ⟨A, B, hA, hB, hAB⟩ : ∃ A B : Set (EuclideanSpace' d), ∃ hA : IsElementary A, ∃ hB : IsElementary B, A ⊆ E ∧ E ⊆ B ∧ (hB.sdiff hA).measure ≤ ε / 2 := by
          have := JordanMeasurable.equiv hE.1 |>.out 1 2;
          exact this.mp hE ( ε / 2 ) ( half_pos hε_pos );
        have h_diff : ∀ ε > 0, ∃ C D : Set (EuclideanSpace' d), ∃ hC : IsElementary C, ∃ hD : IsElementary D, C ⊆ F ∧ F ⊆ D ∧ (hD.sdiff hC).measure ≤ ε / 2 := by
          have := JordanMeasurable.equiv hF.1;
          have := this.out 1 2;
          intro ε_1 a
          simp_all only [gt_iff_lt, exists_and_left, implies_true, exists_prop, List.tfae_cons_of_mem, iff_true,
            div_pos_iff_of_pos_left, Nat.ofNat_pos];
        exact ⟨ A, B, hA, hB, hAB.1, hAB.2.1, hAB.2.2, h_diff ε hε_pos ⟩;
      intro ε hε
      obtain ⟨A, B, hA, hB, hA_sub_E, hE_sub_B, hB_diff_A, C, D, hC, hD, hC_sub_F, hF_sub_D, hD_diff_C⟩ := h_diff ε hε;
      use A \ D, B \ C;
      refine' ⟨ hA.sdiff hD, hB.sdiff hC, _, _, _ ⟩;
      · exact fun x hx => ⟨ hA_sub_E hx.1, fun hx' => hx.2 <| hF_sub_D hx' ⟩;
      · exact Set.sdiff_subset_sdiff hE_sub_B hC_sub_F;
      · refine' le_trans ( IsElementary.measure_mono _ _ _ ) _;
        exact ( B \ A ) ∪ ( D \ C );
        exact IsElementary.union ( hB.sdiff hA ) ( hD.sdiff hC );
        · grind only [= Set.ofPred_true, = Set.mem_union, = Set.subset_def, = Set.ofPred_false, = Set.mem_sdiff];
        · exact le_trans ( IsElementary.measure_of_union _ _ ) ( by linarith );
    refine' le_antisymm _ _;
    · apply_rules [ Jordan_inner_le_outer ];
      exact hE.1.subset ( Set.sdiff_subset );
    · refine' le_of_forall_pos_le_add fun ε ε_pos => _;
      obtain ⟨ A, B, hA, hB, hA', hB', h ⟩ := h_diff ε ε_pos;
      refine' le_trans ( csInf_le _ ⟨ B, hB, hB', rfl ⟩ ) _;
      · exact ⟨ 0, by rintro x ⟨ A, hA, hA', rfl ⟩ ; exact hA.measure_nonneg ⟩;
      · -- Since $A \subseteq E \setminus F$, we have $hA.measure \leq \text{Jordan\_inner\_measure} (E \setminus F)$.
        have hA_le_inner : hA.measure ≤ Jordan_inner_measure (E \ F) := by
          exact le_csSup ⟨ _, fun m hm => by obtain ⟨ A, hA, hA', rfl ⟩ := hm; exact le_csSup ( show BddAbove { m : ℝ | ∃ A : Set ( EuclideanSpace' d ), ∃ hA : IsElementary A, A ⊆ E \ F ∧ m = hA.measure } from ⟨ _, fun m hm => by obtain ⟨ A, hA, hA', rfl ⟩ := hm; exact le_csSup ( show BddAbove { m : ℝ | ∃ A : Set ( EuclideanSpace' d ), ∃ hA : IsElementary A, A ⊆ E \ F ∧ m = hA.measure } from by
                                                                                                                                                                                                                                                                                          refine' ⟨ _, fun m hm => _ ⟩;
                                                                                                                                                                                                                                                                                          exact hB.measure;
                                                                                                                                                                                                                                                                                          obtain ⟨ A, hA, hA', rfl ⟩ := hm;
                                                                                                                                                                                                                                                                                          exact IsElementary.measure_mono hA hB fun ⦃a⦄ a_1 ↦ hB' (hA' a_1) ) ⟨ A, hA, hA', rfl ⟩ ⟩ ) ⟨ A, hA, hA', rfl ⟩ ⟩ ⟨ A, hA, hA', rfl ⟩;
        have hB_le_inner : hB.measure ≤ hA.measure + (hB.sdiff hA).measure := by
          have hB_le_inner : hB.measure ≤ (hA.union (hB.sdiff hA)).measure := by
            apply_rules [ IsElementary.measure_mono ];
            exact fun x hx => by by_cases hx' : x ∈ A <;> simp_all only [gt_iff_lt, exists_and_left,
              Set.union_sdiff_self, Set.mem_union, or_true];
          exact hB_le_inner.trans ( by simpa using IsElementary.measure_of_disjUnion hA ( hB.sdiff hA ) ( Set.disjoint_left.mpr fun x hx₁ hx₂ => by simp_all only [gt_iff_lt,
            exists_and_left, Set.union_sdiff_self, Set.mem_sdiff, not_true_eq_false, and_false] ) |> le_of_eq );
        linarith

/-- Exercise 1.1.6 (i) (Boolean closure) -/
theorem JordanMeasurable.symmDiff {d:ℕ} {E F : Set (EuclideanSpace' d)}
  (hE: JordanMeasurable E) (hF: JordanMeasurable F) : JordanMeasurable (symmDiff E F) := by
  convert JordanMeasurable.union ( hE.sdiff hF ) ( hF.sdiff hE ) using 1
  rfl

/-- Exercise 1.1.6 (ii) (non-negativity) -/
theorem JordanMeasurable.nonneg {d:ℕ} {E : Set (EuclideanSpace' d)}
  (hE: JordanMeasurable E) : 0 ≤ hE.measure := by
  exact Jordan_inner_measure_nonneg E

/- Exercise 1.1.6 (iii) (finite additivity) -/
noncomputable section JordanFiniteAdditivityLemmas

/-
The sum of the inner Jordan measures of two disjoint bounded sets is at most the inner Jordan measure of their union.
-/
theorem Jordan_inner_add_le {d:ℕ} {E F: Set (EuclideanSpace' d)}
  (hE: Bornology.IsBounded E) (hF: Bornology.IsBounded F) (hdisj: Disjoint E F) :
  Jordan_inner_measure E + Jordan_inner_measure F ≤ Jordan_inner_measure (E ∪ F) := by
    -- For any $a \in S_E, b \in S_F$, there exist elementary $A \subseteq E, B \subseteq F$ with $m(A)=a, m(B)=b$.
    -- Since $E, F$ are disjoint, $A, B$ are disjoint.
    -- $A \cup B \subseteq E \cup F$ is elementary, and $m(A \cup B) = m(A) + m(B) = a + b$ (by additivity of elementary measure).
    have h_sum : ∀ a ∈ {m | ∃ A, ∃ hA : IsElementary A, A ⊆ E ∧ m = hA.measure}, ∀ b ∈ {m | ∃ A, ∃ hA : IsElementary A, A ⊆ F ∧ m = hA.measure}, a + b ≤ Jordan_inner_measure (E ∪ F) := by
      intro a ha b hb
      obtain ⟨A, hA, hAE, rfl⟩ := ha
      obtain ⟨B, hB, hBF, rfl⟩ := hb
      have h_union : A ∪ B ⊆ E ∪ F := by
        exact Set.union_subset_union hAE hBF
      have h_elem : IsElementary (A ∪ B) := by
        exact IsElementary.union hA hB
      have h_add : (hA.union hB).measure = hA.measure + hB.measure := by
        apply IsElementary.measure_of_disjUnion hA hB (Disjoint.mono hAE hBF hdisj)
      have h_le : (hA.union hB).measure ≤ Jordan_inner_measure (E ∪ F) := by
        apply le_csSup; (
        obtain ⟨ C, hC ⟩ := IsElementary.contains_bounded ( hE.union hF );
        exact ⟨ _, by rintro x ⟨ A, hA, hAE, rfl ⟩ ; exact hA.measure_mono hC.1 ( hAE.trans hC.2 ) ⟩); use A ∪ B; simp_all only [Set.union_subset_iff,
          and_self, exists_const];
      linarith [h_add, h_le];
    by_contra h_contra;
    -- By definition of supremum, for any $\epsilon > 0$, there exist $a \in S_E$ and $b \in S_F$ such that $a + b > \sup S_E + \sup S_F - \epsilon$.
    obtain ⟨a, ha⟩ : ∃ a ∈ {m | ∃ A, ∃ hA : IsElementary A, A ⊆ E ∧ m = hA.measure}, a > Jordan_inner_measure E - (Jordan_inner_measure E + Jordan_inner_measure F - Jordan_inner_measure (E ∪ F)) / 2 := by
      exact by rcases exists_lt_of_lt_csSup ( show { m : ℝ | ∃ A : Set ( EuclideanSpace' d ), ∃ hA : IsElementary A, A ⊆ E ∧ m = hA.measure }.Nonempty from by exact ⟨ _, ⟨ ∅, IsElementary.empty _, by norm_num, rfl ⟩ ⟩ ) ( show Jordan_inner_measure E - ( Jordan_inner_measure E + Jordan_inner_measure F - Jordan_inner_measure ( E ∪ F ) ) / 2 < Jordan_inner_measure E from by linarith [ show 0 ≤ Jordan_inner_measure F from Jordan_inner_measure_nonneg F ] ) with ⟨ a, ha₁, ha₂ ⟩ ; exact ⟨ a, ha₁, ha₂ ⟩ ;
    obtain ⟨b, hb⟩ : ∃ b ∈ {m | ∃ A, ∃ hA : IsElementary A, A ⊆ F ∧ m = hA.measure}, b > Jordan_inner_measure F - (Jordan_inner_measure E + Jordan_inner_measure F - Jordan_inner_measure (E ∪ F)) / 2 := by
      exact exists_lt_of_lt_csSup ( show { m | ∃ A : Set ( EuclideanSpace' d ), ∃ hA : IsElementary A, A ⊆ F ∧ m = hA.measure }.Nonempty from by exact ⟨ _, ⟨ ∅, IsElementary.empty _, Set.empty_subset _, rfl ⟩ ⟩ ) ( by linarith );
    linarith [ h_sum a ha.1 b hb.1 ]

/-
The outer Jordan measure is subadditive for bounded sets.
-/
theorem Jordan_outer_subadd {d:ℕ} {E F: Set (EuclideanSpace' d)}
  (hE: Bornology.IsBounded E) (hF: Bornology.IsBounded F) :
  Jordan_outer_measure (E ∪ F) ≤ Jordan_outer_measure E + Jordan_outer_measure F := by
    -- Fix any $a \in S_E$ and $b \in S_F$.
    have h_le : ∀ a ∈ {m : ℝ | ∃ A : Set (EuclideanSpace' d), ∃ hA : IsElementary A, E ⊆ A ∧ m = hA.measure}, ∀ b ∈ {m : ℝ | ∃ B : Set (EuclideanSpace' d), ∃ hB : IsElementary B, F ⊆ B ∧ m = hB.measure}, Jordan_outer_measure (E ∪ F) ≤ a + b := by
      rintro a ⟨ A, hA, hEA, rfl ⟩ b ⟨ B, hB, hFB, rfl ⟩;
      refine' le_trans ( csInf_le _ ⟨ A ∪ B, _, _, rfl ⟩ ) _;
      any_goals exact hA.union hB;
      · exact ⟨ 0, by rintro m ⟨ A, hA, hEA, rfl ⟩ ; exact IsElementary.measure_nonneg _ ⟩;
      · exact Set.union_subset_union hEA hFB;
      · exact IsElementary.measure_of_union hA hB;
    refine' le_of_forall_pos_le_add fun ε εpos => _;
    -- Choose $a \in S_E$ and $b \in S_F$ such that $a < m^*(E) + \frac{\epsilon}{2}$ and $b < m^*(F) + \frac{\epsilon}{2}$.
    obtain ⟨a, ha₁, ha₂⟩ : ∃ a ∈ {m : ℝ | ∃ A : Set (EuclideanSpace' d), ∃ hA : IsElementary A, E ⊆ A ∧ m = hA.measure}, a < Jordan_outer_measure E + ε / 2 := by
      have := exists_lt_of_csInf_lt ( show { m : ℝ | ∃ A : Set ( EuclideanSpace' d ), ∃ hA : IsElementary A, E ⊆ A ∧ m = hA.measure }.Nonempty from ?_ ) ( show Jordan_outer_measure E + ε / 2 > Jordan_outer_measure E from by linarith );
      · exact this;
      · exact Exists.elim ( IsElementary.contains_bounded hE ) fun A hA => ⟨ _, ⟨ A, hA.1, hA.2, rfl ⟩ ⟩
    obtain ⟨b, hb₁, hb₂⟩ : ∃ b ∈ {m : ℝ | ∃ B : Set (EuclideanSpace' d), ∃ hB : IsElementary B, F ⊆ B ∧ m = hB.measure}, b < Jordan_outer_measure F + ε / 2 := by
      exact exists_lt_of_csInf_lt ( by rcases IsElementary.contains_bounded hF with ⟨ B, hB₁, hB₂ ⟩ ; exact ⟨ _, ⟨ B, hB₁, hB₂, rfl ⟩ ⟩ ) ( lt_add_of_pos_right _ ( half_pos εpos ) );
    linarith [ h_le a ha₁ b hb₁ ]

end JordanFiniteAdditivityLemmas

theorem JordanMeasurable.mes_of_disjUnion {d:ℕ} {E F : Set (EuclideanSpace' d)}
  (hE: JordanMeasurable E) (hF: JordanMeasurable F) (hEF: Disjoint E F)
  : (hE.union hF).measure = hE.measure + hF.measure := by
  -- Apply the additivity property of the Jordan measure.
  have h_add : Jordan_outer_measure (E ∪ F) = Jordan_outer_measure E + Jordan_outer_measure F := by
    apply le_antisymm
    generalize_proofs at *; (
    apply_rules [ Jordan_outer_subadd, hE.1, hF.1 ]);
    -- By Lemma 1.1.11, we have Jordan_inner_measure E + Jordan_inner_measure F ≤ Jordan_inner_measure (E ∪ F).
    have h_inner_add : Jordan_inner_measure E + Jordan_inner_measure F ≤ Jordan_inner_measure (E ∪ F) := by
      exact Jordan_inner_add_le hE.1 hF.1 hEF;
    linarith [ hE.2, hF.2, Jordan_inner_le_outer hE.1, Jordan_inner_le_outer hF.1, Jordan_inner_le_outer ( hE.1.union hF.1 ) ]
  generalize_proofs at *;
  rw [ JordanMeasurable.eq_outer, JordanMeasurable.eq_outer, JordanMeasurable.eq_outer ] ; simp_all only


/-- Exercise 1.1.6 (iii) (finite additivity) -/
lemma JordanMeasurable.measure_of_disjUnion' {d:ℕ} {S: Finset (Set (EuclideanSpace' d))}
(hE: ∀ E ∈ S, JordanMeasurable E) (hdisj: (S : Set (Set (EuclideanSpace' d))).PairwiseDisjoint id):
  (JordanMeasurable.union' hE).measure = ∑ E:S, (hE E.val E.property).measure := by
  induction S using Finset.induction with
  | empty =>
    simp_all only [Finset.coe_empty, Set.pairwiseDisjoint_empty, Finset.notMem_empty, Set.iUnion_of_empty,
      Set.iUnion_empty, mes_of_empty, Finset.univ_eq_empty, Finset.coe_mem, Finset.sum_empty]
  | insert E S hS ih =>
    simp_all only [Set.PairwiseDisjoint, Finset.univ_eq_attach, Finset.mem_insert,
      Finset.coe_mem, or_true, Finset.coe_insert, Set.iUnion_iUnion_eq_or_left, Finset.attach_insert,
      Finset.mem_image, Finset.mem_attach, Subtype.mk.injEq, true_and, Subtype.exists, exists_prop,
      exists_eq_right, not_false_eq_true, Finset.sum_insert, Finset.coe_attach, Subtype.forall,
      implies_true, Set.injOn_of_eq_iff_eq, Finset.sum_image];
    convert JordanMeasurable.mes_of_disjUnion ( hE E ( Finset.mem_insert_self E S ) ) ( JordanMeasurable.union' fun x hx => hE x ( Finset.mem_insert_of_mem hx ) ) _ using 1;
    · congr! 1;
      · rw [ eq_comm ];
        convert JordanMeasurable.eq_outer ( hE E ( Finset.mem_insert_self E S ) ) using 1;
      · convert ih ( fun x hx => hE x ( Finset.mem_insert_of_mem hx ) ) ( fun x hx y hy hxy => hdisj ( by simp_all only [Finset.mem_insert,
        forall_eq_or_imp, Finset.mem_coe, ne_eq, Set.mem_insert_iff, or_true] ) ( by simp_all only [Finset.mem_insert,
          forall_eq_or_imp, Finset.mem_coe, ne_eq, Set.mem_insert_iff, or_true] ) hxy ) |> Eq.symm;
    · simp_all only [Finset.mem_insert, forall_eq_or_imp, Set.Pairwise, Finset.mem_coe,
      ne_eq, Set.mem_insert_iff, not_true_eq_false, disjoint_self, id_eq, Set.bot_eq_empty,
      IsEmpty.forall_iff, true_and, Set.disjoint_iUnion_right, not_false_eq_true, implies_true,
      forall_const];
      exact fun x hx => hdisj.1 x hx ( by
      obtain ⟨left, right⟩ := hE
      obtain ⟨left_1, right_1⟩ := hdisj
      obtain ⟨left, right_2⟩ := left
      apply Aesop.BuiltinRules.not_intro
      intro a
      subst a
      simp_all only [not_true_eq_false] )

/-- Exercise 1.1.6 (iv) (monotonicity) -/
theorem JordanMeasurable.mono {d:ℕ} {E F : Set (EuclideanSpace' d)}
  (hE: JordanMeasurable E) (hF: JordanMeasurable F) (hEF: E ⊆ F)
  : hE.measure ≤ hF.measure := by
  obtain ⟨ M, M_mem ⟩ := hF;
  obtain ⟨ N, N_mem ⟩ := hE;
  convert le_csInf _ _;
  · obtain ⟨ A, hA ⟩ := IsElementary.contains_bounded M;
    exact ⟨ _, ⟨ A, hA.1, hA.2, rfl ⟩ ⟩;
  · rintro _ ⟨ A, hA, hAF, rfl ⟩;
    refine' csInf_le _ _;
    · exact ⟨ 0, by rintro x ⟨ A, hA, hAE, rfl ⟩ ; exact hA.measure_nonneg ⟩;
    · exact ⟨ A, hA, hEF.trans hAF, rfl ⟩

/-- Exercise 1.1.6 (v) (finite subadditivity) -/
theorem JordanMeasurable.mes_of_union {d:ℕ} {E F : Set (EuclideanSpace' d)}
  (hE: JordanMeasurable E) (hF: JordanMeasurable F)
  : (hE.union hF).measure ≤ hE.measure + hF.measure := by
  by_contra h_contra;
  -- Since $E$ and $F$ are not disjoint, we can find a smaller set $G$ such that $E \cup F = E \cup G$ and $G$ is disjoint from $E$.
  obtain ⟨G, hG⟩ : ∃ G : Set (EuclideanSpace' d), Disjoint E G ∧ E ∪ F = E ∪ G ∧ G ⊆ F := by
    exact ⟨ F \ E, disjoint_sdiff_self_right, by simp_all only [not_le, Set.union_sdiff_self], fun x hx => hx.1 ⟩;
  have hG_measurable : JordanMeasurable G := by
    have hG_measurable : JordanMeasurable (F \ E) := by
      exact sdiff hF hE;
    convert hG_measurable using 1;
    ext x;
    exact ⟨ fun hx => ⟨ hG.2.2 hx, fun hx' => hG.1.le_bot ⟨ hx', hx ⟩ ⟩, fun hx => by rw [ Set.ext_iff ] at hG; specialize hG; have := hG.2.1 x; simp_all only [not_le,
      Set.mem_sdiff, Set.mem_union, or_true, false_or, true_iff] ⟩;
  have hG_measure : (hE.union hG_measurable).measure = hE.measure + hG_measurable.measure := by
    convert JordanMeasurable.mes_of_disjUnion hE hG_measurable hG.1 using 1;
  have hG_measure_le : hG_measurable.measure ≤ hF.measure := by
    apply JordanMeasurable.mono hG_measurable hF hG.2.2;
  exact h_contra <| by simpa only [ hG.2.1 ] using hG_measure.le.trans <| add_le_add_right hG_measure_le _;

/-- Exercise 1.1.6 (v) (finite subadditivity) -/
lemma JordanMeasurable.measure_of_union' {d:ℕ} {S: Finset (Set (EuclideanSpace' d))}
(hE: ∀ E ∈ S, JordanMeasurable E) :
  (JordanMeasurable.union' hE).measure ≤ ∑ E:S, (hE E.val E.property).measure := by
  induction S using Finset.induction_on with
  | empty =>
    simp_all only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, mes_of_empty, Finset.univ_eq_empty,
      Finset.coe_mem, Finset.sum_empty, le_refl]
  | insert a S ha ih =>
    convert le_trans ( JordanMeasurable.mes_of_union ( hE a ( Finset.mem_insert_self a S ) ) ( JordanMeasurable.union' fun E hE' => hE E ( Finset.mem_insert_of_mem hE' ) ) ) ( add_le_add_right ( ih fun E hE' => hE E ( Finset.mem_insert_of_mem hE' ) ) _ ) using 1;
    · simp_all only [Finset.univ_eq_attach, Finset.mem_insert, Finset.coe_mem, or_true, Set.iUnion_iUnion_eq_or_left];
    · simp +decide [Finset.sum_insert, ha]
      classical
      apply Finset.sum_image; intro x _ y _ hxy; exact Subtype.ext (Subtype.mk.inj hxy)

open Pointwise

/-- Exercise 1.1.6 (vi) (translation invariance) -/
theorem JordanMeasurable.translate {d:ℕ} {E: Set (EuclideanSpace' d)}
  (hE: JordanMeasurable E) (x: EuclideanSpace' d) : JordanMeasurable (E + {x}) := by
  refine' ⟨ _, _ ⟩;
  · have := hE.1;
    rw [ isBounded_iff_forall_norm_le ] at *;
    exact ⟨ this.choose + ‖x‖, fun y hy => by rcases Set.mem_add.mp hy with ⟨ y', hy', z', hz', rfl ⟩ ; exact le_trans ( norm_add_le _ _ ) ( add_le_add ( this.choose_spec _ hy' ) ( by simp_all only [Set.mem_singleton_iff,
      Set.add_singleton, Set.image_add_right, Set.mem_preimage, add_neg_cancel_right, le_refl] ) ) ⟩;
  · -- By definition of Jordan inner and outer measures, we have:
    have h_inner : Jordan_inner_measure (E + {x}) = Jordan_inner_measure E := by
      unfold Jordan_inner_measure;
      congr! 3;
      constructor <;> rintro ⟨ A, hA, hA', h ⟩;
      · use A + { -x };
        refine' ⟨ _, _, _ ⟩;
        exact IsElementary.translate hA (-x);
        intro y hy; obtain ⟨ a, ha, b, hb, rfl ⟩ := hy;
        subst h
        simp_all only [Set.add_singleton, Set.image_add_right, Set.mem_singleton_iff]
        subst hb
        obtain ⟨left, right⟩ := hE
        obtain ⟨w, h⟩ := hA
        subst h
        simp_all only [Set.iUnion_subset_iff, Set.mem_iUnion, exists_prop]
        obtain ⟨w_1, h⟩ := ha
        obtain ⟨left_1, right_1⟩ := h
        apply hA'
        on_goal 2 => { exact right_1
        }
        · simp_all only;
        · rw [ h, IsElementary.measure_of_translate ];
      · use A + {x};
        refine' ⟨ _, _, _ ⟩;
        exact IsElementary.translate hA x;
        · exact Set.add_subset_add hA' ( Set.Subset.refl _ );
        · rw [ h, IsElementary.measure_of_translate ]
    have h_outer : Jordan_outer_measure (E + {x}) = Jordan_outer_measure E := by
      rw [ eq_comm, Jordan_outer_measure, Jordan_outer_measure ];
      congr! 3;
      constructor <;> rintro ⟨ A, hA, hA', rfl ⟩;
      · refine' ⟨ A + { x }, _, _, _ ⟩;
        exact IsElementary.translate hA x;
        · exact Set.add_subset_add hA' ( Set.Subset.refl _ );
        · exact Eq.symm (IsElementary.measure_of_translate hA x);
      · refine' ⟨ A + { -x }, _, _, _ ⟩;
        exact IsElementary.translate hA (-x);
        · intro y hy; specialize hA' ( Set.add_mem_add hy ( Set.mem_singleton x ) ) ; simp_all only [Set.add_singleton,
          Set.image_add_right, neg_neg, Set.mem_preimage];
        · exact Eq.symm (IsElementary.measure_of_translate hA (-x));
    exact h_inner.trans ( hE.2.trans h_outer.symm )

/-- Exercise 1.1.6 (vi) (translation invariance) -/
lemma JordanMeasurable.measure_of_translate {d:ℕ} {E: Set (EuclideanSpace' d)}
(hE: JordanMeasurable E) (x: EuclideanSpace' d):
  (hE.translate x).measure ≤ hE.measure := by
  have := hE.1;
  have h_factor : ∀ (E : Set (EuclideanSpace' d)), Bornology.IsBounded E → Jordan_outer_measure (E + {x}) ≤ Jordan_outer_measure E := by
    intros E hE_bounded
    have h_factor : ∀ (A : Set (EuclideanSpace' d)), Bornology.IsBounded E → IsElementary A → E ⊆ A → E + {x} ⊆ A + {x} := by
      exact fun A a a a ↦ Set.add_subset_add_right a;
    apply_rules [ csInf_le_csInf ];
    · exact ⟨ 0, by rintro m ⟨ A, hA, hA', rfl ⟩ ; exact IsElementary.measure_nonneg hA ⟩;
    · exact Exists.elim ( IsElementary.contains_bounded hE_bounded ) fun A hA => ⟨ _, ⟨ A, hA.1, hA.2, rfl ⟩ ⟩;
    · rintro m ⟨ A, hA, hEA, rfl ⟩;
      use A + {x};
      exact ⟨ hA.translate x, h_factor A hE_bounded hA hEA, by exact Eq.symm (IsElementary.measure_of_translate hA x) ⟩;
  convert h_factor E this using 1;
  · convert JordanMeasurable.eq_outer _;
  · exact eq_outer hE;

section Helpers

private lemma Jordan_outer_mono {d:ℕ} {E F: Set (EuclideanSpace' d)}
    (hEF: E ⊆ F) (hF: Bornology.IsBounded F) :
    Jordan_outer_measure E ≤ Jordan_outer_measure F := by
  apply le_csInf
  · obtain ⟨A, hA, hFA⟩ := IsElementary.contains_bounded hF
    exact ⟨hA.measure, A, hA, hFA, rfl⟩
  · rintro _ ⟨A, hA, hFA, rfl⟩
    exact Jordan_outer_le hA (hEF.trans hFA)

private lemma Jordan_inner_mono {d:ℕ} {E F: Set (EuclideanSpace' d)}
    (hEF: E ⊆ F) (hF: Bornology.IsBounded F) :
    Jordan_inner_measure E ≤ Jordan_inner_measure F := by
  apply csSup_le (Jordan_inner_nonempty E)
  rintro _ ⟨A, hA, hAE, rfl⟩
  exact le_Jordan_inner hA (hAE.trans hEF) hF

private lemma Box.isClosed_Icc {d:ℕ} (B: Box d) :
    IsClosed (⟨fun i ↦ BoundedInterval.Icc (B.side i).a (B.side i).b⟩ : Box d).toSet := by
  have heq : (⟨fun i ↦ BoundedInterval.Icc (B.side i).a (B.side i).b⟩ : Box d).toSet =
      ⋂ i : Fin d, (fun x : EuclideanSpace' d ↦ x i) ⁻¹' Set.Icc (B.side i).a (B.side i).b := by
    ext x
    simp [Box.mem_toSet]
  rw [heq]
  exact isClosed_iInter fun i ↦ _root_.isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

private lemma Box.isOpen_Ioo {d:ℕ} (B: Box d) :
    IsOpen (⟨fun i ↦ BoundedInterval.Ioo (B.side i).a (B.side i).b⟩ : Box d).toSet := by
  have heq : (⟨fun i ↦ BoundedInterval.Ioo (B.side i).a (B.side i).b⟩ : Box d).toSet =
      ⋂ i : Fin d, (fun x : EuclideanSpace' d ↦ x i) ⁻¹' Set.Ioo (B.side i).a (B.side i).b := by
    ext x
    simp [Box.mem_toSet]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ _root_.isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

private lemma Box.volume_Icc {d:ℕ} (B: Box d) :
    |(⟨fun i ↦ BoundedInterval.Icc (B.side i).a (B.side i).b⟩ : Box d)|ᵥ = |B|ᵥ := by
  simp [Box.volume, BoundedInterval.length]

private lemma Box.volume_Ioo {d:ℕ} (B: Box d) :
    |(⟨fun i ↦ BoundedInterval.Ioo (B.side i).a (B.side i).b⟩ : Box d)|ᵥ = |B|ᵥ := by
  simp [Box.volume, BoundedInterval.length]

private noncomputable def Box.sub_Icc {d:ℕ} (B: Box d) (N: ℕ) (κ: Fin d → Fin N) : Box d where
  side i := BoundedInterval.Icc
    ((B.side i).a + (κ i : ℝ) * ((B.side i).b - (B.side i).a) / N)
    ((B.side i).a + ((κ i : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N)

private noncomputable def Box.sub_Ioo {d:ℕ} (B: Box d) (N: ℕ) (κ: Fin d → Fin N) : Box d where
  side i := BoundedInterval.Ioo
    ((B.side i).a + (κ i : ℝ) * ((B.side i).b - (B.side i).a) / N)
    ((B.side i).a + ((κ i : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N)

private lemma Box.sub_Ioo_subset_sub_Icc {d:ℕ} (B: Box d) (N: ℕ) (κ: Fin d → Fin N) :
    (Box.sub_Ioo B N κ).toSet ⊆ (Box.sub_Icc B N κ).toSet := by
  intro x hx i
  exact Set.Ioo_subset_Icc_self (hx i)

private lemma Box.sub_Icc_subset_Icc {d:ℕ} (B: Box d) {N: ℕ} (hN: 0 < N)
    (hle: ∀ i, (B.side i).a ≤ (B.side i).b) (κ: Fin d → Fin N) :
    (Box.sub_Icc B N κ).toSet ⊆
      (⟨fun i ↦ BoundedInterval.Icc (B.side i).a (B.side i).b⟩ : Box d).toSet := by
  intro x hx i
  have hmem := hx i
  simp only [Box.sub_Icc, BoundedInterval.set_Icc, Set.mem_Icc] at hmem ⊢
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlen : 0 ≤ (B.side i).b - (B.side i).a := sub_nonneg.mpr (hle i)
  have hk0 : (0 : ℝ) ≤ κ i := Nat.cast_nonneg _
  have hk1 : (κ i : ℝ) + 1 ≤ N := by exact_mod_cast (κ i).isLt
  constructor
  · have : 0 ≤ (κ i : ℝ) * ((B.side i).b - (B.side i).a) / N := by positivity
    linarith
  · have hdiv : ((κ i : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N ≤ (B.side i).b - (B.side i).a := by
      rw [div_le_iff₀ hNpos]
      nlinarith
    linarith

private lemma Box.mem_sub_Icc_of_mem_Icc {d:ℕ} (B: Box d) {N: ℕ} (hN: 0 < N)
    {x: EuclideanSpace' d} (hx: ∀ i, x i ∈ Set.Icc (B.side i).a (B.side i).b) :
    ∃ κ : Fin d → Fin N, x ∈ (Box.sub_Icc B N κ).toSet := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcoord : ∀ i : Fin d, ∃ k : Fin N,
      x i ∈ Set.Icc
        ((B.side i).a + (k : ℝ) * ((B.side i).b - (B.side i).a) / N)
        ((B.side i).a + ((k : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N) := by
    intro i
    obtain ⟨hxa, hxb⟩ := hx i
    by_cases heq : (B.side i).a = (B.side i).b
    · refine ⟨⟨0, hN⟩, ?_⟩
      have hxi : x i = (B.side i).a := le_antisymm (by linarith) hxa
      simp only [Set.mem_Icc, Nat.cast_zero, zero_div, add_zero, heq, sub_self,
        zero_add, mul_zero, hxi, le_refl, and_self]
    · have hlt : (B.side i).a < (B.side i).b := lt_of_le_of_ne (hxa.trans hxb) heq
      have hlen : 0 < (B.side i).b - (B.side i).a := sub_pos.mpr hlt
      by_cases htop : x i = (B.side i).b
      · refine ⟨⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, ?_⟩
        have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          rw [Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
          ring
        have hN1_le : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
        simp only [Set.mem_Icc]
        constructor
        · have : ((N - 1 : ℕ) : ℝ) * ((B.side i).b - (B.side i).a) / N ≤ (B.side i).b - (B.side i).a := by
            rw [div_le_iff₀ hNpos]
            nlinarith
          linarith
        · rw [htop, hN1]
          have : (N : ℝ) * ((B.side i).b - (B.side i).a) / N = (B.side i).b - (B.side i).a := by
            field_simp
          linarith
      · have hxb_lt : x i < (B.side i).b := lt_of_le_of_ne hxb htop
        set t : ℝ := (x i - (B.side i).a) * N / ((B.side i).b - (B.side i).a)
        have ht0 : 0 ≤ t := by positivity
        have htN : t < N := by
          rw [div_lt_iff₀ hlen]
          nlinarith
        have hfloor_lt : ⌊t⌋₊ < N := by
          rw [Nat.floor_lt ht0]
          exact htN
        refine ⟨⟨⌊t⌋₊, hfloor_lt⟩, ?_⟩
        have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
        have h2 : t < (⌊t⌋₊ : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_floor t
        simp only [Set.mem_Icc]
        constructor
        · have : (⌊t⌋₊ : ℝ) * ((B.side i).b - (B.side i).a) / N ≤ x i - (B.side i).a := by
            rw [div_le_iff₀ hNpos]
            have := (le_div_iff₀ hlen).mp h1
            linarith
          linarith
        · have : x i - (B.side i).a ≤ ((⌊t⌋₊ : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N := by
            rw [le_div_iff₀ hNpos]
            have := (div_lt_iff₀ hlen).mp h2
            linarith
          linarith
  choose κ hκ using hcoord
  exact ⟨κ, fun i ↦ hκ i⟩

private lemma Box.volume_sub_Icc {d:ℕ} (B: Box d) {N: ℕ} (hN: 0 < N)
    (hle: ∀ i, (B.side i).a ≤ (B.side i).b) (κ: Fin d → Fin N) :
    |Box.sub_Icc B N κ|ᵥ = |B|ᵥ / (N : ℝ)^d := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp only [Box.volume, Box.sub_Icc, BoundedInterval.length]
  have h1 : ∀ i : Fin d,
      max ((B.side i).a + ((κ i : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N -
        ((B.side i).a + (κ i : ℝ) * ((B.side i).b - (B.side i).a) / N)) 0
      = ((B.side i).b - (B.side i).a) / N := by
    intro i
    have hdiff : (B.side i).a + ((κ i : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N -
        ((B.side i).a + (κ i : ℝ) * ((B.side i).b - (B.side i).a) / N) =
        ((B.side i).b - (B.side i).a) / N := by ring
    rw [hdiff, max_eq_left]
    have : 0 ≤ (B.side i).b - (B.side i).a := sub_nonneg.mpr (hle i)
    positivity
  have h2 : ∀ i : Fin d, max ((B.side i).b - (B.side i).a) 0 = (B.side i).b - (B.side i).a :=
    fun i ↦ max_eq_left (sub_nonneg.mpr (hle i))
  simp_rw [h1, h2, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

private lemma Box.volume_sub_Ioo {d:ℕ} (B: Box d) {N: ℕ} (hN: 0 < N)
    (hle: ∀ i, (B.side i).a ≤ (B.side i).b) (κ: Fin d → Fin N) :
    |Box.sub_Ioo B N κ|ᵥ = |B|ᵥ / (N : ℝ)^d := by
  simpa [Box.volume, Box.sub_Ioo, Box.sub_Icc, BoundedInterval.length] using
    Box.volume_sub_Icc B hN hle κ

private lemma Box.sub_Ioo_pairwiseDisjoint {d:ℕ} (B: Box d) {N: ℕ} (hN: 0 < N)
    (hlt: ∀ i, (B.side i).a < (B.side i).b) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin d → Fin N))
      (fun κ ↦ (Box.sub_Ioo B N κ).toSet) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  intro κ₁ _ κ₂ _ hne
  change Disjoint (Box.sub_Ioo B N κ₁).toSet (Box.sub_Ioo B N κ₂).toSet
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  have h1 := hx₁ i
  have h2 := hx₂ i
  simp only [Box.sub_Ioo, BoundedInterval.set_Ioo, Set.mem_Ioo] at h1 h2
  have hlen : 0 < ((B.side i).b - (B.side i).a) / N := div_pos (sub_pos.mpr (hlt i)) hNpos
  have hk12 : ((κ₁ i : ℝ) < (κ₂ i : ℝ) + 1) := by
    have hlt1 : (κ₁ i : ℝ) * (((B.side i).b - (B.side i).a) / N) <
        ((κ₂ i : ℝ) + 1) * (((B.side i).b - (B.side i).a) / N) := by
      have : (B.side i).a + (κ₁ i : ℝ) * ((B.side i).b - (B.side i).a) / N <
          (B.side i).a + ((κ₂ i : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N := h1.1.trans h2.2
      linarith [show (κ₁ i : ℝ) * (((B.side i).b - (B.side i).a) / N) =
          (κ₁ i : ℝ) * ((B.side i).b - (B.side i).a) / N by ring,
        show ((κ₂ i : ℝ) + 1) * (((B.side i).b - (B.side i).a) / N) =
          ((κ₂ i : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N by ring]
    exact (mul_lt_mul_iff_of_pos_right hlen).mp hlt1
  have hk21 : ((κ₂ i : ℝ) < (κ₁ i : ℝ) + 1) := by
    have hlt2 : (κ₂ i : ℝ) * (((B.side i).b - (B.side i).a) / N) <
        ((κ₁ i : ℝ) + 1) * (((B.side i).b - (B.side i).a) / N) := by
      have : (B.side i).a + (κ₂ i : ℝ) * ((B.side i).b - (B.side i).a) / N <
          (B.side i).a + ((κ₁ i : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N := h2.1.trans h1.2
      linarith [show (κ₂ i : ℝ) * (((B.side i).b - (B.side i).a) / N) =
          (κ₂ i : ℝ) * ((B.side i).b - (B.side i).a) / N by ring,
        show ((κ₁ i : ℝ) + 1) * (((B.side i).b - (B.side i).a) / N) =
          ((κ₁ i : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N by ring]
    exact (mul_lt_mul_iff_of_pos_right hlen).mp hlt2
  have hk12' : (κ₁ i : ℕ) < (κ₂ i : ℕ) + 1 := by exact_mod_cast hk12
  have hk21' : (κ₂ i : ℕ) < (κ₁ i : ℕ) + 1 := by exact_mod_cast hk21
  omega

private lemma Box.sub_Ioo_injective {d:ℕ} (B: Box d) {N: ℕ} (hN: 0 < N)
    (hlt: ∀ i, (B.side i).a < (B.side i).b) :
    Function.Injective (fun κ : Fin d → Fin N ↦ Box.sub_Ioo B N κ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  intro κ₁ κ₂ heq
  dsimp at heq
  apply (Box.sub_Ioo_pairwiseDisjoint B hN hlt).eq (Set.mem_univ κ₁) (Set.mem_univ κ₂)
  rw [Set.not_disjoint_iff]
  have hne : (Box.sub_Ioo B N κ₁).toSet.Nonempty := by
    refine ⟨.toLp 2 (fun i ↦ (B.side i).a + ((κ₁ i : ℝ) + 1 / 2) * ((B.side i).b - (B.side i).a) / N), ?_⟩
    intro i
    simp only [Box.sub_Ioo, BoundedInterval.set_Ioo, Set.mem_Ioo]
    have hlen : 0 < ((B.side i).b - (B.side i).a) / N := div_pos (sub_pos.mpr (hlt i)) hNpos
    have hlo : (κ₁ i : ℝ) * ((B.side i).b - (B.side i).a) / N <
        ((κ₁ i : ℝ) + 1 / 2) * ((B.side i).b - (B.side i).a) / N := by
      have : ((κ₁ i : ℝ) + 1 / 2) * ((B.side i).b - (B.side i).a) / N -
          (κ₁ i : ℝ) * ((B.side i).b - (B.side i).a) / N =
          (1 / 2) * (((B.side i).b - (B.side i).a) / N) := by ring
      linarith
    have hhi : ((κ₁ i : ℝ) + 1 / 2) * ((B.side i).b - (B.side i).a) / N <
        ((κ₁ i : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N := by
      have : ((κ₁ i : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N -
          ((κ₁ i : ℝ) + 1 / 2) * ((B.side i).b - (B.side i).a) / N =
          (1 / 2) * (((B.side i).b - (B.side i).a) / N) := by ring
      linarith
    exact ⟨by linarith, by linarith⟩
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, hx, by change x ∈ (Box.sub_Ioo B N κ₂).toSet; rw [← heq]; exact hx⟩

private lemma Box.sub_Icc_dist_le {d:ℕ} (B: Box d) {N: ℕ} (hN: 0 < N)
    (_hle: ∀ i, (B.side i).a ≤ (B.side i).b) (κ: Fin d → Fin N)
    {x y: EuclideanSpace' d} (hx: x ∈ (Box.sub_Icc B N κ).toSet)
    (hy: y ∈ (Box.sub_Icc B N κ).toSet) :
    dist x y ≤ Real.sqrt (∑ i : Fin d, ((B.side i).b - (B.side i).a)^2) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [dist_eq_norm, EuclideanSpace'.norm_eq]
  have hcoord : ∀ i : Fin d, (x i - y i)^2 ≤ (((B.side i).b - (B.side i).a) / N)^2 := by
    intro i
    have hxi := hx i
    have hyi := hy i
    simp only [Box.sub_Icc, BoundedInterval.set_Icc, Set.mem_Icc] at hxi hyi
    have hstep : ((κ i : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N =
        (κ i : ℝ) * ((B.side i).b - (B.side i).a) / N + ((B.side i).b - (B.side i).a) / N := by ring
    rw [hstep] at hxi hyi
    have habs : |x i - y i| ≤ ((B.side i).b - (B.side i).a) / N := by
      rw [abs_le]
      constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
    nlinarith [abs_nonneg (x i - y i), sq_abs (x i - y i)]
  calc Real.sqrt (∑ i : Fin d, ((x - y) i)^2)
      = Real.sqrt (∑ i : Fin d, (x i - y i)^2) := by rfl
    _ ≤ Real.sqrt (∑ i : Fin d, (((B.side i).b - (B.side i).a) / N)^2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hcoord i)
    _ = Real.sqrt ((∑ i : Fin d, ((B.side i).b - (B.side i).a)^2) / (N : ℝ)^2) := by
        congr 1; simp_rw [div_pow, ← Finset.sum_div]
    _ = Real.sqrt (∑ i : Fin d, ((B.side i).b - (B.side i).a)^2) / Real.sqrt ((N : ℝ)^2) :=
        Real.sqrt_div (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) _
    _ = Real.sqrt (∑ i : Fin d, ((B.side i).b - (B.side i).a)^2) / N := by
        rw [Real.sqrt_sq hNpos.le]

private lemma Box.sub_Icc_convex {d:ℕ} (B: Box d) (N: ℕ) (κ: Fin d → Fin N) :
    Convex ℝ (Box.sub_Icc B N κ).toSet := by
  intro x hx y hy a b ha hb hab i
  simp only [Box.sub_Icc, BoundedInterval.set_Icc, Set.mem_Icc, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  have hxi := hx i
  have hyi := hy i
  set lo := (B.side i).a + (κ i : ℝ) * ((B.side i).b - (B.side i).a) / N
  set hi := (B.side i).a + ((κ i : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N
  constructor
  · calc lo = a * lo + b * lo := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x i + b * y i := add_le_add (mul_le_mul_of_nonneg_left hxi.1 ha)
          (mul_le_mul_of_nonneg_left hyi.1 hb)
  · calc a * x i + b * y i ≤ a * hi + b * hi := add_le_add (mul_le_mul_of_nonneg_left hxi.2 ha)
          (mul_le_mul_of_nonneg_left hyi.2 hb)
      _ = hi := by rw [← add_mul, hab, one_mul]

private lemma IsPreconnected.inter_frontier_nonempty {X: Type*} [TopologicalSpace X]
    {S E: Set X} (hS: IsPreconnected S) (hE: (S ∩ E).Nonempty) (hEc: (S ∩ Eᶜ).Nonempty) :
    (S ∩ frontier E).Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have hsub : S ⊆ interior E ∪ (closure E)ᶜ := by
    intro x hx
    by_cases hx_int : x ∈ interior E
    · exact Or.inl hx_int
    · right
      intro hx_cl
      have : x ∈ S ∩ frontier E := ⟨hx, hx_cl, hx_int⟩
      rw [h_empty] at this
      exact this
  have h1 : (S ∩ interior E).Nonempty := by
    obtain ⟨x, hxS, hxE⟩ := hE
    rcases hsub hxS with hx_int | hx_ncl
    · exact ⟨x, hxS, hx_int⟩
    · exact False.elim (hx_ncl (subset_closure hxE))
  have h2 : (S ∩ (closure E)ᶜ).Nonempty := by
    obtain ⟨y, hyS, hyEc⟩ := hEc
    rcases hsub hyS with hy_int | hy_ncl
    · exact False.elim (hyEc (interior_subset hy_int))
    · exact ⟨y, hyS, hy_ncl⟩
  obtain ⟨x, _, hx_int, hx_ncl⟩ := hS (interior E) (closure E)ᶜ
    isOpen_interior isClosed_closure.isOpen_compl hsub h1 h2
  exact hx_ncl (subset_closure (interior_subset hx_int))

private lemma IsElementary.iUnion_box {d:ℕ} {ι: Type*} (I: Finset ι) (B: ι → Box d) :
    IsElementary (⋃ i ∈ I, (B i).toSet) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using IsElementary.empty d
  | insert a I' ha ih =>
    have heq : (⋃ i ∈ insert a I', (B i).toSet) = (B a).toSet ∪ ⋃ i ∈ I', (B i).toSet := by
      ext x; simp [Finset.mem_insert]
    rw [heq]
    exact (IsElementary.box (B a)).union ih

private lemma IsElementary.measure_iUnion_box_le {d:ℕ} {ι: Type*} (I: Finset ι) (B: ι → Box d)
    (hE: IsElementary (⋃ i ∈ I, (B i).toSet)) :
    hE.measure ≤ ∑ i ∈ I, |B i|ᵥ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have heq : (⋃ i ∈ (∅ : Finset ι), (B i).toSet) = ∅ := by simp
    rw [IsElementary.measure_eq_of_set_eq hE (IsElementary.empty d) heq,
      IsElementary.measure_of_empty, Finset.sum_empty]
  | insert a I' ha ih =>
    have heq : (⋃ i ∈ insert a I', (B i).toSet) = (B a).toSet ∪ ⋃ i ∈ I', (B i).toSet := by
      ext x; simp [Finset.mem_insert]
    have hrest := IsElementary.iUnion_box I' B
    have hm := IsElementary.measure_eq_of_set_eq hE ((IsElementary.box (B a)).union hrest) heq
    have hsub := IsElementary.measure_of_union (IsElementary.box (B a)) hrest
    have hba : (IsElementary.box (B a)).measure = |B a|ᵥ := IsElementary.measure_of_box (B a)
    have hih := ih hrest
    rw [Finset.sum_insert ha]
    linarith

private lemma IsElementary.measure_iUnion_box_eq {d:ℕ} {ι: Type*} (I: Finset ι) (B: ι → Box d)
    (hdisj: (I : Set ι).PairwiseDisjoint (fun i ↦ (B i).toSet))
    (hE: IsElementary (⋃ i ∈ I, (B i).toSet)) :
    hE.measure = ∑ i ∈ I, |B i|ᵥ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have heq : (⋃ i ∈ (∅ : Finset ι), (B i).toSet) = ∅ := by simp
    rw [IsElementary.measure_eq_of_set_eq hE (IsElementary.empty d) heq,
      IsElementary.measure_of_empty, Finset.sum_empty]
  | insert a I' ha ih =>
    have heq : (⋃ i ∈ insert a I', (B i).toSet) = (B a).toSet ∪ ⋃ i ∈ I', (B i).toSet := by
      ext x; simp [Finset.mem_insert]
    have hrest := IsElementary.iUnion_box I' B
    have hdisj' : Disjoint (B a).toSet (⋃ i ∈ I', (B i).toSet) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a I'))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi))
        (fun h ↦ ha (h ▸ hi))
    have hm := IsElementary.measure_eq_of_set_eq hE ((IsElementary.box (B a)).union hrest) heq
    have hadd := IsElementary.measure_of_disjUnion (IsElementary.box (B a)) hrest hdisj'
    have hba : (IsElementary.box (B a)).measure = |B a|ᵥ := IsElementary.measure_of_box (B a)
    have hdisj_sub : (I' : Set ι).PairwiseDisjoint (fun i ↦ (B i).toSet) :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a I'))
    have hih := ih hdisj_sub hrest
    rw [Finset.sum_insert ha]
    linarith

private lemma Box.closed_eq_Icc {d:ℕ} {B: Box d} (hB: IsClosed B.toSet) (hne: B.toSet.Nonempty) :
    B.toSet = (⟨fun i ↦ BoundedInterval.Icc (B.side i).a (B.side i).b⟩ : Box d).toSet := by
  have hle : ∀ i, (B.side i).a ≤ (B.side i).b :=
    fun i ↦ (B.side i).nonempty_implies_le (B.side_nonempty_of_nonempty hne i)
  apply subset_antisymm
  · intro x hx i
    exact (B.side i).subset_Icc _ (hx i)
  · have h_cl : closure B.toSet =
        (⟨fun i ↦ BoundedInterval.Icc (B.side i).a (B.side i).b⟩ : Box d).toSet := by
      apply subset_antisymm
      · exact closure_minimal (fun x hx i ↦ (B.side i).subset_Icc _ (hx i)) (Box.isClosed_Icc B)
      · intro x hx
        rw [Metric.mem_closure_iff]
        intro r hr
        obtain ⟨y₀, hy₀⟩ := hne
        have h_coord : ∀ i : Fin d, ∃ z : ℝ, z ∈ (B.side i : Set ℝ) ∧ |x i - z| < r / (d + 1) := by
          intro i
          have hxi := hx i
          simp only [BoundedInterval.set_Icc, Set.mem_Icc] at hxi
          by_cases hlt : (B.side i).a < (B.side i).b
          · set δ := min ((B.side i).b - (B.side i).a) (r / (d + 1)) / 4
            have hδ : 0 < δ := by positivity
            have hδ1 : δ ≤ ((B.side i).b - (B.side i).a) / 4 :=
              div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
            have hδ2 : δ ≤ r / (d + 1) / 4 :=
              div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
            by_cases hmid : x i ≤ ((B.side i).a + (B.side i).b) / 2
            · refine ⟨x i + δ, (B.side i).Ioo_subset _ ⟨by linarith, by linarith⟩, ?_⟩
              rw [show x i - (x i + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
              linarith [show (0 : ℝ) < r / (d + 1) by positivity]
            · refine ⟨x i - δ, (B.side i).Ioo_subset _ ⟨by linarith, by linarith⟩, ?_⟩
              rw [show x i - (x i - δ) = δ by ring, abs_of_pos hδ]
              linarith [show (0 : ℝ) < r / (d + 1) by positivity]
          · have heq : (B.side i).a = (B.side i).b := le_antisymm (hle i) (not_lt.mp hlt)
            have hxi' : x i = (B.side i).a := by linarith
            refine ⟨y₀ i, hy₀ i, ?_⟩
            have hyi : y₀ i ∈ Set.Icc (B.side i).a (B.side i).b := (B.side i).subset_Icc _ (hy₀ i)
            have hyi' : y₀ i = (B.side i).a := by linarith [hyi.1, hyi.2]
            rw [hxi', hyi', sub_self, abs_zero]
            positivity
        choose z hz_mem hz_dist using h_coord
        refine ⟨.toLp 2 z, hz_mem, ?_⟩
        rw [dist_eq_norm, EuclideanSpace'.norm_eq]
        have hsq : ∑ i : Fin d, (x i - z i)^2 ≤ ∑ _ : Fin d, (r / (d + 1))^2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have := hz_dist i
          nlinarith [abs_nonneg (x i - z i), sq_abs (x i - z i)]
        have hsum : ∑ _ : Fin d, (r / (d + 1))^2 < r^2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hd : (d : ℝ) < (d : ℝ) + 1 := lt_add_one _
          calc (d : ℝ) * (r / (d + 1))^2
              < ((d : ℝ) + 1) * (r / (d + 1))^2 := by nlinarith [sq_pos_of_pos (show 0 < r / (d + 1) by positivity)]
            _ = r^2 / ((d : ℝ) + 1) := by field_simp
            _ ≤ r^2 / 1 := div_le_div_of_nonneg_left (sq_nonneg r) (by norm_num) (by linarith)
            _ = r^2 := div_one _
        calc Real.sqrt (∑ i : Fin d, ((x - .toLp 2 z) i)^2)
            = Real.sqrt (∑ i : Fin d, (x i - z i)^2) := rfl
          _ < Real.sqrt (r^2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (lt_of_le_of_lt hsq hsum)
          _ = r := Real.sqrt_sq hr.le
    rw [← hB.closure_eq]
    exact h_cl.symm.subset

private lemma graph_outer_zero {d:ℕ} {B:Box d} (hB: IsClosed B.toSet) {f: EuclideanSpace' d → ℝ}
    (hf: ContinuousOn f B.toSet) :
    Bornology.IsBounded { p | ∃ x ∈ B.toSet, EuclideanSpace'.prod_equiv d 1 p = ⟨ x, f x ⟩ } ∧
    Jordan_outer_measure { p | ∃ x ∈ B.toSet, EuclideanSpace'.prod_equiv d 1 p = ⟨ x, f x ⟩ } = 0 := by
  set G : Set (EuclideanSpace' (d + 1)) :=
    { p | ∃ x ∈ B.toSet, EuclideanSpace'.prod_equiv d 1 p = ⟨ x, f x ⟩ }
  have hB_cpt : IsCompact B.toSet :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hB, (IsElementary.box B).isBounded⟩
  have hG_bdd : Bornology.IsBounded G := by
    have hB_bdd := (IsElementary.box B).isBounded
    rw [Metric.isBounded_iff_subset_closedBall 0] at hB_bdd ⊢
    obtain ⟨M₁, hM₁⟩ := hB_bdd
    have hf_bdd : ∃ M₂ : ℝ, ∀ x ∈ B.toSet, |f x| ≤ M₂ := by
      rcases B.toSet.eq_empty_or_nonempty with h_emp | h_ne
      · exact ⟨0, fun x hx ↦ by rw [h_emp] at hx; exact hx.elim⟩
      · obtain ⟨M₂, hM₂⟩ := (hB_cpt.image_of_continuousOn hf).isBounded.subset_closedBall 0
        refine ⟨M₂, fun x hx ↦ ?_⟩
        have := hM₂ ⟨x, hx, rfl⟩
        simpa [Metric.mem_closedBall, Real.dist_eq] using this
    obtain ⟨M₂, hM₂⟩ := hf_bdd
    refine ⟨Real.sqrt (M₁ ^ 2 + M₂ ^ 2), fun p hp ↦ ?_⟩
    obtain ⟨x, hxB, hpx⟩ := hp
    have hp_eq : p = (EuclideanSpace'.prod_equiv d 1).symm ⟨x, f x⟩ :=
      ((EuclideanSpace'.prod_equiv d 1).symm_apply_eq.mpr hpx.symm).symm
    rw [hp_eq, Metric.mem_closedBall, dist_zero_right]
    have hx_norm : ‖x‖ ≤ M₁ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM₁ hxB
    have hfx_norm : ‖(f x : EuclideanSpace' 1)‖ ≤ M₂ := by
      have : ‖(f x : EuclideanSpace' 1)‖ = |f x| := by
        rw [EuclideanSpace'.norm_eq]; simp [Real.sqrt_sq_eq_abs]
      rw [this]; exact hM₂ x hxB
    have hsq_prod : ‖(EuclideanSpace'.prod_equiv d 1).symm ⟨x, f x⟩‖ ^ 2 =
        ‖x‖ ^ 2 + ‖(f x : EuclideanSpace' 1)‖ ^ 2 := by
      have hx0 : 0 ≤ ∑ i : Fin d, (x i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hy0 : 0 ≤ ∑ j : Fin 1, ((f x : EuclideanSpace' 1) j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hp0 : 0 ≤ ∑ i : Fin (d + 1), ((EuclideanSpace'.prod_equiv d 1).symm ⟨x, f x⟩ i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      simp only [EuclideanSpace'.norm_eq, Real.sq_sqrt hp0, Real.sq_sqrt hx0, Real.sq_sqrt hy0]
      rw [Fin.sum_univ_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := i.isLt
        have : Fin.castAdd 1 i = ⟨(i : ℕ), Nat.lt_add_right 1 hi⟩ := by ext; simp [Fin.castAdd]
        rw [this]
        simp [EuclideanSpace'.prod_equiv, hi]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := j.isLt
        have : Fin.natAdd d j = ⟨d + (j : ℕ), Nat.add_lt_add_left hj d⟩ := by ext; simp [Fin.natAdd]
        rw [this]
        have hnot : ¬ d + (j : ℕ) < d := Nat.not_lt.mpr (Nat.le_add_right _ _)
        simp [EuclideanSpace'.prod_equiv]
    have hsq : ‖(EuclideanSpace'.prod_equiv d 1).symm ⟨x, f x⟩‖ ^ 2 ≤ M₁ ^ 2 + M₂ ^ 2 := by
      rw [hsq_prod]
      nlinarith [norm_nonneg x, norm_nonneg (f x : EuclideanSpace' 1)]
    nlinarith [Real.sqrt_nonneg (M₁ ^ 2 + M₂ ^ 2),
      Real.sq_sqrt (add_nonneg (sq_nonneg M₁) (sq_nonneg M₂)),
      norm_nonneg ((EuclideanSpace'.prod_equiv d 1).symm ⟨x, f x⟩)]
  refine ⟨hG_bdd, le_antisymm ?_ (Jordan_outer_measure_nonneg G)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  rcases B.toSet.eq_empty_or_nonempty with h_emp | h_ne
  · have hG_emp : G = ∅ := by ext p; simp [G, h_emp]
    rw [hG_emp, ← JordanMeasurable.eq_outer (JordanMeasurable.empty (d + 1)),
      JordanMeasurable.mes_of_empty]
    exact hε.le
  · have hle : ∀ i, (B.side i).a ≤ (B.side i).b :=
      fun i ↦ (B.side i).nonempty_implies_le (B.side_nonempty_of_nonempty h_ne i)
    have hB_eq_Icc := Box.closed_eq_Icc hB h_ne
    set V : ℝ := |B|ᵥ
    have hV_nonneg : 0 ≤ V := by
      simp only [V, Box.volume]
      exact Finset.prod_nonneg fun i _ ↦ BoundedInterval.length_nonneg _
    set δ : ℝ := ε / (2 * (V + 1))
    have hδ_pos : 0 < δ := by positivity
    have huc := hB_cpt.uniformContinuousOn_of_continuous hf
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη_pos, hη⟩ := huc δ hδ_pos
    set diam : ℝ := Real.sqrt (∑ i : Fin d, ((B.side i).b - (B.side i).a)^2)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (diam / η)
    set N' : ℕ := max N 1
    have hN'_pos : 0 < N' := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
    have hN'_real : (0 : ℝ) < N' := Nat.cast_pos.mpr hN'_pos
    have hdiam_lt : diam / N' < η := by
      have : diam / η < N' := lt_of_lt_of_le hN_gt (by exact_mod_cast le_max_left N 1)
      exact (div_lt_iff₀ hN'_real).mpr ((div_lt_iff₀ hη_pos).mp this |>.trans_eq (mul_comm _ _))
    have hκ_sub : ∀ κ : Fin d → Fin N', (Box.sub_Icc B N' κ).toSet ⊆ B.toSet := by
      intro κ; rw [hB_eq_Icc]; exact Box.sub_Icc_subset_Icc B hN'_pos hle κ
    have hκ_ne : ∀ κ : Fin d → Fin N', (Box.sub_Icc B N' κ).toSet.Nonempty := by
      intro κ
      refine ⟨.toLp 2 (fun i ↦ (B.side i).a + (κ i : ℝ) * ((B.side i).b - (B.side i).a) / N'), ?_⟩
      intro i
      simp only [Box.sub_Icc, BoundedInterval.set_Icc, Set.mem_Icc]
      have hlen : 0 ≤ ((B.side i).b - (B.side i).a) / N' := div_nonneg (sub_nonneg.mpr (hle i)) hN'_real.le
      have hsplit : (B.side i).a + ((κ i : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N' =
          (B.side i).a + (κ i : ℝ) * ((B.side i).b - (B.side i).a) / N' + ((B.side i).b - (B.side i).a) / N' := by ring
      exact ⟨le_refl _, by linarith⟩
    choose xκ hxκ using hκ_ne
    let R : (Fin d → Fin N') → Box (d + 1) := fun κ ↦
      (Box.sub_Icc B N' κ).prod ⟨fun _ ↦ BoundedInterval.Icc (f (xκ κ) - δ) (f (xκ κ) + δ)⟩
    have hG_sub : G ⊆ ⋃ κ ∈ (Finset.univ : Finset (Fin d → Fin N')), (R κ).toSet := by
      rintro p ⟨x, hxB, hpx⟩
      have hx_icc : ∀ i, x i ∈ Set.Icc (B.side i).a (B.side i).b := fun i ↦ (B.side i).subset_Icc _ (hxB i)
      obtain ⟨κ, hxκ_mem⟩ := Box.mem_sub_Icc_of_mem_Icc B hN'_pos hx_icc
      refine Set.mem_iUnion₂.mpr ⟨κ, Finset.mem_univ _, ?_⟩
      rw [← Box.prod_toSet]
      have hpx' : (EuclideanSpace'.prod_equiv d 1).symm ⟨x, f x⟩ = p :=
        (EuclideanSpace'.prod_equiv d 1).symm_apply_eq.mpr hpx.symm
      refine ⟨⟨x, f x⟩, ⟨hxκ_mem, ?_⟩, hpx'⟩
      intro j
      simp only [BoundedInterval.set_Icc, Set.mem_Icc]
      have hfx_eq : ((Real.equiv_EuclideanSpace' (f x)) : EuclideanSpace' 1) j = f x := rfl
      rw [hfx_eq]
      have hdist : dist x (xκ κ) < η :=
        lt_of_le_of_lt (Box.sub_Icc_dist_le B hN'_pos hle κ hxκ_mem (hxκ κ)) hdiam_lt
      have hfx := hη x hxB (xκ κ) (hκ_sub κ (hxκ κ)) hdist
      rw [Real.dist_eq, abs_lt] at hfx
      constructor <;> linarith
    have hU_elem := IsElementary.iUnion_box (Finset.univ : Finset (Fin d → Fin N')) R
    have h_outer_le := Jordan_outer_le hU_elem hG_sub
    have h_union_le := IsElementary.measure_iUnion_box_le (Finset.univ : Finset (Fin d → Fin N')) R hU_elem
    have hR_vol : ∀ κ : Fin d → Fin N', |R κ|ᵥ = (V / (N' : ℝ)^d) * (2 * δ) := by
      intro κ
      have h_right : |(⟨fun _ ↦ BoundedInterval.Icc (f (xκ κ) - δ) (f (xκ κ) + δ)⟩ : Box 1)|ᵥ = 2 * δ := by
        simp only [Box.volume, Fin.prod_univ_one, BoundedInterval.length]
        rw [show (f (xκ κ) + δ) - (f (xκ κ) - δ) = 2 * δ by ring, max_eq_left (by positivity)]
      rw [Box.volume_prod, Box.volume_sub_Icc B hN'_pos hle κ, h_right]
    have h_sum_eq : ∑ κ ∈ (Finset.univ : Finset (Fin d → Fin N')), |R κ|ᵥ = 2 * δ * V := by
      simp_rw [hR_vol, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      have hNd : (N' : ℝ)^d ≠ 0 := pow_ne_zero _ hN'_real.ne'
      calc (N' : ℝ)^d * ((V / (N' : ℝ)^d) * (2 * δ))
          = ((N' : ℝ)^d / (N' : ℝ)^d) * (2 * δ * V) := by ring
        _ = 1 * (2 * δ * V) := by rw [div_self hNd]
        _ = 2 * δ * V := one_mul _
    have hδV : 2 * δ * V ≤ ε := by
      have hV1 : 0 < V + 1 := by linarith
      calc 2 * δ * V = 2 * (ε / (2 * (V + 1))) * V := rfl
        _ = ε * (V / (V + 1)) := by field_simp
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hV1).mpr (by linarith)) hε.le
        _ = ε := mul_one _
    linarith

private lemma measure_uniq_sum {d:ℕ} (m0 : Set (EuclideanSpace' d) → ℝ)
    (hm0_empty : m0 ∅ = 0)
    (hm0_add : ∀ {E F : Set (EuclideanSpace' d)}, IsElementary E → IsElementary F →
      Disjoint E F → m0 (E ∪ F) = m0 E + m0 F)
    {ι : Type*} (I : Finset ι) (f : ι → Set (EuclideanSpace' d))
    (hf : ∀ i ∈ I, IsElementary (f i)) (hdisj : (I : Set ι).PairwiseDisjoint f) :
    m0 (⋃ i ∈ I, f i) = ∑ i ∈ I, m0 (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [hm0_empty]
  | insert a I' ha ih =>
    have heq : (⋃ i ∈ insert a I', f i) = f a ∪ ⋃ i ∈ I', f i := by
      ext x; simp [Finset.mem_insert]
    have hf' : ∀ i ∈ I', IsElementary (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hrest_elem : IsElementary (⋃ i ∈ I', f i) := by
      have : (⋃ i ∈ I', f i) = ⋃ E ∈ I'.image f, E := by ext x; simp
      rw [this]
      exact IsElementary.union' fun E hE ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hE
        exact hf' i hi
    have hdisj_rest : Disjoint (f a) (⋃ i ∈ I', f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a I'))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [heq, hm0_add (hf a (Finset.mem_insert_self a I')) hrest_elem hdisj_rest,
      ih hf' (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a I'))),
      Finset.sum_insert ha]

private lemma measure_uniq_cube {d:ℕ} (m0 : Set (EuclideanSpace' d) → ℝ)
    (hm0_empty : m0 ∅ = 0)
    (hm0_add : ∀ {E F : Set (EuclideanSpace' d)}, IsElementary E → IsElementary F →
      Disjoint E F → m0 (E ∪ F) = m0 E + m0 F)
    (hm0_trans : ∀ {E : Set (EuclideanSpace' d)}, IsElementary E → ∀ x, m0 (E + {x}) = m0 E)
    (n : ℕ) (hn : 0 < n) :
    m0 (⟨fun _ ↦ BoundedInterval.Ioc 0 (1 / (n : ℝ))⟩ : Box d).toSet =
      m0 (Box.unit_cube d).toSet / (n : ℝ)^d := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let C : Box d := ⟨fun _ ↦ BoundedInterval.Ioc 0 (1 / (n : ℝ))⟩
  let xk : (Fin d → Fin n) → EuclideanSpace' d := fun k ↦ .toLp 2 (fun i ↦ (k i : ℝ) / n)
  have hsub_disj : ((Finset.univ : Finset (Fin d → Fin n)) : Set (Fin d → Fin n)).PairwiseDisjoint
      (fun k ↦ C.toSet + {xk k}) := by
    intro k₁ _ k₂ _ hne
    change Disjoint (C.toSet + {xk k₁}) (C.toSet + {xk k₂})
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := Set.mem_add.mp hy₁
    obtain ⟨a₂, ha₂, b₂, hb₂, hy₂_eq⟩ := Set.mem_add.mp hy₂
    rw [Set.mem_singleton_iff.mp hb₁] at hy₂_eq
    rw [Set.mem_singleton_iff.mp hb₂] at hy₂_eq
    ext i
    have ha₁i := ha₁ i
    have ha₂i := ha₂ i
    simp only [C, BoundedInterval.set_Ioc, Set.mem_Ioc] at ha₁i ha₂i
    have hcoord : a₂ i + (k₂ i : ℝ) / n = a₁ i + (k₁ i : ℝ) / n := by
      have := congr_fun (congrArg WithLp.ofLp hy₂_eq) i
      simpa [xk] using this
    have hk12 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := by
      have : (k₁ i : ℝ) / n < ((k₂ i : ℝ) + 1) / n := by
        have : ((k₂ i : ℝ) + 1) / n = (k₂ i : ℝ) / n + 1 / n := by ring
        linarith
      exact (div_lt_div_iff_of_pos_right hn_pos).mp this
    have hk21 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := by
      have : (k₂ i : ℝ) / n < ((k₁ i : ℝ) + 1) / n := by
        have : ((k₁ i : ℝ) + 1) / n = (k₁ i : ℝ) / n + 1 / n := by ring
        linarith
      exact (div_lt_div_iff_of_pos_right hn_pos).mp this
    have hk12' : (k₁ i : ℕ) < (k₂ i : ℕ) + 1 := by exact_mod_cast hk12
    have hk21' : (k₂ i : ℕ) < (k₁ i : ℕ) + 1 := by exact_mod_cast hk21
    omega
  have hunion : (⋃ k ∈ (Finset.univ : Finset (Fin d → Fin n)), C.toSet + {xk k}) =
      (Box.unit_cube d).toSet := by
    ext y
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    constructor
    · rintro ⟨k, hy⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hy
      rw [Set.mem_singleton_iff.mp hb]
      intro i
      have hai := ha i
      simp only [C, BoundedInterval.set_Ioc, Set.mem_Ioc] at hai
      simp only [BoundedInterval.set_Ioc, Set.mem_Ioc]
      have hk0 : (0 : ℝ) ≤ k i := Nat.cast_nonneg _
      have hk1 : (k i : ℝ) + 1 ≤ n := by exact_mod_cast (k i).isLt
      have h1 : 0 ≤ (k i : ℝ) / n := by positivity
      have h2 : 1 / (n : ℝ) + (k i : ℝ) / n ≤ 1 := by
        rw [← add_div, div_le_one hn_pos]
        linarith
      exact ⟨by simp [xk]; linarith, by simp [xk]; linarith⟩
    · intro hy
      have hcoord : ∀ i : Fin d, ∃ k : Fin n,
          y i - (k : ℝ) / n ∈ Set.Ioc 0 (1 / (n : ℝ)) := by
        intro i
        have hyi := hy i
        simp only [BoundedInterval.set_Ioc, Set.mem_Ioc] at hyi
        obtain ⟨k, hk_lt, hkl, hku⟩ : ∃ k : ℕ, k < n ∧ (k : ℝ) < y i * n ∧ y i * n ≤ (k : ℝ) + 1 := by
          have hny_pos : 0 < y i * n := mul_pos hyi.1 hn_pos
          have hny_le : y i * n ≤ n := by nlinarith
          by_cases hint : ∃ m : ℕ, y i * n = m
          · obtain ⟨m, hm⟩ := hint
            have hm_pos : 0 < m := by
              by_contra h0
              have hm0 : m = 0 := by omega
              rw [hm0, Nat.cast_zero] at hm
              linarith
            have hm_le : m ≤ n := by exact_mod_cast (hm ▸ hny_le)
            refine ⟨m - 1, by omega, ?_, ?_⟩
            · rw [Nat.cast_sub (Nat.succ_le_of_lt hm_pos), Nat.cast_one, hm]; linarith
            · rw [Nat.cast_sub (Nat.succ_le_of_lt hm_pos), Nat.cast_one, hm]; linarith
          · have hm_lt : ⌊y i * n⌋₊ < n := by
              rw [Nat.floor_lt hny_pos.le]
              rcases eq_or_lt_of_le hny_le with h_eq | h_lt
              · exfalso; exact hint ⟨n, h_eq⟩
              · exact h_lt
            refine ⟨⌊y i * n⌋₊, hm_lt, ?_, by exact_mod_cast (Nat.lt_succ_floor _).le⟩
            rcases eq_or_lt_of_le (Nat.floor_le hny_pos.le) with h_eq | h_lt
            · exfalso; exact hint ⟨⌊y i * n⌋₊, h_eq.symm⟩
            · exact h_lt
        refine ⟨⟨k, hk_lt⟩, ?_⟩
        simp only [Set.mem_Ioc]
        have hlo : (k : ℝ) / n < y i := (div_lt_iff₀ hn_pos).mpr hkl
        have hhi : y i ≤ ((k : ℝ) + 1) / n := (le_div_iff₀ hn_pos).mpr hku
        have hsplit : ((k : ℝ) + 1) / n = (k : ℝ) / n + 1 / n := by ring
        exact ⟨by linarith, by linarith⟩
      choose k hk using hcoord
      refine ⟨k, Set.mem_add.mpr ⟨.toLp 2 (fun i ↦ y i - (k i : ℝ) / n), hk, xk k, rfl, ?_⟩⟩
      apply PiLp.ext; intro i; simp [xk]
  have hC_elem : IsElementary C.toSet := IsElementary.box C
  have hsum := measure_uniq_sum m0 hm0_empty hm0_add (Finset.univ : Finset (Fin d → Fin n))
    (fun k ↦ C.toSet + {xk k}) (fun k _ ↦ hC_elem.translate (xk k)) hsub_disj
  rw [hunion] at hsum
  have hterm : ∀ k : Fin d → Fin n, m0 (C.toSet + {xk k}) = m0 C.toSet :=
    fun k ↦ hm0_trans hC_elem (xk k)
  have hsum2 : ∑ k ∈ (Finset.univ : Finset (Fin d → Fin n)), m0 (C.toSet + {xk k}) =
      (n : ℝ)^d * m0 C.toSet := by
    simp only [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hnd_ne : (n : ℝ)^d ≠ 0 := pow_ne_zero _ hn_pos.ne'
  rw [hsum2] at hsum
  exact (eq_div_iff hnd_ne).mpr (by linarith)

private lemma measure_uniq_grid {d:ℕ} (m0 : Set (EuclideanSpace' d) → ℝ)
    (hm0_empty : m0 ∅ = 0)
    (hm0_add : ∀ {E F : Set (EuclideanSpace' d)}, IsElementary E → IsElementary F →
      Disjoint E F → m0 (E ∪ F) = m0 E + m0 F)
    (hm0_trans : ∀ {E : Set (EuclideanSpace' d)}, IsElementary E → ∀ x, m0 (E + {x}) = m0 E)
    (n : ℕ) (hn : 0 < n) (p q : Fin d → ℤ) (hpq : ∀ i, p i ≤ q i) :
    m0 (⟨fun i ↦ BoundedInterval.Ioc ((p i : ℝ) / n) ((q i : ℝ) / n)⟩ : Box d).toSet =
      m0 (Box.unit_cube d).toSet *
        |(⟨fun i ↦ BoundedInterval.Ioc ((p i : ℝ) / n) ((q i : ℝ) / n)⟩ : Box d)|ᵥ := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let B : Box d := ⟨fun i ↦ BoundedInterval.Ioc ((p i : ℝ) / n) ((q i : ℝ) / n)⟩
  let C : Box d := ⟨fun _ ↦ BoundedInterval.Ioc 0 (1 / (n : ℝ))⟩
  let xk : (Fin d → ℤ) → EuclideanSpace' d := fun k ↦ .toLp 2 (fun i ↦ (k i : ℝ) / n)
  let S : Finset (Fin d → ℤ) := Fintype.piFinset (fun i ↦ Finset.Ico (p i) (q i))
  have hsub_disj : (S : Set (Fin d → ℤ)).PairwiseDisjoint (fun k ↦ C.toSet + {xk k}) := by
    intro k₁ _ k₂ _ hne
    change Disjoint (C.toSet + {xk k₁}) (C.toSet + {xk k₂})
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := Set.mem_add.mp hy₁
    obtain ⟨a₂, ha₂, b₂, hb₂, hy₂_eq⟩ := Set.mem_add.mp hy₂
    rw [Set.mem_singleton_iff.mp hb₁] at hy₂_eq
    rw [Set.mem_singleton_iff.mp hb₂] at hy₂_eq
    ext i
    have ha₁i := ha₁ i
    have ha₂i := ha₂ i
    simp only [C, BoundedInterval.set_Ioc, Set.mem_Ioc] at ha₁i ha₂i
    have hcoord : a₂ i + (k₂ i : ℝ) / n = a₁ i + (k₁ i : ℝ) / n := by
      have := congr_fun (congrArg WithLp.ofLp hy₂_eq) i
      simpa [xk] using this
    have hk12 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := by
      have : (k₁ i : ℝ) / n < ((k₂ i : ℝ) + 1) / n := by
        have : ((k₂ i : ℝ) + 1) / n = (k₂ i : ℝ) / n + 1 / n := by ring
        linarith
      exact (div_lt_div_iff_of_pos_right hn_pos).mp this
    have hk21 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := by
      have : (k₂ i : ℝ) / n < ((k₁ i : ℝ) + 1) / n := by
        have : ((k₁ i : ℝ) + 1) / n = (k₁ i : ℝ) / n + 1 / n := by ring
        linarith
      exact (div_lt_div_iff_of_pos_right hn_pos).mp this
    have hk12' : k₁ i < k₂ i + 1 := by exact_mod_cast hk12
    have hk21' : k₂ i < k₁ i + 1 := by exact_mod_cast hk21
    omega
  have hunion : (⋃ k ∈ S, C.toSet + {xk k}) = B.toSet := by
    ext y
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨k, hk, hy⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hy
      rw [Set.mem_singleton_iff.mp hb]
      intro i
      have hai := ha i
      simp only [C, BoundedInterval.set_Ioc, Set.mem_Ioc] at hai
      simp only [B, BoundedInterval.set_Ioc, Set.mem_Ioc]
      have hki := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hk i)
      have hp_le : (p i : ℝ) / n ≤ (k i : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast hki.1) hn_pos.le
      have hk_le : ((k i : ℝ) + 1) / n ≤ (q i : ℝ) / n := by
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        exact_mod_cast (by omega : k i + 1 ≤ q i)
      have hsplit : 1 / (n : ℝ) + (k i : ℝ) / n = ((k i : ℝ) + 1) / n := by ring
      exact ⟨by simp [xk]; linarith, by simp [xk]; linarith⟩
    · intro hy
      have hcoord : ∀ i : Fin d, ∃ k ∈ Finset.Ico (p i) (q i),
          y i - (k : ℝ) / n ∈ Set.Ioc 0 (1 / (n : ℝ)) := by
        intro i
        have hyi := hy i
        simp only [B, BoundedInterval.set_Ioc, Set.mem_Ioc] at hyi
        have hpi : (p i : ℝ) < y i * n := (div_lt_iff₀ hn_pos).mp hyi.1
        have hqi : y i * n ≤ q i := (le_div_iff₀ hn_pos).mp hyi.2
        set k : ℤ := ⌈y i * n⌉ - 1
        have hk_lt : (k : ℝ) < y i * n := by
          have := Int.ceil_lt_add_one (y i * n)
          push_cast [k]; linarith
        have hk_ge : y i * n ≤ (k : ℝ) + 1 := by
          have := Int.le_ceil (y i * n)
          push_cast [k]; linarith
        have hkp : p i ≤ k := by
          have : (p i : ℝ) < (k : ℝ) + 1 := hpi.trans_le hk_ge
          have : p i < k + 1 := by exact_mod_cast this
          omega
        have hkq : k < q i := by
          have : (k : ℝ) < q i := hk_lt.trans_le hqi
          exact_mod_cast this
        refine ⟨k, Finset.mem_Ico.mpr ⟨hkp, hkq⟩, ?_⟩
        simp only [Set.mem_Ioc]
        have hlo := (div_lt_iff₀ hn_pos).mpr hk_lt
        have hhi := (le_div_iff₀ hn_pos).mpr hk_ge
        have hsplit : ((k : ℝ) + 1) / n = (k : ℝ) / n + 1 / n := by ring
        exact ⟨by linarith, by linarith⟩
      choose k hk_mem hk_in using hcoord
      refine ⟨k, Fintype.mem_piFinset.mpr hk_mem,
        Set.mem_add.mpr ⟨.toLp 2 (fun i ↦ y i - (k i : ℝ) / n), hk_in, xk k, rfl, ?_⟩⟩
      apply PiLp.ext; intro i; simp [xk]
  have hC_elem : IsElementary C.toSet := IsElementary.box C
  have hsum := measure_uniq_sum m0 hm0_empty hm0_add S (fun k ↦ C.toSet + {xk k})
    (fun k _ ↦ hC_elem.translate (xk k)) hsub_disj
  rw [hunion] at hsum
  have hcube := measure_uniq_cube m0 hm0_empty hm0_add hm0_trans n hn
  have hterm : ∀ k ∈ S, m0 (C.toSet + {xk k}) = m0 (Box.unit_cube d).toSet / (n : ℝ)^d :=
    fun k _ ↦ (hm0_trans hC_elem (xk k)).trans hcube
  have hsum2 : ∑ k ∈ S, m0 (C.toSet + {xk k}) =
      (S.card : ℝ) * (m0 (Box.unit_cube d).toSet / (n : ℝ)^d) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.card : ℝ) = ∏ i : Fin d, ((q i - p i : ℤ) : ℝ) := by
    simp only [S, Fintype.card_piFinset]
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Int.card_Ico]
    have hnn : 0 ≤ q i - p i := sub_nonneg.mpr (hpq i)
    exact_mod_cast (Int.toNat_of_nonneg hnn)
  have hvol : |B|ᵥ = ∏ i : Fin d, (((q i - p i : ℤ) : ℝ) / n) := by
    simp only [B, Box.volume, BoundedInterval.length]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hnonneg' : 0 ≤ (q i : ℝ) / n - (p i : ℝ) / n := by
      have : (p i : ℝ) ≤ q i := by exact_mod_cast hpq i
      rw [← sub_div]; exact div_nonneg (sub_nonneg.mpr this) hn_pos.le
    rw [max_eq_left hnonneg']
    push_cast; ring
  have hpow : (∏ i : Fin d, (((q i - p i : ℤ) : ℝ) / n)) =
      (∏ i : Fin d, ((q i - p i : ℤ) : ℝ)) / (n : ℝ)^d := by
    simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    ring
  rw [hsum, hsum2, hcard, hvol, hpow]
  ring

private lemma measure_uniq_box {d:ℕ} (m0 : Set (EuclideanSpace' d) → ℝ)
    (hm0_nonneg : ∀ E, IsElementary E → 0 ≤ m0 E)
    (hm0_empty : m0 ∅ = 0)
    (hm0_add : ∀ {E F : Set (EuclideanSpace' d)}, IsElementary E → IsElementary F →
      Disjoint E F → m0 (E ∪ F) = m0 E + m0 F)
    (hm0_trans : ∀ {E : Set (EuclideanSpace' d)}, IsElementary E → ∀ x, m0 (E + {x}) = m0 E)
    (B : Box d) : m0 B.toSet = m0 (Box.unit_cube d).toSet * |B|ᵥ := by
  classical
  set c : ℝ := m0 (Box.unit_cube d).toSet
  have hm0_mono : ∀ {E F : Set (EuclideanSpace' d)}, IsElementary E → IsElementary F →
      E ⊆ F → m0 E ≤ m0 F := by
    intro E F hE hF hEF
    have h1 := hm0_add hE (hF.sdiff hE) disjoint_sdiff_self_right
    rw [Set.union_sdiff_cancel hEF] at h1
    have hnn := hm0_nonneg (F \ E) (hF.sdiff hE)
    linarith
  rcases B.toSet.eq_empty_or_nonempty with h_emp | h_ne
  · rw [h_emp, hm0_empty, Box.volume_eq_zero_of_empty B h_emp, mul_zero]
  · have hle : ∀ i, (B.side i).a ≤ (B.side i).b :=
      fun i ↦ (B.side i).nonempty_implies_le (B.side_nonempty_of_nonempty h_ne i)
    let p_up : ℕ → Fin d → ℤ := fun n i ↦ ⌊((n + 1 : ℕ) : ℝ) * (B.side i).a⌋ - 1
    let q_up : ℕ → Fin d → ℤ := fun n i ↦ ⌈((n + 1 : ℕ) : ℝ) * (B.side i).b⌉ + 1
    let p_lo : ℕ → Fin d → ℤ := fun n i ↦ ⌈((n + 1 : ℕ) : ℝ) * (B.side i).a⌉ + 1
    let q_lo : ℕ → Fin d → ℤ := fun n i ↦
      max (⌈((n + 1 : ℕ) : ℝ) * (B.side i).a⌉ + 1) (⌊((n + 1 : ℕ) : ℝ) * (B.side i).b⌋ - 1)
    let B_up : ℕ → Box d := fun n ↦
      ⟨fun i ↦ BoundedInterval.Ioc ((p_up n i : ℝ) / (n + 1 : ℕ)) ((q_up n i : ℝ) / (n + 1 : ℕ))⟩
    let B_lo : ℕ → Box d := fun n ↦
      ⟨fun i ↦ BoundedInterval.Ioc ((p_lo n i : ℝ) / (n + 1 : ℕ)) ((q_lo n i : ℝ) / (n + 1 : ℕ))⟩
    have hup_le : ∀ n : ℕ, m0 B.toSet ≤ c * |B_up n|ᵥ := by
      intro n
      have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hsub : B.toSet ⊆ (B_up n).toSet := by
        intro x hx i
        have hxi := (B.side i).subset_Icc _ (hx i)
        simp only [B_up, p_up, q_up, BoundedInterval.set_Ioc, Set.mem_Ioc]
        have ha_lt : ((⌊((n + 1 : ℕ) : ℝ) * (B.side i).a⌋ - 1 : ℤ) : ℝ) / (n + 1 : ℕ) < (B.side i).a := by
          rw [div_lt_iff₀ hn_pos, Int.cast_sub, Int.cast_one]
          have := Int.floor_le (((n + 1 : ℕ) : ℝ) * (B.side i).a)
          linarith
        have hb_le : (B.side i).b ≤ ((⌈((n + 1 : ℕ) : ℝ) * (B.side i).b⌉ + 1 : ℤ) : ℝ) / (n + 1 : ℕ) := by
          rw [le_div_iff₀ hn_pos, Int.cast_add, Int.cast_one]
          have := Int.le_ceil (((n + 1 : ℕ) : ℝ) * (B.side i).b)
          linarith
        exact ⟨ha_lt.trans_le hxi.1, hxi.2.trans hb_le⟩
      have hpq : ∀ i, p_up n i ≤ q_up n i := by
        intro i
        have h1 : (⌊((n + 1 : ℕ) : ℝ) * (B.side i).a⌋ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (B.side i).a :=
          Int.floor_le _
        have h2 : ((n + 1 : ℕ) : ℝ) * (B.side i).b ≤ ⌈((n + 1 : ℕ) : ℝ) * (B.side i).b⌉ :=
          Int.le_ceil _
        have h3 : ((n + 1 : ℕ) : ℝ) * (B.side i).a ≤ ((n + 1 : ℕ) : ℝ) * (B.side i).b :=
          mul_le_mul_of_nonneg_left (hle i) hn_pos.le
        have : (⌊((n + 1 : ℕ) : ℝ) * (B.side i).a⌋ : ℝ) - 1 ≤
            (⌈((n + 1 : ℕ) : ℝ) * (B.side i).b⌉ : ℝ) + 1 := by linarith
        exact_mod_cast this
      calc m0 B.toSet ≤ m0 (B_up n).toSet :=
            hm0_mono (IsElementary.box B) (IsElementary.box (B_up n)) hsub
        _ = c * |B_up n|ᵥ :=
            measure_uniq_grid m0 hm0_empty hm0_add hm0_trans (n + 1) (Nat.succ_pos n) (p_up n) (q_up n) hpq
    have hlo_le : ∀ n : ℕ, c * |B_lo n|ᵥ ≤ m0 B.toSet := by
      intro n
      have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hsub : (B_lo n).toSet ⊆ B.toSet := by
        intro x hx i
        have hxi := hx i
        simp only [B_lo, p_lo, q_lo, BoundedInterval.set_Ioc, Set.mem_Ioc] at hxi
        apply (B.side i).Ioo_subset
        have ha_lt : (B.side i).a < ((⌈((n + 1 : ℕ) : ℝ) * (B.side i).a⌉ + 1 : ℤ) : ℝ) / (n + 1 : ℕ) := by
          rw [lt_div_iff₀ hn_pos, Int.cast_add, Int.cast_one]
          have := Int.le_ceil (((n + 1 : ℕ) : ℝ) * (B.side i).a)
          linarith
        have hmax_lt : (⌈((n + 1 : ℕ) : ℝ) * (B.side i).a⌉ + 1 : ℤ) <
            max (⌈((n + 1 : ℕ) : ℝ) * (B.side i).a⌉ + 1) (⌊((n + 1 : ℕ) : ℝ) * (B.side i).b⌋ - 1) := by
          exact_mod_cast (div_lt_div_iff_of_pos_right hn_pos).mp (hxi.1.trans_le hxi.2)
        have hmax_eq : max (⌈((n + 1 : ℕ) : ℝ) * (B.side i).a⌉ + 1) (⌊((n + 1 : ℕ) : ℝ) * (B.side i).b⌋ - 1) =
            ⌊((n + 1 : ℕ) : ℝ) * (B.side i).b⌋ - 1 :=
          max_eq_right (le_of_lt ((lt_max_iff.mp hmax_lt).resolve_left (lt_irrefl _)))
        have hb_lt : ((⌊((n + 1 : ℕ) : ℝ) * (B.side i).b⌋ - 1 : ℤ) : ℝ) / (n + 1 : ℕ) < (B.side i).b := by
          rw [div_lt_iff₀ hn_pos, Int.cast_sub, Int.cast_one]
          have := Int.floor_le (((n + 1 : ℕ) : ℝ) * (B.side i).b)
          linarith
        have hxi2 : x i ≤ ((⌊((n + 1 : ℕ) : ℝ) * (B.side i).b⌋ - 1 : ℤ) : ℝ) / (n + 1 : ℕ) := by
          rw [← hmax_eq]; exact hxi.2
        exact ⟨ha_lt.trans hxi.1, hxi2.trans_lt hb_lt⟩
      have hpq : ∀ i, p_lo n i ≤ q_lo n i := fun i ↦ le_max_left _ _
      calc c * |B_lo n|ᵥ = m0 (B_lo n).toSet :=
            (measure_uniq_grid m0 hm0_empty hm0_add hm0_trans (n + 1) (Nat.succ_pos n) (p_lo n) (q_lo n) hpq).symm
        _ ≤ m0 B.toSet :=
            hm0_mono (IsElementary.box (B_lo n)) (IsElementary.box B) hsub
    have hup_tendsto : Filter.atTop.Tendsto (fun n ↦ |B_up n|ᵥ) (nhds |B|ᵥ) := by
      simp only [Box.volume]
      refine tendsto_finsetProd Finset.univ fun i _ ↦ ?_
      have hlen_B : |(B.side i)|ₗ = (B.side i).b - (B.side i).a := max_eq_left (sub_nonneg.mpr (hle i))
      rw [hlen_B]
      have h_diff : ∀ n : ℕ, |(B_up n).side i|ₗ - ((B.side i).b - (B.side i).a) ∈
          Set.Icc (0 : ℝ) (4 / ((n : ℝ) + 1)) := by
        intro n
        have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hn_eq : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
        simp only [B_up, p_up, q_up, BoundedInterval.length]
        have h1 : ((n + 1 : ℕ) : ℝ) * (B.side i).a - 2 < ((⌊((n + 1 : ℕ) : ℝ) * (B.side i).a⌋ - 1 : ℤ) : ℝ) := by
          have := Int.sub_one_lt_floor (((n + 1 : ℕ) : ℝ) * (B.side i).a)
          rw [Int.cast_sub, Int.cast_one]; linarith
        have h2 : ((⌊((n + 1 : ℕ) : ℝ) * (B.side i).a⌋ - 1 : ℤ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (B.side i).a - 1 := by
          have := Int.floor_le (((n + 1 : ℕ) : ℝ) * (B.side i).a)
          rw [Int.cast_sub, Int.cast_one]; linarith
        have h3 : ((n + 1 : ℕ) : ℝ) * (B.side i).b + 1 ≤ ((⌈((n + 1 : ℕ) : ℝ) * (B.side i).b⌉ + 1 : ℤ) : ℝ) := by
          have := Int.le_ceil (((n + 1 : ℕ) : ℝ) * (B.side i).b)
          rw [Int.cast_add, Int.cast_one]; linarith
        have h4 : ((⌈((n + 1 : ℕ) : ℝ) * (B.side i).b⌉ + 1 : ℤ) : ℝ) < ((n + 1 : ℕ) : ℝ) * (B.side i).b + 2 := by
          have := Int.ceil_lt_add_one (((n + 1 : ℕ) : ℝ) * (B.side i).b)
          rw [Int.cast_add, Int.cast_one]; linarith
        have hdiff_nn : 0 ≤ (((⌈((n + 1 : ℕ) : ℝ) * (B.side i).b⌉ + 1 : ℤ) : ℝ) / (n + 1 : ℕ) -
            ((⌊((n + 1 : ℕ) : ℝ) * (B.side i).a⌋ - 1 : ℤ) : ℝ) / (n + 1 : ℕ)) := by
          rw [← sub_div, div_nonneg_iff]; left
          exact ⟨by linarith [mul_le_mul_of_nonneg_left (hle i) hn_pos.le], hn_pos.le⟩
        rw [max_eq_left hdiff_nn]
        have hmul : ((B.side i).b - (B.side i).a) * ((n + 1 : ℕ) : ℝ) =
            ((n + 1 : ℕ) : ℝ) * (B.side i).b - ((n + 1 : ℕ) : ℝ) * (B.side i).a := by ring
        constructor
        · rw [sub_nonneg, ← sub_div, le_div_iff₀ hn_pos, hmul]
          linarith
        · rw [← sub_div, hn_eq]
          have : (((⌈((n + 1 : ℕ) : ℝ) * (B.side i).b⌉ + 1 : ℤ) : ℝ) -
                ((⌊((n + 1 : ℕ) : ℝ) * (B.side i).a⌋ - 1 : ℤ) : ℝ)) / ((n + 1 : ℕ) : ℝ) -
                ((B.side i).b - (B.side i).a) < 4 / ((n + 1 : ℕ) : ℝ) := by
            rw [sub_lt_iff_lt_add, div_lt_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne', hmul]
            linarith
          exact hn_eq ▸ this.le
      have h_lim4 : Filter.atTop.Tendsto (fun n : ℕ ↦ (4 : ℝ) / ((n : ℝ) + 1)) (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (4 : ℝ))).div_atTop
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have h_sub0 : Filter.atTop.Tendsto (fun n : ℕ ↦ |(B_up n).side i|ₗ - ((B.side i).b - (B.side i).a)) (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ))) h_lim4
          (fun n ↦ (h_diff n).1) (fun n ↦ (h_diff n).2)
      simpa using h_sub0.add (tendsto_const_nhds (x := (B.side i).b - (B.side i).a))
    have hlo_tendsto : Filter.atTop.Tendsto (fun n ↦ |B_lo n|ᵥ) (nhds |B|ᵥ) := by
      simp only [Box.volume]
      refine tendsto_finsetProd Finset.univ fun i _ ↦ ?_
      have hlen_B : |(B.side i)|ₗ = (B.side i).b - (B.side i).a := max_eq_left (sub_nonneg.mpr (hle i))
      rw [hlen_B]
      have h_lim4 : Filter.atTop.Tendsto (fun n : ℕ ↦ max ((B.side i).b - (B.side i).a - 4 / ((n : ℝ) + 1)) 0)
          (nhds ((B.side i).b - (B.side i).a)) := by
        have h0 : Filter.atTop.Tendsto (fun n : ℕ ↦ (B.side i).b - (B.side i).a - 4 / ((n : ℝ) + 1))
            (nhds ((B.side i).b - (B.side i).a - 0)) :=
          (tendsto_const_nhds (x := (B.side i).b - (B.side i).a)).sub
            ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop
              (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
        rw [sub_zero] at h0
        simpa [max_eq_left (sub_nonneg.mpr (hle i))] using h0.max (tendsto_const_nhds (x := (0 : ℝ)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h_lim4
        (tendsto_const_nhds (x := (B.side i).b - (B.side i).a)) ?_ ?_
      · intro n
        have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hn_eq : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
        simp only [B_lo, p_lo, q_lo, BoundedInterval.length]
        have h1 : ((⌈((n + 1 : ℕ) : ℝ) * (B.side i).a⌉ + 1 : ℤ) : ℝ) < ((n + 1 : ℕ) : ℝ) * (B.side i).a + 2 := by
          have := Int.ceil_lt_add_one (((n + 1 : ℕ) : ℝ) * (B.side i).a)
          rw [Int.cast_add, Int.cast_one]; linarith
        have h2 : ((n + 1 : ℕ) : ℝ) * (B.side i).b - 2 < ((⌊((n + 1 : ℕ) : ℝ) * (B.side i).b⌋ - 1 : ℤ) : ℝ) := by
          have := Int.sub_one_lt_floor (((n + 1 : ℕ) : ℝ) * (B.side i).b)
          rw [Int.cast_sub, Int.cast_one]; linarith
        have hmul : ((B.side i).b - (B.side i).a) * ((n + 1 : ℕ) : ℝ) =
            ((n + 1 : ℕ) : ℝ) * (B.side i).b - ((n + 1 : ℕ) : ℝ) * (B.side i).a := by ring
        have hmax_le : max ((B.side i).b - (B.side i).a - 4 / ((n : ℝ) + 1)) 0 ≤
            ((max (⌈((n + 1 : ℕ) : ℝ) * (B.side i).a⌉ + 1) (⌊((n + 1 : ℕ) : ℝ) * (B.side i).b⌋ - 1) : ℤ) : ℝ) / (n + 1 : ℕ) -
              ((⌈((n + 1 : ℕ) : ℝ) * (B.side i).a⌉ + 1 : ℤ) : ℝ) / (n + 1 : ℕ) := by
          apply max_le
          · rw [← hn_eq, ← sub_div, le_div_iff₀ hn_pos,
              sub_mul, div_mul_cancel₀ _ hn_pos.ne', hmul]
            have hmax_ge : ((⌊((n + 1 : ℕ) : ℝ) * (B.side i).b⌋ - 1 : ℤ) : ℝ) ≤
                ((max (⌈((n + 1 : ℕ) : ℝ) * (B.side i).a⌉ + 1) (⌊((n + 1 : ℕ) : ℝ) * (B.side i).b⌋ - 1) : ℤ) : ℝ) := by
              exact_mod_cast le_max_right _ _
            linarith
          · rw [← sub_div, div_nonneg_iff]; left
            exact ⟨sub_nonneg.mpr (by exact_mod_cast le_max_left _ _), hn_pos.le⟩
        exact hmax_le.trans (le_max_left _ _)
      · intro n
        have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        simp only [B_lo, p_lo, q_lo, BoundedInterval.length]
        apply max_le _ (sub_nonneg.mpr (hle i))
        rcases le_total (⌈((n + 1 : ℕ) : ℝ) * (B.side i).a⌉ + 1)
            (⌊((n + 1 : ℕ) : ℝ) * (B.side i).b⌋ - 1) with hcase | hcase
        · rw [max_eq_right hcase]
          have h1 : ((n + 1 : ℕ) : ℝ) * (B.side i).a ≤ ((⌈((n + 1 : ℕ) : ℝ) * (B.side i).a⌉ + 1 : ℤ) : ℝ) := by
            have := Int.le_ceil (((n + 1 : ℕ) : ℝ) * (B.side i).a)
            rw [Int.cast_add, Int.cast_one]; linarith
          have h2 : ((⌊((n + 1 : ℕ) : ℝ) * (B.side i).b⌋ - 1 : ℤ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (B.side i).b := by
            have := Int.floor_le (((n + 1 : ℕ) : ℝ) * (B.side i).b)
            rw [Int.cast_sub, Int.cast_one]; linarith
          have hmul : ((B.side i).b - (B.side i).a) * ((n + 1 : ℕ) : ℝ) =
              ((n + 1 : ℕ) : ℝ) * (B.side i).b - ((n + 1 : ℕ) : ℝ) * (B.side i).a := by ring
          rw [← sub_div, div_le_iff₀ hn_pos, hmul]
          linarith
        · rw [max_eq_left hcase, sub_self]
          exact sub_nonneg.mpr (hle i)
    have h_le : c * |B|ᵥ ≤ m0 B.toSet :=
      le_of_tendsto ((tendsto_const_nhds (x := c)).mul hlo_tendsto) (Filter.Eventually.of_forall hlo_le)
    have h_ge : m0 B.toSet ≤ c * |B|ᵥ :=
      ge_of_tendsto ((tendsto_const_nhds (x := c)).mul hup_tendsto) (Filter.Eventually.of_forall hup_le)
    linarith

private lemma elem_measure_uniq {d:ℕ} (m0 : Set (EuclideanSpace' d) → ℝ)
    (hm0_nonneg : ∀ E, IsElementary E → 0 ≤ m0 E)
    (hm0_add : ∀ {E F : Set (EuclideanSpace' d)}, IsElementary E → IsElementary F →
      Disjoint E F → m0 (E ∪ F) = m0 E + m0 F)
    (hm0_trans : ∀ {E : Set (EuclideanSpace' d)}, IsElementary E → ∀ x, m0 (E + {x}) = m0 E) :
    0 ≤ m0 (Box.unit_cube d).toSet ∧
      ∀ (E : Set (EuclideanSpace' d)) (hE : IsElementary E),
        m0 E = m0 (Box.unit_cube d).toSet * hE.measure := by
  classical
  set c : ℝ := m0 (Box.unit_cube d).toSet
  have hc_nonneg : 0 ≤ c := hm0_nonneg _ (IsElementary.box _)
  have hm0_empty : m0 ∅ = 0 := by
    have h := hm0_add (IsElementary.empty d) (IsElementary.empty d)
      (Set.disjoint_left.mpr fun _ h _ ↦ h)
    rw [Set.union_empty] at h
    linarith
  refine ⟨hc_nonneg, fun E hE ↦ ?_⟩
  set T := hE.partition.choose
  have hT_disj : (T : Set (Box d)).PairwiseDisjoint Box.toSet := hE.partition.choose_spec.1
  have hE_eq : E = ⋃ B ∈ T, B.toSet := hE.partition.choose_spec.2
  have hsum := measure_uniq_sum m0 hm0_empty hm0_add T Box.toSet
    (fun B _ ↦ IsElementary.box B) hT_disj
  rw [← hE_eq] at hsum
  rw [hsum, hE.measure_eq hT_disj hE_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ ↦
    measure_uniq_box m0 hm0_nonneg hm0_empty hm0_add hm0_trans B

private lemma JordanMeasurable_of_convex {d:ℕ} {K: Set (EuclideanSpace' d)}
    (hbdd: Bornology.IsBounded K) (hconv: Convex ℝ K) : JordanMeasurable K := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact JordanMeasurable.empty d
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hK_univ : K = Set.univ := by
      obtain ⟨x₀, hx₀⟩ := hK_ne
      ext y; simp only [Set.mem_univ, iff_true]
      have : y = x₀ := by apply PiLp.ext; intro i; exact i.elim0
      rwa [this]
    rw [hK_univ]
    have helem0 : IsElementary (Set.univ : Set (EuclideanSpace' 0)) := by
      have heq : (Set.univ : Set (EuclideanSpace' 0)) = (⟨fun i ↦ i.elim0⟩ : Box 0).toSet := by
        ext y; simp [Box.mem_toSet]
      rw [heq]
      exact IsElementary.box _
    exact helem0.jordanMeasurable
  by_cases hint : (interior K).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hint
    have hcl_cpt : IsCompact (closure K) := hbdd.isCompact_closure
    refine ⟨hbdd, le_antisymm (Jordan_inner_le_outer hbdd) ?_⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set O : ℝ := Jordan_outer_measure K
    have hO_nn : 0 ≤ O := Jordan_outer_measure_nonneg K
    set s : ℝ := min (1 / 2) (ε / (2 * (d : ℝ) * (O + 1)))
    have hs_pos : 0 < s := by
      have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      exact lt_min (by norm_num) (by positivity)
    have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
    have hs_le_eps : s ≤ ε / (2 * (d : ℝ) * (O + 1)) := min_le_right _ _
    set t : ℝ := 1 - s
    have ht_pos : 0 < t := by linarith
    have ht_lt1 : t < 1 := by linarith
    have h1_td : 1 - t ^ d ≤ (d : ℝ) * s := by
      have hgs : (1 - t) * ∑ k ∈ Finset.range d, t ^ k = 1 - t ^ d := by
        rw [mul_comm]
        exact geom_sum_mul_neg t d
      have hsum_le : ∑ k ∈ Finset.range d, t ^ k ≤ (d : ℝ) := by
        calc ∑ k ∈ Finset.range d, t ^ k
            ≤ ∑ _ ∈ Finset.range d, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ pow_le_one₀ ht_pos.le ht_lt1.le
          _ = d := by simp
      have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht_lt1.le
      calc 1 - t ^ d = (1 - t) * ∑ k ∈ Finset.range d, t ^ k := hgs.symm
        _ ≤ (1 - t) * d := mul_le_mul_of_nonneg_left hsum_le h1t_nn
        _ = (d : ℝ) * s := by dsimp [t]; ring
    have h_err : (1 - t ^ d) * O ≤ ε := by
      have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      have hds : (d : ℝ) * s ≤ ε / (2 * (O + 1)) := by
        calc (d : ℝ) * s ≤ (d : ℝ) * (ε / (2 * (d : ℝ) * (O + 1))) :=
              mul_le_mul_of_nonneg_left hs_le_eps hd_r.le
          _ = ε / (2 * (O + 1)) := by field_simp
      calc (1 - t ^ d) * O ≤ (d : ℝ) * s * O := mul_le_mul_of_nonneg_right h1_td hO_nn
        _ ≤ (ε / (2 * (O + 1))) * O := mul_le_mul_of_nonneg_right hds hO_nn
        _ = ε / 2 * (O / (O + 1)) := by
            have hO1 : O + 1 ≠ 0 := by linarith
            field_simp
        _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by linarith)) (by positivity)
        _ ≤ ε := by linarith
    let φ : EuclideanSpace' d → EuclideanSpace' d := fun x ↦ x₀ + t • (x - x₀)
    have hφ_cont : Continuous φ := by
      apply Continuous.add continuous_const
      exact (continuous_const : Continuous (fun _ ↦ t)).smul (continuous_id.sub continuous_const)
    have hφ_cpt : IsCompact (φ '' closure K) := hcl_cpt.image hφ_cont
    have hφ_sub : φ '' closure K ⊆ interior K := by
      rintro _ ⟨x, hx, rfl⟩
      have hmem := hconv.add_smul_sub_mem_interior' hx hx₀ ⟨hs_pos, by linarith⟩
      have heq : x + s • (x₀ - x) = φ x := by
        dsimp [φ, t]
        module
      rwa [← heq]
    have h_ball : ∀ z : EuclideanSpace' d, ∃ r > 0, z ∈ φ '' closure K → Metric.ball z (2 * r) ⊆ interior K := by
      intro z
      by_cases hz : z ∈ φ '' closure K
      · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior z (hφ_sub hz)
        exact ⟨r / 2, half_pos hr, fun _ ↦ by simpa [show 2 * (r / 2) = r by ring] using hsub⟩
      · exact ⟨1, one_pos, fun h ↦ absurd h hz⟩
    have h_leb : ∃ η > 0, ∀ z ∈ φ '' closure K, Metric.ball z η ⊆ interior K := by
      rcases (φ '' closure K).eq_empty_or_nonempty with h_emp | h_ne
      · exact ⟨1, one_pos, fun z hz ↦ by rw [h_emp] at hz; exact hz.elim⟩
      · choose r hr_pos hr_sub using h_ball
        have hcov : φ '' closure K ⊆ ⋃ z : φ '' closure K, Metric.ball z.1 (r z.1) := fun z hz ↦
          Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos z)⟩
        obtain ⟨F, hF_cov⟩ := hφ_cpt.elim_finite_subcover (fun z : φ '' closure K ↦ Metric.ball z.1 (r z.1))
          (fun _ ↦ Metric.isOpen_ball) hcov
        have hF_ne : F.Nonempty := by
          obtain ⟨y, hy⟩ := h_ne
          obtain ⟨z, hzF, _⟩ := Set.mem_iUnion₂.mp (hF_cov hy)
          exact ⟨z, hzF⟩
        set η : ℝ := F.inf' hF_ne (fun z ↦ r z.1)
        have hη_pos : 0 < η := (Finset.lt_inf'_iff hF_ne).mpr fun z _ ↦ hr_pos z.1
        refine ⟨η, hη_pos, fun y hy w hw ↦ ?_⟩
        obtain ⟨z, hzF, hyz⟩ := Set.mem_iUnion₂.mp (hF_cov hy)
        have hη_le : η ≤ r z.1 := Finset.inf'_le (fun z ↦ r z.1) hzF
        have hwz : dist w z.1 < 2 * r z.1 :=
          (dist_triangle w y z.1).trans_lt (by linarith [Metric.mem_ball.mp hw, Metric.mem_ball.mp hyz])
        exact hr_sub z.1 z.2 (Metric.mem_ball.mpr hwz)
    obtain ⟨η, hη_pos, hη⟩ := h_leb
    obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hbdd
    set R : ℝ := max R₀ 0 + 1
    have hR_pos : 0 < R := by positivity
    let M : Box d := ⟨fun _ ↦ BoundedInterval.Icc (-R) R⟩
    have hK_sub_M : K ⊆ M.toSet := by
      intro x hx i
      have hmem := hR₀ hx
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hxi := (EuclideanSpace'.coord_le_norm x i).trans hmem
      have habs : |x i| < R := lt_of_le_of_lt hxi (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
      exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
    set diam : ℝ := Real.sqrt (∑ i : Fin d, ((M.side i).b - (M.side i).a)^2)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (diam / η)
    set N' : ℕ := max N 1
    have hN'_pos : 0 < N' := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
    have hN'_real : (0 : ℝ) < N' := Nat.cast_pos.mpr hN'_pos
    have hdiam_lt : diam / N' < η := by
      have : diam / η < N' := lt_of_lt_of_le hN_gt (by exact_mod_cast le_max_left N 1)
      exact (div_lt_iff₀ hN'_real).mpr ((div_lt_iff₀ hη_pos).mp this |>.trans_eq (mul_comm _ _))
    have hM_lt : ∀ i, (M.side i).a < (M.side i).b := fun i ↦ by simp only [M]; linarith
    have hM_le : ∀ i, (M.side i).a ≤ (M.side i).b := fun i ↦ (hM_lt i).le
    let I_cov : Finset (Fin d → Fin N') :=
      Finset.univ.filter (fun κ ↦ ((M.sub_Icc N' κ).toSet ∩ K).Nonempty)
    let G := ⋃ κ ∈ I_cov, (M.sub_Icc N' κ).toSet
    have hG_elem := IsElementary.iUnion_box I_cov (M.sub_Icc N')
    have hK_sub_G : K ⊆ G := by
      intro x hxK
      obtain ⟨κ, hxκ⟩ := Box.mem_sub_Icc_of_mem_Icc M hN'_pos (fun i ↦ hK_sub_M hxK i)
      exact Set.mem_iUnion₂.mpr ⟨κ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxκ, hxK⟩⟩, hxκ⟩
    have hO_le : O ≤ (I_cov.card : ℝ) * (|M|ᵥ / (N' : ℝ)^d) := by
      calc O ≤ hG_elem.measure := Jordan_outer_le hG_elem hK_sub_G
        _ ≤ ∑ κ ∈ I_cov, |M.sub_Icc N' κ|ᵥ := IsElementary.measure_iUnion_box_le I_cov (M.sub_Icc N') hG_elem
        _ = (I_cov.card : ℝ) * (|M|ᵥ / (N' : ℝ)^d) := by
            simp_rw [Box.volume_sub_Icc M hN'_pos hM_le, Finset.sum_const, nsmul_eq_mul]
    let Q' : (Fin d → Fin N') → Box d := fun κ ↦
      ⟨fun i ↦ BoundedInterval.Ioo
        ((1 - t) * x₀ i + t * ((M.sub_Ioo N' κ).side i).a)
        ((1 - t) * x₀ i + t * ((M.sub_Ioo N' κ).side i).b)⟩
    set A := ⋃ κ ∈ I_cov, (Q' κ).toSet
    have hA_elem := IsElementary.iUnion_box I_cov Q'
    have hA_sub : A ⊆ K := by
      intro y hy
      obtain ⟨κ, hκ, hyκ⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨z, hzκ, hzK⟩ := (Finset.mem_filter.mp hκ).2
      let w : EuclideanSpace' d := .toLp 2 (fun i ↦ x₀ i + (y i - x₀ i) / t)
      have hw_oo : w ∈ (M.sub_Ioo N' κ).toSet := by
        intro i
        have hyi := hyκ i
        simp only [Q', BoundedInterval.set_Ioo, Set.mem_Ioo] at hyi
        have hlo : ((M.sub_Ioo N' κ).side i).a < x₀ i + (y i - x₀ i) / t := by
          have : t * ((M.sub_Ioo N' κ).side i).a < t * (x₀ i + (y i - x₀ i) / t) := by
            have heq : t * (x₀ i + (y i - x₀ i) / t) + (1 - t) * x₀ i = y i := by
              field_simp; ring
            linarith [hyi.1, heq]
          exact lt_of_mul_lt_mul_left this ht_pos.le
        have hhi : x₀ i + (y i - x₀ i) / t < ((M.sub_Ioo N' κ).side i).b := by
          have : t * (x₀ i + (y i - x₀ i) / t) < t * ((M.sub_Ioo N' κ).side i).b := by
            have heq : t * (x₀ i + (y i - x₀ i) / t) + (1 - t) * x₀ i = y i := by
              field_simp; ring
            linarith [hyi.2, heq]
          exact lt_of_mul_lt_mul_left this ht_pos.le
        simpa [w] using ⟨hlo, hhi⟩
      have hw_cc : w ∈ (M.sub_Icc N' κ).toSet := Box.sub_Ioo_subset_sub_Icc M N' κ hw_oo
      have hy_eq : y = φ w := by
        apply PiLp.ext; intro i
        dsimp [φ, w]
        field_simp
        ring
      have hdist : dist y (φ z) < η := by
        rw [hy_eq]
        have hdiff : φ w - φ z = t • (w - z) := by dsimp [φ]; module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
        have hdwz : dist w z ≤ diam / N' := Box.sub_Icc_dist_le M hN'_pos hM_le κ hw_cc hzκ
        calc t * dist w z ≤ 1 * dist w z := mul_le_mul_of_nonneg_right ht_lt1.le dist_nonneg
          _ = dist w z := one_mul _
          _ ≤ diam / N' := hdwz
          _ < η := hdiam_lt
      exact interior_subset (hη (φ z) ⟨z, subset_closure hzK, rfl⟩ (Metric.mem_ball.mpr hdist))
    have hQ'_disj : (I_cov : Set (Fin d → Fin N')).PairwiseDisjoint (fun κ ↦ (Q' κ).toSet) := by
      intro κ₁ _ κ₂ _ hne
      change Disjoint (Q' κ₁).toSet (Q' κ₂).toSet
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      let w : EuclideanSpace' d := .toLp 2 (fun i ↦ x₀ i + (y i - x₀ i) / t)
      have hw1 : w ∈ (M.sub_Ioo N' κ₁).toSet := fun i ↦ by
        have hyi := hy₁ i
        simp only [Q', BoundedInterval.set_Ioo, Set.mem_Ioo] at hyi
        have h1 : t * ((M.sub_Ioo N' κ₁).side i).a < t * (x₀ i + (y i - x₀ i) / t) := by
          have heq : t * (x₀ i + (y i - x₀ i) / t) + (1 - t) * x₀ i = y i := by field_simp; ring
          linarith [hyi.1, heq]
        have h2 : t * (x₀ i + (y i - x₀ i) / t) < t * ((M.sub_Ioo N' κ₁).side i).b := by
          have heq : t * (x₀ i + (y i - x₀ i) / t) + (1 - t) * x₀ i = y i := by field_simp; ring
          linarith [hyi.2, heq]
        simpa [w] using ⟨lt_of_mul_lt_mul_left h1 ht_pos.le, lt_of_mul_lt_mul_left h2 ht_pos.le⟩
      have hw2 : w ∈ (M.sub_Ioo N' κ₂).toSet := fun i ↦ by
        have hyi := hy₂ i
        simp only [Q', BoundedInterval.set_Ioo, Set.mem_Ioo] at hyi
        have h1 : t * ((M.sub_Ioo N' κ₂).side i).a < t * (x₀ i + (y i - x₀ i) / t) := by
          have heq : t * (x₀ i + (y i - x₀ i) / t) + (1 - t) * x₀ i = y i := by field_simp; ring
          linarith [hyi.1, heq]
        have h2 : t * (x₀ i + (y i - x₀ i) / t) < t * ((M.sub_Ioo N' κ₂).side i).b := by
          have heq : t * (x₀ i + (y i - x₀ i) / t) + (1 - t) * x₀ i = y i := by field_simp; ring
          linarith [hyi.2, heq]
        simpa [w] using ⟨lt_of_mul_lt_mul_left h1 ht_pos.le, lt_of_mul_lt_mul_left h2 ht_pos.le⟩
      exact Set.disjoint_left.mp (Box.sub_Ioo_pairwiseDisjoint M hN'_pos hM_lt
        (Set.mem_univ κ₁) (Set.mem_univ κ₂) hne) hw1 hw2
    have hQ'_vol : ∀ κ, |Q' κ|ᵥ = t ^ d * (|M|ᵥ / (N' : ℝ) ^ d) := by
      intro κ
      rw [← Box.volume_sub_Ioo M hN'_pos hM_le κ]
      simp only [Q', Box.volume, BoundedInterval.length]
      have hterm : ∀ i : Fin d,
          max (((1 - t) * x₀ i + t * ((M.sub_Ioo N' κ).side i).b) -
               ((1 - t) * x₀ i + t * ((M.sub_Ioo N' κ).side i).a)) 0 =
            t * |(M.sub_Ioo N' κ).side i|ₗ := by
        intro i
        have hdiff : ((1 - t) * x₀ i + t * ((M.sub_Ioo N' κ).side i).b) -
              ((1 - t) * x₀ i + t * ((M.sub_Ioo N' κ).side i).a) =
            t * (((M.sub_Ioo N' κ).side i).b - ((M.sub_Ioo N' κ).side i).a) := by ring
        rw [hdiff, show |(M.sub_Ioo N' κ).side i|ₗ = max (((M.sub_Ioo N' κ).side i).b - ((M.sub_Ioo N' κ).side i).a) 0 from rfl,
          mul_max_of_nonneg _ _ ht_pos.le, mul_zero]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hA_meas : hA_elem.measure = t ^ d * ((I_cov.card : ℝ) * (|M|ᵥ / (N' : ℝ) ^ d)) := by
      rw [IsElementary.measure_iUnion_box_eq I_cov Q' hQ'_disj hA_elem]
      simp_rw [hQ'_vol, Finset.sum_const, nsmul_eq_mul]
      ring
    have h_inner_ge : t ^ d * O ≤ Jordan_inner_measure K := by
      calc t ^ d * O ≤ t ^ d * ((I_cov.card : ℝ) * (|M|ᵥ / (N' : ℝ) ^ d)) :=
            mul_le_mul_of_nonneg_left hO_le (pow_nonneg ht_pos.le _)
        _ = hA_elem.measure := hA_meas.symm
        _ ≤ Jordan_inner_measure K := le_Jordan_inner hA_elem hA_sub hbdd
    have hO_split : O = t ^ d * O + (1 - t ^ d) * O := by ring
    linarith
  · have h_span_ne : affineSpan ℝ K ≠ ⊤ := by
      intro h_top
      obtain ⟨x₀, hx₀⟩ := hK_ne
      have hdir_top : (affineSpan ℝ K).direction = ⊤ := by rw [h_top]; simp
      let s_set := (fun x : EuclideanSpace' d ↦ x - x₀) '' K
      have hspan_top : Submodule.span ℝ s_set = ⊤ := by
        apply le_antisymm le_top
        rw [← hdir_top, direction_affineSpan, vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        have h1 : x - x₀ ∈ Submodule.span ℝ s_set := Submodule.subset_span ⟨x, hx, rfl⟩
        have h2 : y - x₀ ∈ Submodule.span ℝ s_set := Submodule.subset_span ⟨y, hy, rfl⟩
        have heq : (fun x₁ x₂ ↦ x₁ -ᵥ x₂) x y = (x - x₀) - (y - x₀) := by simp [vsub_eq_sub]
        change (fun x₁ x₂ ↦ x₁ -ᵥ x₂) x y ∈ Submodule.span ℝ s_set
        rw [heq]
        exact Submodule.sub_mem _ h1 h2
      -- Extract a basis from `s_set` and build a nonempty open simplex inside `K`
      let b := Module.Basis.ofSpan (le_of_eq hspan_top.symm)
      have hfin_b := Module.Finite.finite_basis b
      haveI := @Fintype.ofFinite _ hfin_b
      have hp_ex : ∀ i, ∃ p ∈ K, p - x₀ = b i := fun i ↦
        Module.Basis.ofSpan_subset (le_of_eq hspan_top.symm) ⟨i, rfl⟩
      choose p hpK hp_eq using hp_ex
      let coord := fun i (y : EuclideanSpace' d) ↦ b.repr (y - x₀) i
      have hcoord_cont : ∀ i, Continuous (coord i) := fun i ↦ by
        have hlin : Continuous (fun v : EuclideanSpace' d ↦ (b.repr v) i) :=
          LinearMap.continuous_of_finiteDimensional
            ((Finsupp.lapply i).comp (b.repr.toLinearMap))
        exact hlin.comp (continuous_id.sub continuous_const)
      let U : Set (EuclideanSpace' d) :=
        { y | (∀ i, 0 < coord i y) ∧ ∑ i, coord i y < 1 }
      have hU_open : IsOpen U := by
        have heqU : U = (⋂ i, (coord i) ⁻¹' Set.Ioi 0) ∩
            ((fun y ↦ ∑ i, coord i y) ⁻¹' Set.Iio 1) := by
          ext y; simp [U]
        rw [heqU]
        exact (isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (hcoord_cont i)).inter
          (isOpen_Iio.preimage (by fun_prop))
      have hU_sub : U ⊆ K := by
        intro y ⟨hy_pos, hy_sum⟩
        have hy_repr := b.sum_repr (y - x₀)
        have h1 : y - x₀ = ∑ i, coord i y • (p i - x₀) := by
          calc y - x₀ = ∑ i, b.repr (y - x₀) i • b i := hy_repr.symm
            _ = ∑ i, coord i y • (p i - x₀) := by simp [coord, hp_eq]
        have h2 : ∑ i, coord i y • (p i - x₀) = (∑ i, coord i y • p i) - (∑ i, coord i y) • x₀ := by
          simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
        rw [h2] at h1
        have hy_eq : y = (1 - ∑ i, coord i y) • x₀ + ∑ i, coord i y • p i := by
          have h3 : y = x₀ + ((∑ i, coord i y • p i) - (∑ i, coord i y) • x₀) := eq_add_of_sub_eq' h1
          conv_lhs => rw [h3]
          rw [sub_smul, one_smul]
          abel
        rw [hy_eq]
        let w : Option _ → ℝ := fun j ↦ Option.elim j (1 - ∑ i, coord i y) (fun i ↦ coord i y)
        let pts : Option _ → EuclideanSpace' d := fun j ↦ Option.elim j x₀ p
        have hw_nn : ∀ j ∈ (Finset.univ : Finset (Option _)), 0 ≤ w j := by
          intro j _
          cases j with
          | none => simp [w]; linarith
          | some i => exact (hy_pos i).le
        have hw_sum : ∑ j ∈ (Finset.univ : Finset (Option _)), w j = 1 := by
          rw [Fintype.sum_option]
          simp [w]
        have hpts : ∀ j ∈ (Finset.univ : Finset (Option _)), pts j ∈ K := by
          intro j _
          cases j with
          | none => exact hx₀
          | some i => exact hpK i
        have hsum_eq : ∑ j ∈ (Finset.univ : Finset (Option _)), w j • pts j =
            (1 - ∑ i, coord i y) • x₀ + ∑ i, coord i y • p i := by
          rw [Fintype.sum_option]
          rfl
        rw [← hsum_eq]
        exact hconv.sum_mem hw_nn hw_sum hpts
      let N : ℝ := (d : ℝ) + 1
      have hN_pos : 0 < N := by positivity
      let y₀ : EuclideanSpace' d := x₀ + ∑ i, (1 / N) • b i
      have hy₀_coord : ∀ i, coord i y₀ = 1 / N := fun i ↦ by
        simp [coord, y₀, map_sum, map_smul, b.repr_self]
      have hy₀_mem : y₀ ∈ U := by
        refine ⟨fun i ↦ by rw [hy₀_coord i]; positivity, ?_⟩
        have hcard := (Module.finrank_eq_card_basis b).symm
        rw [finrank_euclideanSpace_fin] at hcard
        simp_rw [hy₀_coord, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        rw [mul_one_div, div_lt_one hN_pos]
        linarith
      exact hint ⟨y₀, interior_maximal hU_sub hU_open hy₀_mem⟩
    set V : Submodule ℝ (EuclideanSpace' d) := (affineSpan ℝ K).direction
    have hV_ne : V ≠ ⊤ := by
      intro hV_top
      obtain ⟨x₀, hx₀⟩ := hK_ne
      apply h_span_ne
      ext y
      simp only [AffineSubspace.mem_top, iff_true]
      have hv : y -ᵥ x₀ ∈ V := hV_top ▸ Submodule.mem_top
      have hx₀_span : x₀ ∈ affineSpan ℝ K := subset_affineSpan ℝ K hx₀
      simpa using AffineSubspace.vadd_mem_of_mem_direction hv hx₀_span
    have hV_perp_ne : Vᗮ ≠ ⊥ := by
      intro hbot
      have hfin := V.finrank_add_finrank_orthogonal
      rw [hbot, finrank_bot, add_zero] at hfin
      have hlt := Submodule.finrank_lt hV_ne
      linarith
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_perp_ne
    have hj_ex : ∃ j : Fin d, u j ≠ 0 := by
      by_contra h_all
      push Not at h_all
      apply hu_ne
      apply PiLp.ext
      intro i
      exact h_all i
    obtain ⟨j, hj_ne⟩ := hj_ex
    obtain ⟨x₀, hx₀⟩ := hK_ne
    have h_hyper : ∀ x ∈ K,
        x j = x₀ j - (∑ i ∈ Finset.univ.erase j, u i * (x i - x₀ i)) / u j := by
      intro x hx
      have hv : x - x₀ ∈ V := by
        simpa [vsub_eq_sub] using
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hx) (subset_affineSpan ℝ K hx₀)
      have hdot : (x - x₀) ⬝ u = 0 := Submodule.inner_right_of_mem_orthogonal hv hu_mem
      rw [EuclideanSpace'.dot_apply] at hdot
      have hdot' : ∑ i : Fin d, u i * (x i - x₀ i) = 0 := by
        simpa [mul_comm] using hdot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hdot'
      have : u j * (x j - x₀ j) = - ∑ i ∈ Finset.univ.erase j, u i * (x i - x₀ i) := by linarith
      field_simp [hj_ne]
      linarith
    have h_outer0 : Jordan_outer_measure K = 0 := by
      refine le_antisymm ?_ (Jordan_outer_measure_nonneg K)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hbdd
      set R : ℝ := max R₀ 0 + 1
      have hR_pos : 0 < R := by positivity
      have hK_bound : ∀ x ∈ K, ∀ i : Fin d, x i ∈ Set.Icc (-R) R := by
        intro x hx i
        have hmem := hR₀ hx
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        have hxi := (EuclideanSpace'.coord_le_norm x i).trans hmem
        have habs : |x i| < R := lt_of_le_of_lt hxi (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
        exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
      let M : Box d := ⟨fun _ ↦ BoundedInterval.Icc (-R) R⟩
      set S_u : ℝ := ∑ i ∈ Finset.univ.erase j, |u i|
      have hS_u_nn : 0 ≤ S_u := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      set C_err : ℝ := S_u * R / |u j| + 1
      have hC_pos : 0 < C_err := by positivity
      obtain ⟨N, hN_gt⟩ := exists_nat_gt ((2 * R) ^ (d - 1) * (2 * C_err) / ε)
      set N' : ℕ := max N 1
      have hN'_pos : 0 < N' := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
      have hN'_real : (0 : ℝ) < N' := Nat.cast_pos.mpr hN'_pos
      have h_vol_lt : (2 * R) ^ (d - 1) * (2 * (C_err / N')) < ε := by
        have h1 : (2 * R) ^ (d - 1) * (2 * C_err) / ε < N' :=
          lt_of_lt_of_le hN_gt (by exact_mod_cast le_max_left N 1)
        have h2 : (2 * R) ^ (d - 1) * (2 * C_err) < (N' : ℝ) * ε := (div_lt_iff₀ hε).mp h1
        calc (2 * R) ^ (d - 1) * (2 * (C_err / N'))
            = ((2 * R) ^ (d - 1) * (2 * C_err)) / N' := by ring
          _ < ε := (div_lt_iff₀ hN'_real).mpr (by linarith)
      set δ : ℝ := C_err / N'
      have hδ_pos : 0 < δ := div_pos hC_pos hN'_real
      let ι := {i : Fin d // i ≠ j} → Fin N'
      let mid : ι → Fin d → ℝ := fun κ i ↦
        if h : i ≠ j then -R + ((κ ⟨i, h⟩ : ℝ) + 1 / 2) * (2 * R / N') else 0
      let y₀ : ι → ℝ := fun κ ↦
        x₀ j - (∑ i ∈ Finset.univ.erase j, u i * (mid κ i - x₀ i)) / u j
      let B_box : ι → Box d := fun κ ↦
        ⟨fun i ↦ if h : i ≠ j then
          BoundedInterval.Icc (-R + (κ ⟨i, h⟩ : ℝ) * (2 * R / N')) (-R + ((κ ⟨i, h⟩ : ℝ) + 1) * (2 * R / N'))
        else BoundedInterval.Icc (y₀ κ - δ) (y₀ κ + δ)⟩
      have hK_cov : K ⊆ ⋃ κ ∈ (Finset.univ : Finset ι), (B_box κ).toSet := by
        intro x hxK
        have hM_mem : ∀ i : Fin d, x i ∈ Set.Icc (M.side i).a (M.side i).b := fun i ↦ by
          simpa [M] using hK_bound x hxK i
        obtain ⟨κ₀, hκ₀⟩ := Box.mem_sub_Icc_of_mem_Icc M hN'_pos hM_mem
        let κ : ι := fun i ↦ κ₀ i.1
        refine Set.mem_iUnion₂.mpr ⟨κ, Finset.mem_univ _, ?_⟩
        intro i
        by_cases hi : i = j
        · subst hi
          simp only [B_box, dif_neg (not_not.mpr rfl), BoundedInterval.set_Icc, Set.mem_Icc]
          have hdiff : x i - y₀ κ =
              - (∑ k ∈ Finset.univ.erase i, u k * (x k - mid κ k)) / u i := by
            rw [h_hyper x hxK]
            dsimp [y₀]
            have hsum_split :
                ∑ k ∈ Finset.univ.erase i, u k * (x k - x₀ k) -
                  ∑ k ∈ Finset.univ.erase i, u k * (mid κ k - x₀ k) =
                ∑ k ∈ Finset.univ.erase i, u k * (x k - mid κ k) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            field_simp [hj_ne]
            linarith [hsum_split]
          have hcoord_err : ∀ k ∈ Finset.univ.erase i, |x k - mid κ k| ≤ R / N' := by
            intro k hk
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            have hxk := hκ₀ k
            simp only [Box.sub_Icc, M, BoundedInterval.set_Icc, Set.mem_Icc] at hxk
            have hlen : (R - -R) = 2 * R := by ring
            rw [hlen] at hxk
            dsimp [mid]
            rw [dif_pos hki]
            change |x k - (-R + ((κ₀ k : ℝ) + 1 / 2) * (2 * R / N'))| ≤ R / N'
            rw [abs_le]
            have h_lo : -R + ((κ₀ k : ℝ) + 1 / 2) * (2 * R / N') - R / N' =
                -R + (κ₀ k : ℝ) * (2 * R / N') := by ring
            have h_hi : -R + ((κ₀ k : ℝ) + 1 / 2) * (2 * R / N') + R / N' =
                -R + ((κ₀ k : ℝ) + 1) * (2 * R / N') := by ring
            have hxk1 : -R + (κ₀ k : ℝ) * (2 * R / N') ≤ x k := by
              simpa [mul_div_assoc] using hxk.1
            have hxk2 : x k ≤ -R + ((κ₀ k : ℝ) + 1) * (2 * R / N') := by
              simpa [mul_div_assoc] using hxk.2
            constructor <;> linarith
          have habs_diff : |x i - y₀ κ| ≤ δ := by
            rw [hdiff, abs_div, abs_neg]
            have hnum : |∑ k ∈ Finset.univ.erase i, u k * (x k - mid κ k)| ≤ S_u * (R / N') := by
              calc |∑ k ∈ Finset.univ.erase i, u k * (x k - mid κ k)|
                  ≤ ∑ k ∈ Finset.univ.erase i, |u k * (x k - mid κ k)| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ k ∈ Finset.univ.erase i, |u k| * |x k - mid κ k| := by
                    simp_rw [abs_mul]
                _ ≤ ∑ k ∈ Finset.univ.erase i, |u k| * (R / N') :=
                    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hcoord_err k hk) (abs_nonneg _)
                _ = S_u * (R / N') := by rw [← Finset.sum_mul]
            have huj : 0 < |u i| := abs_pos.mpr hj_ne
            calc |∑ k ∈ Finset.univ.erase i, u k * (x k - mid κ k)| / |u i|
                ≤ (S_u * (R / N')) / |u i| := div_le_div_of_nonneg_right hnum huj.le
              _ = (S_u * R / |u i|) / N' := by ring
              _ ≤ δ := by dsimp [δ, C_err]; rw [add_div]; linarith [show (0 : ℝ) < 1 / N' by positivity]
          rw [abs_le] at habs_diff
          constructor <;> linarith
        · simp only [B_box, dif_pos hi, BoundedInterval.set_Icc, Set.mem_Icc]
          have hxi := hκ₀ i
          simp only [Box.sub_Icc, M, BoundedInterval.set_Icc, Set.mem_Icc] at hxi
          have hlen : (R - -R) = 2 * R := by ring
          rw [hlen] at hxi
          simpa [κ, mul_div_assoc] using hxi
      have hU_elem := IsElementary.iUnion_box (Finset.univ : Finset ι) B_box
      have h_vol : ∀ κ : ι, |B_box κ|ᵥ = (2 * R / N') ^ (d - 1) * (2 * δ) := by
        intro κ
        rw [Box.volume, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hj_side : |(B_box κ).side j|ₗ = 2 * δ := by
          simp only [B_box, dif_neg (not_not.mpr rfl), BoundedInterval.length]
          rw [show y₀ κ + δ - (y₀ κ - δ) = 2 * δ by ring, max_eq_left (by positivity)]
        have hother_side : ∀ i ∈ Finset.univ.erase j, |(B_box κ).side i|ₗ = 2 * R / N' := by
          intro i hi
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          simp only [B_box, dif_pos hne, BoundedInterval.length]
          have hdiff : (-R + ((κ ⟨i, hne⟩ : ℝ) + 1) * (2 * R / N')) -
              (-R + (κ ⟨i, hne⟩ : ℝ) * (2 * R / N')) = 2 * R / N' := by ring
          rw [hdiff, max_eq_left (by positivity)]
        rw [hj_side, Finset.prod_congr rfl hother_side, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
        ring
      have h_sum : ∑ κ ∈ (Finset.univ : Finset ι), |B_box κ|ᵥ = (2 * R) ^ (d - 1) * (2 * δ) := by
        have hcard : Fintype.card ι = N' ^ (d - 1) := by
          dsimp [ι]
          have hsub : Fintype.card {i : Fin d // i ≠ j} = d - 1 := by
            have hd : 0 < d := Fin.pos j
            have := Fintype.card_subtype_compl (fun i : Fin d ↦ i = j)
            simp only [Fintype.card_unique, Fintype.card_fin] at this
            omega
          rw [Fintype.card_fun, Fintype.card_fin, hsub]
        simp_rw [h_vol, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow]
        have hN_ne : (N' : ℝ) ≠ 0 := hN'_real.ne'
        rw [div_pow]
        field_simp [hN_ne]
      calc Jordan_outer_measure K
          ≤ hU_elem.measure := Jordan_outer_le hU_elem hK_cov
        _ ≤ ∑ κ ∈ (Finset.univ : Finset ι), |B_box κ|ᵥ :=
            IsElementary.measure_iUnion_box_le (Finset.univ : Finset ι) B_box hU_elem
        _ = (2 * R) ^ (d - 1) * (2 * δ) := h_sum
        _ ≤ ε := h_vol_lt.le
    exact ⟨hbdd, le_antisymm (Jordan_inner_le_outer hbdd) (h_outer0 ▸ Jordan_inner_measure_nonneg K)⟩

private noncomputable def matEquiv {d:ℕ} (A: Matrix (Fin d) (Fin d) ℝ) (hdet: A.det ≠ 0) :
    EuclideanSpace' d ≃ₗ[ℝ] EuclideanSpace' d :=
  letI : Invertible A := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet)
  { toFun := fun x ↦ .toLp 2 (Matrix.toLin' A x.ofLp)
    map_add' := fun x y ↦ by apply PiLp.ext; intro i; simp [map_add]
    map_smul' := fun r x ↦ by apply PiLp.ext; intro i; simp [map_smul]
    invFun := fun x ↦ .toLp 2 (Matrix.toLin' A⁻¹ x.ofLp)
    left_inv := fun x ↦ by apply PiLp.ext; intro i; simp
    right_inv := fun x ↦ by apply PiLp.ext; intro i; simp }

private lemma linear_of_elem_aux {d:ℕ} (T: EuclideanSpace' d ≃ₗ[ℝ] EuclideanSpace' d)
    {E: Set (EuclideanSpace' d)} (hE: IsElementary E) : JordanMeasurable (T '' E) := by
  classical
  set P := hE.partition.choose
  have hE_eq : E = ⋃ B ∈ P, B.toSet := hE.partition.choose_spec.2
  have himg : T '' E = ⋃ S ∈ P.image (fun B ↦ T '' B.toSet), S := by
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, Finset.mem_image, exists_prop]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hE_eq] at hx
      obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨T '' B.toSet, ⟨B, hB, rfl⟩, x, hxB, rfl⟩
    · rintro ⟨_, ⟨B, hB, rfl⟩, x, hxB, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rw [hE_eq]
      exact Set.mem_iUnion₂.mpr ⟨B, hB, hxB⟩
  rw [himg]
  refine JordanMeasurable.union' fun S hS ↦ ?_
  obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hS
  let T_clm : EuclideanSpace' d →L[ℝ] EuclideanSpace' d :=
    { toLinearMap := T.toLinearMap, cont := LinearMap.continuous_of_finiteDimensional _ }
  have hB_bdd : Bornology.IsBounded (T '' B.toSet) := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (IsElementary.box B).isBounded
    refine (Metric.isBounded_closedBall :
      Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace' d) (‖T_clm‖ * max R 0))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxR : ‖x‖ ≤ max R 0 := by
      have := hR hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (T_clm.le_opNorm x).trans (mul_le_mul_of_nonneg_left hxR (norm_nonneg T_clm))
  have hB_conv : Convex ℝ (T '' B.toSet) := by
    have hconvB : Convex ℝ B.toSet := by
      have heq : B.toSet = ⋂ i : Fin d, (fun x : EuclideanSpace' d ↦ x i) ⁻¹' (B.side i).toSet := by
        ext x; simp [Box.mem_toSet]
      rw [heq]
      refine convex_iInter fun i ↦ ?_
      have hside : Convex ℝ (B.side i).toSet := by
        cases hside_eq : B.side i with
        | Ioo a b => rw [BoundedInterval.set_Ioo]; exact convex_Ioo a b
        | Icc a b => rw [BoundedInterval.set_Icc]; exact convex_Icc a b
        | Ioc a b => rw [BoundedInterval.set_Ioc]; exact convex_Ioc a b
        | Ico a b => rw [BoundedInterval.set_Ico]; exact convex_Ico a b
      exact hside.linear_preimage
        { toFun := fun x : EuclideanSpace' d ↦ x i
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    exact hconvB.linear_image T.toLinearMap
  exact JordanMeasurable_of_convex hB_bdd hB_conv

private lemma measure_linear_of_elem_aux {d:ℕ} (T: EuclideanSpace' d ≃ₗ[ℝ] EuclideanSpace' d) :
    ∃ D > 0, ∀ (E: Set (EuclideanSpace' d)) (hE: IsElementary E),
      (linear_of_elem_aux T hE).measure = D * hE.measure := by
  classical
  let m0 : Set (EuclideanSpace' d) → ℝ :=
    fun E ↦ if h : IsElementary E then (linear_of_elem_aux T h).measure else 0
  have hm0_eq : ∀ {E : Set (EuclideanSpace' d)} (hE : IsElementary E),
      m0 E = (linear_of_elem_aux T hE).measure :=
    fun {E} hE ↦ by dsimp only [m0]; split_ifs; rfl
  have hm0_nonneg : ∀ E, IsElementary E → 0 ≤ m0 E := by
    intro E hE; rw [hm0_eq hE]; exact JordanMeasurable.nonneg _
  have hm0_add : ∀ {E F : Set (EuclideanSpace' d)}, IsElementary E → IsElementary F →
      Disjoint E F → m0 (E ∪ F) = m0 E + m0 F := by
    intro E F hE hF hdisj
    rw [hm0_eq (hE.union hF), hm0_eq hE, hm0_eq hF]
    have hdisjT : Disjoint (T '' E) (T '' F) := Set.disjoint_image_of_injective T.injective hdisj
    have heqT : T '' (E ∪ F) = (T '' E) ∪ (T '' F) := Set.image_union _ _ _
    have h1 : (linear_of_elem_aux T (hE.union hF)).measure =
        ((linear_of_elem_aux T hE).union (linear_of_elem_aux T hF)).measure := by
      rw [JordanMeasurable.eq_outer, JordanMeasurable.eq_outer, heqT]
    rw [h1, JordanMeasurable.mes_of_disjUnion _ _ hdisjT]
  have hm0_trans : ∀ {E : Set (EuclideanSpace' d)}, IsElementary E → ∀ x, m0 (E + {x}) = m0 E := by
    intro E hE x
    rw [hm0_eq (hE.translate x), hm0_eq hE]
    have himg : T '' (E + {x}) = (T '' E) + {T x} := by
      ext y; simp only [Set.mem_image, Set.mem_add, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, ⟨e, he, y', hy', hzx⟩, rfl⟩
        obtain rfl := hy'
        exact ⟨T e, ⟨e, he, rfl⟩, T y', rfl, by rw [← hzx, map_add]⟩
      · rintro ⟨w, ⟨e, he, rfl⟩, y', hy', rfl⟩
        obtain rfl := hy'
        exact ⟨e + x, ⟨e, he, x, rfl, rfl⟩, map_add T e x⟩
    have h_le1 : Jordan_outer_measure (T '' (E + {x})) ≤ Jordan_outer_measure (T '' E) := by
      rw [himg, ← JordanMeasurable.eq_outer ((linear_of_elem_aux T hE).translate (T x)),
        ← JordanMeasurable.eq_outer (linear_of_elem_aux T hE)]
      exact JordanMeasurable.measure_of_translate _ (T x)
    have himg2 : (T '' E) = (T '' (E + {x})) + {-T x} := by
      rw [himg]; ext y; simp only [Set.mem_add, Set.mem_singleton_iff]
      constructor
      · intro hy
        exact ⟨y + T x, ⟨y, hy, T x, rfl, rfl⟩, -T x, rfl, by abel⟩
      · rintro ⟨z, ⟨w, hw, t, ht, hwt⟩, s, hs, hzs⟩
        obtain rfl := ht
        obtain rfl := hs
        have hy : y = w := by rw [← hzs, ← hwt]; abel
        rwa [hy]
    have h_le2 : Jordan_outer_measure (T '' E) ≤ Jordan_outer_measure (T '' (E + {x})) := by
      rw [himg2, ← JordanMeasurable.eq_outer ((linear_of_elem_aux T (hE.translate x)).translate (-T x)),
        ← JordanMeasurable.eq_outer (linear_of_elem_aux T (hE.translate x))]
      exact JordanMeasurable.measure_of_translate _ (-T x)
    rw [JordanMeasurable.eq_outer, JordanMeasurable.eq_outer]
    exact le_antisymm h_le1 h_le2
  obtain ⟨hD_nn, hD⟩ := elem_measure_uniq m0 hm0_nonneg hm0_add hm0_trans
  set D : ℝ := m0 (Box.unit_cube d).toSet
  have hD_pos : 0 < D := by
    let Q₀ : Box d := ⟨fun _ ↦ BoundedInterval.Ioo (0 : ℝ) 1⟩
    have hQ₀_open : IsOpen Q₀.toSet := by
      have heq : Q₀.toSet = ⋂ i : Fin d, (fun x : EuclideanSpace' d ↦ x i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
        ext x; simp [Q₀, Box.mem_toSet]
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦ _root_.isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
    have hTQ_open : IsOpen (T '' Q₀.toSet) := by
      have himgQ : T '' Q₀.toSet = T.symm ⁻¹' Q₀.toSet := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩; simpa using hx
        · intro hy; exact ⟨T.symm y, hy, T.apply_symm_apply y⟩
      rw [himgQ]
      exact hQ₀_open.preimage (LinearMap.continuous_of_finiteDimensional T.symm.toLinearMap)
    set p₀ : EuclideanSpace' d := .toLp 2 (fun _ ↦ 1 / 2)
    have hp₀ : p₀ ∈ Q₀.toSet := fun _ ↦ by simp [Q₀, p₀]; norm_num
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hTQ_open (T p₀) ⟨p₀, hp₀, rfl⟩
    set δ : ℝ := r / (Real.sqrt d + 1)
    have hδ_pos : 0 < δ := by positivity
    let B₀ : Box d := ⟨fun i ↦ BoundedInterval.Ioo ((T p₀) i - δ) ((T p₀) i + δ)⟩
    have hB₀_sub : B₀.toSet ⊆ T '' Q₀.toSet := by
      intro y hy
      refine hr_sub (Metric.mem_ball.mpr ?_)
      rw [dist_eq_norm, EuclideanSpace'.norm_eq]
      have hsq : ∑ i : Fin d, ((y - T p₀) i) ^ 2 ≤ d * δ ^ 2 := by
        calc ∑ i : Fin d, ((y - T p₀) i) ^ 2
            ≤ ∑ _ : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              have hyi := hy i
              simp only [B₀, BoundedInterval.set_Ioo, Set.mem_Ioo] at hyi
              have : |(y - T p₀) i| ≤ δ := abs_le.mpr ⟨by simp; linarith [hyi.1], by simp; linarith [hyi.2]⟩
              simpa [sq_abs] using sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
          _ = d * δ ^ 2 := by simp
      have hsq_lt : d * δ ^ 2 < r ^ 2 := by
        have hsd : (d : ℝ) < (Real.sqrt d + 1) ^ 2 := by
          have : (d : ℝ) = (Real.sqrt d) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg d)).symm
          nlinarith [Real.sqrt_nonneg d]
        have hne : Real.sqrt d + 1 ≠ 0 := by positivity
        have hδ_pos' : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
        calc (d : ℝ) * δ ^ 2 < (Real.sqrt d + 1) ^ 2 * δ ^ 2 :=
              mul_lt_mul_of_pos_right hsd hδ_pos'
          _ = r ^ 2 := by
              dsimp [δ]
              rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hne)]
      rw [Real.sqrt_lt' hr_pos]
      calc ∑ i : Fin d, ((y - T p₀) i) ^ 2 ≤ d * δ ^ 2 := hsq
        _ < r ^ 2 := hsq_lt
    have hQ₀_sub_cube : Q₀.toSet ⊆ (Box.unit_cube d).toSet :=
      fun x hx i ↦ ⟨(hx i).1, (hx i).2.le⟩
    have hB₀_vol : 0 < |B₀|ᵥ := by
      simp only [B₀, Box.volume, BoundedInterval.length]
      refine Finset.prod_pos fun i _ ↦ ?_
      rw [show (T p₀) i + δ - ((T p₀) i - δ) = 2 * δ by ring, max_eq_left (by positivity)]
      positivity
    have h_le : |B₀|ᵥ ≤ D := by
      calc |B₀|ᵥ = (IsElementary.box B₀).measure := (IsElementary.measure_of_box B₀).symm
        _ = Jordan_outer_measure B₀.toSet := by
            rw [← JordanMeasurable.mes_of_elementary (IsElementary.box B₀), JordanMeasurable.eq_outer]
        _ ≤ Jordan_outer_measure (T '' (Box.unit_cube d).toSet) :=
            Jordan_outer_mono (hB₀_sub.trans (Set.image_mono hQ₀_sub_cube))
              (linear_of_elem_aux T (IsElementary.box _)).1
        _ = D := by
            rw [← JordanMeasurable.eq_outer (linear_of_elem_aux T (IsElementary.box _)),
              ← hm0_eq (IsElementary.box _)]
    linarith
  exact ⟨D, hD_pos, fun E hE ↦ (hm0_eq hE).symm.trans (hD E hE)⟩

private lemma linear_aux {d:ℕ} (T: EuclideanSpace' d ≃ₗ[ℝ] EuclideanSpace' d)
    {E: Set (EuclideanSpace' d)} (hE: JordanMeasurable E) : JordanMeasurable (T '' E) := by
  classical
  let T_clm : EuclideanSpace' d →L[ℝ] EuclideanSpace' d :=
    { toLinearMap := T.toLinearMap, cont := LinearMap.continuous_of_finiteDimensional _ }
  have hTE_bdd : Bornology.IsBounded (T '' E) := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hE.1
    refine (Metric.isBounded_closedBall :
      Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace' d) (‖T_clm‖ * max R 0))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxR : ‖x‖ ≤ max R 0 := by
      have := hR hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (T_clm.le_opNorm x).trans (mul_le_mul_of_nonneg_left hxR (norm_nonneg T_clm))
  obtain ⟨D, hD_pos, hD⟩ := measure_linear_of_elem_aux T
  refine ⟨hTE_bdd, le_antisymm (Jordan_inner_le_outer hTE_bdd) ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h12 := (JordanMeasurable.equiv hE.1).out 1 2
  obtain ⟨A, B, hA, hB, hAE, hEB, hdiff⟩ := h12.mp hE (ε / D) (div_pos hε hD_pos)
  have hTA_jm := linear_of_elem_aux T hA
  have hTB_jm := linear_of_elem_aux T hB
  have h_in : hTA_jm.measure ≤ Jordan_inner_measure (T '' E) := by
    rw [JordanMeasurable.eq_inner hTA_jm]
    exact Jordan_inner_mono (Set.image_mono hAE) hTE_bdd
  have h_out : Jordan_outer_measure (T '' E) ≤ hTB_jm.measure := by
    rw [JordanMeasurable.eq_outer hTB_jm]
    exact Jordan_outer_mono (Set.image_mono hEB) hTB_jm.1
  have hdiff_eq : hB.measure - hA.measure = (hB.sdiff hA).measure := by
    have hadd := IsElementary.measure_of_disjUnion hA (hB.sdiff hA) disjoint_sdiff_self_right
    have heq := IsElementary.measure_eq_of_set_eq (hA.union (hB.sdiff hA)) hB
      (Set.union_sdiff_cancel (hAE.trans hEB))
    linarith
  have hTA_eq : hTA_jm.measure = D * hA.measure := hD A hA
  have hTB_eq : hTB_jm.measure = D * hB.measure := hD B hB
  have h_bd : D * (hB.measure - hA.measure) ≤ ε := by
    calc D * (hB.measure - hA.measure) ≤ D * (ε / D) :=
          mul_le_mul_of_nonneg_left (hdiff_eq ▸ hdiff) hD_pos.le
      _ = ε := mul_div_cancel₀ ε hD_pos.ne'
  linarith

private lemma measure_linear_aux {d:ℕ} (T: EuclideanSpace' d ≃ₗ[ℝ] EuclideanSpace' d) :
    ∃ D > 0, ∀ (E: Set (EuclideanSpace' d)) (hE: JordanMeasurable E),
      (linear_aux T hE).measure = D * hE.measure := by
  obtain ⟨D, hD_pos, hD⟩ := measure_linear_of_elem_aux T
  refine ⟨D, hD_pos, fun E hE ↦ ?_⟩
  refine le_antisymm ?_ ?_ <;> refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  · have h12 := (JordanMeasurable.equiv hE.1).out 1 2
    obtain ⟨A, B, hA, hB, hAE, hEB, hdiff⟩ := h12.mp hE (ε / max D 1) (div_pos hε (by positivity))
    have hTE_le : (linear_aux T hE).measure ≤ (linear_of_elem_aux T hB).measure :=
      JordanMeasurable.mono (linear_aux T hE) (linear_of_elem_aux T hB) (Set.image_mono hEB)
    have hA_le : hA.measure ≤ hE.measure := by
      rw [← JordanMeasurable.mes_of_elementary hA]
      exact JordanMeasurable.mono hA.jordanMeasurable hE hAE
    have hdiff_eq : hB.measure - hA.measure = (hB.sdiff hA).measure := by
      have hadd := IsElementary.measure_of_disjUnion hA (hB.sdiff hA) disjoint_sdiff_self_right
      have heq := IsElementary.measure_eq_of_set_eq (hA.union (hB.sdiff hA)) hB
        (Set.union_sdiff_cancel (hAE.trans hEB))
      linarith
    have h_bd : D * (hB.measure - hA.measure) ≤ ε := by
      calc D * (hB.measure - hA.measure) ≤ D * (ε / max D 1) :=
            mul_le_mul_of_nonneg_left (hdiff_eq ▸ hdiff) hD_pos.le
        _ = ε * (D / max D 1) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
            (div_le_one_of_le₀ (le_max_left D 1) (by positivity)) hε.le
        _ = ε := mul_one _
    have hDA : D * hA.measure ≤ D * hE.measure := mul_le_mul_of_nonneg_left hA_le hD_pos.le
    rw [hD B hB] at hTE_le
    linarith
  · have h12 := (JordanMeasurable.equiv hE.1).out 1 2
    obtain ⟨A, B, hA, hB, hAE, hEB, hdiff⟩ := h12.mp hE (ε / max D 1) (div_pos hε (by positivity))
    have hA_le_TE : (linear_of_elem_aux T hA).measure ≤ (linear_aux T hE).measure :=
      JordanMeasurable.mono (linear_of_elem_aux T hA) (linear_aux T hE) (Set.image_mono hAE)
    have hE_le_B : hE.measure ≤ hB.measure := by
      rw [← JordanMeasurable.mes_of_elementary hB]
      exact JordanMeasurable.mono hE hB.jordanMeasurable hEB
    have hdiff_eq : hB.measure - hA.measure = (hB.sdiff hA).measure := by
      have hadd := IsElementary.measure_of_disjUnion hA (hB.sdiff hA) disjoint_sdiff_self_right
      have heq := IsElementary.measure_eq_of_set_eq (hA.union (hB.sdiff hA)) hB
        (Set.union_sdiff_cancel (hAE.trans hEB))
      linarith
    have h_bd : D * (hB.measure - hA.measure) ≤ ε := by
      calc D * (hB.measure - hA.measure) ≤ D * (ε / max D 1) :=
            mul_le_mul_of_nonneg_left (hdiff_eq ▸ hdiff) hD_pos.le
        _ = ε * (D / max D 1) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
            (div_le_one_of_le₀ (le_max_left D 1) (by positivity)) hε.le
        _ = ε := mul_one _
    have hDB : D * hE.measure ≤ D * hB.measure := mul_le_mul_of_nonneg_left hE_le_B hD_pos.le
    rw [hD A hA] at hA_le_TE
    linarith

private lemma measure_linear_mat_aux {d:ℕ} (A: Matrix (Fin d) (Fin d) ℝ) (hdet: A.det ≠ 0) :
    (measure_linear_aux (matEquiv A hdet)).choose = |A.det| := by
  classical
  let P : Matrix (Fin d) (Fin d) ℝ → Prop := fun M ↦
    ∀ (h : M.det ≠ 0), (measure_linear_aux (matEquiv M h)).choose = |M.det|
  suffices hP : P A from hP hdet
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero P A hdet ?_ ?_ ?_
  · intro D hD_det hD_ne
    have hD_spec := (measure_linear_aux (matEquiv (Matrix.diagonal D) hD_ne)).choose_spec.2
    have hcube_elem : IsElementary (Box.unit_cube d).toSet := IsElementary.box _
    have hcube_meas : hcube_elem.jordanMeasurable.measure = 1 := by
      rw [JordanMeasurable.mes_of_elementary hcube_elem, IsElementary.measure_of_box]
      simp [Box.volume, BoundedInterval.length]
    have hspec := hD_spec (Box.unit_cube d).toSet hcube_elem.jordanMeasurable
    rw [hcube_meas, mul_one] at hspec
    let B₀ : Box d := ⟨fun i ↦
      if 0 < D i then BoundedInterval.Ioc 0 (D i) else BoundedInterval.Ico (D i) 0⟩
    have hD_nz : ∀ i : Fin d, D i ≠ 0 := by
      intro i hi
      apply hD_det
      rw [Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    have himg : (matEquiv (Matrix.diagonal D) hD_ne) '' (Box.unit_cube d).toSet = B₀.toSet := by
      ext y
      simp only [Set.mem_image, matEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk]
      constructor
      · rintro ⟨x, hx, rfl⟩ i
        have hxi := hx i
        simp only [BoundedInterval.set_Ioc, Set.mem_Ioc] at hxi
        have hval : (matEquiv (Matrix.diagonal D) hD_ne x) i = D i * x i := by
          simp [matEquiv, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
        change (matEquiv (Matrix.diagonal D) hD_ne x) i ∈ (B₀.side i).toSet
        rw [hval]
        by_cases hpos : 0 < D i
        · simp only [B₀, if_pos hpos, BoundedInterval.set_Ioc, Set.mem_Ioc]
          exact ⟨mul_pos hpos hxi.1, by nlinarith⟩
        · have hneg : D i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hD_nz i)
          simp only [B₀, if_neg hpos, BoundedInterval.set_Ico, Set.mem_Ico]
          exact ⟨by nlinarith, mul_neg_of_neg_of_pos hneg hxi.1⟩
      · intro hy
        refine ⟨.toLp 2 (fun i ↦ y i / D i), fun i ↦ ?_, ?_⟩
        · have hyi := hy i
          simp only [BoundedInterval.set_Ioc, Set.mem_Ioc]
          by_cases hpos : 0 < D i
          · simp only [B₀, if_pos hpos, BoundedInterval.set_Ioc, Set.mem_Ioc] at hyi
            exact ⟨div_pos hyi.1 hpos, (div_le_one hpos).mpr hyi.2⟩
          · have hneg : D i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hD_nz i)
            simp only [B₀, if_neg hpos, BoundedInterval.set_Ico, Set.mem_Ico] at hyi
            exact ⟨div_pos_of_neg_of_neg hyi.2 hneg, (div_le_one_of_neg hneg).mpr hyi.1⟩
        · apply PiLp.ext; intro i
          change (Matrix.toLin' (Matrix.diagonal D)
            (WithLp.toLp 2 (fun i ↦ y i / D i)).ofLp) i = y i
          simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
          exact mul_div_cancel₀ (y i) (hD_nz i)
    have hB₀_meas : (linear_aux (matEquiv (Matrix.diagonal D) hD_ne)
        hcube_elem.jordanMeasurable).measure = |B₀|ᵥ := by
      rw [JordanMeasurable.eq_outer, himg, ← JordanMeasurable.eq_outer (IsElementary.box B₀).jordanMeasurable,
        JordanMeasurable.mes_of_elementary (IsElementary.box B₀), IsElementary.measure_of_box]
    have hB₀_vol : |B₀|ᵥ = |(Matrix.diagonal D).det| := by
      rw [Matrix.det_diagonal]
      simp only [B₀, Box.volume]
      have hterm : ∀ i : Fin d, |B₀.side i|ₗ = |D i| := by
        intro i
        by_cases hpos : 0 < D i
        · simp only [B₀, if_pos hpos, BoundedInterval.length, sub_zero, max_eq_left hpos.le,
            abs_of_pos hpos]
        · have hneg : D i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hD_nz i)
          simp only [B₀, if_neg hpos, BoundedInterval.length, zero_sub, max_eq_left (neg_nonneg.mpr hneg.le),
            abs_of_neg hneg]
      calc ∏ i : Fin d, |B₀.side i|ₗ
          = ∏ i : Fin d, |D i| := Finset.prod_congr rfl fun i _ ↦ hterm i
        _ = |∏ i : Fin d, D i| := (Finset.abs_prod Finset.univ D).symm
    linarith
  · intro t
    have h_small : ∀ c : ℝ, |c| ≤ 1 →
        (measure_linear_aux (matEquiv (Matrix.transvection t.i t.j c)
          (by simp [t.hij]))).choose = 1 := by
      intro c hc
      have hct_det : (Matrix.transvection t.i t.j c).det ≠ 0 := by simp [t.hij]
      set T := matEquiv (Matrix.transvection t.i t.j c) hct_det
      have hcube_elem : IsElementary (Box.unit_cube d).toSet := IsElementary.box _
      have hcube_jm := hcube_elem.jordanMeasurable
      have hcube_meas : hcube_jm.measure = 1 := by
        rw [JordanMeasurable.mes_of_elementary hcube_elem, IsElementary.measure_of_box]
        simp [Box.volume, BoundedInterval.length]
      have hD_eq : (measure_linear_aux T).choose = (linear_aux T hcube_jm).measure := by
        have := (measure_linear_aux T).choose_spec.2 (Box.unit_cube d).toSet hcube_jm
        rw [hcube_meas, mul_one] at this
        exact this.symm
      rw [hD_eq, ← hcube_meas]
      set Q := (Box.unit_cube d).toSet
      set E' := T '' Q
      have hE'_jm := linear_aux T hcube_jm
      set E₁ := E' ∩ Q
      set E₂ := E' \ Q
      have hE₁_jm := hE'_jm.inter hcube_jm
      have hE₂_jm := hE'_jm.sdiff hcube_jm
      have hE'_split : E₁ ∪ E₂ = E' := Set.inter_union_sdiff E' Q
      have h_disj12 : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
      have h_mE' : hE'_jm.measure = hE₁_jm.measure + hE₂_jm.measure := by
        have h_eq : hE'_jm.measure = (hE₁_jm.union hE₂_jm).measure := by
          rw [JordanMeasurable.eq_outer, JordanMeasurable.eq_outer, hE'_split]
        rw [h_eq, JordanMeasurable.mes_of_disjUnion hE₁_jm hE₂_jm h_disj12]
      have hT_coord : ∀ (x : EuclideanSpace' d) (k : Fin d),
          (T x) k = if k = t.i then x t.i + c * x t.j else x k := by
        intro x k
        change (Matrix.toLin' (Matrix.transvection t.i t.j c) x.ofLp) k = _
        simp only [Matrix.toLin'_apply, Matrix.mulVec, Matrix.transvection, Matrix.add_apply,
          Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        by_cases hk : k = t.i
        · subst hk
          simp [dotProduct, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.sum_ite_eq']
        · simp [dotProduct, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, hk, ne_comm.mp hk]
      have hT_inv : ∀ (y : EuclideanSpace' d),
          ∃ x : EuclideanSpace' d, T x = y ∧
            (∀ k : Fin d, x k = if k = t.i then y t.i - c * y t.j else y k) := by
        intro y
        let x : EuclideanSpace' d := .toLp 2 (fun k ↦ if k = t.i then y t.i - c * y t.j else y k)
        refine ⟨x, ?_, fun k ↦ rfl⟩
        apply PiLp.ext; intro k
        rw [hT_coord x k]
        by_cases hk : k = t.i
        · subst hk
          simp [x, t.hij.symm]
        · simp [hk, x]
      let ei : EuclideanSpace' d := .toLp 2 (fun k ↦ if k = t.i then 1 else 0)
      let v : EuclideanSpace' d := if 0 ≤ c then -ei else ei
      have hv_coord : ∀ k : Fin d, v k = if k = t.i then (if 0 ≤ c then (-1 : ℝ) else 1) else 0 := by
        intro k
        by_cases hc0 : 0 ≤ c <;> by_cases hk : k = t.i <;> simp [v, ei, hc0, hk]
      have h_disj_v : Disjoint E₁ (E₂ + {v}) := by
        rw [Set.disjoint_left]
        rintro y ⟨⟨x₁, hx₁, rfl⟩, hyQ⟩ ⟨y₂, ⟨⟨⟨x₂, hx₂, rfl⟩, hy₂nQ⟩, _, rfl, hy_eq⟩⟩
        have hx₁_i := hx₁ t.i
        have hx₂_i := hx₂ t.i
        have hyQ_j := hyQ t.j
        simp only [BoundedInterval.set_Ioc, Set.mem_Ioc] at hx₁_i hx₂_i hyQ_j
        have h_eq_k : ∀ k : Fin d, (T x₁) k = (T x₂) k + v k := fun k ↦ by
          have := congr_fun (congrArg WithLp.ofLp hy_eq) k
          simpa using this.symm
        have hj_eq : x₁ t.j = x₂ t.j := by
          have := h_eq_k t.j
          rw [hT_coord x₁ t.j, hT_coord x₂ t.j, if_neg t.hij.symm, hv_coord t.j, if_neg t.hij.symm] at this
          simp only [t.hij.symm, ite_false, add_zero] at this
          exact this
        have hi_eq := h_eq_k t.i
        rw [hT_coord x₁ t.i, hT_coord x₂ t.i, if_pos rfl, hv_coord t.i, if_pos rfl, hj_eq] at hi_eq
        by_cases hc0 : 0 ≤ c
        · rw [if_pos hc0] at hi_eq
          have hy₂_other : ∀ k ≠ t.i, (T x₂) k ∈ Set.Ioc (0 : ℝ) 1 := fun k hk ↦ by
            rw [hT_coord x₂ k, if_neg hk]; exact hx₂ k
          have hy₂_not : ¬ (T x₂) t.i ∈ Set.Ioc (0 : ℝ) 1 := by
            intro hmem
            apply hy₂nQ
            intro k
            by_cases hk : k = t.i
            · exact hk ▸ hmem
            · exact hy₂_other k hk
          rw [hT_coord x₂ t.i, if_pos rfl] at hy₂_not
          have h_gt1 : 1 < x₂ t.i + c * x₂ t.j := by
            by_contra hle1
            apply hy₂_not
            exact ⟨by linarith [hx₂_i.1, mul_nonneg hc0 (hx₂ t.j).1.le], not_lt.mp hle1⟩
          simp only [ite_true] at hi_eq
          linarith [hx₁_i.2]
        · rw [if_neg hc0] at hi_eq
          have hc_neg : c < 0 := not_le.mp hc0
          have hy₂_other : ∀ k ≠ t.i, (T x₂) k ∈ Set.Ioc (0 : ℝ) 1 := fun k hk ↦ by
            rw [hT_coord x₂ k, if_neg hk]; exact hx₂ k
          have hy₂_not : ¬ (T x₂) t.i ∈ Set.Ioc (0 : ℝ) 1 := by
            intro hmem
            apply hy₂nQ
            intro k
            by_cases hk : k = t.i
            · exact hk ▸ hmem
            · exact hy₂_other k hk
          rw [hT_coord x₂ t.i, if_pos rfl] at hy₂_not
          have hx₂j_le : x₂ t.j ≤ 1 := (hx₂ t.j).2
          have h_le0 : x₂ t.i + c * x₂ t.j ≤ 0 := by
            by_contra hgt0
            apply hy₂_not
            exact ⟨not_le.mp hgt0, by nlinarith [hx₂_i.2, (hx₂ t.j).1]⟩
          simp only [ite_true] at hi_eq
          linarith [hx₁_i.1]
      have h_union_eq : E₁ ∪ (E₂ + {v}) = Q := by
        ext z
        constructor
        · rintro (⟨_, hzQ⟩ | ⟨y, ⟨⟨x, hx, rfl⟩, hy_nQ⟩, _, rfl, rfl⟩)
          · exact hzQ
          · intro k
            by_cases hk : k = t.i
            · subst hk
              have h_other : ∀ l ≠ t.i, (T x) l ∈ Set.Ioc (0 : ℝ) 1 := fun l hl ↦ by
                rw [hT_coord x l, if_neg hl]; exact hx l
              have hy_not : ¬ (T x) t.i ∈ Set.Ioc (0 : ℝ) 1 := fun hm ↦ hy_nQ fun l ↦
                if hl : l = t.i then hl ▸ hm else h_other l hl
              rw [hT_coord x t.i, if_pos rfl] at hy_not
              simp only [BoundedInterval.set_Ioc, Set.mem_Ioc]
              have hxk := hx t.i
              have hxj := hx t.j
              simp only [BoundedInterval.set_Ioc, Set.mem_Ioc] at hxk hxj
              have hsum_coord : (T x + v) t.i = (x t.i + c * x t.j) + (if 0 ≤ c then (-1 : ℝ) else 1) := by
                change (T x) t.i + v t.i = _
                rw [hT_coord x t.i, if_pos rfl, hv_coord t.i, if_pos rfl]
              rw [hsum_coord]
              by_cases hc0 : 0 ≤ c
              · rw [if_pos hc0]
                have hgt1 : 1 < x t.i + c * x t.j := by
                  by_contra hle
                  exact hy_not ⟨by nlinarith [hxk.1, hxj.1], not_lt.mp hle⟩
                have hle1 : x t.i + c * x t.j - 1 ≤ 1 := by
                  have hcb : c * x t.j ≤ 1 := by nlinarith [abs_le.mp hc, hxj.1, hxj.2]
                  linarith [hxk.2]
                exact ⟨by linarith, by linarith⟩
              · rw [if_neg hc0]
                have hc_neg : c < 0 := not_le.mp hc0
                have hle0 : x t.i + c * x t.j ≤ 0 := by
                  by_contra hgt
                  exact hy_not ⟨not_le.mp hgt, by nlinarith [hxk.2, hxj.1]⟩
                have hgt0 : 0 < x t.i + c * x t.j + 1 := by
                  have hcb : -1 ≤ c * x t.j := by nlinarith [abs_le.mp hc, hxj.1, hxj.2]
                  linarith [hxk.1]
                exact ⟨by linarith, by linarith⟩
            · have : (T x + v) k = x k := by
                change (T x) k + v k = x k
                rw [hT_coord x k, if_neg hk, hv_coord k, if_neg hk, add_zero]
              rw [this]; exact hx k
        · intro hzQ
          have hz_i := hzQ t.i
          have hz_j := hzQ t.j
          simp only [BoundedInterval.set_Ioc, Set.mem_Ioc] at hz_i hz_j
          by_cases h_in : z t.i - c * z t.j ∈ Set.Ioc (0 : ℝ) 1
          · obtain ⟨x, hxT, hx_coord⟩ := hT_inv z
            refine Or.inl ⟨⟨x, fun k ↦ ?_, hxT⟩, hzQ⟩
            rw [hx_coord k]
            by_cases hk : k = t.i
            · subst hk; simpa using h_in
            · rw [if_neg hk]; exact hzQ k
          · refine Or.inr ⟨z - v, ⟨?_, ?_⟩, v, rfl, sub_add_cancel z v⟩
            · obtain ⟨x, hxT, hx_coord⟩ := hT_inv (z - v)
              refine ⟨x, fun k ↦ ?_, hxT⟩
              rw [hx_coord k]
              have h_zv_j : (z - v) t.j = z t.j := by
                change z t.j - v t.j = z t.j
                rw [hv_coord t.j, if_neg t.hij.symm, sub_zero]
              by_cases hk : k = t.i
              · subst hk
                have h_zv_k : (z - v) t.i = z t.i - (if 0 ≤ c then (-1 : ℝ) else 1) := by
                  change z t.i - v t.i = _
                  rw [hv_coord t.i, if_pos rfl]
                rw [if_pos rfl, h_zv_k, h_zv_j]
                simp only [BoundedInterval.set_Ioc, Set.mem_Ioc] at h_in ⊢
                by_cases hc0 : 0 ≤ c
                · rw [if_pos hc0]
                  have h_le0 : z t.i - c * z t.j ≤ 0 := by
                    by_contra hgt0
                    apply h_in
                    exact ⟨not_le.mp hgt0, by nlinarith [hz_i.2, hz_j.1]⟩
                  have h_gt : 0 < z t.i - (-1) - c * z t.j := by
                    have hcb : c * z t.j ≤ 1 := by nlinarith [abs_le.mp hc, hz_j.1, hz_j.2]
                    linarith [hz_i.1]
                  exact ⟨h_gt, by linarith⟩
                · rw [if_neg hc0]
                  have hc_neg : c < 0 := not_le.mp hc0
                  have h_gt1 : 1 < z t.i - c * z t.j := by
                    by_contra hle1
                    apply h_in
                    exact ⟨by nlinarith [hz_i.1, hz_j.1], not_lt.mp hle1⟩
                  have h_le : z t.i - 1 - c * z t.j ≤ 1 := by
                    have hcb : -1 ≤ c * z t.j := by nlinarith [abs_le.mp hc, hz_j.1, hz_j.2]
                    linarith [hz_i.2]
                  exact ⟨by linarith, h_le⟩
              · rw [if_neg hk]
                have h_zv_k : (z - v) k = z k := by
                  change z k - v k = z k
                  rw [hv_coord k, if_neg hk, sub_zero]
                rw [h_zv_k]; exact hzQ k
            · intro hz_vQ
              have hmem := hz_vQ t.i
              have h_zv_i : (z - v) t.i = z t.i - (if 0 ≤ c then (-1 : ℝ) else 1) := by
                change z t.i - v t.i = _
                rw [hv_coord t.i, if_pos rfl]
              rw [h_zv_i] at hmem
              simp only [BoundedInterval.set_Ioc, Set.mem_Ioc] at hmem
              by_cases hc0 : 0 ≤ c <;> simp only [hc0, if_true, if_false] at hmem <;> linarith [hz_i.1, hz_i.2]
      have hm_trans_eq : (hE₂_jm.translate v).measure = hE₂_jm.measure := by
        have h1 := JordanMeasurable.measure_of_translate hE₂_jm v
        have h2 := JordanMeasurable.measure_of_translate (hE₂_jm.translate v) (-v)
        have heq_set : (E₂ + {v}) + {-v} = E₂ := by ext y; simp
        have h2' : hE₂_jm.measure ≤ (hE₂_jm.translate v).measure := by
          rw [JordanMeasurable.eq_outer ((hE₂_jm.translate v).translate (-v)),
            JordanMeasurable.eq_outer (hE₂_jm.translate v), heq_set] at h2
          rw [JordanMeasurable.eq_outer hE₂_jm, JordanMeasurable.eq_outer (hE₂_jm.translate v)]
          exact h2
        linarith
      have h_mQ : hcube_jm.measure = hE₁_jm.measure + (hE₂_jm.translate v).measure := by
        have heq : hcube_jm.measure = (hE₁_jm.union (hE₂_jm.translate v)).measure := by
          rw [JordanMeasurable.eq_outer, JordanMeasurable.eq_outer, h_union_eq]
        rw [heq, JordanMeasurable.mes_of_disjUnion hE₁_jm (hE₂_jm.translate v) h_disj_v]
      linarith
    intro ht_det
    rw [Matrix.TransvectionStruct.det, abs_one]
    obtain ⟨n, hn⟩ := exists_nat_ge |t.c|
    set n' : ℕ := max n 1
    have hn'_pos : 0 < n' := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
    have hn'_real : (0 : ℝ) < n' := Nat.cast_pos.mpr hn'_pos
    have hc_small : |t.c / n'| ≤ 1 := by
      rw [abs_div, abs_of_pos hn'_real, div_le_one hn'_real]
      exact hn.trans (by exact_mod_cast le_max_left n 1)
    have ht_pow : t.toMatrix = (Matrix.transvection t.i t.j (t.c / n')) ^ n' := by
      rw [show t.toMatrix = Matrix.transvection t.i t.j t.c from rfl]
      have hpow_k : ∀ k : ℕ, (Matrix.transvection t.i t.j (t.c / n')) ^ k =
          Matrix.transvection t.i t.j (k * (t.c / n')) := by
        intro k
        induction k with
        | zero => simp [Matrix.transvection_zero]
        | succ k ih =>
          rw [pow_succ, ih, Matrix.transvection_mul_transvection_same _ _ t.hij]
          congr 1; push_cast; ring
      rw [hpow_k n']
      congr 1
      field_simp [hn'_real.ne']
    have hpow_det : ∀ k : ℕ,
        (measure_linear_aux (matEquiv ((Matrix.transvection t.i t.j (t.c / n')) ^ k)
          (by simp [t.hij]))).choose = 1 := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero]
        have h1_det : (1 : Matrix (Fin d) (Fin d) ℝ).det ≠ 0 := by simp
        have hcube_elem : IsElementary (Box.unit_cube d).toSet := IsElementary.box _
        have hcube_jm := hcube_elem.jordanMeasurable
        have hcube_meas : hcube_jm.measure = 1 := by
          rw [JordanMeasurable.mes_of_elementary hcube_elem, IsElementary.measure_of_box]
          simp [Box.volume, BoundedInterval.length]
        have himg : (matEquiv (1 : Matrix (Fin d) (Fin d) ℝ) h1_det) '' (Box.unit_cube d).toSet =
            (Box.unit_cube d).toSet := by
          ext y; simp [matEquiv]
        have hspec := (measure_linear_aux (matEquiv 1 h1_det)).choose_spec.2 _ hcube_jm
        rw [hcube_meas, mul_one] at hspec
        have hm1 : (linear_aux (matEquiv 1 h1_det) hcube_jm).measure = 1 := by
          rw [JordanMeasurable.eq_outer, himg, ← JordanMeasurable.eq_outer hcube_jm, hcube_meas]
        linarith
      | succ k ih =>
        have hk_det : ((Matrix.transvection t.i t.j (t.c / n')) ^ k).det ≠ 0 := by simp [t.hij]
        have h1_det : (Matrix.transvection t.i t.j (t.c / n')).det ≠ 0 := by simp [t.hij]
        have hsk_det : ((Matrix.transvection t.i t.j (t.c / n')) ^ (k + 1)).det ≠ 0 := by simp [t.hij]
        have hcube_elem : IsElementary (Box.unit_cube d).toSet := IsElementary.box _
        have hcube_jm := hcube_elem.jordanMeasurable
        have hcube_meas : hcube_jm.measure = 1 := by
          rw [JordanMeasurable.mes_of_elementary hcube_elem, IsElementary.measure_of_box]
          simp [Box.volume, BoundedInterval.length]
        have himg : (matEquiv ((Matrix.transvection t.i t.j (t.c / n')) ^ (k + 1)) hsk_det) '' (Box.unit_cube d).toSet =
            (matEquiv ((Matrix.transvection t.i t.j (t.c / n')) ^ k) hk_det) ''
              ((matEquiv (Matrix.transvection t.i t.j (t.c / n')) h1_det) '' (Box.unit_cube d).toSet) := by
          rw [← Set.image_comp]
          congr 1; funext x; apply PiLp.ext; intro i
          simp [matEquiv, pow_succ, Matrix.toLin'_mul]
        have h_s1 := (measure_linear_aux (matEquiv _ hsk_det)).choose_spec.2 _ hcube_jm
        rw [hcube_meas, mul_one] at h_s1
        have h_s2 := (measure_linear_aux (matEquiv _ hk_det)).choose_spec.2 _
          (linear_aux (matEquiv _ h1_det) hcube_jm)
        have h_s3 := (measure_linear_aux (matEquiv _ h1_det)).choose_spec.2 _ hcube_jm
        rw [hcube_meas, mul_one] at h_s3
        have hm_eq : (linear_aux (matEquiv _ hsk_det) hcube_jm).measure =
            (linear_aux (matEquiv _ hk_det) (linear_aux (matEquiv _ h1_det) hcube_jm)).measure := by
          rw [JordanMeasurable.eq_outer, JordanMeasurable.eq_outer, himg]
        rw [← h_s1, hm_eq, h_s2, h_s3, ih, h_small (t.c / n') hc_small, mul_one]
    have hD_eq : (measure_linear_aux (matEquiv t.toMatrix ht_det)).choose =
        (measure_linear_aux (matEquiv ((Matrix.transvection t.i t.j (t.c / n')) ^ n')
          (by simp [t.hij]))).choose := by
      have hcube_elem : IsElementary (Box.unit_cube d).toSet := IsElementary.box _
      have hcube_jm := hcube_elem.jordanMeasurable
      have hcube_meas : hcube_jm.measure = 1 := by
        rw [JordanMeasurable.mes_of_elementary hcube_elem, IsElementary.measure_of_box]
        simp [Box.volume, BoundedInterval.length]
      have h1 := (measure_linear_aux (matEquiv t.toMatrix ht_det)).choose_spec.2 _ hcube_jm
      have h2 := (measure_linear_aux (matEquiv ((Matrix.transvection t.i t.j (t.c / n')) ^ n')
        (by simp [t.hij]))).choose_spec.2 _ hcube_jm
      rw [hcube_meas, mul_one] at h1 h2
      have hm : (linear_aux (matEquiv t.toMatrix ht_det) hcube_jm).measure =
          (linear_aux (matEquiv ((Matrix.transvection t.i t.j (t.c / n')) ^ n')
            (by simp [t.hij])) hcube_jm).measure := by
        rw [JordanMeasurable.eq_outer, JordanMeasurable.eq_outer]
        congr 2; funext x; apply PiLp.ext; intro i
        simp [matEquiv, ht_pow]
      linarith
    rw [hD_eq, hpow_det n']
  · intro M₁ M₂ hM₁_det hM₂_det hP₁ hP₂ hM₁₂_det
    have hcube_elem : IsElementary (Box.unit_cube d).toSet := IsElementary.box _
    have hcube_jm := hcube_elem.jordanMeasurable
    have hcube_meas : hcube_jm.measure = 1 := by
      rw [JordanMeasurable.mes_of_elementary hcube_elem, IsElementary.measure_of_box]
      simp [Box.volume, BoundedInterval.length]
    have himg : (matEquiv (M₁ * M₂) hM₁₂_det) '' (Box.unit_cube d).toSet =
        (matEquiv M₁ hM₁_det) '' ((matEquiv M₂ hM₂_det) '' (Box.unit_cube d).toSet) := by
      rw [← Set.image_comp]
      congr 1; funext x; apply PiLp.ext; intro i
      simp [matEquiv, Matrix.toLin'_mul]
    have h1 := (measure_linear_aux (matEquiv (M₁ * M₂) hM₁₂_det)).choose_spec.2 _ hcube_jm
    rw [hcube_meas, mul_one] at h1
    have h2 := (measure_linear_aux (matEquiv M₁ hM₁_det)).choose_spec.2 _
      (linear_aux (matEquiv M₂ hM₂_det) hcube_jm)
    have h3 := (measure_linear_aux (matEquiv M₂ hM₂_det)).choose_spec.2 _ hcube_jm
    rw [hcube_meas, mul_one] at h3
    have hm : (linear_aux (matEquiv (M₁ * M₂) hM₁₂_det) hcube_jm).measure =
        (linear_aux (matEquiv M₁ hM₁_det) (linear_aux (matEquiv M₂ hM₂_det) hcube_jm)).measure := by
      rw [JordanMeasurable.eq_outer, JordanMeasurable.eq_outer, himg]
    rw [← h1, hm, h2, h3, hP₁ hM₁_det, hP₂ hM₂_det, Matrix.det_mul, abs_mul]

private lemma outer_measure_of_closure_aux {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) :
    Jordan_outer_measure (closure E) = Jordan_outer_measure E := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨A, hA, hEA, hAμ⟩ := le_Jordan_outer (lt_add_of_pos_right _ hε) hE
    set T := hA.partition.choose
    have hT_disj : (T : Set (Box d)).PairwiseDisjoint Box.toSet := hA.partition.choose_spec.1
    have hA_eq : A = ⋃ B ∈ T, B.toSet := hA.partition.choose_spec.2
    let B_cl : Box d → Box d := fun B ↦ ⟨fun i ↦ BoundedInterval.Icc (B.side i).a (B.side i).b⟩
    set A' := ⋃ B ∈ T, (B_cl B).toSet
    have hA'_elem := IsElementary.iUnion_box T B_cl
    have hA'_closed : IsClosed A' :=
      isClosed_biUnion_finset fun B _ ↦ Box.isClosed_Icc B
    have hA_sub : A ⊆ A' := by
      rw [hA_eq]
      intro x hx
      obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨B, hB, fun i ↦ (B.side i).subset_Icc _ (hxB i)⟩
    have hcl_sub : closure E ⊆ A' := closure_minimal (hEA.trans hA_sub) hA'_closed
    have hA'_meas := IsElementary.measure_iUnion_box_le T B_cl hA'_elem
    have hsum_eq : ∑ B ∈ T, |B_cl B|ᵥ = hA.measure := by
      rw [hA.measure_eq hT_disj hA_eq]
    calc Jordan_outer_measure (closure E)
        ≤ hA'_elem.measure := Jordan_outer_le hA'_elem hcl_sub
      _ ≤ ∑ B ∈ T, |B_cl B|ᵥ := hA'_meas
      _ = hA.measure := hsum_eq
      _ ≤ Jordan_outer_measure E + ε := hAμ.le
  · exact Jordan_outer_mono subset_closure hE.closure

private lemma inner_measure_of_interior_aux {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) :
    Jordan_inner_measure (interior E) = Jordan_inner_measure E := by
  apply le_antisymm
  · exact Jordan_inner_mono interior_subset hE
  · apply csSup_le (Jordan_inner_nonempty E)
    rintro _ ⟨A, hA, hAE, rfl⟩
    set T := hA.partition.choose
    have hT_disj : (T : Set (Box d)).PairwiseDisjoint Box.toSet := hA.partition.choose_spec.1
    have hA_eq : A = ⋃ B ∈ T, B.toSet := hA.partition.choose_spec.2
    let T' := T.filter (fun B ↦ ∀ i, (B.side i).a < (B.side i).b)
    let B_op : Box d → Box d := fun B ↦ ⟨fun i ↦ BoundedInterval.Ioo (B.side i).a (B.side i).b⟩
    set A' := ⋃ B ∈ T', (B_op B).toSet
    have hA'_elem := IsElementary.iUnion_box T' B_op
    have hA'_open : IsOpen A' :=
      isOpen_biUnion fun B _ ↦ Box.isOpen_Ioo B
    have hA'_sub : A' ⊆ A := by
      rw [hA_eq]
      intro x hx
      obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨B, (Finset.mem_filter.mp hB).1, fun i ↦ (B.side i).Ioo_subset _ (hxB i)⟩
    have hA'_int : A' ⊆ interior E := interior_maximal (hA'_sub.trans hAE) hA'_open
    have hT'_disj : (T' : Set (Box d)).PairwiseDisjoint (fun B ↦ (B_op B).toSet) := by
      intro B₁ hB₁ B₂ hB₂ hne
      have h1 : (B_op B₁).toSet ⊆ B₁.toSet := fun x hx i ↦ (B₁.side i).Ioo_subset _ (hx i)
      have h2 : (B_op B₂).toSet ⊆ B₂.toSet := fun x hx i ↦ (B₂.side i).Ioo_subset _ (hx i)
      exact (hT_disj (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hne).mono h1 h2
    have hA'_meas := IsElementary.measure_iUnion_box_eq T' B_op hT'_disj hA'_elem
    have hsum_eq : ∑ B ∈ T', |B_op B|ᵥ = hA.measure := by
      rw [hA.measure_eq hT_disj hA_eq]
      have h_zero : ∀ B ∈ T, B ∉ T' → |B|ᵥ = 0 := by
        intro B hB hBn
        have hnot : ¬ ∀ i, (B.side i).a < (B.side i).b := fun h ↦ hBn (Finset.mem_filter.mpr ⟨hB, h⟩)
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [BoundedInterval.length, max_eq_right (sub_nonpos.mpr hi)]
      have hT_split : ∑ B ∈ T, |B|ᵥ = ∑ B ∈ T', |B|ᵥ := by
        rw [← Finset.sum_filter_add_sum_filter_not T (fun B ↦ ∀ i, (B.side i).a < (B.side i).b)]
        have h0 : ∑ B ∈ T.filter (fun B ↦ ¬ ∀ i, (B.side i).a < (B.side i).b), |B|ᵥ = 0 := by
          apply Finset.sum_eq_zero
          intro B hB
          obtain ⟨hBT, hBn⟩ := Finset.mem_filter.mp hB
          exact h_zero B hBT (fun h ↦ hBn (Finset.mem_filter.mp h).2)
        rw [h0, add_zero]
      rw [hT_split]
    rw [← hsum_eq, ← hA'_meas]
    exact le_Jordan_inner hA'_elem hA'_int (hE.subset interior_subset)

end Helpers

/-- Exercise 1.1.7 (i) (Regions under graphs are Jordan measurable) -/
lemma JordanMeasurable.graph {d:ℕ} {B:Box d} (hB: IsClosed B.toSet) {f: EuclideanSpace' d → ℝ}
  (hf: ContinuousOn f B.toSet) :
  JordanMeasurable { p | ∃ x ∈ B.toSet, EuclideanSpace'.prod_equiv d 1 p = ⟨ x, f x ⟩ } := by
  -- [Exercise solution]
  obtain ⟨hbdd, houter⟩ := graph_outer_zero hB hf
  exact ⟨hbdd, le_antisymm (Jordan_inner_le_outer hbdd)
    (houter ▸ Jordan_inner_measure_nonneg _)⟩

/-- Exercise 1.1.7 (i) (Regions under graphs are Jordan measurable) -/
lemma JordanMeasurable.measure_of_graph {d:ℕ} {B:Box d} (hB: IsClosed B.toSet)
  {f: EuclideanSpace' d → ℝ} (hf: ContinuousOn f B.toSet) :
  (JordanMeasurable.graph hB hf).measure = 0 := by
  -- [Exercise solution]
  rw [JordanMeasurable.eq_outer]
  exact (graph_outer_zero hB hf).2

/-- Exercise 1.1.7 (i) (Regions under graphs are Jordan measurable) -/
lemma JordanMeasurable.undergraph {d:ℕ} {B:Box d} (hB: IsClosed B.toSet)
  {f: EuclideanSpace' d → ℝ} (hf: ContinuousOn f B.toSet) :
  JordanMeasurable
    { p | ∃ x ∈ B.toSet, ∃ t:ℝ, EuclideanSpace'.prod_equiv d 1 p = ⟨ x, t ⟩ ∧ 0 ≤ t ∧ t ≤ f x } := by
  -- [Exercise solution]
  set U : Set (EuclideanSpace' (d + 1)) :=
    { p | ∃ x ∈ B.toSet, ∃ t:ℝ, EuclideanSpace'.prod_equiv d 1 p = ⟨ x, t ⟩ ∧ 0 ≤ t ∧ t ≤ f x }
  have hB_cpt : IsCompact B.toSet :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hB, (IsElementary.box B).isBounded⟩
  have hf_bdd : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x ∈ B.toSet, |f x| ≤ M₂ := by
    rcases B.toSet.eq_empty_or_nonempty with h_emp | h_ne
    · exact ⟨0, le_refl 0, fun x hx ↦ by rw [h_emp] at hx; exact hx.elim⟩
    · obtain ⟨M₂, hM₂⟩ := (hB_cpt.image_of_continuousOn hf).isBounded.subset_closedBall 0
      refine ⟨max M₂ 0, le_max_right _ _, fun x hx ↦ ?_⟩
      have := hM₂ ⟨x, hx, rfl⟩
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      exact this.trans (le_max_left _ _)
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := hf_bdd
  have hU_bdd : Bornology.IsBounded U := by
    have hbox : IsElementary (B.prod (⟨fun _ ↦ BoundedInterval.Icc 0 M₂⟩ : Box 1)).toSet :=
      IsElementary.box _
    apply hbox.isBounded.subset
    rintro p ⟨x, hxB, t, hpx, ht0, htf⟩
    rw [← Box.prod_toSet]
    refine ⟨⟨x, Real.equiv_EuclideanSpace' t⟩, ⟨hxB, ?_⟩,
      (EuclideanSpace'.prod_equiv d 1).symm_apply_eq.mpr hpx.symm⟩
    intro _
    exact ⟨ht0, htf.trans ((le_abs_self (f x)).trans (hM₂ x hxB))⟩
  have h12 := (JordanMeasurable.equiv hU_bdd).out 1 2
  rw [h12]
  intro ε hε
  rcases B.toSet.eq_empty_or_nonempty with h_emp | h_ne
  · have hU_emp : U = ∅ := by ext p; simp [U, h_emp]
    rw [hU_emp]
    exact ⟨∅, ∅, IsElementary.empty _, IsElementary.empty _, Set.Subset.rfl, Set.Subset.rfl, by simp [hε.le]⟩
  · have hle : ∀ i, (B.side i).a ≤ (B.side i).b :=
      fun i ↦ (B.side i).nonempty_implies_le (B.side_nonempty_of_nonempty h_ne i)
    by_cases hV0 : |B|ᵥ = 0
    · let B_prod : Box (d + 1) := B.prod (⟨fun _ ↦ BoundedInterval.Icc 0 M₂⟩ : Box 1)
      have hU_sub : U ⊆ B_prod.toSet := by
        rintro p ⟨x, hxB, t, hpx, ht0, htf⟩
        dsimp only [B_prod]
        rw [← Box.prod_toSet]
        refine ⟨⟨x, Real.equiv_EuclideanSpace' t⟩, ⟨hxB, ?_⟩,
          (EuclideanSpace'.prod_equiv d 1).symm_apply_eq.mpr hpx.symm⟩
        intro _
        exact ⟨ht0, htf.trans ((le_abs_self (f x)).trans (hM₂ x hxB))⟩
      have h_vol0 : (IsElementary.box B_prod).measure = 0 := by
        rw [IsElementary.measure_of_box, Box.volume_prod, hV0, zero_mul]
      refine ⟨∅, B_prod.toSet, IsElementary.empty _, IsElementary.box B_prod, Set.empty_subset _, hU_sub, ?_⟩
      have heq := IsElementary.measure_eq_of_set_eq
        ((IsElementary.box B_prod).sdiff (IsElementary.empty _))
        (IsElementary.box B_prod) (by simp)
      rw [heq, h_vol0]
      exact hε.le
    · have hV_pos : 0 < |B|ᵥ := lt_of_le_of_ne (by
        simp only [Box.volume]; exact Finset.prod_nonneg fun i _ ↦ BoundedInterval.length_nonneg _) (Ne.symm hV0)
      have hlt : ∀ i, (B.side i).a < (B.side i).b := by
        intro i
        by_contra h_nlt
        have heq : (B.side i).a = (B.side i).b := le_antisymm (hle i) (not_lt.mp h_nlt)
        have hlen0 : |(B.side i)|ₗ = 0 := by simp [BoundedInterval.length, heq]
        have : |B|ᵥ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hlen0
        exact hV0 this
      have hB_eq_Icc := Box.closed_eq_Icc hB h_ne
      set δ : ℝ := ε / (2 * (|B|ᵥ + 1))
      have hδ_pos : 0 < δ := by positivity
      have huc := hB_cpt.uniformContinuousOn_of_continuous hf
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨η, hη_pos, hη⟩ := huc δ hδ_pos
      set diam : ℝ := Real.sqrt (∑ i : Fin d, ((B.side i).b - (B.side i).a)^2)
      obtain ⟨N, hN_gt⟩ := exists_nat_gt (diam / η)
      set N' : ℕ := max N 1
      have hN'_pos : 0 < N' := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
      have hN'_real : (0 : ℝ) < N' := Nat.cast_pos.mpr hN'_pos
      have hdiam_lt : diam / N' < η := by
        have : diam / η < N' := lt_of_lt_of_le hN_gt (by exact_mod_cast le_max_left N 1)
        exact (div_lt_iff₀ hN'_real).mpr ((div_lt_iff₀ hη_pos).mp this |>.trans_eq (mul_comm _ _))
      have hκ_sub : ∀ κ : Fin d → Fin N', (Box.sub_Icc B N' κ).toSet ⊆ B.toSet := by
        intro κ; rw [hB_eq_Icc]; exact Box.sub_Icc_subset_Icc B hN'_pos hle κ
      have hκ_ne : ∀ κ : Fin d → Fin N', (Box.sub_Icc B N' κ).toSet.Nonempty := by
        intro κ
        refine ⟨.toLp 2 (fun i ↦ (B.side i).a + (κ i : ℝ) * ((B.side i).b - (B.side i).a) / N'), ?_⟩
        intro i
        simp only [Box.sub_Icc, BoundedInterval.set_Icc, Set.mem_Icc]
        have hlen : 0 ≤ ((B.side i).b - (B.side i).a) / N' := div_nonneg (sub_nonneg.mpr (hle i)) hN'_real.le
        have hsplit : (B.side i).a + ((κ i : ℝ) + 1) * ((B.side i).b - (B.side i).a) / N' =
            (B.side i).a + (κ i : ℝ) * ((B.side i).b - (B.side i).a) / N' + ((B.side i).b - (B.side i).a) / N' := by ring
        exact ⟨le_refl _, by linarith⟩
      choose xκ hxκ using hκ_ne
      let L_box : (Fin d → Fin N') → Box (d + 1) := fun κ ↦
        (Box.sub_Ioo B N' κ).prod ⟨fun _ ↦ BoundedInterval.Ioo 0 (f (xκ κ) - δ)⟩
      let U_box : (Fin d → Fin N') → Box (d + 1) := fun κ ↦
        (Box.sub_Icc B N' κ).prod ⟨fun _ ↦ BoundedInterval.Icc 0 (f (xκ κ) + δ)⟩
      set A := ⋃ κ ∈ (Finset.univ : Finset (Fin d → Fin N')), (L_box κ).toSet
      set C := ⋃ κ ∈ (Finset.univ : Finset (Fin d → Fin N')), (U_box κ).toSet
      have hA_elem := IsElementary.iUnion_box (Finset.univ : Finset (Fin d → Fin N')) L_box
      have hC_elem := IsElementary.iUnion_box (Finset.univ : Finset (Fin d → Fin N')) U_box
      have hA_sub : A ⊆ U := by
        rintro p hp
        obtain ⟨κ, _, hpκ⟩ := Set.mem_iUnion₂.mp hp
        rw [← Box.prod_toSet] at hpκ
        obtain ⟨⟨x, t⟩, ⟨hx_sub, ht_sub⟩, rfl⟩ := hpκ
        have hx_icc := Box.sub_Ioo_subset_sub_Icc B N' κ hx_sub
        have hxB := hκ_sub κ hx_icc
        have ht_mem : t 0 ∈ Set.Ioo 0 (f (xκ κ) - δ) := ht_sub 0
        have hdist : dist x (xκ κ) < η :=
          lt_of_le_of_lt (Box.sub_Icc_dist_le B hN'_pos hle κ hx_icc (hxκ κ)) hdiam_lt
        have hfx := hη x hxB (xκ κ) (hκ_sub κ (hxκ κ)) hdist
        rw [Real.dist_eq, abs_lt] at hfx
        have ht_eq : Real.equiv_EuclideanSpace' (t 0) = t := by
          apply PiLp.ext; intro i; have hi : i = 0 := Fin.eq_zero i; subst hi; rfl
        refine ⟨x, hxB, t 0, ?_, ht_mem.1.le, by linarith [ht_mem.2, hfx.1]⟩
        rw [ht_eq]
        exact (EuclideanSpace'.prod_equiv d 1).apply_symm_apply ⟨x, t⟩
      have hU_sub : U ⊆ C := by
        rintro p ⟨x, hxB, t, hpx, ht0, htf⟩
        have hx_icc : ∀ i, x i ∈ Set.Icc (B.side i).a (B.side i).b := fun i ↦ (B.side i).subset_Icc _ (hxB i)
        obtain ⟨κ, hxκ_mem⟩ := Box.mem_sub_Icc_of_mem_Icc B hN'_pos hx_icc
        refine Set.mem_iUnion₂.mpr ⟨κ, Finset.mem_univ _, ?_⟩
        rw [← Box.prod_toSet]
        refine ⟨⟨x, Real.equiv_EuclideanSpace' t⟩, ⟨hxκ_mem, ?_⟩,
          (EuclideanSpace'.prod_equiv d 1).symm_apply_eq.mpr hpx.symm⟩
        intro j
        have ht_val : ((Real.equiv_EuclideanSpace' t) : EuclideanSpace' 1) j = t := rfl
        simp only [BoundedInterval.set_Icc, Set.mem_Icc, ht_val]
        have hdist : dist x (xκ κ) < η :=
          lt_of_le_of_lt (Box.sub_Icc_dist_le B hN'_pos hle κ hxκ_mem (hxκ κ)) hdiam_lt
        have hfx := hη x hxB (xκ κ) (hκ_sub κ (hxκ κ)) hdist
        rw [Real.dist_eq, abs_lt] at hfx
        exact ⟨ht0, by linarith⟩
      have hL_disj : ((Finset.univ : Finset (Fin d → Fin N')) : Set _).PairwiseDisjoint
          (fun κ ↦ (L_box κ).toSet) := by
        intro κ₁ _ κ₂ _ hne
        change Disjoint (L_box κ₁).toSet (L_box κ₂).toSet
        rw [Set.disjoint_left]
        intro p hp₁ hp₂
        rw [← Box.prod_toSet] at hp₁ hp₂
        obtain ⟨⟨x₁, t₁⟩, ⟨hx₁, _⟩, hp₁_eq⟩ := hp₁
        obtain ⟨⟨x₂, t₂⟩, ⟨hx₂, _⟩, hp₂_eq⟩ := hp₂
        have heq := (EuclideanSpace'.prod_equiv d 1).symm.injective (hp₁_eq.trans hp₂_eq.symm)
        have hx_eq : x₁ = x₂ := (Prod.ext_iff.mp heq).1
        exact Set.disjoint_left.mp (Box.sub_Ioo_pairwiseDisjoint B hN'_pos hlt
          (Set.mem_univ κ₁) (Set.mem_univ κ₂) hne) hx₁ (hx_eq ▸ hx₂)
      have hA_meas := IsElementary.measure_iUnion_box_eq Finset.univ L_box hL_disj hA_elem
      have hC_meas := IsElementary.measure_iUnion_box_le Finset.univ U_box hC_elem
      have h_diff_vol : ∀ κ : Fin d → Fin N', |U_box κ|ᵥ - |L_box κ|ᵥ ≤ (|B|ᵥ / (N' : ℝ)^d) * (2 * δ) := by
        intro κ
        have hlenL : |(⟨fun _ ↦ BoundedInterval.Ioo 0 (f (xκ κ) - δ)⟩ : Box 1)|ᵥ =
            max (f (xκ κ) - δ) 0 := by simp [Box.volume, BoundedInterval.length]
        have hlenU : |(⟨fun _ ↦ BoundedInterval.Icc 0 (f (xκ κ) + δ)⟩ : Box 1)|ᵥ =
            max (f (xκ κ) + δ) 0 := by simp [Box.volume, BoundedInterval.length]
        rw [Box.volume_prod, Box.volume_prod, Box.volume_sub_Icc B hN'_pos hle κ,
          Box.volume_sub_Ioo B hN'_pos hle κ, hlenL, hlenU]
        have hsub_len : max (f (xκ κ) + δ) 0 - max (f (xκ κ) - δ) 0 ≤ 2 * δ := by
          rcases le_total (f (xκ κ) + δ) 0 with h1 | h1
          · have h2 : f (xκ κ) - δ ≤ 0 := by linarith
            rw [max_eq_right h1, max_eq_right h2, sub_self]; positivity
          · rcases le_total (f (xκ κ) - δ) 0 with h2 | h2
            · rw [max_eq_left h1, max_eq_right h2, sub_zero]; linarith
            · rw [max_eq_left h1, max_eq_left h2]; ring_nf; linarith
        have hq_nn : 0 ≤ |B|ᵥ / (N' : ℝ)^d := by positivity
        nlinarith
      have h_sdiff : (hC_elem.sdiff hA_elem).measure = hC_elem.measure - hA_elem.measure := by
        have hdisj_AC : Disjoint A (C \ A) := disjoint_sdiff_self_right
        have heq_AC : A ∪ (C \ A) = C := Set.union_sdiff_cancel (hA_sub.trans hU_sub)
        have hadd := IsElementary.measure_of_disjUnion hA_elem (hC_elem.sdiff hA_elem) hdisj_AC
        have heq_m := IsElementary.measure_eq_of_set_eq (hA_elem.union (hC_elem.sdiff hA_elem)) hC_elem heq_AC
        linarith
      have h_sum_diff : ∑ κ ∈ (Finset.univ : Finset (Fin d → Fin N')), |U_box κ|ᵥ -
          ∑ κ ∈ (Finset.univ : Finset (Fin d → Fin N')), |L_box κ|ᵥ ≤ 2 * δ * |B|ᵥ := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ κ ∈ (Finset.univ : Finset (Fin d → Fin N')), (|U_box κ|ᵥ - |L_box κ|ᵥ)
            ≤ ∑ _ ∈ (Finset.univ : Finset (Fin d → Fin N')), ((|B|ᵥ / (N' : ℝ)^d) * (2 * δ)) :=
              Finset.sum_le_sum fun κ _ ↦ h_diff_vol κ
          _ = 2 * δ * |B|ᵥ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow]
              have hNd : (N' : ℝ)^d ≠ 0 := pow_ne_zero _ hN'_real.ne'
              field_simp
      have hδV : 2 * δ * |B|ᵥ ≤ ε := by
        have hV1 : 0 < |B|ᵥ + 1 := by linarith
        calc 2 * δ * |B|ᵥ = ε * (|B|ᵥ / (|B|ᵥ + 1)) := by dsimp [δ]; field_simp
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hV1).mpr (by linarith)) hε.le
          _ = ε := mul_one _
      exact ⟨A, C, hA_elem, hC_elem, hA_sub, hU_sub, by linarith⟩

/-- Exercise 1.1.8(i) (A triangle is Jordan measurable) -/
lemma JordanMeasurable.triangle (T: Affine.Triangle ℝ (EuclideanSpace' 2)) : JordanMeasurable T.closedInterior := by
  -- [Exercise solution]
  rw [← T.convexHull_eq_closedInterior]
  have h_bdd : Bornology.IsBounded (Set.range T.points) := (Set.finite_range T.points).isBounded
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp h_bdd
  exact JordanMeasurable_of_convex
    (Metric.isBounded_closedBall.subset (convexHull_min hR (convex_closedBall 0 R)))
    (convex_convexHull ℝ _)

/-- The 2D wedge product (signed area parallelogram factor) of two vectors. -/
abbrev EuclideanSpace'.plane_wedge (x y: EuclideanSpace' 2) := x 1 * y 0 - x 0 * y 1

/-- Exercise 1.1.8(ii) (Jordan measure of a triangle) -/
lemma JordanMeasurable.measure_triangle (T: Affine.Triangle ℝ (EuclideanSpace' 2)) : (JordanMeasurable.triangle T).measure = |(T.points 1 - T.points 0).plane_wedge (T.points 2 - T.points 0)| / 2 := by
  -- [Exercise solution]
  classical
  set p₀ := T.points 0
  set v₁ := T.points 1 - p₀
  set v₂ := T.points 2 - p₀
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![v₁ 0, v₂ 0; v₁ 1, v₂ 1]
  have hAdet_eq : A.det = - v₁.plane_wedge v₂ := by
    simp [A, Matrix.det_fin_two, EuclideanSpace'.plane_wedge]
    ring
  have hAdet_ne : A.det ≠ 0 := by
    intro h0
    have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent
    have h_rel : ∀ a b : ℝ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      let w : {x : Fin 3 // x ≠ 0} → ℝ := fun x ↦ if x.1 = 1 then a else b
      have hsum : ∑ x : {x : Fin 3 // x ≠ 0}, w x • (T.points x.1 -ᵥ p₀) = 0 := by
        have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
            {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
        rw [huniv, Finset.sum_pair (by decide)]
        simpa [w, vsub_eq_sub, v₁, v₂] using hab
      have hw0 := (Fintype.linearIndependent_iff.mp hlin) w hsum
      exact ⟨by simpa [w] using hw0 ⟨1, by decide⟩, by simpa [w] using hw0 ⟨2, by decide⟩⟩
    have hv1_ne : v₁ ≠ 0 := by
      intro hv0
      have : T.points 1 = T.points 0 := sub_eq_zero.mp hv0
      exact T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0) this
    have hrel0 : (v₂ 0) • v₁ + (-v₁ 0) • v₂ = 0 := by
      apply PiLp.ext; intro i
      fin_cases i
      · simp; ring
      · have hw : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 = 0 := by
          have := hAdet_eq; rw [h0] at this; simp [EuclideanSpace'.plane_wedge] at this; linarith
        simp; linarith
    have hrel1 : (v₂ 1) • v₁ + (-v₁ 1) • v₂ = 0 := by
      apply PiLp.ext; intro i
      fin_cases i
      · have hw : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 = 0 := by
          have := hAdet_eq; rw [h0] at this; simp [EuclideanSpace'.plane_wedge] at this; linarith
        simp; linarith
      · simp; ring
    obtain ⟨_, h10⟩ := h_rel _ _ hrel0
    obtain ⟨_, h11⟩ := h_rel _ _ hrel1
    apply hv1_ne
    apply PiLp.ext; intro i; fin_cases i
    · exact neg_eq_zero.mp h10
    · exact neg_eq_zero.mp h11
  let S₀ : Set (EuclideanSpace' 2) := { x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 }
  have hS₀_bdd : Bornology.IsBounded S₀ := by
    refine (IsElementary.box (⟨fun _ ↦ BoundedInterval.Icc (0 : ℝ) 1⟩ : Box 2)).isBounded.subset ?_
    intro x ⟨hx0, hx1, hx01⟩ i
    fin_cases i <;> exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  have hS₀_conv : Convex ℝ S₀ := by
    intro x ⟨hx0, hx1, hx01⟩ y ⟨hy0, hy1, hy01⟩ a b ha hb hab
    exact ⟨by simp; nlinarith, by simp; nlinarith, by simp; nlinarith⟩
  have hS₀_jm : JordanMeasurable S₀ := JordanMeasurable_of_convex hS₀_bdd hS₀_conv
  have hS₀_meas : hS₀_jm.measure = 1 / 2 := by
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := -1
    have hM₁_det : M₁.det ≠ 0 := by simp [M₁, Matrix.det_fin_two]
    set S₁ := ((matEquiv M₁ hM₁_det) '' S₀) + {.toLp 2 (fun _ ↦ (1 : ℝ))}
    have hS₁_mem : ∀ y : EuclideanSpace' 2,
        y ∈ S₁ ↔ y 0 ≤ 1 ∧ y 1 ≤ 1 ∧ 1 ≤ y 0 + y 1 := by
      intro y
      constructor
      · rintro ⟨_, ⟨x, ⟨hx0, hx1, hx01⟩, rfl⟩, _, rfl, rfl⟩
        have hadd : ∀ i, (matEquiv M₁ hM₁_det x + .toLp 2 (fun _ ↦ (1 : ℝ))) i = -x i + 1 := by
          intro i; simp [matEquiv, M₁]
        simp only [hadd]
        exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨hy0, hy1, hy01⟩
        let x : EuclideanSpace' 2 := .toLp 2 ![1 - y 0, 1 - y 1]
        have hxS : x ∈ S₀ := ⟨by simp [x]; linarith, by simp [x]; linarith, by simp [x]; linarith⟩
        refine ⟨matEquiv M₁ hM₁_det x, ⟨x, hxS, rfl⟩, .toLp 2 (fun _ ↦ (1 : ℝ)), rfl, ?_⟩
        apply PiLp.ext; intro i; fin_cases i <;> simp [matEquiv, M₁, x]
    have hS₁_jm : JordanMeasurable S₁ := (linear_aux (matEquiv M₁ hM₁_det) hS₀_jm).translate _
    have hS₁_meas : hS₁_jm.measure = hS₀_jm.measure := by
      have hm1 : (linear_aux (matEquiv M₁ hM₁_det) hS₀_jm).measure = hS₀_jm.measure := by
        have hsp := (measure_linear_aux (matEquiv M₁ hM₁_det)).choose_spec.2 S₀ hS₀_jm
        rw [measure_linear_mat_aux M₁ hM₁_det] at hsp
        have hdet1 : |M₁.det| = 1 := by simp [M₁, Matrix.det_fin_two]
        rw [hsp, hdet1, one_mul]
      have ht1 := JordanMeasurable.measure_of_translate (linear_aux (matEquiv M₁ hM₁_det) hS₀_jm)
        (.toLp 2 (fun _ ↦ (1 : ℝ)))
      have ht2 := JordanMeasurable.measure_of_translate hS₁_jm (-.toLp 2 (fun _ ↦ (1 : ℝ)))
      have hback : S₁ + {-.toLp 2 (fun _ ↦ (1 : ℝ))} = (matEquiv M₁ hM₁_det) '' S₀ := by
        ext z; simp [S₁]
      have ht2' : (linear_aux (matEquiv M₁ hM₁_det) hS₀_jm).measure ≤ hS₁_jm.measure := by
        rw [JordanMeasurable.eq_outer (hS₁_jm.translate (-.toLp 2 (fun _ ↦ (1 : ℝ)))),
          JordanMeasurable.eq_outer hS₁_jm] at ht2
        rw [JordanMeasurable.eq_outer (linear_aux (matEquiv M₁ hM₁_det) hS₀_jm),
          JordanMeasurable.eq_outer hS₁_jm, ← hback]
        exact ht2
      linarith
    let B₀ : Box 2 := ⟨fun _ ↦ BoundedInterval.Icc 0 1⟩
    have hB₀_elem := IsElementary.box B₀
    have hB₀_jm := hB₀_elem.jordanMeasurable
    have hB₀_meas : hB₀_jm.measure = 1 := by
      rw [JordanMeasurable.mes_of_elementary hB₀_elem, IsElementary.measure_of_box]
      simp [B₀, Box.volume, BoundedInterval.length]
    have h_union_eq : S₀ ∪ S₁ = B₀.toSet := by
      ext y
      simp only [Set.mem_union, hS₁_mem]
      constructor
      · rintro (⟨h0, h1, h01⟩ | ⟨h0, h1, h01⟩) <;> intro i <;> fin_cases i <;>
          exact ⟨by dsimp; linarith, by dsimp; linarith⟩
      · intro hy
        have hy0 := hy 0; have hy1 := hy 1
        simp only [B₀, BoundedInterval.set_Icc, Set.mem_Icc] at hy0 hy1
        rcases le_total (y 0 + y 1) 1 with hle | hge
        · exact Or.inl ⟨hy0.1, hy1.1, hle⟩
        · exact Or.inr ⟨hy0.2, hy1.2, hge⟩
    let B₁ : Box 1 := ⟨fun _ ↦ BoundedInterval.Icc 0 1⟩
    have hB₁_cl : IsClosed B₁.toSet := Box.isClosed_Icc B₁
    let f : EuclideanSpace' 1 → ℝ := fun t ↦ 1 - t 0
    have hf_cont : ContinuousOn f B₁.toSet := (continuous_const.sub (PiLp.continuous_apply 2 _ 0)).continuousOn
    have hG_jm := JordanMeasurable.graph hB₁_cl hf_cont
    have hG_meas := JordanMeasurable.measure_of_graph hB₁_cl hf_cont
    have h_inter_sub : S₀ ∩ S₁ ⊆ { p | ∃ x ∈ B₁.toSet, EuclideanSpace'.prod_equiv 1 1 p = ⟨x, f x⟩ } := by
      rintro y ⟨⟨hy0, hy1, hy01⟩, hyS₁⟩
      obtain ⟨hy0', hy1', hy01'⟩ := (hS₁_mem y).mp hyS₁
      refine ⟨.toLp 2 (fun _ ↦ y 0), fun _ ↦ ⟨hy0, hy0'⟩, ?_⟩
      apply Prod.ext
      · apply PiLp.ext; intro i; fin_cases i; simp [EuclideanSpace'.prod_equiv]
      · apply PiLp.ext; intro i; fin_cases i
        have : y 1 = 1 - y 0 := by linarith
        simpa [EuclideanSpace'.prod_equiv, f] using this
    have h_inter_bdd : Bornology.IsBounded (S₀ ∩ S₁) :=
      hS₀_bdd.subset Set.inter_subset_left
    have h_inter_outer : Jordan_outer_measure (S₀ ∩ S₁) = 0 := by
      apply le_antisymm _ (Jordan_outer_measure_nonneg _)
      calc Jordan_outer_measure (S₀ ∩ S₁)
          ≤ Jordan_outer_measure { p | ∃ x ∈ B₁.toSet, EuclideanSpace'.prod_equiv 1 1 p = ⟨x, f x⟩ } :=
            Jordan_outer_mono h_inter_sub hG_jm.1
        _ = hG_jm.measure := (JordanMeasurable.eq_outer hG_jm).symm
        _ = 0 := hG_meas
    have h_inter_jm : JordanMeasurable (S₀ ∩ S₁) :=
      ⟨h_inter_bdd, le_antisymm (Jordan_inner_le_outer h_inter_bdd)
        (h_inter_outer ▸ Jordan_inner_measure_nonneg _)⟩
    have h_inter_meas : h_inter_jm.measure = 0 := by
      rw [JordanMeasurable.eq_outer, h_inter_outer]
    have h_sdiff_jm := hS₀_jm.sdiff h_inter_jm
    have h1 : hS₀_jm.measure = h_sdiff_jm.measure + h_inter_jm.measure := by
      have h_eq : hS₀_jm.measure = (h_sdiff_jm.union h_inter_jm).measure := by
        rw [JordanMeasurable.eq_outer, JordanMeasurable.eq_outer,
          Set.diff_union_of_subset Set.inter_subset_left]
      rw [h_eq, JordanMeasurable.mes_of_disjUnion _ _ disjoint_sdiff_self_left]
    have h2 : hB₀_jm.measure = h_sdiff_jm.measure + hS₁_jm.measure := by
      have h_eq : hB₀_jm.measure = (h_sdiff_jm.union hS₁_jm).measure := by
        rw [JordanMeasurable.eq_outer, JordanMeasurable.eq_outer, ← h_union_eq]
        congr 1
        ext z; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
      have h_disj : Disjoint (S₀ \ (S₀ ∩ S₁)) S₁ := by
        rw [Set.disjoint_left]; intro z hz1 hz2; exact hz1.2 ⟨hz1.1, hz2⟩
      rw [h_eq, JordanMeasurable.mes_of_disjUnion _ _ h_disj]
    linarith
  have himg_tri : T.closedInterior = ((matEquiv A hAdet_ne) '' S₀) + {p₀} := by
    ext p
    simp only [Set.mem_add, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · intro hp
      obtain ⟨w, hw1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype <|
        Set.mem_of_mem_of_subset hp T.closedInterior_subset_affineSpan
      rw [Affine.Simplex.affineCombination_mem_closedInterior_iff hw1] at hp
      have hw0 : 0 ≤ w 0 := (hp 0).1
      have hw1' : 0 ≤ w 1 := (hp 1).1
      have hw2 : 0 ≤ w 2 := (hp 2).1
      have hsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hw1
      let x : EuclideanSpace' 2 := .toLp 2 ![w 1, w 2]
      have hxS : x ∈ S₀ := ⟨hw1', hw2, by dsimp [x]; linarith⟩
      refine ⟨matEquiv A hAdet_ne x, ⟨x, hxS, rfl⟩, p₀, rfl, ?_⟩
      have h_comb : Finset.univ.affineCombination ℝ T.points w =
          p₀ + w 1 • v₁ + w 2 • v₂ := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Fin.sum_univ_three]
        have hw0_eq : w 0 = 1 - w 1 - w 2 := by linarith
        simp only [p₀, v₁, v₂]
        rw [hw0_eq]
        module
      rw [h_comb]
      apply PiLp.ext; intro i; fin_cases i <;>
        simp [matEquiv, A, x, Matrix.toLin'_apply] <;> ring
    · rintro ⟨_, ⟨x, ⟨hx0, hx1, hx01⟩, rfl⟩, _, rfl, rfl⟩
      rw [← T.convexHull_eq_closedInterior]
      let w : Fin 3 → ℝ := ![1 - x 0 - x 1, x 0, x 1]
      have hw1 : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
      have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun i _ ↦ by
        fin_cases i <;> simp [w] <;> linarith
      have hcomb : Finset.univ.affineCombination ℝ T.points w = matEquiv A hAdet_ne x + p₀ := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
        have h_base : ∑ i : Fin 3, w i • T.points i = p₀ + x 0 • v₁ + x 1 • v₂ := by
          rw [Fin.sum_univ_three]
          simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            p₀, v₁, v₂]
          module
        rw [h_base]
        have hmul : ∀ k : Fin 2, (Matrix.mulVec A x.ofLp) k = ∑ j : Fin 2, A k j * x j :=
          fun _ ↦ rfl
        apply PiLp.ext; intro i
        fin_cases i <;>
          (change p₀ _ + x 0 * v₁ _ + x 1 * v₂ _ = (Matrix.mulVec A x.ofLp) _ + p₀ _
           rw [hmul, Fin.sum_univ_two]
           simp [A]
           ring)
      rw [← hcomb]
      exact affineCombination_mem_convexHull hw_nn hw1
  have himg_jm := (linear_aux (matEquiv A hAdet_ne) hS₀_jm).translate p₀
  have hm_tri : (JordanMeasurable.triangle T).measure = himg_jm.measure := by
    rw [JordanMeasurable.eq_outer, himg_tri, ← JordanMeasurable.eq_outer himg_jm]
  have hm_trans : himg_jm.measure = (linear_aux (matEquiv A hAdet_ne) hS₀_jm).measure := by
    have h1 := JordanMeasurable.measure_of_translate (linear_aux (matEquiv A hAdet_ne) hS₀_jm) p₀
    have h2 := JordanMeasurable.measure_of_translate himg_jm (-p₀)
    have hback : ((matEquiv A hAdet_ne '' S₀) + {p₀}) + {-p₀} = matEquiv A hAdet_ne '' S₀ := by
      ext z; simp
    have h2' : (linear_aux (matEquiv A hAdet_ne) hS₀_jm).measure ≤ himg_jm.measure := by
      rw [JordanMeasurable.eq_outer (himg_jm.translate (-p₀)), JordanMeasurable.eq_outer himg_jm,
        hback] at h2
      rw [JordanMeasurable.eq_outer (linear_aux (matEquiv A hAdet_ne) hS₀_jm),
        JordanMeasurable.eq_outer himg_jm]
      exact h2
    linarith
  have hm_lin : (linear_aux (matEquiv A hAdet_ne) hS₀_jm).measure = |A.det| * hS₀_jm.measure := by
    have hsp := (measure_linear_aux (matEquiv A hAdet_ne)).choose_spec.2 S₀ hS₀_jm
    rwa [measure_linear_mat_aux A hAdet_ne] at hsp
  rw [hm_tri, hm_trans, hm_lin, hS₀_meas, hAdet_eq, abs_neg]
  ring

/-- Exercise 1.1.9  A polytope is the convex hull of a finite set of vertices. -/
abbrev IsPolytope {d:ℕ} (P: Set (EuclideanSpace' d)) : Prop :=
  ∃ (V: Finset (EuclideanSpace' d)), P = convexHull ℝ (V : Set _)

/-- Exercise 1.1.9: Every polytope is Jordan measurable. -/
lemma JordanMeasurable.polytope {d:ℕ} {P: Set (EuclideanSpace' d)} (hP: IsPolytope P) : JordanMeasurable P := by
  -- [Exercise solution]
  obtain ⟨V, rfl⟩ := hP
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp V.finite_toSet.isBounded
  exact JordanMeasurable_of_convex
    (Metric.isBounded_closedBall.subset (convexHull_min hR (convex_closedBall 0 R)))
    (convex_convexHull ℝ _)

/-- Exercise 1.1.10 (1) -/
-- An open ball is Jordan measurable.
lemma JordanMeasurable.ball {d:ℕ} (x₀: EuclideanSpace' d) {r: ℝ} (hr: 0 < r) : JordanMeasurable (Metric.ball x₀ r) := by
  -- [Exercise solution]
  exact JordanMeasurable_of_convex Metric.isBounded_ball (convex_ball x₀ r)

/-- Exercise 1.1.10 (1) -/
-- A closed ball is Jordan measurable.
lemma JordanMeasurable.closedBall {d:ℕ} (x₀: EuclideanSpace' d) {r: ℝ} (hr: 0 < r) : JordanMeasurable (Metric.closedBall x₀ r) := by
  -- [Exercise solution]
  exact JordanMeasurable_of_convex Metric.isBounded_closedBall (convex_closedBall x₀ r)


/-- Exercise 1.1.10 (1) -/
-- The Jordan measure of a ball is proportional to r^d with a dimension-dependent constant.
lemma JordanMeasurable.measure_ball (d:ℕ) : ∃ c, ∀ (x₀: EuclideanSpace' d) (r: ℝ) (hr: 0 < r), (ball x₀ hr).measure = c * r^d := by
  -- [Exercise solution]
  refine ⟨(ball (0 : EuclideanSpace' d) one_pos).measure, fun x₀ r hr ↦ ?_⟩
  have htrans : (ball x₀ hr).measure = (ball (0 : EuclideanSpace' d) hr).measure := by
    have heq : Metric.ball x₀ r = Metric.ball (0 : EuclideanSpace' d) r + {x₀} := by
      ext y; simp only [Metric.mem_ball, dist_eq_norm, Set.mem_add, Set.mem_singleton_iff]
      constructor
      · intro hy; exact ⟨y - x₀, by simpa using hy, x₀, rfl, sub_add_cancel y x₀⟩
      · rintro ⟨z, hz, _, rfl, rfl⟩; simpa using hz
    have hback : Metric.ball (0 : EuclideanSpace' d) r = Metric.ball x₀ r + {-x₀} := by
      rw [heq]; ext y; simp
    have ht1 : (ball x₀ hr).measure ≤ (ball (0 : EuclideanSpace' d) hr).measure := by
      have hle := JordanMeasurable.measure_of_translate (ball (0 : EuclideanSpace' d) hr) x₀
      rw [JordanMeasurable.eq_outer ((ball (0 : EuclideanSpace' d) hr).translate x₀),
        JordanMeasurable.eq_outer (ball (0 : EuclideanSpace' d) hr), ← heq] at hle
      rw [JordanMeasurable.eq_outer (ball x₀ hr),
        JordanMeasurable.eq_outer (ball (0 : EuclideanSpace' d) hr)]
      exact hle
    have ht2 : (ball (0 : EuclideanSpace' d) hr).measure ≤ (ball x₀ hr).measure := by
      have hle := JordanMeasurable.measure_of_translate (ball x₀ hr) (-x₀)
      rw [JordanMeasurable.eq_outer ((ball x₀ hr).translate (-x₀)),
        JordanMeasurable.eq_outer (ball x₀ hr), ← hback] at hle
      rw [JordanMeasurable.eq_outer (ball (0 : EuclideanSpace' d) hr),
        JordanMeasurable.eq_outer (ball x₀ hr)]
      exact hle
    exact le_antisymm ht1 ht2
  let S : Matrix (Fin d) (Fin d) ℝ := r • 1
  have hS_det_eq : S.det = r ^ d := by
    simp [S, Matrix.det_smul, Fintype.card_fin]
  have hS_det : S.det ≠ 0 := by rw [hS_det_eq]; exact pow_ne_zero _ hr.ne'
  have himg : Metric.ball (0 : EuclideanSpace' d) r =
      (matEquiv S hS_det) '' Metric.ball (0 : EuclideanSpace' d) 1 := by
    have hmap : ∀ x : EuclideanSpace' d, matEquiv S hS_det x = r • x := fun x ↦ by
      apply PiLp.ext; intro i
      simp [matEquiv, S, Matrix.toLin'_apply]
    ext y
    simp only [Metric.mem_ball, dist_zero_right, Set.mem_image, hmap]
    constructor
    · intro hy
      refine ⟨r⁻¹ • y, ?_, smul_inv_smul₀ hr.ne' y⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr]
      simpa using hy
    · rintro ⟨x, hx, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
  have hlin : (ball (0 : EuclideanSpace' d) hr).measure =
      r ^ d * (ball (0 : EuclideanSpace' d) one_pos).measure := by
    have hsp := (measure_linear_aux (matEquiv S hS_det)).choose_spec.2
      (Metric.ball (0 : EuclideanSpace' d) 1) (ball (0 : EuclideanSpace' d) one_pos)
    rw [measure_linear_mat_aux S hS_det, hS_det_eq, abs_of_pos (pow_pos hr d)] at hsp
    have hm_eq : (ball (0 : EuclideanSpace' d) hr).measure =
        (linear_aux (matEquiv S hS_det) (ball (0 : EuclideanSpace' d) one_pos)).measure := by
      rw [JordanMeasurable.eq_outer, JordanMeasurable.eq_outer, himg]
    linarith
  rw [htrans, hlin, mul_comm]

/-- The Jordan measure of a closed ball equals that of the open ball. -/
lemma JordanMeasurable.measure_closedBall {d:ℕ} (x₀: EuclideanSpace' d) {r: ℝ} (hr: 0 < r): (closedBall x₀ hr).measure = (ball x₀ hr).measure := by
  -- [Exercise solution]
  rw [JordanMeasurable.eq_outer (closedBall x₀ hr), JordanMeasurable.eq_outer (ball x₀ hr),
    ← closure_ball x₀ hr.ne']
  exact outer_measure_of_closure_aux Metric.isBounded_ball

/-- Exercise 1.1.10 (2) -/
-- The ball measure constant is bounded above by 2^d.
lemma JordanMeasurable.measure_ball_le (d:ℕ) : (measure_ball d).choose ≤ 2^d := by
  -- [Exercise solution]
  have hc : (ball (0 : EuclideanSpace' d) one_pos).measure = (measure_ball d).choose := by
    have h := (measure_ball d).choose_spec 0 1 one_pos
    simpa using h
  rw [← hc]
  let B : Box d := ⟨fun _ ↦ BoundedInterval.Icc (-1) 1⟩
  have hB_elem : IsElementary B.toSet := IsElementary.box B
  have hsub : Metric.ball (0 : EuclideanSpace' d) 1 ⊆ B.toSet := by
    intro x hx i
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hxi : |x i| < 1 := (EuclideanSpace'.coord_le_norm x i).trans_lt hx
    rw [abs_lt] at hxi
    exact ⟨hxi.1.le, hxi.2.le⟩
  have hle := JordanMeasurable.mono (ball 0 one_pos) hB_elem.jordanMeasurable hsub
  rw [JordanMeasurable.mes_of_elementary hB_elem, IsElementary.measure_of_box] at hle
  have hvol : |B|ᵥ = (2 : ℝ) ^ d := by
    simp only [B, Box.volume, BoundedInterval.length]
    rw [show (1 : ℝ) - (-1) = 2 by norm_num, max_eq_left (by norm_num),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  linarith

/-- Exercise 1.1.10 (2) -/
-- The ball measure constant is bounded below by 2^d / d!.
lemma JordanMeasurable.le_measure_ball (d:ℕ) : 2^d/d.factorial ≤ (measure_ball d).choose := by
  -- [Exercise solution]
  classical
  have hc : (closedBall (0 : EuclideanSpace' d) one_pos).measure = (measure_ball d).choose := by
    rw [measure_closedBall 0 one_pos]
    have h := (measure_ball d).choose_spec 0 1 one_pos
    simpa using h
  rw [← hc]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have heq : Metric.closedBall (0 : EuclideanSpace' 0) 1 = (Box.unit_cube 0).toSet := by
      ext x; simp only [Metric.mem_closedBall, dist_zero_right, EuclideanSpace'.norm_eq,
        Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero, zero_le_one, true_iff]
      intro i; exact i.elim0
    have hcube_elem : IsElementary (Box.unit_cube 0).toSet := IsElementary.box _
    have hcube_meas : hcube_elem.jordanMeasurable.measure = 1 := by
      rw [JordanMeasurable.mes_of_elementary hcube_elem, IsElementary.measure_of_box]
      simp [Box.volume]
    have hm_eq : (closedBall (0 : EuclideanSpace' 0) one_pos).measure = 1 := by
      rw [JordanMeasurable.eq_outer, heq, ← JordanMeasurable.eq_outer hcube_elem.jordanMeasurable,
        hcube_meas]
    rw [hm_eq]
    norm_num
  · -- Step 1: Ordered simplex `S₁` in the unit cube `[0, 1]^d`
    let B₀ : Box d := ⟨fun _ ↦ BoundedInterval.Icc 0 1⟩
    have hB₀_elem : IsElementary B₀.toSet := IsElementary.box B₀
    have hB₀_meas : hB₀_elem.jordanMeasurable.measure = 1 := by
      rw [JordanMeasurable.mes_of_elementary hB₀_elem, IsElementary.measure_of_box]
      simp [B₀, Box.volume, BoundedInterval.length]
    let S₁ : Set (EuclideanSpace' d) := { x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ Monotone x }
    have hS₁_bdd : Bornology.IsBounded S₁ :=
      hB₀_elem.isBounded.subset fun x hx i ↦ hx.1 i
    have hS₁_conv : Convex ℝ S₁ := by
      intro x hx y hy a b ha hb hab
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · constructor
        · change 0 ≤ a * x i + b * y i
          nlinarith [(hx.1 i).1, (hy.1 i).1]
        · change a * x i + b * y i ≤ 1
          nlinarith [(hx.1 i).2, (hy.1 i).2]
      · change a * x i + b * y i ≤ a * x j + b * y j
        exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 hij) ha)
          (mul_le_mul_of_nonneg_left (hy.2 hij) hb)
    have hS₁_jm : JordanMeasurable S₁ := JordanMeasurable_of_convex hS₁_bdd hS₁_conv
    -- Step 2: Permutations of `S₁` cover `[0, 1]^d`, giving `1 / d! ≤ S₁.measure`
    let T_perm : Equiv.Perm (Fin d) → EuclideanSpace' d ≃ₗ[ℝ] EuclideanSpace' d := fun π ↦
      { toFun := fun x ↦ .toLp 2 (fun i ↦ x (π i))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun x ↦ .toLp 2 (fun i ↦ x (π.symm i))
        left_inv := fun x ↦ by apply PiLp.ext; intro i; simp
        right_inv := fun x ↦ by apply PiLp.ext; intro i; simp }
    have hT_perm_apply : ∀ (π : Equiv.Perm (Fin d)) (x : EuclideanSpace' d) (i : Fin d),
        (T_perm π x) i = x (π i) := fun _ _ _ ↦ rfl
    have h_sort : ∀ y : Fin d → ℝ, ∃ σ : Equiv.Perm (Fin d), Monotone (y ∘ σ) := by
      intro y
      let invCount : Equiv.Perm (Fin d) → ℕ := fun σ ↦
        (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2 ∧ y (σ p.2) < y (σ p.1))).card
      obtain ⟨σ, _, hσ_min⟩ := Finset.exists_min_image Finset.univ invCount ⟨1, Finset.mem_univ _⟩
      refine ⟨σ, ?_⟩
      have hadj : ∀ k : ℕ, (hk : k + 1 < d) →
          y (σ ⟨k, Nat.lt_of_succ_lt hk⟩) ≤ y (σ ⟨k + 1, hk⟩) := by
        intro k hk
        by_contra hlt
        rw [not_le] at hlt
        let a : Fin d := ⟨k, Nat.lt_of_succ_lt hk⟩
        let b : Fin d := ⟨k + 1, hk⟩
        have hab : a < b := Nat.lt_succ_self k
        let τ := Equiv.swap a b
        let σ' := σ * τ
        let S := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2 ∧ y (σ p.2) < y (σ p.1))
        let S' := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2 ∧ y (σ' p.2) < y (σ' p.1))
        let f : Fin d × Fin d → Fin d × Fin d := fun p ↦ (τ p.1, τ p.2)
        have hf_inj : Function.Injective f := fun p₁ p₂ h ↦ by
          refine Prod.ext (τ.injective ?_) (τ.injective ?_)
          · simpa [f] using congrArg Prod.fst h
          · simpa [f] using congrArg Prod.snd h
        have hf_map : ∀ p ∈ S', f p ∈ S \ {(a, b)} := by
          intro ⟨p₁, p₂⟩ hp
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hp_ne : (p₁, p₂) ≠ (a, b) := by
            intro h
            have h1 : p₁ = a := congrArg Prod.fst h
            have h2 : p₂ = b := congrArg Prod.snd h
            subst h1 h2
            have hval : σ' a = σ b ∧ σ' b = σ a := by
              simp [σ', τ, Equiv.Perm.mul_apply]
            rw [hval.1, hval.2] at hp
            linarith
          have hfp_lt : τ p₁ < τ p₂ := by
            by_cases hp1a : p₁ = a
            · subst hp1a
              have hp2b : p₂ ≠ b := fun h ↦ hp_ne (Prod.ext rfl h)
              have hlt' : b < p₂ := by
                change k + 1 < (p₂ : ℕ)
                have : k < (p₂ : ℕ) := hp.1
                have : (p₂ : ℕ) ≠ k + 1 := fun heq ↦ hp2b (Fin.ext heq)
                omega
              simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (hab.trans hlt')) hp2b]
              exact hlt'
            · by_cases hp1b : p₁ = b
              · subst hp1b
                have hlt1 : a < p₂ := hab.trans hp.1
                have hp2a : p₂ ≠ a := ne_of_gt hlt1
                have hp2b : p₂ ≠ b := ne_of_gt hp.1
                simp only [τ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp2a hp2b]
                exact hlt1
              · by_cases hp2a : p₂ = a
                · subst hp2a
                  have hlt1 : p₁ < b := hp.1.trans hab
                  simp only [τ, Equiv.swap_apply_of_ne_of_ne hp1a hp1b, Equiv.swap_apply_left]
                  exact hlt1
                · by_cases hp2b : p₂ = b
                  · subst hp2b
                    have hlt1 : p₁ < a := by
                      change (p₁ : ℕ) < k
                      have : (p₁ : ℕ) < k + 1 := hp.1
                      have : (p₁ : ℕ) ≠ k := fun heq ↦ hp1a (Fin.ext heq)
                      omega
                    simp only [τ, Equiv.swap_apply_of_ne_of_ne hp1a hp1b, Equiv.swap_apply_right]
                    exact hlt1
                  · simp only [τ, Equiv.swap_apply_of_ne_of_ne hp1a hp1b,
                      Equiv.swap_apply_of_ne_of_ne hp2a hp2b]
                    exact hp.1
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfp_lt, ?_⟩, ?_⟩
          · simpa [f, σ', Equiv.Perm.mul_apply] using hp.2
          · intro h
            simp only [Finset.mem_singleton, f, Prod.mk.injEq] at h
            apply hp_ne
            have h1' : p₁ = b := τ.injective (by simpa [τ] using h.1)
            have h2' : p₂ = a := τ.injective (by simpa [τ] using h.2)
            exact absurd (hab.trans (h1' ▸ h2' ▸ hp.1)) (lt_irrefl a)
        have hlt_card : S'.card < S.card := by
          have hsub : S'.image f ⊆ S \ {(a, b)} := by
            rintro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            exact hf_map p hp
          have hab_mem : (a, b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hlt⟩
          calc S'.card = (S'.image f).card := (Finset.card_image_of_injective S' hf_inj).symm
            _ ≤ (S \ {(a, b)}).card := Finset.card_le_card hsub
            _ < S.card := by rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hab_mem),
                Finset.card_singleton]; exact Nat.sub_lt (Finset.card_pos.mpr ⟨_, hab_mem⟩) Nat.one_pos
        exact absurd (hσ_min σ' (Finset.mem_univ _)) (not_le.mpr hlt_card)
      have h_step : ∀ i j : ℕ, (hi : i < d) → (hj : j < d) → i ≤ j →
          y (σ ⟨i, hi⟩) ≤ y (σ ⟨j, hj⟩) := by
        intro i j hi hj hij
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
        induction m with
        | zero => simp
        | succ m ih =>
          have hm1 : i + m < d := by omega
          exact (ih hm1 (Nat.le_add_right i m)).trans (hadj (i + m) hj)
      intro i j hij
      exact h_step i.1 j.1 i.isLt j.isLt hij
    have hB₀_cov : B₀.toSet ⊆ ⋃ π : Equiv.Perm (Fin d), T_perm π '' S₁ := by
      intro y hy
      obtain ⟨σ, hσ⟩ := h_sort y.ofLp
      let x : EuclideanSpace' d := .toLp 2 (y.ofLp ∘ σ)
      have hxS₁ : x ∈ S₁ := ⟨fun i ↦ hy (σ i), hσ⟩
      refine Set.mem_iUnion.mpr ⟨σ⁻¹, x, hxS₁, ?_⟩
      apply PiLp.ext; intro i
      rw [hT_perm_apply σ⁻¹ x i]
      simp [x]
    let img_perm : Finset (Set (EuclideanSpace' d)) :=
      Finset.univ.image (fun π : Equiv.Perm (Fin d) ↦ T_perm π '' S₁)
    have himg_jm : ∀ E ∈ img_perm, JordanMeasurable E := by
      intro E hE
      obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hE
      exact linear_aux (T_perm π) hS₁_jm
    have himg_meas : ∀ (π : Equiv.Perm (Fin d)),
        (linear_aux (T_perm π) hS₁_jm).measure = hS₁_jm.measure := fun π ↦ by
      have hsp := (measure_linear_aux (T_perm π)).choose_spec.2
      have hcube_elem : IsElementary (Box.unit_cube d).toSet := IsElementary.box _
      have hcube_jm := hcube_elem.jordanMeasurable
      have hcube_meas : hcube_jm.measure = 1 := by
        rw [JordanMeasurable.mes_of_elementary hcube_elem, IsElementary.measure_of_box]
        simp [Box.volume, BoundedInterval.length]
      have himg_cube : T_perm π '' (Box.unit_cube d).toSet = (Box.unit_cube d).toSet := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩ i
          exact hw (π i)
        · intro hz
          refine ⟨T_perm π⁻¹ z, fun i ↦ hz (π⁻¹ i), ?_⟩
          apply PiLp.ext; intro i
          change z (π⁻¹ (π i)) = z i
          simp
      have hD_eq : (measure_linear_aux (T_perm π)).choose = 1 := by
        have h1 := hsp (Box.unit_cube d).toSet hcube_jm
        rw [hcube_meas, mul_one] at h1
        have h2 : (linear_aux (T_perm π) hcube_jm).measure = 1 := by
          rw [JordanMeasurable.eq_outer, himg_cube, ← JordanMeasurable.eq_outer hcube_jm, hcube_meas]
        linarith
      rw [hsp S₁ hS₁_jm, hD_eq, one_mul]
    have hB₀_sub_union : B₀.toSet ⊆ ⋃ E ∈ img_perm, E := by
      intro y hy
      obtain ⟨π, hyπ⟩ := Set.mem_iUnion.mp (hB₀_cov hy)
      exact Set.mem_iUnion₂.mpr ⟨T_perm π '' S₁, Finset.mem_image_of_mem _ (Finset.mem_univ π), hyπ⟩
    have h1_le_sum : 1 ≤ (d.factorial : ℝ) * hS₁_jm.measure := by
      have hm1 := JordanMeasurable.mono hB₀_elem.jordanMeasurable (JordanMeasurable.union' himg_jm) hB₀_sub_union
      have hm2 := JordanMeasurable.measure_of_union' himg_jm
      have hsum_le : ∑ E : img_perm, (himg_jm E.1 E.2).measure ≤ (d.factorial : ℝ) * hS₁_jm.measure := by
        have h_each : ∀ E : img_perm, (himg_jm E.1 E.2).measure ≤ hS₁_jm.measure := fun ⟨E, hE⟩ ↦ by
          obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hE
          rw [← himg_meas π, JordanMeasurable.eq_outer (himg_jm (T_perm π '' S₁) hE)]
        calc ∑ E : img_perm, (himg_jm E.1 E.2).measure
            ≤ ∑ _ : img_perm, hS₁_jm.measure := Finset.sum_le_sum fun E _ ↦ h_each E
          _ = (img_perm.card : ℝ) * hS₁_jm.measure := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d.factorial : ℝ) * hS₁_jm.measure := by
              gcongr
              · exact JordanMeasurable.nonneg hS₁_jm
              · calc img_perm.card ≤ (Finset.univ : Finset (Equiv.Perm (Fin d))).card := Finset.card_image_le
                  _ = d.factorial := by simp [Fintype.card_perm]
      linarith
    have hS₁_ge : 1 / (d.factorial : ℝ) ≤ hS₁_jm.measure := by
      have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
      exact (div_le_iff₀ hfac_pos).mpr (by linarith)
    -- Step 3: Lower triangular map from `S₁` to standard simplex `Δ`
    let Δ : Set (EuclideanSpace' d) := { y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 }
    let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦
      if i = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0
    have hM_low : M.IsLowerTriangular := by
      intro i j hij
      have hij' : (i : ℕ) < (j : ℕ) := hij
      have hne : i ≠ j := ne_of_lt hij
      have hne1 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
      simp [M, hne, hne1]
    have hM_det_eq : M.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular M hM_low]
      simp [M]
    have hM_det : M.det ≠ 0 := by rw [hM_det_eq]; norm_num
    have hM_mulVec : ∀ (x : EuclideanSpace' d) (i : Fin d),
        (Matrix.mulVec M x.ofLp) i =
          if h : (i : ℕ) = 0 then x i else x i - x ⟨(i : ℕ) - 1, by omega⟩ := by
      intro x i
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      by_cases hi0 : (i : ℕ) = 0
      · rw [dif_pos hi0]
        have hsum : ∑ j : Fin d, (if i = j then (1 : ℝ) else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0) * x j =
            ∑ j : Fin d, (if i = j then x j else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · simp [hij]
          · have : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
            simp [hij, this]
        rw [hsum, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
      · rw [dif_neg hi0]
        let ip : Fin d := ⟨(i : ℕ) - 1, by omega⟩
        have hip_ne : i ≠ ip := by intro h; apply hi0; have := congrArg Fin.val h; dsimp [ip] at this; omega
        have hsum : ∑ j : Fin d, (if i = j then (1 : ℝ) else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0) * x j =
            ∑ j : Fin d, ((if i = j then x j else 0) + (if ip = j then -x j else 0)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · have h2 : ip ≠ j := hij ▸ hip_ne.symm
            simp [hij, h2]
          · by_cases hjp : ip = j
            · have h1 : (i : ℕ) = (j : ℕ) + 1 := by
                have := congrArg Fin.val hjp; dsimp [ip] at this; omega
              simp [hij, hjp, h1]
            · have h1 : (i : ℕ) ≠ (j : ℕ) + 1 := by
                intro h; apply hjp; ext; dsimp [ip]; omega
              simp [hij, hjp, h1]
        rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq,
          if_pos (Finset.mem_univ i), if_pos (Finset.mem_univ ip)]
        ring
    have h_telescope : ∀ (x : EuclideanSpace' d) (k : ℕ) (hk : k < d),
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) ≤ k), (Matrix.mulVec M x.ofLp) i = x ⟨k, hk⟩ := by
      intro x k hk
      induction k with
      | zero =>
        have hfilt : Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) ≤ 0) = {⟨0, hk⟩} := by
          ext i; simp [Fin.ext_iff]
        rw [hfilt, Finset.sum_singleton, hM_mulVec x ⟨0, hk⟩, dif_pos rfl]
      | succ k ih =>
        have hk' : k < d := Nat.lt_of_succ_lt hk
        have hfilt : Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) ≤ k + 1) =
            insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) ≤ k)) := by
          ext i; simp [Fin.ext_iff]; omega
        have hnot : (⟨k + 1, hk⟩ : Fin d) ∉ Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) ≤ k) := by
          simp
        rw [hfilt, Finset.sum_insert hnot, ih hk', hM_mulVec x ⟨k + 1, hk⟩, dif_neg (Nat.succ_ne_zero k)]
        have hpred : (⟨(⟨k + 1, hk⟩ : Fin d).val - 1, by omega⟩ : Fin d) = ⟨k, hk'⟩ := by
          ext; simp
        rw [hpred]
        ring
    have himg_Δ : (matEquiv M hM_det) '' S₁ = Δ := by
      ext y
      constructor
      · rintro ⟨x, hxS, rfl⟩
        have hcoord : ∀ i, (matEquiv M hM_det x) i = (Matrix.mulVec M x.ofLp) i := fun _ ↦ rfl
        refine ⟨fun i ↦ ?_, ?_⟩
        · rw [hcoord i, hM_mulVec x i]
          by_cases hi0 : (i : ℕ) = 0
          · rw [dif_pos hi0]; exact (hxS.1 i).1
          · rw [dif_neg hi0]
            have hle : (⟨(i : ℕ) - 1, by omega⟩ : Fin d) ≤ i := by
              change (i : ℕ) - 1 ≤ i.val; omega
            linarith [hxS.2 hle]
        · have hfilt : Finset.univ = Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) ≤ d - 1) := by
            ext i; simp; omega
          simp_rw [hcoord]
          rw [hfilt, h_telescope x (d - 1) (Nat.sub_lt hd_pos Nat.one_pos)]
          exact (hxS.1 ⟨d - 1, Nat.sub_lt hd_pos Nat.one_pos⟩).2
      · intro hyΔ
        let x : EuclideanSpace' d := .toLp 2 (fun i ↦ ∑ j ∈ Finset.univ.filter (· ≤ i), y j)
        have hxS : x ∈ S₁ := by
          refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i₁ i₂ h12 ↦ ?_⟩
          · change 0 ≤ ∑ j ∈ Finset.univ.filter (· ≤ i), y j
            exact Finset.sum_nonneg fun j _ ↦ hyΔ.1 j
          · change ∑ j ∈ Finset.univ.filter (· ≤ i), y j ≤ 1
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun j _ _ ↦ hyΔ.1 j).trans hyΔ.2
          · change ∑ j ∈ Finset.univ.filter (· ≤ i₁), y j ≤ ∑ j ∈ Finset.univ.filter (· ≤ i₂), y j
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans h12⟩)
              fun j _ _ ↦ hyΔ.1 j
        refine ⟨x, hxS, ?_⟩
        apply PiLp.ext; intro i
        change (Matrix.mulVec M x.ofLp) i = y i
        rw [hM_mulVec x i]
        by_cases hi0 : (i : ℕ) = 0
        · rw [dif_pos hi0]
          have hfilt : Finset.univ.filter (· ≤ i) = {i} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            change (j : ℕ) ≤ (i : ℕ) ↔ j = i
            rw [Fin.ext_iff]; omega
          simp [x, hfilt]
        · rw [dif_neg hi0]
          let ip : Fin d := ⟨(i : ℕ) - 1, by omega⟩
          have hfilt : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· ≤ ip)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            change (j : ℕ) ≤ (i : ℕ) ↔ j = i ∨ (j : ℕ) ≤ (ip : ℕ)
            rw [Fin.ext_iff]; dsimp [ip]; omega
          have hnot : i ∉ Finset.univ.filter (· ≤ ip) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change ¬((i : ℕ) ≤ (ip : ℕ))
            dsimp [ip]; omega
          simp only [x]
          rw [hfilt, Finset.sum_insert hnot]
          ring
    have hΔ_jm : JordanMeasurable Δ := by
      rw [← himg_Δ]; exact linear_aux (matEquiv M hM_det) hS₁_jm
    have hΔ_meas : 1 / (d.factorial : ℝ) ≤ hΔ_jm.measure := by
      have hsp := (measure_linear_aux (matEquiv M hM_det)).choose_spec.2 S₁ hS₁_jm
      rw [measure_linear_mat_aux M hM_det, hM_det_eq, abs_one, one_mul] at hsp
      have hmeq : hΔ_jm.measure = (linear_aux (matEquiv M hM_det) hS₁_jm).measure := by
        rw [JordanMeasurable.eq_outer, JordanMeasurable.eq_outer, himg_Δ]
      linarith
    -- Step 4: Open simplex `Δ_open` has the same measure as `Δ`
    let Δ_open : Set (EuclideanSpace' d) := { y | (∀ i, 0 < y i) ∧ ∑ i, y i < 1 }
    have hΔo_bdd : Bornology.IsBounded Δ_open :=
      hΔ_jm.1.subset fun y hy ↦ ⟨fun i ↦ (hy.1 i).le, hy.2.le⟩
    have hΔo_conv : Convex ℝ Δ_open := by
      intro x hx y hy a b ha hb hab
      refine ⟨fun i ↦ ?_, ?_⟩
      · change 0 < a * x i + b * y i
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          rw [hb1, zero_mul, zero_add, one_mul]; exact hy.1 i
        · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx.1 i)) (mul_nonneg hb (hy.1 i).le)
      · change ∑ i : Fin d, (a * x i + b * y i) < 1
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          rw [hb1, zero_mul, zero_add, one_mul]; exact hy.2
        · nlinarith [hx.2, hy.2]
    have hΔo_jm : JordanMeasurable Δ_open := JordanMeasurable_of_convex hΔo_bdd hΔo_conv
    let c₀ : EuclideanSpace' d := .toLp 2 (fun _ ↦ 1 / ((d : ℝ) + 1))
    have hc₀_mem : c₀ ∈ Δ_open := by
      refine ⟨fun _ ↦ by positivity, ?_⟩
      simp only [c₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one_div]
      exact (div_lt_one (by positivity)).mpr (by linarith)
    have hΔ_cl : Δ ⊆ closure Δ_open := by
      intro y hy
      rw [Metric.mem_closure_iff]
      intro r hr
      let t : ℝ := min (1 / 2) (r / (2 * (‖c₀ - y‖ + 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
      have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let yt : EuclideanSpace' d := (1 - t) • y + t • c₀
      refine ⟨yt, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
      · change 0 < (1 - t) * y i + t * c₀ i
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hy.1 i))
          (mul_pos ht_pos (hc₀_mem.1 i))
      · change ∑ i : Fin d, ((1 - t) * y i + t * c₀ i) < 1
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 : (1 - t) * ∑ i, y i ≤ 1 - t := mul_le_of_le_one_right (by linarith) hy.2
        have h2 : t * ∑ i, c₀ i < t * 1 := mul_lt_mul_of_pos_left hc₀_mem.2 ht_pos
        linarith
      · have hdiff : yt - y = t • (c₀ - y) := by dsimp [yt]; module
        rw [dist_eq_norm, norm_sub_rev, hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have ht_le : t ≤ r / (2 * (‖c₀ - y‖ + 1)) := min_le_right _ _
        have hmul : t * ‖c₀ - y‖ ≤ (r / (2 * (‖c₀ - y‖ + 1))) * ‖c₀ - y‖ :=
          mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
        have hden : 0 < ‖c₀ - y‖ + 1 := by positivity
        have hle2 : (r / (2 * (‖c₀ - y‖ + 1))) * ‖c₀ - y‖ ≤ r / 2 := by
          have hle_div : ‖c₀ - y‖ / (‖c₀ - y‖ + 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
          calc (r / (2 * (‖c₀ - y‖ + 1))) * ‖c₀ - y‖
              = (r / 2) * (‖c₀ - y‖ / (‖c₀ - y‖ + 1)) := by field_simp
            _ ≤ (r / 2) * 1 := mul_le_mul_of_nonneg_left hle_div (by positivity)
            _ = r / 2 := mul_one _
        linarith
    have hΔo_ge : 1 / (d.factorial : ℝ) ≤ hΔo_jm.measure := by
      calc 1 / (d.factorial : ℝ) ≤ hΔ_jm.measure := hΔ_meas
        _ = Jordan_outer_measure Δ := JordanMeasurable.eq_outer hΔ_jm
        _ ≤ Jordan_outer_measure (closure Δ_open) := Jordan_outer_mono hΔ_cl hΔo_bdd.closure
        _ = Jordan_outer_measure Δ_open := outer_measure_of_closure_aux hΔo_bdd
        _ = hΔo_jm.measure := (JordanMeasurable.eq_outer hΔo_jm).symm
    -- Step 5: Reflect `Δ_open` across all `2^d` orthants inside `closedBall 0 1`
    let D : (Fin d → Bool) → Matrix (Fin d) (Fin d) ℝ := fun σ ↦
      Matrix.diagonal (fun i ↦ if σ i then (1 : ℝ) else -1)
    have hD_det_abs : ∀ σ, |(D σ).det| = 1 := fun σ ↦ by
      rw [Matrix.det_diagonal, Finset.abs_prod]
      have hterm : ∀ i : Fin d, |(if σ i then (1 : ℝ) else -1)| = 1 := fun i ↦ by
        cases σ i <;> norm_num
      simp [hterm]
    have hD_det : ∀ σ, (D σ).det ≠ 0 := fun σ h ↦ by
      have := hD_det_abs σ; rw [h, abs_zero] at this; norm_num at this
    let O : (Fin d → Bool) → Set (EuclideanSpace' d) := fun σ ↦
      (matEquiv (D σ) (hD_det σ)) '' Δ_open
    have hO_apply : ∀ σ (y : EuclideanSpace' d) (i : Fin d),
        (matEquiv (D σ) (hD_det σ) y) i = (if σ i then (1 : ℝ) else -1) * y i := fun σ y i ↦ by
      change (Matrix.toLin' (D σ) y.ofLp) i = _
      simp [D, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    have hO_disj : Set.PairwiseDisjoint .univ O := by
      intro σ₁ _ σ₂ _ hne
      change Disjoint (O σ₁) (O σ₂)
      rw [Set.disjoint_left]
      rintro z ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
      apply hne
      funext i
      have hi := congr_arg (fun v : EuclideanSpace' d ↦ v i) heq
      rw [hO_apply σ₁ y₁ i, hO_apply σ₂ y₂ i] at hi
      cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp [h1, h2] at hi
      · rfl
      · linarith [hy₁.1 i, hy₂.1 i]
      · linarith [hy₁.1 i, hy₂.1 i]
      · rfl
    have hO_inj : Function.Injective O := by
      intro σ₁ σ₂ heq
      by_contra hne
      have hdisj := hO_disj (Set.mem_univ σ₁) (Set.mem_univ σ₂) hne
      have hne_emp : (O σ₁).Nonempty := ⟨_, ⟨c₀, hc₀_mem, rfl⟩⟩
      obtain ⟨z, hz⟩ := hne_emp
      exact Set.disjoint_left.mp hdisj hz (heq ▸ hz)
    have hO_sub_ball : ∀ σ, O σ ⊆ Metric.closedBall (0 : EuclideanSpace' d) 1 := by
      rintro σ _ ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace'.norm_eq]
      have hsq : ∑ i : Fin d, ((matEquiv (D σ) (hD_det σ) y) i) ^ 2 ≤ 1 ^ 2 := by
        have hterm : ∀ i : Fin d, ((matEquiv (D σ) (hD_det σ) y) i) ^ 2 = (y i) ^ 2 := fun i ↦ by
          rw [hO_apply σ y i]; cases σ i <;> norm_num
        simp_rw [hterm]
        have hsum_nn : 0 ≤ ∑ i : Fin d, y i := Finset.sum_nonneg fun i _ ↦ (hy.1 i).le
        calc ∑ i : Fin d, (y i) ^ 2
            ≤ (∑ i : Fin d, y i) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ (hy.1 i).le
          _ ≤ 1 ^ 2 := by nlinarith [hy.2, hsum_nn]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq zero_le_one)
    let S_O : Finset (Set (EuclideanSpace' d)) := Finset.univ.image O
    have hS_O_jm : ∀ E ∈ S_O, JordanMeasurable E := by
      intro E hE
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hE
      exact linear_aux (matEquiv (D σ) (hD_det σ)) hΔo_jm
    have hS_O_disj : (S_O : Set (Set (EuclideanSpace' d))).PairwiseDisjoint id := by
      intro E₁ hE₁ E₂ hE₂ hne
      obtain ⟨σ₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE₁)
      obtain ⟨σ₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE₂)
      exact hO_disj (Set.mem_univ σ₁) (Set.mem_univ σ₂) (fun h ↦ hne (congrArg O h))
    have hS_O_meas : ∀ σ, (linear_aux (matEquiv (D σ) (hD_det σ)) hΔo_jm).measure =
        hΔo_jm.measure := fun σ ↦ by
      have hsp := (measure_linear_aux (matEquiv (D σ) (hD_det σ))).choose_spec.2 Δ_open hΔo_jm
      rw [measure_linear_mat_aux (D σ) (hD_det σ), hD_det_abs σ, one_mul] at hsp
      rw [← hsp]
    have hU_sub_ball : (⋃ E ∈ S_O, E) ⊆ Metric.closedBall (0 : EuclideanSpace' d) 1 := by
      intro z hz
      obtain ⟨E, hE, hzE⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hE
      exact hO_sub_ball σ hzE
    have h_union_eq : (JordanMeasurable.union' hS_O_jm).measure = (2 : ℝ) ^ d * hΔo_jm.measure := by
      rw [JordanMeasurable.measure_of_disjUnion' hS_O_jm hS_O_disj]
      let e : (Fin d → Bool) ≃ S_O :=
        Equiv.ofBijective (fun σ ↦ ⟨O σ, Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩)
          ⟨fun _ _ h ↦ hO_inj (congrArg Subtype.val h), fun ⟨E, hE⟩ ↦
            let ⟨σ, _, hσ⟩ := Finset.mem_image.mp hE; ⟨σ, Subtype.ext hσ⟩⟩
      have hsum_eq : ∑ E : S_O, (hS_O_jm E.1 E.2).measure = ∑ _ : Fin d → Bool, hΔo_jm.measure := by
        refine (Fintype.sum_equiv e (fun _ ↦ hΔo_jm.measure)
          (fun E ↦ (hS_O_jm E.1 E.2).measure) fun σ ↦ ?_).symm
        change hΔo_jm.measure = (hS_O_jm (O σ) (Finset.mem_image_of_mem _ (Finset.mem_univ σ))).measure
        rw [← hS_O_meas σ, JordanMeasurable.eq_outer (linear_aux (matEquiv (D σ) (hD_det σ)) hΔo_jm)]
      rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      norm_num
    have h_final := JordanMeasurable.mono (JordanMeasurable.union' hS_O_jm)
      (closedBall 0 one_pos) hU_sub_ball
    rw [h_union_eq] at h_final
    have h2d_nn : (0 : ℝ) ≤ 2 ^ d := by positivity
    calc (2 : ℝ) ^ d / (d.factorial : ℝ)
        = (2 : ℝ) ^ d * (1 / (d.factorial : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ d * hΔo_jm.measure := mul_le_mul_of_nonneg_left hΔo_ge h2d_nn
      _ ≤ (closedBall 0 one_pos).measure := h_final

/-- Exercise 1.1.11 (1) -/
-- The linear image of an elementary set is Jordan measurable.
lemma JordanMeasurable.linear_of_elem {d:ℕ} (T: EuclideanSpace' d ≃ₗ[ℝ] EuclideanSpace' d)
{E: Set (EuclideanSpace' d)} (hE: IsElementary E): JordanMeasurable (T '' E) := by
  -- [Exercise solution]
  exact linear_of_elem_aux T hE

/-- Exercise 1.1.11 (1) -/
-- The measure of a linear image of an elementary set scales by a fixed factor depending on the transformation.
lemma JordanMeasurable.measure_linear_of_elem {d:ℕ} (T: EuclideanSpace' d ≃ₗ[ℝ] EuclideanSpace' d) : ∃ D > 0, ∀ (E: Set (EuclideanSpace' d)) (hE: IsElementary E), (linear_of_elem T hE).measure = D * hE.measure := by
  -- [Exercise solution]
  exact measure_linear_of_elem_aux T

/-- Exercise 1.1.11 (2) -/
-- The linear image of a Jordan measurable set is Jordan measurable.
lemma JordanMeasurable.linear {d:ℕ} (T: EuclideanSpace' d ≃ₗ[ℝ] EuclideanSpace' d)
{E: Set (EuclideanSpace' d)} (hE: JordanMeasurable E): JordanMeasurable (T '' E) := by
  -- [Exercise solution]
  exact linear_aux T hE

/-- Exercise 1.1.11 (2) -/
-- The measure of a linear image of a Jordan measurable set equals the original measure (up to determinant scaling).
lemma JordanMeasurable.measure_linear {d:ℕ} (T: EuclideanSpace' d ≃ₗ[ℝ] EuclideanSpace' d) :
∃ D > 0, ∀ (E: Set (EuclideanSpace' d)) (hE: JordanMeasurable E), (linear T hE).measure = D * hE.measure := by
  -- [Exercise solution]
  exact measure_linear_aux T

/-- An invertible matrix defines a linear equivalence on Euclidean space. -/
noncomputable def Matrix.linear_equiv {d:ℕ} (A: Matrix (Fin d) (Fin d) ℝ) [Invertible A] :
EuclideanSpace' d ≃ₗ[ℝ] EuclideanSpace' d where
  toFun x := .toLp 2 (toLin' A x.ofLp)
  map_add' x y := by
    apply PiLp.ext; intro i; simp [map_add]
  map_smul' r x := by
    apply PiLp.ext; intro i; simp [map_smul]
  invFun x := .toLp 2 (toLin' A⁻¹ x.ofLp)
  left_inv x := by
    apply PiLp.ext; intro i; simp
  right_inv x := by
    apply PiLp.ext; intro i; simp

/-- Exercise 1.1.11 (3) -/
-- For a linear map from an invertible matrix, the measure scaling factor equals the absolute value of the determinant.
lemma JordanMeasurable.measure_linear_det {d:ℕ} (A: Matrix (Fin d) (Fin d) ℝ) [Invertible A] :
(measure_linear A.linear_equiv).choose = |A.det| := by
  -- [Exercise solution]
  have hdet : A.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse (invOf_mul_self A)
  have hcube_elem : IsElementary (Box.unit_cube d).toSet := IsElementary.box _
  have hcube_jm := hcube_elem.jordanMeasurable
  have hcube_meas : hcube_jm.measure = 1 := by
    rw [JordanMeasurable.mes_of_elementary hcube_elem, IsElementary.measure_of_box]
    simp [Box.volume, BoundedInterval.length]
  have h1 := (measure_linear A.linear_equiv).choose_spec.2 _ hcube_jm
  rw [hcube_meas, mul_one] at h1
  have h2 := (measure_linear_aux (matEquiv A hdet)).choose_spec.2 _ hcube_jm
  rw [hcube_meas, mul_one, measure_linear_mat_aux A hdet] at h2
  have himg : A.linear_equiv '' (Box.unit_cube d).toSet =
      (matEquiv A hdet) '' (Box.unit_cube d).toSet := rfl
  have hm : (linear A.linear_equiv hcube_jm).measure =
      (linear_aux (matEquiv A hdet) hcube_jm).measure := by
    rw [JordanMeasurable.eq_outer, JordanMeasurable.eq_outer, himg]
  linarith

/-- A set is Jordan null if it is Jordan measurable with measure zero. -/
abbrev JordanMeasurable.null {d:ℕ} (E: Set (EuclideanSpace' d)) : Prop := ∃ hE: JordanMeasurable E, hE.measure = 0

/-- A set is Jordan null iff it's bounded with outer Jordan measure zero. -/
lemma JordanMeasurable.null_iff {d:ℕ} {E: Set (EuclideanSpace' d)} : null E ↔ Bornology.IsBounded E ∧ Jordan_outer_measure E = 0 := by
  -- [Exercise solution]
  constructor
  · rintro ⟨hE, hm⟩
    refine ⟨hE.1, ?_⟩
    rw [← JordanMeasurable.eq_outer hE]
    exact hm
  · rintro ⟨hbdd, houter⟩
    have hinner : Jordan_inner_measure E = 0 :=
      le_antisymm (houter ▸ Jordan_inner_le_outer hbdd) (Jordan_inner_measure_nonneg E)
    have hJM : JordanMeasurable E := ⟨hbdd, hinner.trans houter.symm⟩
    exact ⟨hJM, hinner⟩

/-- Exercise 1.1.12 -/
-- A subset of a Jordan null set is also Jordan null.
lemma JordanMeasurable.null_mono {d:ℕ} {E F: Set (EuclideanSpace' d)} (h: null E) (hEF: F ⊆ E) : null F := by
  -- [Exercise solution]
  rw [JordanMeasurable.null_iff] at h ⊢
  refine ⟨h.1.subset hEF, le_antisymm ?_ (Jordan_outer_measure_nonneg F)⟩
  calc Jordan_outer_measure F
      ≤ Jordan_outer_measure E := Jordan_outer_mono hEF h.1
    _ = 0 := h.2

/-- Exercise 1.1.13 -/
-- The Jordan measure equals the limit of scaled lattice point counts in the set.
theorem JordanMeasure.measure_eq {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: JordanMeasurable E):
  Filter.atTop.Tendsto (fun N:ℕ ↦ (N:ℝ)^(-d:ℝ) * Nat.card ↥(E ∩ (Set.range (fun (n:Fin d → ℤ) ↦ .toLp 2 (fun i ↦ (N:ℝ)⁻¹*(n i))))))
  (nhds hE.measure) := by
  -- [Exercise solution]
  let L : ℕ → (Fin d → ℤ) → EuclideanSpace' d := fun N n ↦ .toLp 2 (fun i ↦ (N : ℝ)⁻¹ * (n i))
  let cnt : Set (EuclideanSpace' d) → ℕ → ℕ := fun S N ↦ Nat.card { n : Fin d → ℤ | L N n ∈ S }
  have hL_inj : ∀ N : ℕ, 0 < N → Function.Injective (L N) := by
    intro N hN n₁ n₂ h
    have hN0 : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
    funext i
    have hi := congr_arg (fun v : EuclideanSpace' d ↦ v i) h
    change (N : ℝ)⁻¹ * (n₁ i : ℝ) = (N : ℝ)⁻¹ * (n₂ i : ℝ) at hi
    exact Int.cast_inj.mp (mul_left_cancel₀ hN0 hi)
  have h_card_eq : ∀ (S : Set (EuclideanSpace' d)) (N : ℕ), 0 < N →
      Nat.card ↥(S ∩ Set.range (L N)) = cnt S N := by
    intro S N hN
    let e : { n : Fin d → ℤ | L N n ∈ S } ≃ ↥(S ∩ Set.range (L N)) :=
      Equiv.ofBijective (fun ⟨n, hn⟩ ↦ ⟨L N n, hn, n, rfl⟩)
        ⟨fun ⟨n₁, _⟩ ⟨n₂, _⟩ h ↦ Subtype.ext (hL_inj N hN (congrArg Subtype.val h)),
         fun ⟨x, hxS, n, hn⟩ ↦ ⟨⟨n, by change L N n ∈ S; rw [hn]; exact hxS⟩, Subtype.ext hn⟩⟩
    exact (Nat.card_congr e).symm
  have h_fin : ∀ {S : Set (EuclideanSpace' d)}, Bornology.IsBounded S →
      ∀ N : ℕ, 0 < N → { n : Fin d → ℤ | L N n ∈ S }.Finite := by
    intro S hS N hN
    obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : EuclideanSpace' d)
    let M : ℤ := ⌈(N : ℝ) * max R 0⌉ + 1
    let box_fin : Set (Fin d → ℤ) := { n : Fin d → ℤ | ∀ i : Fin d, n i ∈ Set.Icc (-M) M }
    have h_box_fin : box_fin.Finite := by
      have h_inj : Function.Injective (fun n : box_fin ↦
          fun i : Fin d ↦ (⟨n.1 i, Finset.mem_Icc.mpr (n.2 i)⟩ : Finset.Icc (-M) M)) := by
        intro n₁ n₂ h
        apply Subtype.ext
        funext i
        exact congrArg Subtype.val (congr_fun h i)
      exact Finite.of_injective _ h_inj
    have hsub : { n : Fin d → ℤ | L N n ∈ S } ⊆ box_fin := by
      intro n hn i
      have hball : ‖L N n‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hn
      have hi_norm : |(L N n) i| ≤ ‖L N n‖ := by
        have hsq : ((L N n) i) ^ 2 ≤ ∑ j : Fin d, ((L N n) j) ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg ((L N n) j)) (Finset.mem_univ i)
        rw [EuclideanSpace'.norm_eq]
        exact (Real.sqrt_sq_eq_abs ((L N n) i)).symm.le.trans (Real.sqrt_le_sqrt hsq)
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hi_le : |(L N n) i| ≤ max R 0 := hi_norm.trans (hball.trans (le_max_left R 0))
      have hni : |(n i : ℝ)| ≤ (N : ℝ) * max R 0 := by
        have hL_i : (L N n) i = (N : ℝ)⁻¹ * (n i : ℝ) := rfl
        calc |(n i : ℝ)|
            = |(N : ℝ) * ((N : ℝ)⁻¹ * (n i : ℝ))| := by
              rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
          _ = |(N : ℝ)| * |(L N n) i| := by rw [← hL_i, abs_mul]
          _ = (N : ℝ) * |(L N n) i| := by rw [abs_of_pos hN_pos]
          _ ≤ (N : ℝ) * max R 0 := mul_le_mul_of_nonneg_left hi_le hN_pos.le
      have hM_gt : (N : ℝ) * max R 0 < (M : ℝ) := by
        have hceil := Int.le_ceil ((N : ℝ) * max R 0)
        push_cast [M]
        linarith
      have hni_lt : |(n i : ℝ)| < (M : ℝ) := hni.trans_lt hM_gt
      have hbd := abs_lt.mp hni_lt
      exact ⟨Int.cast_le.mp hbd.1.le, Int.cast_le.mp hbd.2.le⟩
    exact h_box_fin.subset hsub
  have h_mono : ∀ {S₁ S₂ : Set (EuclideanSpace' d)}, S₁ ⊆ S₂ → Bornology.IsBounded S₂ →
      ∀ N : ℕ, 0 < N → cnt S₁ N ≤ cnt S₂ N := by
    intro S₁ S₂ hsub hS₂ N hN
    dsimp only [cnt]
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (fun n hn ↦ hsub hn) (h_fin hS₂ N hN)
  have h_Icc_le : ∀ A B : ℤ, (Nat.card ↥(Set.Icc A B) : ℝ) ≤ max ((B : ℝ) + 1 - A) 0 := by
    intro A B
    rw [← Finset.coe_Icc, Nat.card_coe_set_eq, Set.ncard_coe_finset, Int.card_Icc]
    rcases le_total 0 (B + 1 - A) with hpos | hneg
    · have hm_eq : ((B + 1 - A).toNat : ℤ) = B + 1 - A := Int.toNat_of_nonneg hpos
      have : ((B + 1 - A).toNat : ℝ) = (B : ℝ) + 1 - A := by exact_mod_cast hm_eq
      rw [this]
      exact le_max_left _ _
    · have hm_eq : (B + 1 - A).toNat = 0 := Int.toNat_of_nonpos hneg
      simp [hm_eq]
  have h_Icc_ge : ∀ A B : ℤ, (B : ℝ) + 1 - A ≤ (Nat.card ↥(Set.Icc A B) : ℝ) := by
    intro A B
    rw [← Finset.coe_Icc, Nat.card_coe_set_eq, Set.ncard_coe_finset, Int.card_Icc]
    exact_mod_cast Int.self_le_toNat (B + 1 - A)
  have h_interval : ∀ I : BoundedInterval,
      Filter.atTop.Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * (Nat.card { k : ℤ | (N : ℝ)⁻¹ * (k : ℝ) ∈ (I : Set ℝ) } : ℝ))
        (nhds |I|ₗ) := by
    intro I
    have h_lim_inv : Filter.atTop.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h_lo_lim : Filter.atTop.Tendsto (fun N : ℕ ↦ |I|ₗ - (N : ℝ)⁻¹) (nhds |I|ₗ) := by
      simpa using tendsto_const_nhds.sub h_lim_inv
    have h_hi_lim : Filter.atTop.Tendsto (fun N : ℕ ↦ |I|ₗ + (N : ℝ)⁻¹) (nhds |I|ₗ) := by
      simpa using tendsto_const_nhds.add h_lim_inv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_lim h_hi_lim ?_ ?_
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun N hN ↦ ?_⟩
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rcases le_or_gt I.b I.a with hba | hab
      · have hlen : |I|ₗ = 0 := max_eq_right (sub_nonpos.mpr hba)
        rw [hlen]
        have h_nn : 0 ≤ (N : ℝ)⁻¹ * (Nat.card { k : ℤ | (N : ℝ)⁻¹ * (k : ℝ) ∈ (I : Set ℝ) } : ℝ) := by
          positivity
        linarith [inv_nonneg.mpr hN_pos.le]
      · have hlen : |I|ₗ = I.b - I.a := max_eq_left (sub_nonneg.mpr hab.le)
        let A : ℤ := ⌊(N : ℝ) * I.a⌋ + 1
        let B : ℤ := ⌈(N : ℝ) * I.b⌉ - 1
        have hsub : Set.Icc A B ⊆ { k : ℤ | (N : ℝ)⁻¹ * (k : ℝ) ∈ (I : Set ℝ) } := by
          intro k ⟨hkA, hkB⟩
          apply I.Ioo_subset
          have hk1 : (N : ℝ) * I.a < (k : ℝ) := by
            have hlt : (N : ℝ) * I.a < (⌊(N : ℝ) * I.a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
            have hle : (A : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hkA
            push_cast [A] at hle
            linarith
          have hk2 : (k : ℝ) < (N : ℝ) * I.b := by
            have hlt : (⌈(N : ℝ) * I.b⌉ : ℝ) - 1 < (N : ℝ) * I.b := by
              linarith [Int.ceil_lt_add_one ((N : ℝ) * I.b)]
            have hle : (k : ℝ) ≤ (B : ℝ) := Int.cast_le.mpr hkB
            push_cast [B] at hle
            linarith
          constructor
          · calc I.a = (N : ℝ)⁻¹ * ((N : ℝ) * I.a) := by rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
              _ < (N : ℝ)⁻¹ * (k : ℝ) := mul_lt_mul_of_pos_left hk1 (inv_pos.mpr hN_pos)
          · calc (N : ℝ)⁻¹ * (k : ℝ) < (N : ℝ)⁻¹ * ((N : ℝ) * I.b) := mul_lt_mul_of_pos_left hk2 (inv_pos.mpr hN_pos)
              _ = I.b := by rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
        have hfin_SI : { k : ℤ | (N : ℝ)⁻¹ * (k : ℝ) ∈ (I : Set ℝ) }.Finite := by
          refine (Set.finite_Icc ⌈(N : ℝ) * I.a⌉ ⌊(N : ℝ) * I.b⌋).subset fun k hk ↦ ?_
          have hmem := I.subset_Icc _ hk
          constructor
          · exact Int.ceil_le.mpr (by
              calc (N : ℝ) * I.a ≤ (N : ℝ) * ((N : ℝ)⁻¹ * (k : ℝ)) := mul_le_mul_of_nonneg_left hmem.1 hN_pos.le
                _ = (k : ℝ) := by rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul])
          · exact Int.le_floor.mpr (by
              calc (k : ℝ) = (N : ℝ) * ((N : ℝ)⁻¹ * (k : ℝ)) := by rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
                _ ≤ (N : ℝ) * I.b := mul_le_mul_of_nonneg_left hmem.2 hN_pos.le)
        have hcard_ge : Nat.card ↥(Set.Icc A B) ≤
            Nat.card { k : ℤ | (N : ℝ)⁻¹ * (k : ℝ) ∈ (I : Set ℝ) } := by
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
          exact Set.ncard_le_ncard hsub hfin_SI
        have h_est : (N : ℝ) * |I|ₗ - 1 ≤
            (Nat.card { k : ℤ | (N : ℝ)⁻¹ * (k : ℝ) ∈ (I : Set ℝ) } : ℝ) := by
          have h1 := h_Icc_ge A B
          have h2 : (Nat.card ↥(Set.Icc A B) : ℝ) ≤
              (Nat.card { k : ℤ | (N : ℝ)⁻¹ * (k : ℝ) ∈ (I : Set ℝ) } : ℝ) := Nat.cast_le.mpr hcard_ge
          have hfl : (⌊(N : ℝ) * I.a⌋ : ℝ) ≤ (N : ℝ) * I.a := Int.floor_le _
          have hcl : (N : ℝ) * I.b ≤ (⌈(N : ℝ) * I.b⌉ : ℝ) := Int.le_ceil _
          dsimp [A, B] at h1 h2
          push_cast at h1
          rw [Nat.card_coe_set_eq]
          rw [hlen]
          linarith
        calc |I|ₗ - (N : ℝ)⁻¹ = (N : ℝ)⁻¹ * ((N : ℝ) * |I|ₗ - 1) := by
              rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
          _ ≤ (N : ℝ)⁻¹ * (Nat.card { k : ℤ | (N : ℝ)⁻¹ * (k : ℝ) ∈ (I : Set ℝ) } : ℝ) :=
              mul_le_mul_of_nonneg_left h_est (inv_nonneg.mpr hN_pos.le)
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun N hN ↦ ?_⟩
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      let A : ℤ := ⌈(N : ℝ) * I.a⌉
      let B : ℤ := ⌊(N : ℝ) * I.b⌋
      have hsub : { k : ℤ | (N : ℝ)⁻¹ * (k : ℝ) ∈ (I : Set ℝ) } ⊆ Set.Icc A B := by
        intro k hk
        have hmem := I.subset_Icc _ hk
        constructor
        · exact Int.ceil_le.mpr (by
            calc (N : ℝ) * I.a ≤ (N : ℝ) * ((N : ℝ)⁻¹ * (k : ℝ)) := mul_le_mul_of_nonneg_left hmem.1 hN_pos.le
              _ = (k : ℝ) := by rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul])
        · exact Int.le_floor.mpr (by
            calc (k : ℝ) = (N : ℝ) * ((N : ℝ)⁻¹ * (k : ℝ)) := by rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
              _ ≤ (N : ℝ) * I.b := mul_le_mul_of_nonneg_left hmem.2 hN_pos.le)
      have hcard_le : Nat.card { k : ℤ | (N : ℝ)⁻¹ * (k : ℝ) ∈ (I : Set ℝ) } ≤
          Nat.card ↥(Set.Icc A B) := by
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact Set.ncard_le_ncard hsub (Set.finite_Icc A B)
      have h_est : (Nat.card { k : ℤ | (N : ℝ)⁻¹ * (k : ℝ) ∈ (I : Set ℝ) } : ℝ) ≤
          (N : ℝ) * |I|ₗ + 1 := by
        have h1 : (Nat.card { k : ℤ | (N : ℝ)⁻¹ * (k : ℝ) ∈ (I : Set ℝ) } : ℝ) ≤
            (Nat.card ↥(Set.Icc A B) : ℝ) := Nat.cast_le.mpr hcard_le
        have h2 := h_Icc_le A B
        have hfl : (⌊(N : ℝ) * I.b⌋ : ℝ) ≤ (N : ℝ) * I.b := Int.floor_le _
        have hcl : (N : ℝ) * I.a ≤ (⌈(N : ℝ) * I.a⌉ : ℝ) := Int.le_ceil _
        have hlen_ge : I.b - I.a ≤ |I|ₗ := le_max_left _ _
        have hlen_nn : 0 ≤ |I|ₗ := I.length_nonneg
        have hmax : max ((B : ℝ) + 1 - A) 0 ≤ (N : ℝ) * |I|ₗ + 1 := by
          refine max_le ?_ (by positivity)
          dsimp [A, B]
          have hmul_le : (N : ℝ) * (I.b - I.a) ≤ (N : ℝ) * |I|ₗ :=
            mul_le_mul_of_nonneg_left hlen_ge hN_pos.le
          linarith
        linarith
      calc (N : ℝ)⁻¹ * (Nat.card { k : ℤ | (N : ℝ)⁻¹ * (k : ℝ) ∈ (I : Set ℝ) } : ℝ)
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * |I|ₗ + 1) :=
            mul_le_mul_of_nonneg_left h_est (inv_nonneg.mpr hN_pos.le)
        _ = |I|ₗ + (N : ℝ)⁻¹ := by
            rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  have h_box : ∀ B : Box d,
      Filter.atTop.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-d : ℝ) * (cnt B.toSet N : ℝ)) (nhds |B|ᵥ) := by
    intro B
    have h_eq_ev : ∀ᶠ N : ℕ in Filter.atTop,
        (N : ℝ) ^ (-d : ℝ) * (cnt B.toSet N : ℝ) =
          ∏ i : Fin d, ((N : ℝ)⁻¹ * (Nat.card { k : ℤ | (N : ℝ)⁻¹ * (k : ℝ) ∈ (B.side i : Set ℝ) } : ℝ)) := by
      rw [Filter.eventually_atTop]
      refine ⟨1, fun N hN ↦ ?_⟩
      have hrpow : (N : ℝ) ^ (-d : ℝ) = ∏ _ : Fin d, (N : ℝ)⁻¹ := by
        have h_neg : (-d : ℝ) = -(d : ℝ) := by norm_cast
        rw [h_neg, Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_natCast, ← inv_pow,
          Finset.prod_const, Finset.card_fin]
      have heqv : { n : Fin d → ℤ | L N n ∈ B.toSet } ≃
          ∀ i : Fin d, { k : ℤ | (N : ℝ)⁻¹ * (k : ℝ) ∈ (B.side i : Set ℝ) } :=
        ⟨fun ⟨n, hn⟩ i ↦ ⟨n i, hn i⟩, fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩,
         fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      have hcnt : cnt B.toSet N =
          ∏ i : Fin d, Nat.card { k : ℤ | (N : ℝ)⁻¹ * (k : ℝ) ∈ (B.side i : Set ℝ) } := by
        dsimp only [cnt]
        rw [Nat.card_congr heqv, Nat.card_pi]
      rw [hrpow, hcnt, Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm h_eq_ev) ?_
    exact tendsto_finsetProd Finset.univ fun i _ ↦ h_interval (B.side i)
  have h_elem : ∀ {A : Set (EuclideanSpace' d)} (hA : IsElementary A),
      Filter.atTop.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-d : ℝ) * (cnt A N : ℝ)) (nhds hA.measure) := by
    intro A hA
    obtain ⟨T, hT_disj, hT_eq⟩ := hA.partition
    rw [hA.measure_eq hT_disj hT_eq]
    have h_sum_ev : ∀ᶠ N : ℕ in Filter.atTop,
        (N : ℝ) ^ (-d : ℝ) * (cnt A N : ℝ) =
          ∑ B ∈ T, (N : ℝ) ^ (-d : ℝ) * (cnt B.toSet N : ℝ) := by
      rw [Filter.eventually_atTop]
      refine ⟨1, fun N hN ↦ ?_⟩
      have h_box_fin : ∀ B : Box d, { n : Fin d → ℤ | L N n ∈ B.toSet }.Finite := fun B ↦
        h_fin (IsElementary.box B).isBounded N hN
      have h_union_eq : (T.biUnion fun B ↦ (h_box_fin B).toFinset : Set (Fin d → ℤ)) =
          { n : Fin d → ℤ | L N n ∈ A } := by
        ext n
        simp only [Finset.mem_coe, Finset.mem_biUnion, Set.Finite.mem_toFinset]
        simp [hT_eq]
      have h_disj_fin : (T : Set (Box d)).PairwiseDisjoint
          (fun B ↦ (h_box_fin B).toFinset) := by
        intro B₁ hB₁ B₂ hB₂ hne
        change Disjoint (h_box_fin B₁).toFinset (h_box_fin B₂).toFinset
        rw [Finset.disjoint_left]
        intro n hn₁ hn₂
        rw [Set.Finite.mem_toFinset] at hn₁ hn₂
        exact Set.disjoint_left.mp (hT_disj hB₁ hB₂ hne) hn₁ hn₂
      have h_cnt_eq : cnt A N = ∑ B ∈ T, cnt B.toSet N := by
        dsimp only [cnt]
        rw [Nat.card_coe_set_eq, ← h_union_eq, Set.ncard_coe_finset, Finset.card_biUnion h_disj_fin]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (h_box_fin B)]
      rw [h_cnt_eq, Nat.cast_sum, Finset.mul_sum]
    refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm h_sum_ev) ?_
    exact tendsto_finsetSum T fun B _ ↦ h_box B
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A, hA, hAE, hA_lt⟩ := Jordan_inner_le
    (show Jordan_inner_measure E - ε / 2 < Jordan_inner_measure E by linarith)
  obtain ⟨B, hB, hEB, hB_lt⟩ := le_Jordan_outer
    (show Jordan_outer_measure E < Jordan_outer_measure E + ε / 2 by linarith) hE.1
  rw [← hE.eq_inner] at hA_lt
  rw [← hE.eq_outer] at hB_lt
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (h_elem hA) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (h_elem hB) (ε / 2) (half_pos hε)
  refine ⟨max 1 (max N₁ N₂), fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hN)
  have hN_ge1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_ge2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have h1 := hN₁ N hN_ge1
  have h2 := hN₂ N hN_ge2
  rw [Real.dist_eq, abs_sub_lt_iff] at h1 h2
  have hcA : cnt A N ≤ cnt E N := h_mono hAE hE.1 N hN_pos
  have hcB : cnt E N ≤ cnt B N := h_mono hEB hB.isBounded N hN_pos
  have hrpow_nn : 0 ≤ (N : ℝ) ^ (-d : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have h_le1 : (N : ℝ) ^ (-d : ℝ) * (cnt A N : ℝ) ≤ (N : ℝ) ^ (-d : ℝ) * (cnt E N : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcA) hrpow_nn
  have h_le2 : (N : ℝ) ^ (-d : ℝ) * (cnt E N : ℝ) ≤ (N : ℝ) ^ (-d : ℝ) * (cnt B N : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcB) hrpow_nn
  change dist ((N : ℝ) ^ (-d : ℝ) * (Nat.card ↥(E ∩ Set.range (L N)) : ℝ)) hE.measure < ε
  rw [h_card_eq E N hN_pos, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A dyadic box at scale 2^(-n) with multi-index i: the half-open cube \[i/2^n, (i+1)/2^n). -/
noncomputable abbrev Box.dyadic {d:ℕ} (n:ℤ) (i:Fin d → ℤ) : Box d where
  side j := BoundedInterval.Ico ((i j)/2^n) ((i j + 1)/2^n)

/-- Lower metric entropy: count of dyadic boxes at scale n fully contained in E. -/
noncomputable abbrev metric_entropy_lower {d:ℕ} (E: Set (EuclideanSpace' d)) (n:ℤ) : ℕ := Nat.card { i:Fin d → ℤ | (Box.dyadic n i).toSet ⊆ E }

/-- Upper metric entropy: count of dyadic boxes at scale n that intersect E. -/
noncomputable abbrev metric_entropy_upper {d:ℕ} (E: Set (EuclideanSpace' d)) (n:ℤ) : ℕ := Nat.card { i:Fin d → ℤ | (Box.dyadic n i).toSet ∩ E ≠ ∅ }

private lemma dyadic_nonempty {d:ℕ} (n:ℤ) (i:Fin d → ℤ) :
    (Box.dyadic n i).toSet.Nonempty := by
  refine ⟨WithLp.toLp 2 (fun j ↦ (i j : ℝ) / (2 : ℝ) ^ n), fun j ↦ ?_⟩
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  change (i j : ℝ) / (2 : ℝ) ^ n ≤ (i j : ℝ) / (2 : ℝ) ^ n ∧
    (i j : ℝ) / (2 : ℝ) ^ n < ((i j : ℝ) + 1) / (2 : ℝ) ^ n
  exact ⟨le_rfl, div_lt_div_of_pos_right (by linarith) h2n⟩

private lemma dyadic_pairwiseDisjoint {d:ℕ} (n:ℤ) :
    Set.PairwiseDisjoint .univ (fun i : Fin d → ℤ ↦ (Box.dyadic n i).toSet) := by
  intro i₁ _ i₂ _ hne
  change Disjoint (Box.dyadic n i₁).toSet (Box.dyadic n i₂).toSet
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext j
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hmem : ∀ i : Fin d → ℤ, x ∈ (Box.dyadic n i).toSet → ⌊x j * (2 : ℝ) ^ n⌋ = i j := by
    intro i hx
    have hxj := hx j
    change (i j : ℝ) / (2 : ℝ) ^ n ≤ x j ∧ x j < ((i j : ℝ) + 1) / (2 : ℝ) ^ n at hxj
    rw [Int.floor_eq_iff]
    constructor
    · calc (i j : ℝ) = ((i j : ℝ) / (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by rw [div_mul_cancel₀ _ h2n.ne']
        _ ≤ x j * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hxj.1 h2n.le
    · calc x j * (2 : ℝ) ^ n < (((i j : ℝ) + 1) / (2 : ℝ) ^ n) * (2 : ℝ) ^ n :=
          mul_lt_mul_of_pos_right hxj.2 h2n
        _ = (i j : ℝ) + 1 := by rw [div_mul_cancel₀ _ h2n.ne']
  rw [← hmem i₁ hx₁, hmem i₂ hx₂]

private lemma dyadic_cover {d:ℕ} (n:ℤ) (x : EuclideanSpace' d) :
    ∃ i : Fin d → ℤ, x ∈ (Box.dyadic n i).toSet := by
  refine ⟨fun j ↦ ⌊x j * (2 : ℝ) ^ n⌋, fun j ↦ ?_⟩
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  change (⌊x j * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n ≤ x j ∧
    x j < ((⌊x j * (2 : ℝ) ^ n⌋ : ℝ) + 1) / (2 : ℝ) ^ n
  constructor
  · calc (⌊x j * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n
        ≤ (x j * (2 : ℝ) ^ n) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right (Int.floor_le _) h2n.le
      _ = x j := mul_div_cancel_right₀ _ h2n.ne'
  · calc x j = (x j * (2 : ℝ) ^ n) / (2 : ℝ) ^ n := (mul_div_cancel_right₀ _ h2n.ne').symm
      _ < ((⌊x j * (2 : ℝ) ^ n⌋ : ℝ) + 1) / (2 : ℝ) ^ n :=
          div_lt_div_of_pos_right (Int.lt_floor_add_one _) h2n

private lemma dyadic_volume {d:ℕ} (n:ℤ) (i:Fin d → ℤ) :
    |(Box.dyadic n i)|ᵥ = (2 : ℝ) ^ (-(d * n : ℤ)) := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hside : ∀ j : Fin d, |(Box.dyadic n i).side j|ₗ = (2 : ℝ) ^ (-n) := fun j ↦ by
    have hdiff : ((i j : ℝ) + 1) / (2 : ℝ) ^ n - (i j : ℝ) / (2 : ℝ) ^ n = (2 : ℝ) ^ (-n) := by
      rw [← sub_div, add_sub_cancel_left, one_div, zpow_neg]
    dsimp [Box.dyadic, BoundedInterval.length]
    rw [hdiff]
    exact max_eq_left (zpow_nonneg (by norm_num) (-n))
  calc |(Box.dyadic n i)|ᵥ = ∏ j : Fin d, |(Box.dyadic n i).side j|ₗ := rfl
    _ = ∏ _ : Fin d, (2 : ℝ) ^ (-n) := Finset.prod_congr rfl fun j _ ↦ hside j
    _ = ((2 : ℝ) ^ (-n)) ^ d := by rw [Finset.prod_const, Finset.card_fin]
    _ = (2 : ℝ) ^ ((-n) * (d : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
    _ = (2 : ℝ) ^ (-(d * n : ℤ)) := by ring_nf

private lemma dyadic_upper_fin {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) (n:ℤ) :
    { i : Fin d → ℤ | (Box.dyadic n i).toSet ∩ E ≠ ∅ }.Finite := by
  obtain ⟨R, hR⟩ := hE.subset_closedBall (0 : EuclideanSpace' d)
  let M : ℤ := ⌈(2 : ℝ) ^ n * max R 0⌉ + 1
  let box_fin : Set (Fin d → ℤ) := { i : Fin d → ℤ | ∀ j : Fin d, i j ∈ Set.Icc (-M) M }
  have h_box_fin : box_fin.Finite := by
    have h_inj : Function.Injective (fun i : box_fin ↦
        fun j : Fin d ↦ (⟨i.1 j, Finset.mem_Icc.mpr (i.2 j)⟩ : Finset.Icc (-M) M)) := by
      intro i₁ i₂ h
      apply Subtype.ext
      funext j
      exact congrArg Subtype.val (congr_fun h j)
    exact Finite.of_injective _ h_inj
  refine h_box_fin.subset fun i hi j ↦ ?_
  obtain ⟨x, hx_box, hx_E⟩ := Set.nonempty_iff_ne_empty.mpr hi
  have hball : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx_E
  have hj_norm : |x j| ≤ ‖x‖ := by
    have hsq : (x j) ^ 2 ≤ ∑ k : Fin d, (x k) ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ j)
    rw [EuclideanSpace'.norm_eq]
    exact (Real.sqrt_sq_eq_abs (x j)).symm.le.trans (Real.sqrt_le_sqrt hsq)
  have hj_le : |x j| ≤ max R 0 := hj_norm.trans (hball.trans (le_max_left R 0))
  have hx_bd := abs_le.mp hj_le
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hxj := hx_box j
  change (i j : ℝ) / (2 : ℝ) ^ n ≤ x j ∧ x j < ((i j : ℝ) + 1) / (2 : ℝ) ^ n at hxj
  have hi_le : (i j : ℝ) ≤ (2 : ℝ) ^ n * max R 0 := by
    calc (i j : ℝ) = ((i j : ℝ) / (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by rw [div_mul_cancel₀ _ h2n.ne']
      _ ≤ x j * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hxj.1 h2n.le
      _ ≤ max R 0 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hx_bd.2 h2n.le
      _ = (2 : ℝ) ^ n * max R 0 := mul_comm _ _
  have hi_ge : -((2 : ℝ) ^ n * max R 0) - 1 < (i j : ℝ) := by
    have h1 : x j * (2 : ℝ) ^ n < (i j : ℝ) + 1 := by
      calc x j * (2 : ℝ) ^ n < (((i j : ℝ) + 1) / (2 : ℝ) ^ n) * (2 : ℝ) ^ n :=
            mul_lt_mul_of_pos_right hxj.2 h2n
        _ = (i j : ℝ) + 1 := by rw [div_mul_cancel₀ _ h2n.ne']
    have h2 : -((2 : ℝ) ^ n * max R 0) ≤ x j * (2 : ℝ) ^ n := by
      calc -((2 : ℝ) ^ n * max R 0) = (-max R 0) * (2 : ℝ) ^ n := by ring
        _ ≤ x j * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hx_bd.1 h2n.le
    linarith
  have hM_ge : (2 : ℝ) ^ n * max R 0 + 1 ≤ (M : ℝ) := by
    have hceil := Int.le_ceil ((2 : ℝ) ^ n * max R 0)
    push_cast [M]
    linarith
  constructor
  · have h1 : -(M : ℝ) ≤ (i j : ℝ) := by linarith
    exact_mod_cast h1
  · have h2 : (i j : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast h2

private lemma dyadic_lower_fin {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) (n:ℤ) :
    { i : Fin d → ℤ | (Box.dyadic n i).toSet ⊆ E }.Finite := by
  refine (dyadic_upper_fin hE n).subset fun i hi ↦ ?_
  obtain ⟨x, hx⟩ := dyadic_nonempty n i
  exact Set.nonempty_iff_ne_empty.mp ⟨x, hx, hi hx⟩

private lemma dyadic_elem_approx {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) (n:ℤ) :
    ∃ hA : IsElementary (⋃ i ∈ (dyadic_lower_fin hE n).toFinset, (Box.dyadic n i).toSet),
    ∃ hB : IsElementary (⋃ i ∈ (dyadic_upper_fin hE n).toFinset, (Box.dyadic n i).toSet),
      (⋃ i ∈ (dyadic_lower_fin hE n).toFinset, (Box.dyadic n i).toSet) ⊆ E ∧
      E ⊆ (⋃ i ∈ (dyadic_upper_fin hE n).toFinset, (Box.dyadic n i).toSet) ∧
      hA.measure = (2 : ℝ) ^ (-(d * n : ℤ)) * (metric_entropy_lower E n : ℝ) ∧
      hB.measure = (2 : ℝ) ^ (-(d * n : ℤ)) * (metric_entropy_upper E n : ℝ) := by
  have hfin_lo := dyadic_lower_fin hE n
  have hfin_up := dyadic_upper_fin hE n
  let I_lo := hfin_lo.toFinset
  let I_up := hfin_up.toFinset
  have hA : IsElementary (⋃ i ∈ I_lo, (Box.dyadic n i).toSet) :=
    IsElementary.iUnion_box I_lo (Box.dyadic n)
  have hB : IsElementary (⋃ i ∈ I_up, (Box.dyadic n i).toSet) :=
    IsElementary.iUnion_box I_up (Box.dyadic n)
  refine ⟨hA, hB, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    exact (hfin_lo.mem_toFinset.mp hi) hxi
  · intro x hx
    obtain ⟨i, hxi⟩ := dyadic_cover n x
    refine Set.mem_iUnion₂.mpr ⟨i, hfin_up.mem_toFinset.mpr ?_, hxi⟩
    exact Set.nonempty_iff_ne_empty.mp ⟨x, hxi, hx⟩
  · have hdisj : (I_lo : Set (Fin d → ℤ)).PairwiseDisjoint (fun i ↦ (Box.dyadic n i).toSet) :=
      (dyadic_pairwiseDisjoint n).subset (Set.subset_univ _)
    rw [IsElementary.measure_iUnion_box_eq I_lo (Box.dyadic n) hdisj hA]
    simp_rw [dyadic_volume n]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    dsimp [I_lo, metric_entropy_lower]
    exact (Set.ncard_eq_toFinset_card _ hfin_lo).symm
  · have hdisj : (I_up : Set (Fin d → ℤ)).PairwiseDisjoint (fun i ↦ (Box.dyadic n i).toSet) :=
      (dyadic_pairwiseDisjoint n).subset (Set.subset_univ _)
    rw [IsElementary.measure_iUnion_box_eq I_up (Box.dyadic n) hdisj hB]
    simp_rw [dyadic_volume n]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    dsimp [I_up, metric_entropy_upper]
    exact (Set.ncard_eq_toFinset_card _ hfin_up).symm

private lemma dyadic_step_tendsto_zero :
    Filter.atTop.Tendsto (fun n : ℤ ↦ (2 : ℝ) ^ (-n : ℤ)) (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨(N : ℤ), fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (zpow_pos (by norm_num) _)]
  have hle : (2 : ℝ) ^ (-n) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have heq : (2 : ℝ) ^ (-(N : ℤ)) = (1 / 2 : ℝ) ^ N := by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
  linarith

private lemma dyadic_lim_of_isElementary {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) :
    Filter.atTop.Tendsto (fun n : ℤ ↦ (2 : ℝ) ^ (-(d * n : ℤ)) * (metric_entropy_lower A n : ℝ))
      (nhds hA.measure) ∧
    Filter.atTop.Tendsto (fun n : ℤ ↦ (2 : ℝ) ^ (-(d * n : ℤ)) * (metric_entropy_upper A n : ℝ))
      (nhds hA.measure) := by
  obtain ⟨T, hT_disj, hT_eq⟩ := hA.partition
  let B_plus : Box d → ℤ → Box d := fun B n ↦
    ⟨fun j ↦ BoundedInterval.Icc ((B.side j).a - (2 : ℝ) ^ (-n)) ((B.side j).b + (2 : ℝ) ^ (-n))⟩
  let B_minus : Box d → ℤ → Box d := fun B n ↦
    ⟨fun j ↦ BoundedInterval.Ioo ((B.side j).a + (2 : ℝ) ^ (-n)) ((B.side j).b - (2 : ℝ) ^ (-n))⟩
  have h_plus_lim : ∀ B : Box d,
      Filter.atTop.Tendsto (fun n : ℤ ↦ |B_plus B n|ᵥ) (nhds |B|ᵥ) := fun B ↦ by
    refine tendsto_finsetProd Finset.univ fun j _ ↦ ?_
    have hcont : Continuous (fun r : ℝ ↦ max ((B.side j).b - (B.side j).a + 2 * r) 0) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).max continuous_const)
    have h0 : max ((B.side j).b - (B.side j).a + 2 * (0 : ℝ)) 0 = |B.side j|ₗ := by
      dsimp [BoundedInterval.length]; ring_nf
    have heq : (fun n : ℤ ↦ |(B_plus B n).side j|ₗ) =
        fun n : ℤ ↦ max ((B.side j).b - (B.side j).a + 2 * (2 : ℝ) ^ (-n)) 0 := by
      ext n
      dsimp [B_plus, BoundedInterval.length]
      ring_nf
    rw [heq, ← h0]
    exact (hcont.tendsto 0).comp dyadic_step_tendsto_zero
  have h_minus_lim : ∀ B : Box d,
      Filter.atTop.Tendsto (fun n : ℤ ↦ |B_minus B n|ᵥ) (nhds |B|ᵥ) := fun B ↦ by
    refine tendsto_finsetProd Finset.univ fun j _ ↦ ?_
    have hcont : Continuous (fun r : ℝ ↦ max ((B.side j).b - (B.side j).a - 2 * r) 0) :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const)
    have h0 : max ((B.side j).b - (B.side j).a - 2 * (0 : ℝ)) 0 = |B.side j|ₗ := by
      dsimp [BoundedInterval.length]; ring_nf
    have heq : (fun n : ℤ ↦ |(B_minus B n).side j|ₗ) =
        fun n : ℤ ↦ max ((B.side j).b - (B.side j).a - 2 * (2 : ℝ) ^ (-n)) 0 := by
      ext n
      dsimp [B_minus, BoundedInterval.length]
      ring_nf
    rw [heq, ← h0]
    exact (hcont.tendsto 0).comp dyadic_step_tendsto_zero
  have h_lower_bd : ∀ n : ℤ,
      ∑ B ∈ T, |B_minus B n|ᵥ ≤ (2 : ℝ) ^ (-(d * n : ℤ)) * (metric_entropy_lower A n : ℝ) ∧
      (2 : ℝ) ^ (-(d * n : ℤ)) * (metric_entropy_lower A n : ℝ) ≤ hA.measure := by
    intro n
    obtain ⟨hE_lo, _, h_sub_A, _, hm_lo, _⟩ := dyadic_elem_approx hA.isBounded n
    rw [← hm_lo]
    refine ⟨?_, IsElementary.measure_mono hE_lo hA h_sub_A⟩
    have hU_elem : IsElementary (⋃ B ∈ T, (B_minus B n).toSet) :=
      IsElementary.iUnion_box T (fun B ↦ B_minus B n)
    have h_Bm_sub_B : ∀ B : Box d, (B_minus B n).toSet ⊆ B.toSet := by
      intro B y hy j
      apply (B.side j).Ioo_subset
      have hyj := hy j
      change (B.side j).a + (2 : ℝ) ^ (-n) < y j ∧ y j < (B.side j).b - (2 : ℝ) ^ (-n) at hyj
      have h2nn : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) (-n)
      constructor <;> linarith
    have hU_disj : (T : Set (Box d)).PairwiseDisjoint (fun B ↦ (B_minus B n).toSet) := by
      intro B₁ hB₁ B₂ hB₂ hne
      exact (hT_disj hB₁ hB₂ hne).mono (h_Bm_sub_B B₁) (h_Bm_sub_B B₂)
    have hU_meas := IsElementary.measure_iUnion_box_eq T (fun B ↦ B_minus B n) hU_disj hU_elem
    have hU_sub : (⋃ B ∈ T, (B_minus B n).toSet) ⊆
        ⋃ i ∈ (dyadic_lower_fin hA.isBounded n).toFinset, (Box.dyadic n i).toSet := by
      intro y hy
      obtain ⟨B, hBT, hyB⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨i, hyi⟩ := dyadic_cover n y
      have h2nn : (0 : ℝ) < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) (-n)
      have hdy_sub : (Box.dyadic n i).toSet ⊆ B.toSet := by
        intro z hz j
        apply (B.side j).Ioo_subset
        have hzj := hz j
        have hyj' := hyi j
        have hyBm := hyB j
        change (i j : ℝ) / (2 : ℝ) ^ n ≤ z j ∧ z j < ((i j : ℝ) + 1) / (2 : ℝ) ^ n at hzj
        change (i j : ℝ) / (2 : ℝ) ^ n ≤ y j ∧ y j < ((i j : ℝ) + 1) / (2 : ℝ) ^ n at hyj'
        change (B.side j).a + (2 : ℝ) ^ (-n) < y j ∧ y j < (B.side j).b - (2 : ℝ) ^ (-n) at hyBm
        have hwidth : ((i j : ℝ) + 1) / (2 : ℝ) ^ n = (i j : ℝ) / (2 : ℝ) ^ n + (2 : ℝ) ^ (-n) := by
          rw [add_div, one_div, zpow_neg]
        rw [hwidth] at hzj hyj'
        constructor <;> linarith
      have hi_mem : i ∈ (dyadic_lower_fin hA.isBounded n).toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact fun z hz ↦ hT_eq ▸ Set.mem_iUnion₂.mpr ⟨B, hBT, hdy_sub hz⟩
      exact Set.mem_iUnion₂.mpr ⟨i, hi_mem, hyi⟩
    rw [← hU_meas]
    exact IsElementary.measure_mono hU_elem hE_lo hU_sub
  have h_upper_bd : ∀ n : ℤ,
      hA.measure ≤ (2 : ℝ) ^ (-(d * n : ℤ)) * (metric_entropy_upper A n : ℝ) ∧
      (2 : ℝ) ^ (-(d * n : ℤ)) * (metric_entropy_upper A n : ℝ) ≤ ∑ B ∈ T, |B_plus B n|ᵥ := by
    intro n
    obtain ⟨_, hE_up, _, h_A_sub, _, hm_up⟩ := dyadic_elem_approx hA.isBounded n
    rw [← hm_up]
    refine ⟨IsElementary.measure_mono hA hE_up h_A_sub, ?_⟩
    have hU_elem : IsElementary (⋃ B ∈ T, (B_plus B n).toSet) :=
      IsElementary.iUnion_box T (fun B ↦ B_plus B n)
    have h_sub_U : (⋃ i ∈ (dyadic_upper_fin hA.isBounded n).toFinset, (Box.dyadic n i).toSet) ⊆
        ⋃ B ∈ T, (B_plus B n).toSet := by
      intro y hy
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hy
      rw [Set.Finite.mem_toFinset] at hi
      obtain ⟨x, hxi, hxA⟩ := Set.nonempty_iff_ne_empty.mpr hi
      rw [hT_eq] at hxA
      obtain ⟨B, hBT, hxB⟩ := Set.mem_iUnion₂.mp hxA
      refine Set.mem_iUnion₂.mpr ⟨B, hBT, fun j ↦ ?_⟩
      have hxj := hxB j
      have hxb := (B.side j).subset_Icc _ hxj
      have hxi' := hxi j
      have hyi' := hyi j
      change (i j : ℝ) / (2 : ℝ) ^ n ≤ x j ∧ x j < ((i j : ℝ) + 1) / (2 : ℝ) ^ n at hxi'
      change (i j : ℝ) / (2 : ℝ) ^ n ≤ y j ∧ y j < ((i j : ℝ) + 1) / (2 : ℝ) ^ n at hyi'
      change (B.side j).a - (2 : ℝ) ^ (-n) ≤ y j ∧ y j ≤ (B.side j).b + (2 : ℝ) ^ (-n)
      have hwidth : ((i j : ℝ) + 1) / (2 : ℝ) ^ n = (i j : ℝ) / (2 : ℝ) ^ n + (2 : ℝ) ^ (-n) := by
        rw [add_div, one_div, zpow_neg]
      rw [hwidth] at hxi' hyi'
      constructor <;> linarith [hxb.1, hxb.2]
    exact (IsElementary.measure_mono hE_up hU_elem h_sub_U).trans
      (IsElementary.measure_iUnion_box_le T (fun B ↦ B_plus B n) hU_elem)
  have hsum_minus : Filter.atTop.Tendsto (fun n : ℤ ↦ ∑ B ∈ T, |B_minus B n|ᵥ) (nhds hA.measure) := by
    rw [hA.measure_eq hT_disj hT_eq]
    exact tendsto_finsetSum T fun B _ ↦ h_minus_lim B
  have hsum_plus : Filter.atTop.Tendsto (fun n : ℤ ↦ ∑ B ∈ T, |B_plus B n|ᵥ) (nhds hA.measure) := by
    rw [hA.measure_eq hT_disj hT_eq]
    exact tendsto_finsetSum T fun B _ ↦ h_plus_lim B
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsum_minus tendsto_const_nhds
      (fun n ↦ (h_lower_bd n).1) (fun n ↦ (h_lower_bd n).2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_plus
      (fun n ↦ (h_upper_bd n).1) (fun n ↦ (h_upper_bd n).2)

private lemma dyadic_lim_lower {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: JordanMeasurable E) :
    Filter.atTop.Tendsto (fun n ↦ (2:ℝ)^(-(d*n:ℤ)) * (metric_entropy_lower E n)) (nhds hE.measure) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A, hA, hAE, hA_lt⟩ := Jordan_inner_le
    (show Jordan_inner_measure E - ε / 2 < Jordan_inner_measure E by linarith)
  rw [← hE.eq_inner] at hA_lt
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (dyadic_lim_of_isElementary hA).1
    (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn_dist := hN₀ n hn
  rw [Real.dist_eq, abs_lt] at hn_dist
  have h_mono : metric_entropy_lower A n ≤ metric_entropy_lower E n := by
    dsimp [metric_entropy_lower]
    exact Set.ncard_le_ncard (fun i hi ↦ hi.trans hAE) (dyadic_lower_fin hE.1 n)
  obtain ⟨hA_E, _, hA_E_sub, _, hm_lo, _⟩ := dyadic_elem_approx hE.1 n
  have h_le_E : (2 : ℝ) ^ (-(d * n : ℤ)) * (metric_entropy_lower E n : ℝ) ≤ hE.measure := by
    rw [← hm_lo, hE.eq_inner]
    exact le_Jordan_inner hA_E hA_E_sub hE.1
  have h_ge_A : (2 : ℝ) ^ (-(d * n : ℤ)) * (metric_entropy_lower A n : ℝ) ≤
      (2 : ℝ) ^ (-(d * n : ℤ)) * (metric_entropy_lower E n : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h_mono) (zpow_nonneg (by norm_num) _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma dyadic_lim_upper {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: JordanMeasurable E) :
    Filter.atTop.Tendsto (fun n ↦ (2:ℝ)^(-(d*n:ℤ)) * (metric_entropy_upper E n)) (nhds hE.measure) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB, hEB, hB_lt⟩ := le_Jordan_outer
    (show Jordan_outer_measure E < Jordan_outer_measure E + ε / 2 by linarith) hE.1
  rw [← hE.eq_outer] at hB_lt
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (dyadic_lim_of_isElementary hB).2
    (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn_dist := hN₀ n hn
  rw [Real.dist_eq, abs_lt] at hn_dist
  have h_mono : metric_entropy_upper E n ≤ metric_entropy_upper B n := by
    dsimp [metric_entropy_upper]
    refine Set.ncard_le_ncard (fun i hi ↦ ?_) (dyadic_upper_fin hB.isBounded n)
    change (Box.dyadic n i).toSet ∩ E ≠ ∅ at hi
    obtain ⟨x, hx1, hx2⟩ := Set.nonempty_iff_ne_empty.mpr hi
    exact Set.nonempty_iff_ne_empty.mp ⟨x, hx1, hEB hx2⟩
  obtain ⟨_, hB_E, _, hEB_E, _, hm_up⟩ := dyadic_elem_approx hE.1 n
  have h_ge_E : hE.measure ≤ (2 : ℝ) ^ (-(d * n : ℤ)) * (metric_entropy_upper E n : ℝ) := by
    rw [← hm_up, hE.eq_outer]
    exact Jordan_outer_le hB_E hEB_E
  have h_le_B : (2 : ℝ) ^ (-(d * n : ℤ)) * (metric_entropy_upper E n : ℝ) ≤
      (2 : ℝ) ^ (-(d * n : ℤ)) * (metric_entropy_upper B n : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h_mono) (zpow_nonneg (by norm_num) _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Exercise 1.1.14 -/
-- Jordan measurability is characterized by convergence of scaled dyadic metric entropy difference to zero.
theorem JordanMeasure.iff {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) :
  JordanMeasurable E ↔ Filter.atTop.Tendsto (fun n ↦ (2:ℝ)^(-(d*n:ℤ)) * ((metric_entropy_upper E n - metric_entropy_lower E n))) (nhds 0) := by
  -- [Exercise solution]
  constructor
  · intro hJM
    have hsub := (dyadic_lim_upper hJM).sub (dyadic_lim_lower hJM)
    rw [sub_self] at hsub
    simpa only [mul_sub] using hsub
  · intro h_lim
    refine ⟨hE, le_antisymm (Jordan_inner_le_outer hE) (le_of_forall_pos_le_add fun ε hε ↦ ?_)⟩
    rw [Metric.tendsto_atTop] at h_lim
    obtain ⟨n, hn⟩ := h_lim ε hε
    have hnn := hn n le_rfl
    rw [Real.dist_eq, sub_zero] at hnn
    obtain ⟨hA, hB, hAE, hEB, hmA, hmB⟩ := dyadic_elem_approx hE n
    have h_diff_le : hB.measure - hA.measure ≤ ε := by
      rw [hmB, hmA, ← mul_sub]
      exact (le_abs_self _).trans hnn.le
    have h_in := le_Jordan_inner hA hAE hE
    have h_out := Jordan_outer_le hB hEB
    linarith

/-- Jordan measure equals the limit of scaled lower metric entropy. -/
theorem JordanMeasure.eq_lim_lower {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: JordanMeasurable E) :
   Filter.atTop.Tendsto (fun n ↦ (2:ℝ)^(-(d*n:ℤ)) * (metric_entropy_lower E n)) (nhds hE.measure) := by
  -- [Exercise solution]
  exact dyadic_lim_lower hE

/-- Jordan measure equals the limit of scaled upper metric entropy. -/
theorem JordanMeasure.eq_lim_upper {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: JordanMeasurable E) :
   Filter.atTop.Tendsto (fun n ↦ (2:ℝ)^(-(d*n:ℤ)) * (metric_entropy_upper E n)) (nhds hE.measure) := by
  -- [Exercise solution]
  exact dyadic_lim_upper hE

private lemma measure_uniq_aux {d:ℕ} (m0 : Set (EuclideanSpace' d) → ℝ)
    (hm0_nonneg : ∀ E, JordanMeasurable E → 0 ≤ m0 E)
    (hm0_add : ∀ {E F : Set (EuclideanSpace' d)}, JordanMeasurable E → JordanMeasurable F →
      Disjoint E F → m0 (E ∪ F) = m0 E + m0 F)
    (hm0_trans : ∀ {E : Set (EuclideanSpace' d)}, JordanMeasurable E → ∀ x, m0 (E + {x}) = m0 E) :
    0 ≤ m0 (Box.unit_cube d).toSet ∧
      ∀ E : Set (EuclideanSpace' d), (hE : JordanMeasurable E) →
        m0 E = m0 (Box.unit_cube d).toSet * hE.measure := by
  classical
  set c : ℝ := m0 (Box.unit_cube d).toSet
  have hc_nonneg : 0 ≤ c := hm0_nonneg _ (IsElementary.box _).jordanMeasurable
  have hm0_empty : m0 ∅ = 0 := by
    have h := hm0_add (JordanMeasurable.empty d) (JordanMeasurable.empty d)
      (Set.disjoint_left.mpr fun _ h _ ↦ h)
    rw [Set.union_empty] at h
    linarith
  have hm0_mono : ∀ {E F : Set (EuclideanSpace' d)}, JordanMeasurable E → JordanMeasurable F →
      E ⊆ F → m0 E ≤ m0 F := by
    intro E F hE hF hEF
    have h1 := hm0_add hE (hF.sdiff hE) disjoint_sdiff_self_right
    rw [Set.union_sdiff_cancel hEF] at h1
    have hnn := hm0_nonneg (F \ E) (hF.sdiff hE)
    linarith
  have hm0_elem : ∀ (E : Set (EuclideanSpace' d)) (hE : IsElementary E),
      m0 E = c * hE.measure :=
    (elem_measure_uniq m0 (fun E hE ↦ hm0_nonneg E hE.jordanMeasurable)
      (fun hE hF hdisj ↦ hm0_add hE.jordanMeasurable hF.jordanMeasurable hdisj)
      (fun hE x ↦ hm0_trans hE.jordanMeasurable x)).2
  refine ⟨hc_nonneg, fun E hE ↦ ?_⟩
  refine le_antisymm ?_ ?_ <;> refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  · have hε' : 0 < ε / (c + 1) := by positivity
    have h12 := (JordanMeasurable.equiv hE.1).out 1 2
    obtain ⟨A, B, hA, hB, hAE, hEB, hdiff⟩ := h12.mp hE (ε / (c + 1)) hε'
    have hmB : m0 B = c * hB.measure := hm0_elem B hB
    have h_mono2 : m0 E ≤ m0 B := hm0_mono hE hB.jordanMeasurable hEB
    have hA_meas : hA.measure ≤ hE.measure := by
      rw [← JordanMeasurable.mes_of_elementary hA]
      exact JordanMeasurable.mono hA.jordanMeasurable hE hAE
    have hdiff_eq : hB.measure - hA.measure = (hB.sdiff hA).measure := by
      have hadd' := IsElementary.measure_of_disjUnion hA (hB.sdiff hA) disjoint_sdiff_self_right
      have heq' := IsElementary.measure_eq_of_set_eq (hA.union (hB.sdiff hA)) hB
        (Set.union_sdiff_cancel (hAE.trans hEB))
      linarith
    have hcdiff : c * (hB.measure - hA.measure) ≤ ε := by
      calc c * (hB.measure - hA.measure)
          ≤ c * (ε / (c + 1)) := mul_le_mul_of_nonneg_left (hdiff_eq ▸ hdiff) hc_nonneg
        _ = ε * (c / (c + 1)) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hε.le
        _ = ε := mul_one _
    have hcA : c * hA.measure ≤ c * hE.measure := mul_le_mul_of_nonneg_left hA_meas hc_nonneg
    rw [mul_sub] at hcdiff
    linarith
  · have hε' : 0 < ε / (c + 1) := by positivity
    have h12 := (JordanMeasurable.equiv hE.1).out 1 2
    obtain ⟨A, B, hA, hB, hAE, hEB, hdiff⟩ := h12.mp hE (ε / (c + 1)) hε'
    have hmA : m0 A = c * hA.measure := hm0_elem A hA
    have h_mono1 : m0 A ≤ m0 E := hm0_mono hA.jordanMeasurable hE hAE
    have hB_meas : hE.measure ≤ hB.measure := by
      rw [← JordanMeasurable.mes_of_elementary hB]
      exact JordanMeasurable.mono hE hB.jordanMeasurable hEB
    have hdiff_eq : hB.measure - hA.measure = (hB.sdiff hA).measure := by
      have hadd' := IsElementary.measure_of_disjUnion hA (hB.sdiff hA) disjoint_sdiff_self_right
      have heq' := IsElementary.measure_eq_of_set_eq (hA.union (hB.sdiff hA)) hB
        (Set.union_sdiff_cancel (hAE.trans hEB))
      linarith
    have hcdiff : c * (hB.measure - hA.measure) ≤ ε := by
      calc c * (hB.measure - hA.measure)
          ≤ c * (ε / (c + 1)) := mul_le_mul_of_nonneg_left (hdiff_eq ▸ hdiff) hc_nonneg
        _ = ε * (c / (c + 1)) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hε.le
        _ = ε := mul_one _
    have hcB : c * hE.measure ≤ c * hB.measure := mul_le_mul_of_nonneg_left hB_meas hc_nonneg
    rw [mul_sub] at hcdiff
    linarith

/-- Exercise 1.1.15 (Uniqueness of Jordan measure) -/
theorem JordanMeasure.measure_uniq {d:ℕ} {m': (E: Set (EuclideanSpace' d)) → (JordanMeasurable E) → ℝ}
  (hnonneg: ∀ E: Set (EuclideanSpace' d), ∀ hE: JordanMeasurable E, m' E hE ≥ 0)
  (hadd: ∀ E F: Set (EuclideanSpace' d), ∀ (hE: JordanMeasurable E) (hF: JordanMeasurable F),
   Disjoint E F → m' (E ∪ F) (hE.union hF) = m' E hE + m' F hF)
  (htrans: ∀ E: Set (EuclideanSpace' d), ∀ (hE: JordanMeasurable E) (x: EuclideanSpace' d), m' (E + {x}) (hE.translate x) = m' E hE) : ∃ c, c ≥ 0 ∧ ∀ E: Set (EuclideanSpace' d), ∀ hE: JordanMeasurable E, m' E hE = c * hE.measure := by
  -- [Exercise solution]
  classical
  let m0 : Set (EuclideanSpace' d) → ℝ := fun E ↦ if h : JordanMeasurable E then m' E h else 0
  have hm0_eq : ∀ {E : Set (EuclideanSpace' d)} (hE : JordanMeasurable E), m0 E = m' E hE :=
    fun {E} hE ↦ by dsimp only [m0]; split_ifs; rfl
  obtain ⟨hc_nn, hc⟩ := measure_uniq_aux m0
    (fun E hE ↦ by rw [hm0_eq hE]; exact hnonneg E hE)
    (fun {E F} hE hF hdisj ↦ by rw [hm0_eq (hE.union hF), hm0_eq hE, hm0_eq hF]; exact hadd E F hE hF hdisj)
    (fun {E} hE x ↦ by rw [hm0_eq (hE.translate x), hm0_eq hE]; exact htrans E hE x)
  exact ⟨m0 (Box.unit_cube d).toSet, hc_nn, fun E hE ↦ by rw [← hm0_eq hE]; exact hc E hE⟩

/-- With unit cube normalization, the unique such function equals Jordan measure. -/
theorem JordanMeasure.measure_uniq' {d:ℕ} {m': (E: Set (EuclideanSpace' d)) → (JordanMeasurable E) → ℝ}
  (hnonneg: ∀ E: Set (EuclideanSpace' d), ∀ hE: JordanMeasurable E, m' E hE ≥ 0)
  (hadd: ∀ E F: Set (EuclideanSpace' d), ∀ (hE: JordanMeasurable E) (hF: JordanMeasurable F),
   Disjoint E F → m' (E ∪ F) (hE.union hF) = m' E hE + m' F hF)
  (htrans: ∀ E: Set (EuclideanSpace' d), ∀ (hE: JordanMeasurable E) (x: EuclideanSpace' d), m' (E + {x}) (hE.translate x) = m' E hE)
  (hcube : m' (Box.unit_cube d) (IsElementary.box _).jordanMeasurable = 1) :
  ∀ E: Set (EuclideanSpace' d), ∀ hE: JordanMeasurable E, m' E hE = hE.measure := by
  -- [Exercise solution]
  obtain ⟨c, _, hc⟩ := JordanMeasure.measure_uniq hnonneg hadd htrans
  have h_cube_elem : IsElementary (Box.unit_cube d).toSet := IsElementary.box (Box.unit_cube d)
  have h_cube_meas : h_cube_elem.jordanMeasurable.measure = 1 := by
    rw [JordanMeasurable.mes_of_elementary h_cube_elem, IsElementary.measure_of_box]
    simp [Box.volume, BoundedInterval.length]
  have hc1 : c = 1 := by
    have := hc (Box.unit_cube d).toSet h_cube_elem.jordanMeasurable
    rw [hcube, h_cube_meas, mul_one] at this
    exact this.symm
  intro E hE
  rw [hc E hE, hc1, one_mul]


/-- The Cartesian product of bounded sets is bounded. -/
lemma EuclideanSpace'.norm_prod_equiv_symm {d₁ d₂:ℕ}
    (y : EuclideanSpace' d₁) (z : EuclideanSpace' d₂) :
    ‖(EuclideanSpace'.prod_equiv d₁ d₂).symm (y, z)‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  have hy : 0 ≤ ∑ i : Fin d₁, (y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz : 0 ≤ ∑ j : Fin d₂, (z j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : 0 ≤ ∑ i : Fin (d₁ + d₂), ((EuclideanSpace'.prod_equiv d₁ d₂).symm (y, z) i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [EuclideanSpace'.norm_eq, Real.sq_sqrt hsum, Real.sq_sqrt hy, Real.sq_sqrt hz]
  rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    have : Fin.castAdd d₂ i = ⟨(i : ℕ), Nat.lt_add_right d₂ hi⟩ := by
      ext; simp [Fin.castAdd]
    rw [this, EuclideanSpace'.prod_equiv_symm_apply_left y z hi]
  · apply Finset.sum_congr rfl
    intro j _
    have hj := j.isLt
    have : Fin.natAdd d₁ j = ⟨d₁ + (j : ℕ), Nat.add_lt_add_left hj d₁⟩ := by
      ext; simp [Fin.natAdd]
    rw [this, EuclideanSpace'.prod_equiv_symm_apply_right y z hj]

lemma EuclideanSpace'.prod_mono {d₁ d₂:ℕ}
    {E₁ E₁' : Set (EuclideanSpace' d₁)} {E₂ E₂' : Set (EuclideanSpace' d₂)}
    (h₁ : E₁ ⊆ E₁') (h₂ : E₂ ⊆ E₂') :
    EuclideanSpace'.prod E₁ E₂ ⊆ EuclideanSpace'.prod E₁' E₂' :=
  Set.image_mono (Set.prod_mono h₁ h₂)

lemma EuclideanSpace'.prod_isBounded {d₁ d₂:ℕ}
    {E₁ : Set (EuclideanSpace' d₁)} {E₂ : Set (EuclideanSpace' d₂)}
    (hE₁ : Bornology.IsBounded E₁) (hE₂ : Bornology.IsBounded E₂) :
    Bornology.IsBounded (EuclideanSpace'.prod E₁ E₂) := by
  rw [Metric.isBounded_iff_subset_closedBall 0] at hE₁ hE₂ ⊢
  obtain ⟨M₁, hM₁⟩ := hE₁
  obtain ⟨M₂, hM₂⟩ := hE₂
  refine ⟨Real.sqrt (M₁ ^ 2 + M₂ ^ 2), ?_⟩
  intro x hx
  obtain ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩ := hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hy' : ‖y‖ ≤ M₁ := by
    have := hM₁ hy
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have hz' : ‖z‖ ≤ M₂ := by
    have := hM₂ hz
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have : ‖(EuclideanSpace'.prod_equiv d₁ d₂).symm (y, z)‖ ^ 2 ≤ M₁ ^ 2 + M₂ ^ 2 := by
    rw [EuclideanSpace'.norm_prod_equiv_symm]
    nlinarith [norm_nonneg y, norm_nonneg z]
  nlinarith [Real.sqrt_nonneg (M₁ ^ 2 + M₂ ^ 2),
    Real.sq_sqrt (add_nonneg (sq_nonneg M₁) (sq_nonneg M₂)),
    norm_nonneg ((EuclideanSpace'.prod_equiv d₁ d₂).symm (y, z))]

/-- Outer Jordan measure of a product is at most the product of the measures. -/
lemma Jordan_outer_measure_prod_le {d₁ d₂:ℕ} {E₁: Set (EuclideanSpace' d₁)}
    {E₂: Set (EuclideanSpace' d₂)} (hE₁: JordanMeasurable E₁) (hE₂: JordanMeasurable E₂) :
    Jordan_outer_measure (EuclideanSpace'.prod E₁ E₂) ≤ hE₁.measure * hE₂.measure := by
  have hμ₁ : 0 ≤ hE₁.measure := JordanMeasurable.nonneg hE₁
  have hμ₂ : 0 ≤ hE₂.measure := JordanMeasurable.nonneg hE₂
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := min (1 : ℝ) (ε / (hE₁.measure + hE₂.measure + 1)) with hδdef
  have hden : (0 : ℝ) < hE₁.measure + hE₂.measure + 1 := by positivity
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε hden)
  have hm₁ : Jordan_outer_measure E₁ < hE₁.measure + δ := by
    rw [← hE₁.eq_outer]; exact lt_add_of_pos_right _ hδpos
  have hm₂ : Jordan_outer_measure E₂ < hE₂.measure + δ := by
    rw [← hE₂.eq_outer]; exact lt_add_of_pos_right _ hδpos
  obtain ⟨A, hA, hAE, hAμ⟩ := le_Jordan_outer hm₁ hE₁.1
  obtain ⟨B, hB, hBF, hBμ⟩ := le_Jordan_outer hm₂ hE₂.1
  have hprod_le : Jordan_outer_measure (EuclideanSpace'.prod E₁ E₂) ≤
      (hA.prod hB).measure :=
    Jordan_outer_le (hA.prod hB) (EuclideanSpace'.prod_mono hAE hBF)
  rw [IsElementary.measure_of_prod hA hB] at hprod_le
  have hA_nn : 0 ≤ hA.measure := IsElementary.measure_nonneg hA
  have hB_nn : 0 ≤ hB.measure := IsElementary.measure_nonneg hB
  have hmul : hA.measure * hB.measure ≤
      (hE₁.measure + δ) * (hE₂.measure + δ) :=
    mul_le_mul (le_of_lt hAμ) (le_of_lt hBμ) hB_nn (add_nonneg hμ₁ hδpos.le)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (hE₁.measure + hE₂.measure + 1) ≤ ε :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hexp : (hE₁.measure + δ) * (hE₂.measure + δ) ≤
      hE₁.measure * hE₂.measure + ε := by
    calc
      (hE₁.measure + δ) * (hE₂.measure + δ)
          = hE₁.measure * hE₂.measure + δ * (hE₁.measure + hE₂.measure + δ) := by ring
      _ ≤ hE₁.measure * hE₂.measure + δ * (hE₁.measure + hE₂.measure + 1) := by
          nlinarith [hμ₁, hμ₂, hδpos.le, hδ1]
      _ ≤ hE₁.measure * hE₂.measure + ε := by nlinarith
  linarith

/-- Inner Jordan measure of a product is at least the product of the measures. -/
lemma Jordan_inner_measure_prod_ge {d₁ d₂:ℕ} {E₁: Set (EuclideanSpace' d₁)}
    {E₂: Set (EuclideanSpace' d₂)} (hE₁: JordanMeasurable E₁) (hE₂: JordanMeasurable E₂) :
    hE₁.measure * hE₂.measure ≤ Jordan_inner_measure (EuclideanSpace'.prod E₁ E₂) := by
  have hμ₁ : 0 ≤ hE₁.measure := JordanMeasurable.nonneg hE₁
  have hμ₂ : 0 ≤ hE₂.measure := JordanMeasurable.nonneg hE₂
  have hbound := EuclideanSpace'.prod_isBounded hE₁.1 hE₂.1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_cases h0 : hE₁.measure = 0 ∨ hE₂.measure = 0
  · have : hE₁.measure * hE₂.measure = 0 := by
      rcases h0 with h | h <;> simp [h]
    linarith [Jordan_inner_measure_nonneg (EuclideanSpace'.prod E₁ E₂)]
  · push Not at h0
    have hpos₁ : 0 < hE₁.measure := lt_of_le_of_ne hμ₁ (Ne.symm h0.1)
    have hpos₂ : 0 < hE₂.measure := lt_of_le_of_ne hμ₂ (Ne.symm h0.2)
    have hden : (0 : ℝ) < hE₁.measure + hE₂.measure + 1 := by positivity
    set δ := min (min (hE₁.measure / 2) (hE₂.measure / 2))
      (min (1 : ℝ) (ε / (hE₁.measure + hE₂.measure + 1))) with hδdef
    have hδpos : 0 < δ :=
      lt_min (lt_min (half_pos hpos₁) (half_pos hpos₂))
        (lt_min (by norm_num) (div_pos hε hden))
    have hm₁ : hE₁.measure - δ < Jordan_inner_measure E₁ := by
      rw [← hE₁.eq_inner]; linarith
    have hm₂ : hE₂.measure - δ < Jordan_inner_measure E₂ := by
      rw [← hE₂.eq_inner]; linarith
    obtain ⟨A, hA, hAE, hAμ⟩ := Jordan_inner_le hm₁
    obtain ⟨B, hB, hBF, hBμ⟩ := Jordan_inner_le hm₂
    have hprod_ge : (hA.prod hB).measure ≤
        Jordan_inner_measure (EuclideanSpace'.prod E₁ E₂) :=
      le_Jordan_inner (hA.prod hB) (EuclideanSpace'.prod_mono hAE hBF) hbound
    rw [IsElementary.measure_of_prod hA hB] at hprod_ge
    have hA_nn : 0 ≤ hA.measure := IsElementary.measure_nonneg hA
    have hδle₁ : δ ≤ hE₁.measure / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδle₂ : δ ≤ hE₂.measure / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hsub₂ : 0 ≤ hE₂.measure - δ := by nlinarith
    have hmul : (hE₁.measure - δ) * (hE₂.measure - δ) ≤ hA.measure * hB.measure :=
      mul_le_mul (le_of_lt hAμ) (le_of_lt hBμ) hsub₂ hA_nn
    have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hδε : δ * (hE₁.measure + hE₂.measure + 1) ≤ ε :=
      (le_div_iff₀ hden).mp ((min_le_right _ _).trans (min_le_right _ _))
    have : hE₁.measure * hE₂.measure ≤ (hE₁.measure - δ) * (hE₂.measure - δ) + ε := by
      calc
        hE₁.measure * hE₂.measure
            = (hE₁.measure - δ) * (hE₂.measure - δ) + δ * (hE₁.measure + hE₂.measure - δ) := by ring
        _ ≤ (hE₁.measure - δ) * (hE₂.measure - δ) + δ * (hE₁.measure + hE₂.measure + 1) := by
            nlinarith [hμ₁, hμ₂, hδpos.le, hδ1]
        _ ≤ (hE₁.measure - δ) * (hE₂.measure - δ) + ε := by nlinarith
    linarith

/-- Exercise 1.1.16 -/
theorem JordanMeasurable.prod {d₁ d₂:ℕ} {E₁: Set (EuclideanSpace' d₁)} {E₂: Set (EuclideanSpace' d₂)}
  (hE₁: JordanMeasurable E₁) (hE₂: JordanMeasurable E₂) : JordanMeasurable (EuclideanSpace'.prod E₁ E₂) := by
  have hbound := EuclideanSpace'.prod_isBounded hE₁.1 hE₂.1
  refine ⟨hbound, le_antisymm (Jordan_inner_le_outer hbound) ?_⟩
  calc Jordan_outer_measure (EuclideanSpace'.prod E₁ E₂)
      ≤ hE₁.measure * hE₂.measure := Jordan_outer_measure_prod_le hE₁ hE₂
    _ ≤ Jordan_inner_measure (EuclideanSpace'.prod E₁ E₂) :=
        Jordan_inner_measure_prod_ge hE₁ hE₂

/-- Jordan measure is multiplicative on products: μ(E₁ × E₂) = μ(E₁) \* μ(E₂). -/
theorem JordanMeasurable.measure_of_prod {d₁ d₂:ℕ} {E₁: Set (EuclideanSpace' d₁)} {E₂: Set (EuclideanSpace' d₂)}
  (hE₁: JordanMeasurable E₁) (hE₂: JordanMeasurable E₂)
  : (hE₁.prod hE₂).measure = hE₁.measure * hE₂.measure := by
  have hp := hE₁.prod hE₂
  refine le_antisymm ?_ ?_
  · rw [JordanMeasurable.eq_outer hp]
    exact Jordan_outer_measure_prod_le hE₁ hE₂
  · rw [JordanMeasurable.eq_inner hp]
    exact Jordan_inner_measure_prod_ge hE₁ hE₂

/-- Two sets are isometric if one is an orthogonal transformation plus translation of the other. -/
abbrev Isometric {d:ℕ} (E F: Set (EuclideanSpace' d)) : Prop :=
 ∃ A ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∃ x₀, F = ((fun x => WithLp.toLp 2 (Matrix.toLin' A x.ofLp)) '' E) + {x₀}

/-- Exercise 1.1.17 -/
theorem JordanMeasurable.measure_of_equidecomposable {d n:ℕ} {E F: Set (EuclideanSpace' d)}
  (hE: JordanMeasurable E) (hF: JordanMeasurable F)
  {P Q: Fin n → Set (EuclideanSpace' d)} (hP: ∀ i, JordanMeasurable (P i))
  (hPQ: ∀ i, Isometric (P i) (Q i))
  (hPE: E = ⋃ i, P i) (hQF: F = ⋃ i, Q i) (hPdisj: Set.PairwiseDisjoint .univ P)
  (hQdisj: Set.PairwiseDisjoint .univ (fun i ↦ (interior (Q i)))) : hE.measure = hF.measure := by
  -- [Exercise solution] (Upstream statement fix: added missing hypothesis `hP : ∀ i, JordanMeasurable (P i)`, since without measurability of the pieces the statement is false by the Banach-Tarski paradox in d = 3)
  classical
  have hQ_info : ∀ i, ∃ hQi : JordanMeasurable (Q i), hQi.measure = (hP i).measure := by
    intro i
    obtain ⟨A, hA, x₀, hQeq⟩ := hPQ i
    have hA_orth : A * star A = 1 := Matrix.mem_unitaryGroup_iff.mp hA
    have hdet_sq : A.det * A.det = 1 := by
      have h1 := congrArg Matrix.det hA_orth
      rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
        star_trivial, Matrix.det_one] at h1
      exact h1
    have hdet : A.det ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hdet_sq
      exact one_ne_zero hdet_sq.symm
    have habs_det : |A.det| = 1 := by
      have hsq : A.det ^ 2 = 1 := by simpa [sq] using hdet_sq
      rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
    let T := matEquiv A hdet
    have hT_jm : JordanMeasurable (T '' P i) := linear_aux T (hP i)
    have hT_meas : hT_jm.measure = (hP i).measure := by
      have h1 := (measure_linear_aux T).choose_spec.2 (P i) (hP i)
      rw [measure_linear_mat_aux A hdet, habs_det, one_mul] at h1
      exact h1
    have hQeq' : Q i = (T '' P i) + {x₀} := by
      rw [hQeq]
      rfl
    have hQi : JordanMeasurable (Q i) := by
      rw [hQeq']
      exact hT_jm.translate x₀
    refine ⟨hQi, ?_⟩
    have htr1 : (hT_jm.translate x₀).measure ≤ hT_jm.measure :=
      JordanMeasurable.measure_of_translate hT_jm x₀
    have htr2 : ((hT_jm.translate x₀).translate (-x₀)).measure ≤ (hT_jm.translate x₀).measure :=
      JordanMeasurable.measure_of_translate (hT_jm.translate x₀) (-x₀)
    have hback_set : ((T '' P i) + {x₀}) + {-x₀} = T '' P i := by
      ext y; simp only [Set.mem_add, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, ⟨w, hw, t, rfl, rfl⟩, s, rfl, rfl⟩
        simpa [add_assoc] using hw
      · intro hy
        exact ⟨y + x₀, ⟨y, hy, x₀, rfl, rfl⟩, -x₀, rfl, by abel⟩
    have hback_meas : ((hT_jm.translate x₀).translate (-x₀)).measure = hT_jm.measure := by
      rw [JordanMeasurable.eq_outer, JordanMeasurable.eq_outer, hback_set]
    have htr : (hT_jm.translate x₀).measure = hT_jm.measure :=
      le_antisymm htr1 (hback_meas ▸ htr2)
    have heq_m : hQi.measure = (hT_jm.translate x₀).measure := by
      rw [JordanMeasurable.eq_outer, JordanMeasurable.eq_outer, hQeq']
    rw [heq_m, htr, hT_meas]
  choose hQ hQ_meas using hQ_info
  have hQ_int_info : ∀ i, ∃ hQi : JordanMeasurable (interior (Q i)), hQi.measure = (hP i).measure := by
    intro i
    have h_bdd : Bornology.IsBounded (interior (Q i)) := (hQ i).1.subset interior_subset
    have h_in_eq : Jordan_inner_measure (interior (Q i)) = (hQ i).measure := by
      rw [inner_measure_of_interior_aux (hQ i).1, ← JordanMeasurable.eq_inner (hQ i)]
    have h_out_le : Jordan_outer_measure (interior (Q i)) ≤ (hQ i).measure := by
      rw [JordanMeasurable.eq_outer (hQ i)]
      exact Jordan_outer_mono interior_subset (hQ i).1
    have hQi : JordanMeasurable (interior (Q i)) :=
      ⟨h_bdd, le_antisymm (Jordan_inner_le_outer h_bdd) (h_out_le.trans h_in_eq.symm.le)⟩
    refine ⟨hQi, ?_⟩
    rw [JordanMeasurable.eq_inner hQi, h_in_eq, hQ_meas i]
  choose hQint hQint_meas using hQ_int_info
  have hsum_disj : ∀ (R : Fin n → Set (EuclideanSpace' d)) (hR : ∀ i, JordanMeasurable (R i)),
      Set.PairwiseDisjoint .univ R → ∀ s : Finset (Fin n),
        ∃ hS : JordanMeasurable (⋃ i ∈ s, R i), hS.measure = ∑ i ∈ s, (hR i).measure := by
    intro R hR hRdisj s
    induction s using Finset.induction_on with
    | empty =>
      have hemp : (⋃ i ∈ (∅ : Finset (Fin n)), R i) = ∅ := by simp
      refine ⟨by rw [hemp]; exact JordanMeasurable.empty d, ?_⟩
      have hm : ∀ h0 : JordanMeasurable (⋃ i ∈ (∅ : Finset (Fin n)), R i), h0.measure = 0 := fun h0 ↦ by
        have h1 : h0.measure = (JordanMeasurable.empty d).measure := by
          rw [JordanMeasurable.eq_outer h0, JordanMeasurable.eq_outer (JordanMeasurable.empty d), hemp]
        rw [h1, JordanMeasurable.mes_of_empty d]
      rw [Finset.sum_empty]
      exact hm _
    | @insert a s ha ih =>
      obtain ⟨hS, hS_meas⟩ := ih
      have h_eq : (⋃ i ∈ insert a s, R i) = R a ∪ (⋃ i ∈ s, R i) := by
        ext x; simp
      have hdisj : Disjoint (R a) (⋃ i ∈ s, R i) := by
        rw [Set.disjoint_iUnion₂_right]
        intro b hb
        exact hRdisj (Set.mem_univ a) (Set.mem_univ b) (fun hab ↦ ha (hab ▸ hb))
      have hU : JordanMeasurable (⋃ i ∈ insert a s, R i) := by
        rw [h_eq]; exact (hR a).union hS
      refine ⟨hU, ?_⟩
      have heq_m : hU.measure = ((hR a).union hS).measure := by
        rw [JordanMeasurable.eq_outer hU, JordanMeasurable.eq_outer ((hR a).union hS), h_eq]
      rw [heq_m, JordanMeasurable.mes_of_disjUnion (hR a) hS hdisj, hS_meas, Finset.sum_insert ha]
  have hsum_sub : ∀ s : Finset (Fin n),
      ∃ hS : JordanMeasurable (⋃ i ∈ s, Q i), hS.measure ≤ ∑ i ∈ s, (hP i).measure := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hemp : (⋃ i ∈ (∅ : Finset (Fin n)), Q i) = ∅ := by simp
      refine ⟨by rw [hemp]; exact JordanMeasurable.empty d, ?_⟩
      have hm : ∀ h0 : JordanMeasurable (⋃ i ∈ (∅ : Finset (Fin n)), Q i), h0.measure = 0 := fun h0 ↦ by
        have h1 : h0.measure = (JordanMeasurable.empty d).measure := by
          rw [JordanMeasurable.eq_outer h0, JordanMeasurable.eq_outer (JordanMeasurable.empty d), hemp]
        rw [h1, JordanMeasurable.mes_of_empty d]
      rw [Finset.sum_empty, hm _]
    | @insert a s ha ih =>
      obtain ⟨hS, hS_le⟩ := ih
      have h_eq : (⋃ i ∈ insert a s, Q i) = Q a ∪ (⋃ i ∈ s, Q i) := by
        ext x; simp
      have hU : JordanMeasurable (⋃ i ∈ insert a s, Q i) := by
        rw [h_eq]; exact (hQ a).union hS
      refine ⟨hU, ?_⟩
      have heq_m : hU.measure = ((hQ a).union hS).measure := by
        rw [JordanMeasurable.eq_outer hU, JordanMeasurable.eq_outer ((hQ a).union hS), h_eq]
      rw [heq_m, Finset.sum_insert ha]
      calc ((hQ a).union hS).measure
          ≤ (hQ a).measure + hS.measure := JordanMeasurable.mes_of_union (hQ a) hS
        _ ≤ (hP a).measure + ∑ i ∈ s, (hP i).measure := add_le_add (hQ_meas a).le hS_le
  obtain ⟨hE', hE'_meas⟩ := hsum_disj P hP hPdisj Finset.univ
  have hE_eq_sum : hE.measure = ∑ i, (hP i).measure := by
    have hset : (⋃ i ∈ (Finset.univ : Finset (Fin n)), P i) = E := by
      rw [hPE]; ext x; simp
    have hm : hE.measure = hE'.measure := by
      rw [JordanMeasurable.eq_outer, JordanMeasurable.eq_outer, hset]
    rw [hm, hE'_meas]
  obtain ⟨hQintU, hQintU_meas⟩ := hsum_disj (fun i ↦ interior (Q i)) hQint hQdisj Finset.univ
  have h_le_F : ∑ i, (hP i).measure ≤ hF.measure := by
    have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin n)), interior (Q i)) ⊆ F := by
      rw [hQF]
      intro x hx
      obtain ⟨i, _, hxi⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion.mpr ⟨i, interior_subset hxi⟩
    have hm := JordanMeasurable.mono hQintU hF hsub
    rw [hQintU_meas] at hm
    simpa [hQint_meas] using hm
  obtain ⟨hF', hF'_le⟩ := hsum_sub Finset.univ
  have hF_le_sum : hF.measure ≤ ∑ i, (hP i).measure := by
    have hset : (⋃ i ∈ (Finset.univ : Finset (Fin n)), Q i) = F := by
      rw [hQF]; ext x; simp
    have hm : hF.measure = hF'.measure := by
      rw [JordanMeasurable.eq_outer, JordanMeasurable.eq_outer, hset]
    rw [hm]
    exact hF'_le
  linarith

/-- Exercise 1.1.18 (1) -/
-- The outer Jordan measure of a set equals the outer measure of its closure.
theorem JordanMeasurable.outer_measure_of_closure {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) :
  Jordan_outer_measure (closure E) = Jordan_outer_measure E := by
  -- [Exercise solution]
  exact outer_measure_of_closure_aux hE

/-- Exercise 1.1.18 (2) -/
-- The inner Jordan measure of a set equals the inner measure of its interior.
theorem JordanMeasurable.inner_measure_of_interior {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) :
  Jordan_inner_measure (interior E) = Jordan_inner_measure E := by
  -- [Exercise solution]
  exact inner_measure_of_interior_aux hE

/-- Exercise 1.1.18 (3) -/
-- A bounded set is Jordan measurable if and only if its boundary is Jordan null.
theorem JordanMeasurable.iff_boundary_null {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) :
  JordanMeasurable E ↔ JordanMeasurable.null (frontier E) := by
  -- [Exercise solution]
  classical
  rw [JordanMeasurable.null_iff]
  have hfr_bdd : Bornology.IsBounded (frontier E) := hE.closure.subset frontier_subset_closure
  constructor
  · intro hJM
    refine ⟨hfr_bdd, le_antisymm ?_ (Jordan_outer_measure_nonneg _)⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have h12 := (JordanMeasurable.equiv hE).out 1 2
    obtain ⟨A, B, hA, hB, hAE, hEB, hdiff⟩ := h12.mp hJM ε hε
    -- Shrink A to an open elementary set A' ⊆ interior E of the same measure
    set TA := hA.partition.choose
    have hTA_disj : (TA : Set (Box d)).PairwiseDisjoint Box.toSet := hA.partition.choose_spec.1
    have hA_eq : A = ⋃ Q ∈ TA, Q.toSet := hA.partition.choose_spec.2
    let TA' := TA.filter (fun Q ↦ ∀ i, (Q.side i).a < (Q.side i).b)
    let Q_op : Box d → Box d := fun Q ↦ ⟨fun i ↦ BoundedInterval.Ioo (Q.side i).a (Q.side i).b⟩
    set A' := ⋃ Q ∈ TA', (Q_op Q).toSet
    have hA'_elem := IsElementary.iUnion_box TA' Q_op
    have hA'_open : IsOpen A' := isOpen_biUnion fun Q _ ↦ Box.isOpen_Ioo Q
    have hA'_sub : A' ⊆ interior E := interior_maximal (fun x hx ↦ by
      obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp hx
      exact hAE (hA_eq ▸ Set.mem_iUnion₂.mpr ⟨Q, (Finset.mem_filter.mp hQ).1,
        fun i ↦ (Q.side i).Ioo_subset _ (hxQ i)⟩)) hA'_open
    have hTA'_disj : (TA' : Set (Box d)).PairwiseDisjoint (fun Q ↦ (Q_op Q).toSet) := by
      intro Q₁ hQ₁ Q₂ hQ₂ hne
      have h1 : (Q_op Q₁).toSet ⊆ Q₁.toSet := fun x hx i ↦ (Q₁.side i).Ioo_subset _ (hx i)
      have h2 : (Q_op Q₂).toSet ⊆ Q₂.toSet := fun x hx i ↦ (Q₂.side i).Ioo_subset _ (hx i)
      exact (hTA_disj (Finset.mem_filter.mp hQ₁).1 (Finset.mem_filter.mp hQ₂).1 hne).mono h1 h2
    have hA'_meas : hA'_elem.measure = hA.measure := by
      rw [IsElementary.measure_iUnion_box_eq TA' Q_op hTA'_disj hA'_elem, hA.measure_eq hTA_disj hA_eq]
      rw [← Finset.sum_filter_add_sum_filter_not TA (fun Q ↦ ∀ i, (Q.side i).a < (Q.side i).b)]
      have h0 : ∑ Q ∈ TA.filter (fun Q ↦ ¬ ∀ i, (Q.side i).a < (Q.side i).b), |Q|ᵥ = 0 := by
        apply Finset.sum_eq_zero
        intro Q hQ
        have hnot := (Finset.mem_filter.mp hQ).2
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [BoundedInterval.length, max_eq_right (sub_nonpos.mpr hi)]
      rw [h0, add_zero]
    -- Enlarge B to a closed elementary set B' ⊇ closure E of measure ≤ hB.measure
    set TB := hB.partition.choose
    have hTB_disj : (TB : Set (Box d)).PairwiseDisjoint Box.toSet := hB.partition.choose_spec.1
    have hB_eq : B = ⋃ Q ∈ TB, Q.toSet := hB.partition.choose_spec.2
    let Q_cl : Box d → Box d := fun Q ↦ ⟨fun i ↦ BoundedInterval.Icc (Q.side i).a (Q.side i).b⟩
    set B' := ⋃ Q ∈ TB, (Q_cl Q).toSet
    have hB'_elem := IsElementary.iUnion_box TB Q_cl
    have hB'_closed : IsClosed B' := isClosed_biUnion_finset fun Q _ ↦ Box.isClosed_Icc Q
    have hB'_sup : closure E ⊆ B' := closure_minimal (fun x hx ↦ by
      obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp (hB_eq ▸ hEB hx)
      exact Set.mem_iUnion₂.mpr ⟨Q, hQ, fun i ↦ (Q.side i).subset_Icc _ (hxQ i)⟩) hB'_closed
    have hB'_meas : hB'_elem.measure ≤ hB.measure := by
      calc hB'_elem.measure ≤ ∑ Q ∈ TB, |Q_cl Q|ᵥ := IsElementary.measure_iUnion_box_le TB Q_cl hB'_elem
        _ = ∑ Q ∈ TB, |Q|ᵥ := Finset.sum_congr rfl fun Q _ ↦ Box.volume_Icc Q
        _ = hB.measure := (hB.measure_eq hTB_disj hB_eq).symm
    have hfr_sub : frontier E ⊆ B' \ A' := fun x ⟨hx_cl, hx_int⟩ ↦ ⟨hB'_sup hx_cl, fun hxA ↦ hx_int (hA'_sub hxA)⟩
    have hA'B' : A' ⊆ B' := fun x hx ↦ hB'_sup (closure_mono (interior_subset) (subset_closure (hA'_sub hx)))
    have hadd' := IsElementary.measure_of_disjUnion hA'_elem (hB'_elem.sdiff hA'_elem) disjoint_sdiff_self_right
    have heq' := IsElementary.measure_eq_of_set_eq (hA'_elem.union (hB'_elem.sdiff hA'_elem)) hB'_elem
      (Set.union_sdiff_cancel hA'B')
    have haddB := IsElementary.measure_of_disjUnion hA (hB.sdiff hA) disjoint_sdiff_self_right
    have heqB := IsElementary.measure_eq_of_set_eq (hA.union (hB.sdiff hA)) hB
      (Set.union_sdiff_cancel (hAE.trans hEB))
    calc Jordan_outer_measure (frontier E)
        ≤ (hB'_elem.sdiff hA'_elem).measure := Jordan_outer_le (hB'_elem.sdiff hA'_elem) hfr_sub
      _ = hB'_elem.measure - hA'_elem.measure := by linarith
      _ ≤ hB.measure - hA.measure := by linarith
      _ = (hB.sdiff hA).measure := by linarith
      _ ≤ ε := hdiff
  · rintro ⟨_, hfr0⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hE_elem : IsElementary E := by
        rcases E.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · exact IsElementary.empty 0
        · have heq : E = Set.univ := by
            ext y; simp only [Set.mem_univ, iff_true]
            have : y = x := by apply PiLp.ext; intro i; exact i.elim0
            rwa [this]
          rw [heq]
          exact ⟨{⟨Fin.elim0⟩}, by ext y; simp [Box.mem_toSet]⟩
      exact hE_elem.jordanMeasurable
    · have h12 := (JordanMeasurable.equiv hE).out 1 2
      rw [h12]
      intro ε hε
      obtain ⟨C, hC, hfrC, hCμ⟩ := le_Jordan_outer (show Jordan_outer_measure (frontier E) < ε / 2 by linarith) hfr_bdd
      -- Thicken C into an open elementary set U ⊇ C with measure < ε
      set TC := hC.partition.choose
      have hTC_disj : (TC : Set (Box d)).PairwiseDisjoint Box.toSet := hC.partition.choose_spec.1
      have hC_eq : C = ⋃ Q ∈ TC, Q.toSet := hC.partition.choose_spec.2
      have hTC_pos : (0 : ℝ) < (TC.card : ℝ) + 1 := Nat.cast_add_one_pos TC.card
      have hTC_den_pos : (0 : ℝ) < 2 * ((TC.card : ℝ) + 1) := mul_pos two_pos hTC_pos
      have hQ_thicken : ∀ Q : Box d, ∃ Q_op : Box d,
          IsOpen Q_op.toSet ∧ Q.toSet ⊆ Q_op.toSet ∧ |Q_op|ᵥ ≤ |Q|ᵥ + ε / (2 * ((TC.card : ℝ) + 1)) := by
        intro Q
        let f : ℝ → Box d := fun δ ↦ ⟨fun i ↦ BoundedInterval.Ioo ((Q.side i).a - δ) ((Q.side i).b + δ)⟩
        have hcont : Continuous (fun δ : ℝ ↦ |f δ|ᵥ) := by
          simp only [Box.volume, f, BoundedInterval.length]
          fun_prop
        have hf0 : |f 0|ᵥ = |Q|ᵥ := by
          simp [f, Box.volume, BoundedInterval.length]
        have h_at := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0))
          (ε / (2 * ((TC.card : ℝ) + 1))) (div_pos hε hTC_den_pos)
        obtain ⟨δ, hδ_pos, hδ⟩ := h_at
        have hδ2 : 0 < δ / 2 := half_pos hδ_pos
        have hdist : dist (δ / 2) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hδ2]; linarith
        have hle' := hδ hdist
        rw [Real.dist_eq, hf0, abs_lt] at hle'
        refine ⟨f (δ / 2), ?_, fun x hx i ↦ ?_, by linarith [hle'.2]⟩
        · have heq : (f (δ / 2)).toSet =
              ⋂ i : Fin d, (fun x : EuclideanSpace' d ↦ x i) ⁻¹'
                Set.Ioo ((Q.side i).a - δ / 2) ((Q.side i).b + δ / 2) := by
            ext x; simp [f, Box.mem_toSet]
          rw [heq]
          exact isOpen_iInter_of_finite fun i ↦ _root_.isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
        have hxi := (Q.side i).subset_Icc _ (hx i)
        simp only [f, BoundedInterval.set_Ioo, Set.mem_Ioo]
        exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
      choose Q_op hQ_op_open hQ_op_sup hQ_op_vol using hQ_thicken
      set U := ⋃ Q ∈ TC, (Q_op Q).toSet
      have hU_elem := IsElementary.iUnion_box TC Q_op
      have hU_open : IsOpen U := isOpen_biUnion fun Q hQ ↦ hQ_op_open Q
      have hfrU : frontier E ⊆ U := fun x hx ↦ by
        obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp (hC_eq ▸ hfrC hx)
        exact Set.mem_iUnion₂.mpr ⟨Q, hQ, hQ_op_sup Q hxQ⟩
      have hU_meas : hU_elem.measure < ε := by
        calc hU_elem.measure
            ≤ ∑ Q ∈ TC, |Q_op Q|ᵥ := IsElementary.measure_iUnion_box_le TC Q_op hU_elem
          _ ≤ ∑ Q ∈ TC, (|Q|ᵥ + ε / (2 * ((TC.card : ℝ) + 1))) := Finset.sum_le_sum fun Q _ ↦ hQ_op_vol Q
          _ = ∑ Q ∈ TC, |Q|ᵥ + (TC.card : ℝ) * (ε / (2 * ((TC.card : ℝ) + 1))) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          _ = hC.measure + ε / 2 * ((TC.card : ℝ) / ((TC.card : ℝ) + 1)) := by
              rw [← hC.measure_eq hTC_disj hC_eq,
                show (2 : ℝ) * ((TC.card : ℝ) + 1) = ((TC.card : ℝ) + 1) * 2 by ring, ← div_div]
              ring
          _ ≤ hC.measure + ε / 2 * 1 := by
              gcongr
              exact div_le_one_of_le₀ (by linarith) hTC_pos.le
          _ < ε := by linarith
      -- Cover E by a large closed box M
      obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hE
      set R : ℝ := max R₀ 0 + 1
      have hR_pos : 0 < R := by positivity
      let M : Box d := ⟨fun _ ↦ BoundedInterval.Icc (-R) R⟩
      have hE_sub_M : E ⊆ M.toSet := by
        intro x hx i
        have hmem := hR₀ hx
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        have hxi := (EuclideanSpace'.coord_le_norm x i).trans hmem
        have habs : |x i| < R := lt_of_le_of_lt hxi (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
        exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
      -- Get Lebesgue number δ > 0 for frontier E ⊆ U
      have hfr_cpt : IsCompact (frontier E) :=
        Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_frontier, hfr_bdd⟩
      have h_ball : ∀ x : EuclideanSpace' d, ∃ r > 0, x ∈ frontier E → Metric.ball x (2 * r) ⊆ U := by
        intro x
        by_cases hx : x ∈ frontier E
        · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU_open x (hfrU hx)
          exact ⟨r / 2, half_pos hr, fun _ ↦ by simpa [show 2 * (r / 2) = r by ring] using hsub⟩
        · exact ⟨1, one_pos, fun h ↦ absurd h hx⟩
      have h_leb : ∃ δ > 0, ∀ x ∈ frontier E, Metric.ball x δ ⊆ U := by
        rcases (frontier E).eq_empty_or_nonempty with h_emp | h_ne
        · exact ⟨1, one_pos, fun x hx ↦ by rw [h_emp] at hx; exact hx.elim⟩
        · choose r hr_pos hr_sub using h_ball
          have hcov : frontier E ⊆ ⋃ x : frontier E, Metric.ball x.1 (r x.1) := fun x hx ↦
            Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x)⟩
          obtain ⟨F, hF_cov⟩ := hfr_cpt.elim_finite_subcover (fun x : frontier E ↦ Metric.ball x.1 (r x.1))
            (fun _ ↦ Metric.isOpen_ball) hcov
          have hF_ne : F.Nonempty := by
            obtain ⟨y, hy⟩ := h_ne
            obtain ⟨x, hxF, _⟩ := Set.mem_iUnion₂.mp (hF_cov hy)
            exact ⟨x, hxF⟩
          set δ : ℝ := F.inf' hF_ne (fun x ↦ r x.1)
          have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun x _ ↦ hr_pos x.1
          refine ⟨δ, hδ_pos, fun y hy z hz ↦ ?_⟩
          obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF_cov hy)
          have hδ_le : δ ≤ r x.1 := Finset.inf'_le (fun x ↦ r x.1) hxF
          have hzx : dist z x.1 < 2 * r x.1 :=
            (dist_triangle z y x.1).trans_lt (by linarith [Metric.mem_ball.mp hz, Metric.mem_ball.mp hyx])
          exact hr_sub x.1 x.2 (Metric.mem_ball.mpr hzx)
      obtain ⟨δ, hδ_pos, hδ⟩ := h_leb
      -- Subdivide M into subboxes of diameter < δ
      set diam : ℝ := Real.sqrt (∑ i : Fin d, ((M.side i).b - (M.side i).a)^2)
      obtain ⟨N, hN_gt⟩ := exists_nat_gt (diam / δ)
      set N' : ℕ := max N 1
      have hN'_pos : 0 < N' := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
      have hN'_real : (0 : ℝ) < N' := Nat.cast_pos.mpr hN'_pos
      have hdiam_lt : diam / N' < δ := by
        have : diam / δ < N' := lt_of_lt_of_le hN_gt (by exact_mod_cast le_max_left N 1)
        exact (div_lt_iff₀ hN'_real).mpr ((div_lt_iff₀ hδ_pos).mp this |>.trans_eq (mul_comm _ _))
      have hM_lt : ∀ i, (M.side i).a < (M.side i).b := fun i ↦ by
        simp only [M]; linarith
      have hM_le : ∀ i, (M.side i).a ≤ (M.side i).b := fun i ↦ (hM_lt i).le
      let I_in : Finset (Fin d → Fin N') := Finset.univ.filter (fun κ ↦ (Box.sub_Icc M N' κ).toSet ⊆ E)
      set A := ⋃ κ ∈ I_in, (Box.sub_Ioo M N' κ).toSet
      set B := (⋃ κ ∈ I_in, (Box.sub_Icc M N' κ).toSet) ∪ U
      have hA_elem := IsElementary.iUnion_box I_in (Box.sub_Ioo M N')
      have hB_elem := (IsElementary.iUnion_box I_in (Box.sub_Icc M N')).union hU_elem
      have hAE : A ⊆ E := by
        intro x hx
        obtain ⟨κ, hκ, hxκ⟩ := Set.mem_iUnion₂.mp hx
        exact (Finset.mem_filter.mp hκ).2 (Box.sub_Ioo_subset_sub_Icc M N' κ hxκ)
      have hEB : E ⊆ B := by
        intro x hxE
        obtain ⟨κ, hxκ⟩ := Box.mem_sub_Icc_of_mem_Icc M hN'_pos (fun i ↦ hE_sub_M hxE i)
        by_cases hsub : (Box.sub_Icc M N' κ).toSet ⊆ E
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨κ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩, hxκ⟩)
        · rw [Set.not_subset] at hsub
          obtain ⟨y, hyκ, hyEc⟩ := hsub
          have hconv := (Box.sub_Icc_convex M N' κ).isPreconnected
          obtain ⟨z, hzκ, hz_fr⟩ := hconv.inter_frontier_nonempty ⟨x, hxκ, hxE⟩ ⟨y, hyκ, hyEc⟩
          have hdist : dist x z < δ :=
            lt_of_le_of_lt (Box.sub_Icc_dist_le M hN'_pos hM_le κ hxκ hzκ) hdiam_lt
          exact Or.inr (hδ z hz_fr (Metric.mem_ball.mpr hdist))
      have hA_meas : hA_elem.measure = ∑ κ ∈ I_in, |Box.sub_Ioo M N' κ|ᵥ :=
        IsElementary.measure_iUnion_box_eq I_in (Box.sub_Ioo M N')
          ((Box.sub_Ioo_pairwiseDisjoint M hN'_pos hM_lt).subset (Set.subset_univ _)) hA_elem
      have hB_meas : hB_elem.measure ≤ (∑ κ ∈ I_in, |Box.sub_Icc M N' κ|ᵥ) + hU_elem.measure := by
        have h1 := IsElementary.measure_of_union (IsElementary.iUnion_box I_in (Box.sub_Icc M N')) hU_elem
        have h2 := IsElementary.measure_iUnion_box_le I_in (Box.sub_Icc M N')
          (IsElementary.iUnion_box I_in (Box.sub_Icc M N'))
        have hm := IsElementary.measure_eq_of_set_eq hB_elem
          ((IsElementary.iUnion_box I_in (Box.sub_Icc M N')).union hU_elem) rfl
        linarith
      have hvol_eq : ∑ κ ∈ I_in, |Box.sub_Icc M N' κ|ᵥ = ∑ κ ∈ I_in, |Box.sub_Ioo M N' κ|ᵥ :=
        Finset.sum_congr rfl fun κ _ ↦ by
          rw [Box.volume_sub_Icc M hN'_pos hM_le κ, Box.volume_sub_Ioo M hN'_pos hM_le κ]
      have hadd' := IsElementary.measure_of_disjUnion hA_elem (hB_elem.sdiff hA_elem) disjoint_sdiff_self_right
      have heq' := IsElementary.measure_eq_of_set_eq (hA_elem.union (hB_elem.sdiff hA_elem)) hB_elem
        (Set.union_sdiff_cancel (hAE.trans hEB))
      refine ⟨A, B, hA_elem, hB_elem, hAE, hEB, ?_⟩
      linarith

/-- The unit square with all rational points removed (not Jordan measurable). -/
abbrev bullet_riddled_square : Set (EuclideanSpace' 2) := { x | ∀ i, x i ∈ Set.Icc 0 1 ∧ x i ∉ (fun (q:ℚ) ↦ (q:ℝ)) '' .univ}

/-- The set of rational points in the unit square (not Jordan measurable). -/
abbrev bullets : Set (EuclideanSpace' 2) := { x | ∀ i, x i ∈ Set.Icc 0 1 ∧ x i ∈ (fun (q:ℚ) ↦ (q:ℝ)) '' .univ}

/-- The bullet-riddled square has inner Jordan measure 0 (no elementary subset). -/
theorem bullet_riddled_square.inner : Jordan_inner_measure bullet_riddled_square = 0 := by
  -- [Exercise solution]
  apply le_antisymm _ (Jordan_inner_measure_nonneg _)
  apply csSup_le (Jordan_inner_nonempty _)
  rintro _ ⟨A, hA, hA_sub, rfl⟩
  set T := hA.partition.choose
  have hT_disj : (T : Set (Box 2)).PairwiseDisjoint Box.toSet := hA.partition.choose_spec.1
  have hA_eq : A = ⋃ B ∈ T, B.toSet := hA.partition.choose_spec.2
  rw [hA.measure_eq hT_disj hA_eq]
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro B hB
  by_contra hne0
  have hB_nn : 0 ≤ |B|ᵥ := by
    rw [← IsElementary.measure_of_box B]; exact IsElementary.measure_nonneg _
  have hB_pos : 0 < |B|ᵥ := lt_of_le_of_ne hB_nn (Ne.symm hne0)
  have hside_pos : ∀ i : Fin 2, 0 < |(B.side i)|ₗ := by
    intro i
    by_contra hle0
    have h0 : |(B.side i)|ₗ = 0 := le_antisymm (not_lt.mp hle0) (BoundedInterval.length_nonneg _)
    have : |B|ᵥ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
    linarith
  have hlt : ∀ i : Fin 2, (B.side i).a < (B.side i).b := by
    intro i
    have := hside_pos i
    simp only [BoundedInterval.length, lt_max_iff] at this
    rcases this with h | h
    · linarith
    · linarith
  have hq : ∀ i : Fin 2, ∃ q : ℚ, (q : ℝ) ∈ Set.Ioo (B.side i).a (B.side i).b := fun i ↦
    exists_rat_btwn (hlt i)
  choose q hq using hq
  let x : EuclideanSpace' 2 := .toLp 2 (fun i ↦ (q i : ℝ))
  have hxB : x ∈ B.toSet := fun i ↦ (B.side i).Ioo_subset _ (hq i)
  have hx_brs : x ∈ bullet_riddled_square := hA_sub (hA_eq ▸ Set.mem_iUnion₂.mpr ⟨B, hB, hxB⟩)
  exact (hx_brs 0).2 ⟨q 0, Set.mem_univ _, rfl⟩

/-- The bullet-riddled square has outer Jordan measure 1 (fills the unit square). -/
theorem bullet_riddled_square.outer : Jordan_outer_measure bullet_riddled_square = 1 := by
  -- [Exercise solution]
  let B₀ : Box 2 := ⟨fun _ ↦ BoundedInterval.Icc 0 1⟩
  have h_sub : bullet_riddled_square ⊆ B₀.toSet := fun x hx i ↦ (hx i).1
  have hB₀_bdd : Bornology.IsBounded B₀.toSet := (IsElementary.box B₀).isBounded
  have h_bdd : Bornology.IsBounded bullet_riddled_square := hB₀_bdd.subset h_sub
  have h_cl : B₀.toSet ⊆ closure bullet_riddled_square := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro r hr
    have hcoord : ∀ i : Fin 2, ∃ y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 ∧ Irrational y ∧ |x i - y| < r / 4 := by
      intro i
      have hxi : x i ∈ Set.Icc (0 : ℝ) 1 := hx i
      set a := max 0 (x i - r / 4)
      set b := min 1 (x i + r / 4)
      have hab : a < b := by
        simp only [a, b, max_lt_iff, lt_min_iff]
        exact ⟨⟨by norm_num, by linarith [hxi.2]⟩, ⟨by linarith [hxi.1], by linarith⟩⟩
      obtain ⟨y, hy_irr, hya, hyb⟩ := exists_irrational_btwn hab
      have hy01 : y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(le_max_left 0 _).trans hya.le, hyb.le.trans (min_le_left 1 _)⟩
      have hdist : |x i - y| < r / 4 := by
        rw [abs_lt]
        have ha1 : x i - r / 4 ≤ a := le_max_right _ _
        have hb1 : b ≤ x i + r / 4 := min_le_right _ _
        constructor <;> linarith
      exact ⟨y, hy01, hy_irr, hdist⟩
    choose y hy01 hy_irr hy_dist using hcoord
    refine ⟨.toLp 2 y, fun i ↦ ⟨hy01 i, ?_⟩, ?_⟩
    · rintro ⟨q, _, hq⟩
      exact hy_irr i ⟨q, hq⟩
    · rw [dist_eq_norm, EuclideanSpace'.norm_eq]
      have hsq : ∑ i : Fin 2, ((x - .toLp 2 y) i)^2 < r^2 := by
        calc ∑ i : Fin 2, (x i - y i)^2
            ≤ ∑ _ : Fin 2, (r / 4)^2 := Finset.sum_le_sum fun i _ ↦ by
                have := hy_dist i
                nlinarith [abs_nonneg (x i - y i), sq_abs (x i - y i)]
          _ = 2 * (r / 4)^2 := by simp
          _ < r^2 := by nlinarith [sq_pos_of_pos hr]
      calc Real.sqrt (∑ i : Fin 2, ((x - .toLp 2 y) i)^2)
          < Real.sqrt (r^2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq
        _ = r := Real.sqrt_sq hr.le
  have hB₀_vol : |B₀|ᵥ = 1 := by simp [B₀, Box.volume, BoundedInterval.length]
  apply le_antisymm
  · calc Jordan_outer_measure bullet_riddled_square
        ≤ (IsElementary.box B₀).measure := Jordan_outer_le (IsElementary.box B₀) h_sub
      _ = 1 := by rw [IsElementary.measure_of_box, hB₀_vol]
  · calc (1 : ℝ) = (IsElementary.box B₀).measure := by rw [IsElementary.measure_of_box, hB₀_vol]
      _ = Jordan_outer_measure B₀.toSet := by
          rw [← JordanMeasurable.mes_of_elementary (IsElementary.box B₀),
            JordanMeasurable.eq_outer]
      _ ≤ Jordan_outer_measure (closure bullet_riddled_square) :=
          Jordan_outer_mono h_cl h_bdd.closure
      _ = Jordan_outer_measure bullet_riddled_square :=
          JordanMeasurable.outer_measure_of_closure h_bdd

/-- The rational points in the unit square have inner Jordan measure 0. -/
theorem bullets.inner : Jordan_inner_measure bullets = 0 := by
  -- [Exercise solution]
  apply le_antisymm _ (Jordan_inner_measure_nonneg _)
  apply csSup_le (Jordan_inner_nonempty _)
  rintro _ ⟨A, hA, hA_sub, rfl⟩
  set T := hA.partition.choose
  have hT_disj : (T : Set (Box 2)).PairwiseDisjoint Box.toSet := hA.partition.choose_spec.1
  have hA_eq : A = ⋃ B ∈ T, B.toSet := hA.partition.choose_spec.2
  rw [hA.measure_eq hT_disj hA_eq]
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro B hB
  by_contra hne0
  have hB_nn : 0 ≤ |B|ᵥ := by
    rw [← IsElementary.measure_of_box B]; exact IsElementary.measure_nonneg _
  have hB_pos : 0 < |B|ᵥ := lt_of_le_of_ne hB_nn (Ne.symm hne0)
  have hside_pos : ∀ i : Fin 2, 0 < |(B.side i)|ₗ := by
    intro i
    by_contra hle0
    have h0 : |(B.side i)|ₗ = 0 := le_antisymm (not_lt.mp hle0) (BoundedInterval.length_nonneg _)
    have : |B|ᵥ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
    linarith
  have hlt : ∀ i : Fin 2, (B.side i).a < (B.side i).b := by
    intro i
    have := hside_pos i
    simp only [BoundedInterval.length, lt_max_iff] at this
    rcases this with h | h <;> linarith
  have hirr : ∀ i : Fin 2, ∃ y : ℝ, Irrational y ∧ y ∈ Set.Ioo (B.side i).a (B.side i).b := fun i ↦
    exists_irrational_btwn (hlt i)
  choose y hy_irr hy_mem using hirr
  let x : EuclideanSpace' 2 := .toLp 2 y
  have hxB : x ∈ B.toSet := fun i ↦ (B.side i).Ioo_subset _ (hy_mem i)
  have hx_bul : x ∈ bullets := hA_sub (hA_eq ▸ Set.mem_iUnion₂.mpr ⟨B, hB, hxB⟩)
  obtain ⟨q, _, hq⟩ := (hx_bul 0).2
  exact hy_irr 0 ⟨q, hq⟩

/-- The rational points in the unit square have outer Jordan measure 1. -/
theorem bullets.outer : Jordan_outer_measure bullets = 1 := by
  -- [Exercise solution]
  let B₀ : Box 2 := ⟨fun _ ↦ BoundedInterval.Icc 0 1⟩
  have h_sub : bullets ⊆ B₀.toSet := fun x hx i ↦ (hx i).1
  have hB₀_bdd : Bornology.IsBounded B₀.toSet := (IsElementary.box B₀).isBounded
  have h_bdd : Bornology.IsBounded bullets := hB₀_bdd.subset h_sub
  have h_cl : B₀.toSet ⊆ closure bullets := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro r hr
    have hcoord : ∀ i : Fin 2, ∃ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ |x i - q| < r / 4 := by
      intro i
      have hxi : x i ∈ Set.Icc (0 : ℝ) 1 := hx i
      set a := max 0 (x i - r / 4)
      set b := min 1 (x i + r / 4)
      have hab : a < b := by
        simp only [a, b, max_lt_iff, lt_min_iff]
        exact ⟨⟨by norm_num, by linarith [hxi.2]⟩, ⟨by linarith [hxi.1], by linarith⟩⟩
      obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
      have hq01 : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(le_max_left 0 _).trans hqa.le, hqb.le.trans (min_le_left 1 _)⟩
      have hdist : |x i - q| < r / 4 := by
        rw [abs_lt]
        have ha1 : x i - r / 4 ≤ a := le_max_right _ _
        have hb1 : b ≤ x i + r / 4 := min_le_right _ _
        constructor <;> linarith
      exact ⟨q, hq01, hdist⟩
    choose q hq01 hq_dist using hcoord
    refine ⟨.toLp 2 (fun i ↦ (q i : ℝ)), fun i ↦ ⟨hq01 i, ⟨q i, Set.mem_univ _, rfl⟩⟩, ?_⟩
    rw [dist_eq_norm, EuclideanSpace'.norm_eq]
    have hsq : ∑ i : Fin 2, ((x - .toLp 2 (fun i ↦ (q i : ℝ))) i)^2 < r^2 := by
      calc ∑ i : Fin 2, (x i - q i)^2
          ≤ ∑ _ : Fin 2, (r / 4)^2 := Finset.sum_le_sum fun i _ ↦ by
              have := hq_dist i
              nlinarith [abs_nonneg (x i - q i), sq_abs (x i - q i)]
        _ = 2 * (r / 4)^2 := by simp
        _ < r^2 := by nlinarith [sq_pos_of_pos hr]
    calc Real.sqrt (∑ i : Fin 2, ((x - .toLp 2 (fun i ↦ (q i : ℝ))) i)^2)
        < Real.sqrt (r^2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq
      _ = r := Real.sqrt_sq hr.le
  have hB₀_vol : |B₀|ᵥ = 1 := by simp [B₀, Box.volume, BoundedInterval.length]
  apply le_antisymm
  · calc Jordan_outer_measure bullets
        ≤ (IsElementary.box B₀).measure := Jordan_outer_le (IsElementary.box B₀) h_sub
      _ = 1 := by rw [IsElementary.measure_of_box, hB₀_vol]
  · calc (1 : ℝ) = (IsElementary.box B₀).measure := by rw [IsElementary.measure_of_box, hB₀_vol]
      _ = Jordan_outer_measure B₀.toSet := by
          rw [← JordanMeasurable.mes_of_elementary (IsElementary.box B₀),
            JordanMeasurable.eq_outer]
      _ ≤ Jordan_outer_measure (closure bullets) :=
          Jordan_outer_mono h_cl h_bdd.closure
      _ = Jordan_outer_measure bullets :=
          JordanMeasurable.outer_measure_of_closure h_bdd

/-- The bullet-riddled square is not Jordan measurable (inner ≠ outer). -/
theorem bullet_riddled_square.not_jordanMeasurable : ¬ JordanMeasurable bullet_riddled_square := by
  -- [Exercise solution]
  intro hJM
  have := hJM.2
  rw [_root_.bullet_riddled_square.inner, _root_.bullet_riddled_square.outer] at this
  norm_num at this

/-- The set of rational points is not Jordan measurable (inner ≠ outer). -/
theorem bullets.not_jordanMeasurable : ¬ JordanMeasurable bullets := by
  -- [Exercise solution]
  intro hJM
  have := hJM.2
  rw [_root_.bullets.inner, _root_.bullets.outer] at this
  norm_num at this

/-- Exercise 1.1.19 (Caratheodory property) -/
theorem JordanMeasurable.caratheodory {d:ℕ} {E F: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) (hF: IsElementary F) :
  Jordan_outer_measure E = Jordan_outer_measure (E ∩ F) + Jordan_outer_measure (E \ F) := by
  -- [Exercise solution]
  apply le_antisymm
  · have h_eq : E = (E ∩ F) ∪ (E \ F) := (Set.inter_union_sdiff E F).symm
    conv_lhs => rw [h_eq]
    exact Jordan_outer_subadd (hE.subset Set.inter_subset_left) (hE.subset Set.sdiff_subset)
  · apply le_csInf
    · obtain ⟨A, hA, hEA⟩ := IsElementary.contains_bounded hE
      exact ⟨hA.measure, A, hA, hEA, rfl⟩
    · rintro _ ⟨A, hA, hEA, rfl⟩
      have h1 : Jordan_outer_measure (E ∩ F) ≤ (hA.inter hF).measure :=
        Jordan_outer_le (hA.inter hF) (Set.inter_subset_inter_left F hEA)
      have h2 : Jordan_outer_measure (E \ F) ≤ (hA.sdiff hF).measure :=
        Jordan_outer_le (hA.sdiff hF) (Set.sdiff_subset_sdiff_left hEA)
      have hdisj : Disjoint (A ∩ F) (A \ F) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
      have hadd := IsElementary.measure_of_disjUnion (hA.inter hF) (hA.sdiff hF) hdisj
      have heq := IsElementary.measure_eq_of_set_eq ((hA.inter hF).union (hA.sdiff hF)) hA
        (Set.inter_union_sdiff A F)
      linarith
